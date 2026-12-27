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
private def s2722803 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126456722931776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 123709085524113) (lf 1153061709118554334)) (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 105015642742935) (lf 123710025195679) (lf 3350935)) (node (lf 118208171532435) (lf 106115691372719) (lf 136904835916005) (lf 109960827043856)) (node (lf 6509797393) (lf 8486466157489704943750) (lf 62129856716849) (lf 1376291))) (node (node (node (lf 13221601413) (lf 1925187) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 14094467220) (lf 141304224751841)) (node (lf 10134659219) (lf 1531963) (lf 6510338129) (lf 3473751)) (node (lf 3825410057) (lf 1581121) (lf 9150666052579048063176) (lf 10201096216)) (node (lf 125906229436549) (lf 1794253) (lf 9445818464107210014896) (lf 12215189558))) (node (node (node (lf 1122313) (lf 15772221512) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 1761433) (lf 3326211)) (node (lf 10268876947) (lf 106115557187765) (lf 1062975421309026468) (lf 3244399)) (node (lf 103914386186389) (lf 1630403) (lf 132507057823917) (lf 98966515908636)) (node (lf 819750800968704134) (lf 1062963875027648652) (lf 1024053) (lf 105565196386356))) (node (node (node (lf 110512261177481) (lf 15772418144) (lf 110512261177481) (lf 110512261177481)) (lf 837769598330101906) (lf 16846119067) (lf 3195179)) (node (lf 47830433718291) (lf 7084401006900703232156) (lf 1071984270166769830) (lf 3359103)) (node (lf 999903581552459926) (lf 1630279) (lf 140203907735783) (lf 11275583518)) (node (lf 1532077) (lf 62127843434569) (lf 141304224653501) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 8855378520966094717072) (lf 1148555359906676926)) (node (node (lf 113811198828687) (lf 16913358972) (lf 113811198828687) (lf 113811198828687)) (lf 104465886920854) (lf 123710025097375) (lf 3178821)) (node (lf 118209782210711) (lf 140200686117039) (lf 132506789404873) (lf 15771762704)) (node (lf 6510092313) (lf 12101532526851584983048) (lf 13577312605488242360368) (lf 1597475))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 188022797295638) (lf 141304224555201)) (node (lf 10403111059) (lf 16845873339) (lf 17248821457) (lf 3318163)) (node (lf 1269787) (lf 141300197744817) (lf 909419) (lf 123155503644696)) (node (lf 1368103) (lf 1794243) (lf 9445818463007429755056) (lf 13423149128))) (node (node (node (lf 9739988966106397196292) (lf 139651399532616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 132503030833297) (lf 16711868569) (lf 3547567)) (node (lf 86321931657349) (lf 139100906021045) (lf 1612349146718330950) (lf 3457393)) (node (lf 103364630364308) (lf 55530505183301) (lf 139104127590573) (lf 13087506460)) (node (lf 92919941079177) (lf 100949364644900102929432590) (lf 17249018089) (lf 117659824472116))) (node (node (node (lf 7379454317793767399558) (lf 139653010145376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 103366241173668) (lf 68725987057741) (lf 3457327)) (node (lf 47832446984211) (lf 69823350956091) (lf 66527500755045) (lf 3506559)) (node (lf 2080612377) (lf 56630687883271) (lf 140203907735727) (lf 10603749406)) (node (lf 128655344124076) (lf 53331750363153) (lf 139105000063164) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 14362001475) (lf 1409359877) (lf 1409359877)) (lf 91277957943850287122137102) (lf 1794259) (lf 141304359002305)) (node (node (lf 792713258540826760) (lf 139654083887216) (lf 792713258540826760) (lf 792713258540826760)) (lf 66524279136309) (lf 140202699612319) (lf 3457353)) (node (lf 7896026202252887867526) (lf 140200551866527) (lf 136905372803301) (lf 139647641436176)) (node (lf 99517413531813) (lf 13490512009) (lf 132507192107185) (lf 15301640227))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 11215908654132681342992) (lf 14967038151) (lf 9482770506747171700960)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 1876069) (lf 3359079)) (node (lf 102814874558611) (lf 140750441922748) (lf 2056427) (lf 15771828248)) (node (lf 96218610196615) (lf 6241787981) (lf 1859795) (lf 15436415078))) (node (node (node (lf 92919001325703) (lf 15772336214) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607889) (lf 2040009) (lf 3178773)) (node (lf 10268876933) (lf 139101174472885) (lf 1612349146650951718) (lf 3449251)) (node (lf 1302559) (lf 125907840344261) (lf 9298240007368015970476) (lf 125354795368476)) (node (lf 792726454291169416) (lf 14027448463) (lf 16980598971) (lf 15772057652))) (node (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (lf 103366241058964) (lf 1826911) (lf 3506485)) (node (lf 100615582834835) (lf 69823350956079) (lf 66527500755017) (lf 86871082516496)) (node (lf 6509813785) (lf 127007083520135) (lf 131407143362735) (lf 123155906297886)) (node (lf 11879686309) (lf 132506252353743) (lf 210015244632158) (lf 138550679928886)))) (node (node (node (node (lf 10000343173) (lf 15301640259) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 1728709) (lf 141304358904033)) (node (lf 936845489248239752) (lf 35737953542169) (lf 140202699514015) (lf 3342667)) (node (lf 1677910025) (lf 140200551768223) (lf 128108474212521) (lf 11275534360)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 141303419347121) (lf 16643981347))) (node (node (node (lf 11208417415) (lf 123158724870216) (lf 11208417415) (lf 11208417415)) (lf 106114751783057) (lf 999917328870719638) (lf 3162371)) (node (lf 29138736029701) (lf 35738222026781) (lf 130307497435301) (lf 3539303)) (node (lf 981886983952629915) (lf 1597507) (lf 62129722662957) (lf 139648178307096)) (node (lf 127004935774343) (lf 14027432077) (lf 1024121) (lf 16644374648))) (node (node (node (lf 110510650499205) (lf 139652339056726) (lf 110510650499205) (lf 110510650499205)) (lf 12148170899) (lf 1117015867253129368) (lf 3211559)) (node (lf 12147990677) (lf 103915996946589) (lf 131407143297191) (lf 3187075)) (node (lf 122608365592731) (lf 15369609413) (lf 69826572574799) (lf 136349911810076)) (node (lf 1044931881915957384) (lf 16040845519) (lf 9372081034554964132026) (lf 139650057355316))) (node (node (node (lf 918828891648401540) (lf 131956831289446) (lf 918828891648401540) (lf 918828891648401540)) (lf 1396149973103861782) (lf 69825364451415) (lf 3473719)) (node (lf 118208171548823) (lf 69823216672799) (lf 66528037642313) (lf 100065222246416)) (node (lf 1946361873) (lf 127008023044231) (lf 9372026984762365821102) (lf 131951999451166)) (node (lf 11611185293) (lf 132506252353741) (lf 141304358887615) (lf 109964048269376))))) (node (node (node (node (node (lf 1106053) (lf 15772155968) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 132505178546321) (lf 1153061709118554302)) (node (node (lf 113811198713999) (lf 16108052592) (lf 113811198713999) (lf 113811198713999)) (lf 104465887019174) (lf 140202833862871) (lf 3375425)) (node (lf 118209782145171) (lf 106115691372703) (lf 128108608659657) (lf 117657408552976)) (node (lf 6510092317) (lf 1646665) (lf 13577312605488510992464) (lf 12080021539))) (node (node (node (lf 11074183301) (lf 1597547) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 1761367) (lf 141304224751809)) (node (lf 10403094675) (lf 12819341499) (lf 1585320401457348688) (lf 3490135)) (node (lf 10330428896601853558792) (lf 11806208975238779568176) (lf 8855486620552901755048) (lf 13087473688)) (node (lf 810742502202318980) (lf 1695939) (lf 8892402629997261095088) (lf 12886278208))) (node (node (node (lf 40133852209159) (lf 131954818023496) (lf 40133852209159) (lf 40133852209159)) (lf 132503030833321) (lf 15101255881) (lf 3350935)) (node (lf 99516339626131) (lf 106115557187741) (lf 1062977070777794724) (lf 3285391)) (node (lf 103914386137229) (lf 1728707) (lf 139104396091597) (lf 100066027552796)) (node (lf 1035923583082487942) (lf 1695823) (lf 827445) (lf 12080144436))) (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 1126021967331868826) (lf 3260715)) (node (lf 30238650343447) (lf 9298023808194401697964) (lf 1071983720075411622) (lf 3383707)) (node (lf 999903581552459918) (lf 47834058006599) (lf 132507192058063) (lf 98966650126366)) (node (lf 1532079) (lf 62127843418185) (lf 140754468946156) (lf 117659958689846)))) (node (node (node (node (lf 1597575) (lf 139650862661696) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 8855446076609906933904) (lf 141304359002361)) (node (node (lf 783713206245908614) (lf 17047576702) (lf 783713206245908614) (lf 783713206245908614)) (lf 855784546461073558) (lf 140202833862815) (lf 3227975)) (node (lf 118209782145159) (lf 140200686117023) (lf 132506789404841) (lf 131951059927056)) (node (lf 6510092305) (lf 12101532530700077023240) (lf 13577312604388730732592) (lf 13422362659))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 62126769446959) (lf 188022327394326) (lf 141303956250849)) (node (lf 14161207443) (lf 12819325083) (lf 140752589668560) (lf 3375457)) (node (lf 87421711769747) (lf 141300197728433) (lf 1941739) (lf 125354526933016)) (node (lf 56628540203047) (lf 1925339) (lf 2056419) (lf 14362673238))) (node (node (node (lf 84122371432583) (lf 123159664394326) (lf 84122371432583) (lf 84122371432583)) (lf 106114751733905) (lf 1843401) (lf 3383707)) (node (lf 99516339658901) (lf 139100906021021) (lf 1612349146718330918) (lf 3482023)) (node (lf 103364630364300) (lf 55530236715013) (lf 130307497500845) (lf 109961632350236)) (node (lf 97318121824393) (lf 14027448519) (lf 17181909224) (lf 123157382692916))) (node (node (node (lf 7379454317793767399556) (lf 126459138850916) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 103366241173652) (lf 53332555702301) (lf 3211569)) (node (lf 47832447049751) (lf 35738356211759) (lf 57731273498697) (lf 3539327)) (node (lf 4362330141) (lf 98531217785703672605851654) (lf 132507191861423) (lf 13087522846)) (node (lf 1417261) (lf 62127843385361) (lf 140754468831420) (lf 15772074038)))) (node (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 1728659) (lf 141304358969585)) (node (node (lf 936828446616682632) (lf 138555109113976) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558553) (lf 140202699579599) (lf 3490121)) (node (lf 7896026205551489900678) (lf 105015642808479) (lf 132506789388489) (lf 85772107743256)) (node (lf 95119098552453) (lf 15638012101) (lf 141303419363537) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 17046683715) (lf 10134610055) (lf 10134610055)) (lf 106114751783081) (lf 14967038103) (lf 9482770506746634698944)) (node (lf 1220629) (lf 9224227824150620029082) (lf 130307497681061) (lf 3424615)) (node (lf 102815008776339) (lf 1153027620231151792) (lf 1941613) (lf 131951596797976)) (node (lf 127005338443943) (lf 7315497029) (lf 1859763) (lf 1376363))) (node (node (node (lf 110512261111943) (lf 131955757547606) (lf 110512261111943) (lf 110512261111943)) (lf 8855301943827497320592) (lf 1646745) (lf 3375385)) (node (lf 12147957909) (lf 106115557073053) (lf 131407277777063) (lf 3473785)) (node (lf 87421577519247) (lf 15369576645) (lf 9298226494919463764140) (lf 126454307012636)) (node (lf 1044931881915957412) (lf 14966972615) (lf 17114816731) (lf 131953475846196))) (node (node (node (lf 112710479126669) (lf 138553766936676) (lf 112710479126669) (lf 112710479126669)) (lf 1499191) (lf 69825498701911) (lf 3522869)) (node (lf 118207768879251) (lf 69823350956063) (lf 66528037642341) (lf 9663963152)) (node (lf 4362330129) (lf 127008023109831) (lf 140203773255855) (lf 125354929586206)) (node (lf 12685025453) (lf 123709085573265) (lf 210015244632126) (lf 139650191573046)))) (node (node (node (node (lf 11074084997) (lf 15302418532) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 1728661) (lf 141304358904001)) (node (lf 1204243) (lf 66524816023605) (lf 9371954918371161194702) (lf 3359055)) (node (lf 3825410071) (lf 7084410014100092207262) (lf 136905372803241) (lf 98966247473176)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 132507057660081) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 125357748158536) (lf 13355901063) (lf 13355901063)) (lf 132504104607919) (lf 1843415) (lf 3187075)) (node (lf 10182728842672787832836) (lf 35738221977645) (lf 1062977070778040516) (lf 3228009)) (node (lf 981886983818403986) (lf 565315) (lf 110016824868412175078228012) (lf 86871887822876)) (node (lf 127005875364007) (lf 15906480325) (lf 991333) (lf 16912810108))) (node (node (node (lf 92919001325701) (lf 125359358771296) (lf 92919001325701) (lf 92919001325701)) (lf 12550856883) (lf 16846151899) (lf 3227943)) (node (lf 12147925125) (lf 139100905971885) (lf 1071984270166999238) (lf 3219847)) (node (lf 105014031999119) (lf 13758931077) (lf 69826572574767) (lf 138548935098396)) (node (lf 1044931881915941000) (lf 16040714383) (lf 2072701) (lf 105565330604086))) (node (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (lf 1396146674501730326) (lf 69825364418639) (lf 3506487)) (node (lf 100615582834823) (lf 106115691405495) (lf 13282196226605860044900) (lf 105562780467216)) (node (lf 4362313753) (lf 8486466157489772093634) (lf 9372022478413690945710) (lf 136350046027806)) (node (lf 15906218149) (lf 123709085556881) (lf 141304358756543) (lf 117660629778496))))) (node (node (node (node (node (lf 1204357) (lf 131954281152576) (lf 1204357) (lf 1204357)) (lf 1433647) (lf 132506252353681) (lf 1153061709118423230)) (node (node (lf 96217938911367) (lf 16643981419) (lf 96217938911367) (lf 96217938911367)) (lf 104465887019158) (lf 123710025162911) (lf 3522881)) (node (lf 100615985488007) (lf 140200686117047) (lf 128108608659625) (lf 123154966773776)) (node (lf 4362280977) (lf 12101532530700077023300) (lf 13577312605488510992432) (lf 12214255651))) (node (node (node (lf 13221798021) (lf 1925315) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 52232641372183) (lf 141304224686305)) (node (lf 12013707411) (lf 12685107379) (lf 17248821471) (lf 3539287)) (node (lf 10268893321) (lf 106115691421873) (lf 9150666052578913616040) (lf 109961363914776)) (node (lf 1026915284316102788) (lf 1794255) (lf 9445818464107209818288) (lf 1376323))) (node (node (node (lf 40133852209157) (lf 136352864600136) (lf 40133852209157) (lf 40133852209157)) (lf 106114751766673) (lf 16711950551) (lf 3449251)) (node (lf 10537312403) (lf 139101174472891) (lf 1892455) (lf 3375473)) (node (lf 846763051944411276) (lf 1859779) (lf 139104396091565) (lf 105563585773596)) (node (lf 1035927981531652230) (lf 7449731143) (lf 2039929) (lf 13087703092))) (node (node (node (lf 7379382255801213173892) (lf 136354475212896) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11363464596172608667668) (lf 68725987057755) (lf 3309867)) (node (lf 47830836387863) (lf 9298023808194401632412) (lf 1908841) (lf 3441023)) (node (lf 999903581552427150) (lf 56630687899719) (lf 132507192058031) (lf 100066161770526)) (node (lf 1925295) (lf 62128917192781) (lf 1153060609606910140) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 13422362691) (lf 1597587) (lf 1597587)) (lf 7449468967) (lf 8855446076609772716176) (lf 141304359002353)) (node (node (lf 927837190414786694) (lf 136355548954736) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737953558581) (lf 140202699612375) (lf 3375433)) (node (lf 7895918115861830975622) (lf 105015911309471) (lf 136904835915945) (lf 136349106503696)) (node (lf 319523) (lf 12101532530700077006856) (lf 141303419363565) (lf 14362001443))) (node (node (node (lf 10134560903) (lf 16644595832) (lf 10134560903) (lf 10134560903)) (lf 62126769446957) (lf 1540282755446259734) (lf 141303956250817)) (node (lf 12013756563) (lf 16845889723) (lf 15504023779) (lf 3490145)) (node (lf 102815008792731) (lf 106115624304816) (lf 1958123) (lf 126454038577176)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 2056403) (lf 15033761888))) (node (node (node (lf 92918464454791) (lf 125358687682646) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607913) (lf 2040033) (lf 3211529)) (node (lf 10537345173) (lf 106115557138605) (lf 1612345848116068390) (lf 3252619)) (node (lf 846763051944411276) (lf 11953940561512599404548) (lf 139104127393965) (lf 117658213859356)) (node (lf 128104984289445) (lf 14966989007) (lf 17114833147) (lf 125356405981236))) (node (node (node (lf 86321394720901) (lf 15772450916) (lf 86321394720901) (lf 86321394720901)) (lf 99517749035156) (lf 68725987057693) (lf 3244337)) (node (lf 47832446984199) (lf 35738356211743) (lf 66528037642343) (lf 83572547584016)) (node (lf 6509813789) (lf 127007486189767) (lf 140203773452495) (lf 109961766567966)) (node (lf 4094042157) (lf 132505178595529) (lf 2089087) (lf 131953610063926)))) (node (node (node (node (lf 4630683653) (lf 15033172035) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 14698602707) (lf 141304358969569)) (node (node (lf 936845489248256140) (lf 139654620758136) (lf 936845489248256140) (lf 936845489248256140)) (lf 66524816023607) (lf 122609976598687) (lf 3162443)) (node (lf 7896026205551422750854) (lf 140200551833775) (lf 132506789388457) (lf 86871619387416)) (node (lf 125905692598437) (lf 13490495625) (lf 141303419363505) (lf 1925155))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 14430036119) (lf 9482770504547611443392)) (node (lf 29138736029715) (lf 1548349) (lf 125909316706469) (lf 3457383)) (node (lf 120407194820755) (lf 140750441922736) (lf 68727060930661) (lf 136349643374616)) (node (lf 100616656707719) (lf 14027432133) (lf 1728691) (lf 1925288))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 12282405043) (lf 2039961) (lf 3473689)) (node (lf 99516339626117) (lf 139101174472877) (lf 128108608413863) (lf 3506553)) (node (lf 105014032031895) (lf 13490495621) (lf 1957999) (lf 15771861020)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 17114816699) (lf 136351522422836))) (node (node (node (lf 95118293049477) (lf 139653278580836) (lf 95118293049477) (lf 95118293049477)) (lf 34638441930791) (lf 53332690001951) (lf 3359031)) (node (lf 87421443301511) (lf 69823216705591) (lf 62129454227529) (lf 11275468816)) (node (lf 6509813777) (lf 118211393151111) (lf 9372026984762366017710) (lf 126454441230366)) (node (lf 15906250925) (lf 132505178595473) (lf 210015244501054) (lf 12885450816)))) (node (node (node (node (lf 13221568645) (lf 15435874371) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 14161584277) (lf 141304358772929)) (node (lf 1543675923) (lf 66524279119897) (lf 8265145767599913156766) (lf 3359063)) (node (lf 1677893641) (lf 9371810785588751548590) (lf 132506789159081) (lf 100065759117336)) (node (lf 99517413499013) (lf 1695949) (lf 141303419314385) (lf 17046683683))) (node (node (node (lf 13356032135) (lf 126457259802696) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 1761481) (lf 3195139)) (node (lf 86321931657363) (lf 35738221912093) (lf 1062977070778040484) (lf 3342697)) (node (lf 981886983952621714) (lf 581699) (lf 139104396091621) (lf 10469269532)) (node (lf 127005338427527) (lf 13758931085) (lf 991285) (lf 17047027838))) (node (node (node (lf 110512261111941) (lf 126458870415456) (lf 110512261111941) (lf 110512261111941)) (lf 12282388627) (lf 14967070875) (lf 3309863)) (node (lf 6641530511650192507012) (lf 139100905971869) (lf 1071984270166999206) (lf 3375485)) (node (lf 855771350710796430) (lf 15369543813) (lf 69826438291503) (lf 139648446742556)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1711436585126035516) (lf 12214362166))) (node (node (node (lf 87420906365063) (lf 138553901154406) (lf 87420906365063) (lf 87420906365063)) (lf 11437260579666835849238) (lf 69825364418591) (lf 3522871)) (node (lf 118207768879239) (lf 106115691405471) (lf 13282196222757368004680) (lf 9664225296)) (node (lf 6509797401) (lf 7896134315035445444742) (lf 1974385) (lf 138549069316126)) (node (lf 12684992653) (lf 132505178579089) (lf 140204578824415) (lf 123158187999296))))) (node (node (node (node (node (lf 1597573) (lf 136352327729216) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 8855446076609906966728) (lf 1153061708313116862)) (node (node (lf 113810124955783) (lf 16644923512) (lf 113810124955783) (lf 113810124955783)) (lf 100617260679318) (lf 140202833862863) (lf 3547567)) (node (lf 118208171532423) (lf 106115691307167) (lf 136905372803303) (lf 126453501706256)) (node (lf 6509764625) (lf 12101424440460528091144) (lf 13577312605488510795824) (lf 12885426211))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8781505959783715618958) (lf 188022797295686) (lf 141304224686273)) (node (lf 14161191059) (lf 12685107355) (lf 141302345490641) (lf 3178845)) (node (lf 84122707067016) (lf 141300197744829) (lf 893035) (lf 117657945423896)) (node (lf 1026919682631049348) (lf 1925327) (lf 9445818464106941382832) (lf 1597608))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 15101255833) (lf 3514795)) (node (lf 12147925139) (lf 103916399665309) (lf 61029808136231) (lf 3441009)) (node (lf 86321998758028) (lf 1613893) (lf 139104127590605) (lf 10469531676)) (node (lf 97318121824421) (lf 5302181903) (lf 206716307046456) (lf 109963242962996))) (node (node (node (lf 7379454317793297612932) (lf 138553498501216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 103915996881045) (lf 53332555816989) (lf 3326251)) (node (lf 47832447000599) (lf 1564735) (lf 62129454243941) (lf 3473791)) (node (lf 8191210140077751713934) (lf 47833655336967) (lf 140203907735759) (lf 105563719991326)) (node (lf 1925307) (lf 62128917192777) (lf 140754468946108) (lf 125356540198966)))) (node (node (node (node (lf 106662426886276) (lf 13423370312) (lf 106662426886276) (lf 106662426886276)) (lf 4228243471) (lf 1761491) (lf 141304359002337)) (node (node (lf 927837191354310790) (lf 138554572243056) (lf 927837191354310790) (lf 927837191354310790)) (lf 31339772813337) (lf 122610245099679) (lf 3424585)) (node (lf 7896026205551489900690) (lf 140200551866551) (lf 128108608430249) (lf 138548129792016)) (node (lf 1351717) (lf 13490512069) (lf 132507192107217) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 1540282755446259734) (lf 141303956119745)) (node (lf 14161240211) (lf 12550824091) (lf 1053968771944571074) (lf 3514795)) (node (lf 120407194837147) (lf 1153027620231151792) (lf 1925347) (lf 10201423896)) (node (lf 100617059377319) (lf 1679437) (lf 2056371) (lf 15302197348))) (node (node (node (lf 110510650499207) (lf 126458199326806) (lf 110510650499207) (lf 110510650499207)) (lf 132503030800529) (lf 1843353) (lf 3490067)) (node (lf 99516071190661) (lf 106115557138589) (lf 13208364209916567142438) (lf 3375481)) (node (lf 103364630315148) (lf 13758963909) (lf 8855504637150434525356) (lf 123155772080156)) (node (lf 128104447385737) (lf 16040730831) (lf 16980599003) (lf 126455917625396))) (node (node (node (lf 95117487743109) (lf 131956697071716) (lf 95117487743109) (lf 95117487743109)) (lf 846776247694688404) (lf 12839366271999406604316) (lf 3375413)) (node (lf 87421443301523) (lf 69823350956087) (lf 62129454243913) (lf 85771570872336)) (node (lf 4362330137) (lf 113812943986823) (lf 140203773452463) (lf 117658348077086)) (node (lf 7315267629) (lf 114912858284177) (lf 69826438225983) (lf 136351656640566)))) (node (node (node (node (lf 9463472261) (lf 15033983072) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 14430134419) (lf 141304358969537)) (node (node (lf 936845489248256136) (lf 139654889193596) (lf 936845489248256136) (lf 936845489248256136)) (lf 66524279136281) (lf 140202699579551) (lf 3293515)) (node (lf 1253401) (lf 140200551833759) (lf 136904835899561) (lf 10200834072)) (node (lf 99517145063557) (lf 15638077641) (lf 141303419347153) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 117661166649416) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 122609976533143) (lf 9482761497348356702400)) (node (lf 29139004497941) (lf 35738222026805) (lf 128108474179749) (lf 3506535)) (node (lf 837756402579759250) (lf 140750441906352) (lf 62129722662989) (lf 138548666662936)) (node (lf 127005875314855) (lf 15906513101) (lf 137454121795762) (lf 16107503728))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 12550840499) (lf 16711950537) (lf 3522841)) (node (lf 10537312389) (lf 139101174472861) (lf 127008828350631) (lf 3539321)) (node (lf 122606218076311) (lf 125907571875973) (lf 69826572574823) (lf 131951865233436)) (node (lf 1044928033423917192) (lf 13893165199) (lf 16846119099) (lf 138550545711156))) (node (node (node (lf 112711552966797) (lf 15772467302) (lf 112711552966797) (lf 112711552966797)) (lf 1396149973103861798) (lf 69825498701855) (lf 3424567)) (node (lf 100615985504407) (lf 69823216672815) (lf 66527500738633) (lf 98965710602256)) (node (lf 6510092319) (lf 127007486173319) (lf 8855513644349823500462) (lf 15771877406)) (node (lf 12684992677) (lf 114912724066449) (lf 1720444884026638398) (lf 13087801408)))) (node (node (node (node (lf 11074117765) (lf 15436636262) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 1613973) (lf 141304224751857)) (node (lf 1234000593027235859) (lf 66524816023577) (lf 1843297) (lf 3424599)) (node (lf 3825410069) (lf 9371810785588751483038) (lf 136904835670185) (lf 105563317338136)) (node (lf 125906229502117) (lf 1679555) (lf 9445818464107210014928) (lf 12080971828))) (node (node (node (lf 7305658333200028598407) (lf 13422649416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751766697) (lf 2040023) (lf 3293443)) (node (lf 99516071190675) (lf 95509714830349899919622172) (lf 1044961022799544484) (lf 3309933)) (node (lf 1286173) (lf 1614019) (lf 132507057823949) (lf 11275567132)) (node (lf 127005875298439) (lf 15906480269) (lf 1024101) (lf 100067638165556))) (node (node (node (lf 92919001391241) (lf 15033262176) (lf 92919001391241) (lf 92919001391241)) (lf 12550824083) (lf 14698569883) (lf 3326247)) (node (lf 1237015) (lf 139100905906333) (lf 1044962122311188646) (lf 3473789)) (node (lf 999886538786652302) (lf 8412634141899923931268) (lf 110620845065368920025317422) (lf 10603487262)) (node (lf 1433773) (lf 1712209) (lf 139105067180221) (lf 13087719478))) (node (node (node (lf 96217938927759) (lf 139653412798566) (lf 96217938927759) (lf 96217938927759)) (lf 1396149973036613654) (lf 140202833862875) (lf 3277117)) (node (lf 100615985488019) (lf 140200686117051) (lf 132506789404901) (lf 13087408144)) (node (lf 4362313745) (lf 8486430125394151096454) (lf 62129856913457) (lf 139648580960286)) (node (lf 15906349229) (lf 132506252353737) (lf 140204578824383) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e821cbc397080d 0xd942134899852a 0x67416c82709137 0x954142419d81aa) (w 0x3540cb8270913b 0x228617c85f4913f 0xbfe17f830903d1 0x12240b2803b07b9)) (q (w 0x78c10a8219027a 0x22961de80789147 0x1a34453c6e30d39 0x22ae37186749153) (w 0x1372450c4771141 0x155c2f948ad8b66 0x6640c8854e915f 0x16d420e83bb04de))) (q (q (w 0x191437285f49163 0x12041d648b38d3e 0x3ac13c48b58912 0x22e62e685e2916f) (w 0x3a45dc6e30dc1 0x10aa45ec0ef01ea 0x22cc21448bf81d6 0x230e075847d1183)) (q (w 0x1f32462c60b1171 0x231e3e987d70a7a 0x232631186210ff9 0x2324433862f1011) (w 0xbf418381e89197 0x233e0cc81d6919b 0x1f54468c4510f8d 0x235622887f891a7)))) (q (q (q (w 0x114c42248d7900e 0x1c9246dc45511b3 0x236c39a88dd88a2 0xd4c0cc84c291b7) (w 0x238622987c691bf 0x238e2e686110bcd 0x239630b860b1011 0x239444b86231015)) (q (w 0x23a629e88b891cf 0x202c475c8050ffe 0x23a43d748ed9012 0x23a63db87bd0f76) (w 0x238a477c5cd0bcd 0x1cdc39c88f185a2 0x173416d85e691e7 0x13b42c448f58c1e))) (q (q (w 0x2254308880691ef 0x1a8247cc8e71126 0xa2247dc6b50d96 0xc5c14248fd862e) (w 0x240629e84ba91ff 0x114c3fc490386a6 0x241e34e8426920b 0x6dc26f49098c96)) (q (w 0x1ab635786ac9217 0x1792486c6470dd1 0x21b40f4490f8b9a 0x1f82488c1910332) (w 0xbbc2fa491388a6 0x245e30788ee922b 0x7a248cc4e910b5 0x34c3a0491b8322))))) (q (q (q (q (w 0x247e11f81e8923b 0x82e107820b04ed 0x17a2107c24d066d 0xa341324921877e) (w 0x2496069879e9247 0x1b12493c0d30f8d 0x14f42f549298dc6 0x24b606987d89257)) (q (w 0x1a5a497c19904d1 0x7741cd86650d52 0x24ce0da82869263 0x31c49ac25904d5) (w 0x24e6063800e926f 0xcba1e3c3c7084d 0x644138493b849a 0x24fe16885e6927b))) (q (q (w 0x199a4a0c30b0669 0xa22333c1dd0c86 0x25161818943836a 0x7a24a3c2dd0bcd) (w 0x33448e49498ba2 0x252e12a826a923b 0x3a4a6c1f103d1 0x150c2f5482d905a)) (q (w 0x1ccc279872a929f 0x254e095800e92a3 0x3a4aac5cd128d 0x6dc270495784ba) (w 0x256e16e826a92b3 0x6bc144495d81b2 0xc3e18781e892bf 0x9bc4b0c5b50841)))) (q (q (q (w 0x172a4b1c19906a6 0x9340ed49658c16 0x189c19b49678332 0x1b8c3584969849a) (w 0x25ae2da82868d63 0x1b82332c66503b9 0x6e40ec49299252 0xa1a4b7c50f12db)) (q (w 0x255e0db837112ae 0x25c611f819103b5 0x25ce325869d0851 0x3cc3b5c76b001d) (w 0x1dba079c0f901fa 0x3ce0798813117a 0x76207ec25512b5 0xcda45ec51d049a))) (q (q (w 0x36c49c497585ae 0x25de17782769273 0x25e610d82130659 0x15424bdc5c10e6d) (w 0x117424d497d8776 0x5940ae83d312ff 0x260e1a984be9303 0x1c6a4c2c5d70b6d)) (q (w 0x182439c49878b82 0x9dc21382e708e6 0x1c5233ac6750d3a 0x1a8c213498982ee) (w 0x11cc13b867b0c8e 0x1b4434f498b85de 0x109c4c7c6e5131b 0x264e368868e9323)))))) (q (q (q (q (q (w 0x19da4cac5cd0c01 0x9dc33bc6e50da2 0x6cc38c49978bea 0x241e23989069333) (w 0x18ec34485bf0699 0x11a4232839b0d2a 0xe2c1c284a30026 0x241c325868d0d56)) (q (w 0xf9c23987210e5e 0x12fc0fd855088cb 0x7ec0ed44698976 0x532483c55103ea) (w 0x7a445282c30262 0x12f40e38195012e 0x1c4c1c38041120e 0x1a3435584a308da))) (q (q (w 0x11a41a3873707ce 0x16da098c7310afa 0x59c05681330bb2 0x228406f82e70e2a) (w 0x1a74370842d0bea 0xd7400781310c96 0x1cac234841f0832 0x6dc38e846509ea)) (q (w 0x188c39b89990e32 0xe941ce87310e3e 0xf2c1e985cb0786 0x1c941a0837d07ae) (w 0xd8401e84d708a2 0x1c9c23985ed09aa 0x9c2098c57d087e 0x12f425f85e1083e)))) (q (q (q (w 0xb6c0f4414d8332 0x9b4138825702cf 0xf0e20f835f032e 0x16da232c96104d9) (w 0x3c12b85d10826 0x1b860c8819703d2 0xf0c370893908c9 0x262c146871b029a)) (q (w 0xd040db81b30e3a 0x135401e81a906c2 0x59a1e1c73109ae 0xf0c38c41678592) (w 0x15f409883210c66 0xdf42e5839d093e 0x135401e84510682 0x4c621f87270bda))) (q (q (w 0x6dc38e89911229 0x1ccc316871f0e32 0x1c9c2e584730262 0x4c626a8361087e) (w 0x1c621e1c91b04d9 0x6644c346e1836e 0x10438c8907097a 0xd1c39b868d070e)) (q (w 0x19d248dc73108d2 0x1c6c0f4828d0baa 0x19d63988199032a 0x15440ff8271130d) (w 0x6a40d98675097a 0x246c32587310e6e 0x1c7438c873307ce 0xd84234841f0dc2))))) (q (q (q (q (w 0x1cc426b84d909aa 0x19d612a826c8c97 0x192c370c5bf0e55 0x185c30987370e3e) (w 0x172c09887390c16 0x1c9c1be839d07a6 0xd042288725087e 0x109a098c4d5007a)) (q (w 0x15c0ed464b88e6 0x258609784629237 0x12ea4c3c25703d1 0xa3413b49998a8e) (w 0xb2c16f81e89337 0x57c155831c933b 0x190c320499f82ca 0x190e12c80b08c83))) (q (q (w 0x12fc0fa859912f9 0x25f60cc84bd03b6 0x9ac18681f703d1 0x268612a889d04da) (w 0x1a8a4d1c0c3001d 0x269e33d89a58d5e 0x24d24d4c0a90221 0xb9c2fa49358186)) (q (w 0x26b612d81e89357 0x172a4cdc2ef1335 0x7d42cf49af89aa 0x19ec13d49b18b4e) (w 0x10b4323c6a30c8e 0x26d62ea81e89367 0x1ea24d9c0e71365 0x1abc34949b788a2)))) (q (q (q (w 0x26ce4d987da8d27 0x233232bc6490cad 0x26e619b833505a6 0x16842d383b70aa5) (w 0x26f609681609377 0x1e7a4c2c4151309 0xa124dfc7bf036e 0x9a24e0c1bb135a)) (q (w 0x192433e49c384aa 0x26fe14989be8cfb 0x7a24e2c259001d 0xa4c4bb49c78366) (w 0x272e096814a9393 0xcb2324c6490ce5 0x67c4e146738496 0x175412f85b6939b))) (q (q (w 0x27461f38384939f 0x274e3d481b70fc1 0xa4c3de81b70fe5 0x275e16081e893ab) (w 0x276616c82c703d1 0x9c413581971389 0x16bc15483c2938b 0x1b2c36443c38a62)) (q (w 0x174c24889608d93 0x2776011826a93b7 0x1efa4efc1f704d5 0x1f024f0c2990526) (w 0x27864f087db051e 0x172a4f1c61f0b95 0x1b2c34849e58c46 0x53a32ac6550d23))))))) (q (q (q (q (q (q (w 0x152425e49e780da 0x27ae0be874493d3 0x18e400049ed8312 0x18cc2e546398c76) (w 0x27be181832c8c77 0x39c4f8c6470855 0x9ac01189a293e7 0x268e12a89d91386)) (q (w 0x1a8e351890d0be1 0x26d2486c0df0859 0x124430449b58a62 0x268e0dd89a293eb) (w 0x27de3d082930f45 0x1e8a4eac9d511cd 0x6dc3de49f9836e 0x27f609783ac93f7))) (q (q (w 0x26ca4ffc5cd0c05 0x1eaa4d9c7fb08e6 0x188c3d14a01887e 0x4c44d781891407) (w 0x262c4284a05836e 0x26ca4c5c7eb1006 0x281421f818913c2 0x188c09881a906c2)) (q (w 0x27cc42c49b3935e 0x6a41b087f3087e 0x176c4d9860b13aa 0x26cc4fd8131135e) (w 0x27124d9c9af0c16 0x1ef44eac1b302ce 0xf449c860b1116 0x10fc1be49fb8682)))) (q (q (q (w 0x6243d14a058682 0xa4c21f898a940f 0x6dc4ea87eb1006 0x26cc49c89fb140e) (w 0xd841a089af0c46 0x262e098803d0352 0x964210801d001d 0x7cc13681db0b6a)) (q (w 0x26ce49c89c50322 0x16dc0cb8413001d 0x26cc4c3893904da 0x10fc228837d074e) (w 0x13540d989c50786 0xd0401e893909ae 0x268c0be873e8787 0x1ed401e83410382))) (q (q (w 0x261e2df87ae8383 0x16dc209800f0342 0x185c50349a38682 0x24e413689a30bb2) (w 0x24e63da87bb0682 0x1b9445081650ec1 0x11cc216869f0c8a 0x96430481110f7a)) (q (w 0xe941b089390b5e 0xd041be83d307ae 0x6ec3d587a101ce 0x10fc0e081e30436) (w 0xf409884d709b2 0x262c1e189af08a2 0x19161ae84be8383 0x52234fc5c10fe1))))) (q (q (q (q (w 0x92c04b49398256 0x10402387a10df2 0x1f841a383e7070e 0xf5c1e5836d08d2) (w 0x15f43f58361073a 0x1c404a49a38d1a 0x27164c5869e9367 0x170421f89f310ad)) (q (w 0x262c09881a906c2 0x1b44a949c5938a 0x254e20f814f0292 0x7a41698075029d) (w 0x58c007812d01ae 0xa043b0873f01fe 0x26024eac03d0682 0x17043dd49f38606))) (q (q (w 0x27140db898b13f7 0x1eac23987bc9413 0x104c12e85b69417 0x31409580b0941b) (w 0x2846209825d141f 0x28260e08a090f3d 0x1d8c0b189a902c9 0x10b4459817105ce)) (q (w 0x39c30b87d908e6 0x1f024d4c7c90f7e 0x6dc4e289a90312 0x4c401e83611412) (w 0xdcc1eb83d30382 0x13d423487cc9353 0x1a341c3838b068e 0x10b434e81210dc6)))) (q (q (q (w 0xf9c239839d074e 0x27cc3df49c58fa6 0x37c07280e70ec6 0x185c31687d9138a) (w 0x1f243e389bf0f82 0x127c26b84d506c2 0xf5c0e0898b0262 0x7064d4836d06e6)) (q (w 0xf5c0db89f30ec1 0x4841c549bf86e6 0x268c1f387e709ea 0x48634683610fda) (w 0x5c40be89d5137d 0x1b8c09081b70376 0x18cc08d842d0d3a 0x127c26b84d506c2))) (q (q (w 0x4861eb83d3074e 0x1eaa26bc9f90fb5 0x274c1b98a0b0242 0x11cc3f9469d86da) (w 0x1a740db87e30242 0x185c1b689d306e6 0xa3c14c84d70c5a 0x262c09889a90382)) (q (w 0xf450284d50b96 0x4c62df87cc8243 0x101a090c4510241 0x706048809700e6) (w 0x24a090c4550241 0xee420344d580aa 0x25a26bc0970122 0xbe4461469d80be)))))) (q (q (q (q (q (w 0x262e09781489187 0x268e15882af0b6d 0xb8a4d4c21d0121 0xb344eb42e3854e) (w 0x27160fb82e4937f 0x1f2a34ec24f0d39 0xf5c4fe49d38b82 0xd0445a816502c2)) (q (w 0x27561dd84bc916b 0x18844ebc5c1112d 0x113443449f390d2 0xf0c3d649f98242) (w 0x4844d789f90c2a 0x27f620b85b68787 0x182c43383c313a5 0x4844d789f90c2a))) (q (q (w 0x11f417985f48787 0x23e10e808e85e7 0xcd41988239137d 0xcdc12282fe8c2b) (w 0x7c413449af8662 0x274e0fa85e50b5e 0x25a4fcc3eb0715 0x155c2f84a0580fe)) (q (w 0x284e36886e49413 0xc7a50ac62b0b95 0x137a50bc1df03c2 0x43250cc501095a) (w 0x53a50dc0050006 0x15bc0f44a1d80e2 0x9544ee89c2943f 0xb4444489be93bb)))) (q (q (q (w 0xb0c16981e89443 0x289624586049447 0x289e26788fb0855 0x78412b81a504d1) (w 0xec01e82869453 0x28b61ea85789457 0x1372454c8a90711 0x1b443634a2f895a)) (q (w 0x284e50986b28d8f 0x70a35ac6cb0d69 0xa0c142821301f6 0x9ac15189c49463) (w 0x32c13849c584da 0x28d601d84e29467 0xcd2347c6c70d1d 0xb344df88cd0426))) (q (q (w 0xcdc12288cc8d8f 0x1fc1134a378662 0x26fc36388cd0472 0x9aa363ca37059a) (w 0x91c0f44a398b5e 0xcc419b82fb0602 0x28f60dd82829477 0x10a451fc8a70d9d)) (q (w 0x290e31485e69483 0xaca522c2fb03d1 0x263c2144a47825a 0x292e09681489493) (w 0x2532526c53d0bc9 0xc426f494d842a 0x9c412b894c949f 0x9a2528c33704d6))))) (q (q (q (q (w 0x295625e8a538b66 0x180a52bc5b304d9 0x19040004a598432 0x133e1b284ce8c83) (w 0xc7a52dc07f02c9 0xc541874a5d8546 0x297e0d0826c861f 0xa0a530c5550c05)) (q (w 0xc543018a63843e 0x86c1434a658b9a 0x7a4533c255113a 0x1a3c1c54a698ba2) (w 0x1a3e1f585570b12 0x297644e8a6714b9 0x1a124efc9df04d9 0x8740b246858d0e))) (q (q (w 0x162a343c3130512 0xc3c44e4a6b87d6 0x29be1b284cc94db 0x29c623e8a4905e5) (w 0x9ac53389a114b9 0x7ec2f549a184aa 0x29d604083dc94e7 0x289e2ab8365144d)) (q (w 0x299612a8a6502cd 0x29de01780350121 0x43a53cc0a70b6d 0xcd2087c1130012) (w 0xe41414113919a 0x29f6280872a94f7 0x7a2359c6d10d65 0x1d8a368c2d5058a)))) (q (q (q (w 0x8644ff4a7f88fa 0x12b426d4a818da2 0x2a1618182889507 0x181c30285691369) (w 0x95407b88fe950f 0xb3412383369513 0x178c2d584c09517 0x7a41888604951b)) (q (w 0x14ac2f24a8f936a 0xcc41358a510b5e 0x7e40d24a5185a2 0x844524a91803e) (w 0xd601a808e914b 0x15ea047c5310bb1 0xd041c0457b8a5a 0x15de29685768703))) (q (q (w 0xdea2bac52d0ae9 0xd041bf437b8682 0x12be1a284ae86ff 0xd7a1bec34106f9) (w 0x14b42bc435f867e 0x153e295854e8af3 0x154a2a8c52b0aa1 0x14b451645538a56)) (q (w 0x14ee293853a8bb3 0xd320d6c18d0359 0xcf41b5434d8676 0x157e294855e86d7) (w 0x25ba4a2c1051289 0x13ac537496f80a6 0x274e16d89d2945b 0x22c2483c52b120d)))))))) (q (q (q (q (q (q (q (w 0xd044ab48b18a56 0xf1e23d83c692af 0x289a540c32b1501 0x85c4514a2789de) (w 0x228e19f8952842f 0x2347c4ef0d1d 0x18f4000463f8c7e 0x27e327809e8003)) (q (w 0x77231ec66103b9 0x19a410841dd8cc6 0x193e34a839a8423 0xe6a330c6970735) (w 0x1a6c1e4439b8d32 0x1b2c10843c98dc6 0x27e357809e8423 0x2327c6d90c9d))) (q (q (w 0x1b6c31e40018db6 0x196e366865a8c7b 0x1aea331c6cd0d15 0x1b0c0ee46698d9a) (w 0x18fe354863e83bb 0x197a330c6a90cc1 0x2094007465f8d02 0xe8e1d1800e8d03)) (q (w 0x3a1a1c343001d 0x1e24007433f867e 0x1a56411800e8d17 0x3a19cc339001d) (w 0xd1400743418682 0xe7e1cf800e868b 0x3a1d4c3a9001d 0x206c00746978f4e)))) (q (q (q (w 0x1a6e407800e8d33 0x3a354c7f7001d 0x20d400746af9062 0x1b0e414800e8d77) (w 0x3a365c813001d 0x207c00746cd8fbe 0x1b6e391800e8db3 0x3a371c817001d)) (q (w 0x1bfc00747238f8a 0x3e3a4800e8dff 0xeb2006c00d0759 0x2c1d64007800e) (w 0xeb64e082888017 0x85a192c3251501 0x145c4be42178012 0x277c00d81a48e93))) (q (q (w 0x34416478984da 0x1e9e44380070016 0x1f1607d80f1067d 0x9e23efc2ed116d) (w 0x203e37587f78cfa 0x16a42e8824305c1 0x145429e85eb0bc6 0x14fc1fc859e9027)) (q (w 0x206e0ff85e6902f 0x854129481f8a9e 0x75c0f881a684a7 0x208e0dc850f12de) (w 0x17544ef82e504d5 0x96413648258b5e 0xa12418c1991053 0x14d45354835861e))))) (q (q (q (q (w 0xd943e74953845e 0x15842d0497d8f8e 0x88c18d49c18a16 0xc6e2e689950c0a) (w 0x954535c19704d9 0x13cc27c883a9503 0x13a427988789527 0x25ac0da8342952b)) (q (w 0x207e40f85e292d7 0x16e454bc5bb10e5 0x2a6e2de87cc9533 0x13dc3e64a9d8b76) (w 0x3c434b4a9f8f8e 0xc2419a4aa181f6 0x2912192c6d1064a 0xcdc1988239048a))) (q (q (w 0x2a9618083349547 0x242553c3250661 0x9a2554c2150442 0x28a412b8aab8046) (w 0x2ab61f3838c9453 0x17ac2f381f51291 0x2abe2e686049293 0x9ac01181fb0349)) (q (w 0x17ac2f385af04d2 0x95c514826a9563 0x91411c81e89453 0x2ace12b8a46848b) (w 0x2ad62aa84710c01 0x173c247841512c1 0x105c08080b0882b 0x221c122870c882f)))) (q (q (q (w 0x198435f853a956f 0x42418182848a77 0x125c55746bf84aa 0x1fcc18587649573) (w 0xc0c182877e9577 0x17442f34abb9576 0x125c1858aae957b 0x7c40d24abf8c22)) (q (w 0x2b0e2ab84ca9583 0x2b1606380db0671 0x1322373c6e70be1 0x343544ac78aae) (w 0x1aea564c0070016 0x2b2e44580070016 0x242566c611155d 0x2b4603e8acf80e2))) (q (q (w 0xd7a569c8bb0be9 0x8242f94ad58042 0xc5c5574207840e 0x1d9c24b880a8413) (w 0xb44167875a95af 0x2b6e168894a95b3 0x270a56ec5610b4d 0x189c3f64adf85a2)) (q (w 0x1fd2570c7f10fb6 0x2b8e41788270c4e 0x179a572c5451199 0x2ba61378ae78b5e) (w 0x2bae30686111009 0x2bac40586271121 0x202430d889695d7 0x1082575caeb111e)))))) (q (q (q (q (q (w 0x9419f4aed881e 0x2bc61f4838c95df 0x1a62579c0c70d31 0x2bd6003800d0016) (w 0x1aba57bc34715d9 0x1a4c36a4af981b6 0x103c06c842095f7 0x2b264018ac895fb)) (q (w 0x9ea57fc43d1019 0x159c4ca4b0181c6 0x2c162a2890e9607 0x18344774b0785b6) (w 0xccc57285a89613 0x15940dd84dc95cb 0x1c00586ca9617 0xcba586c851001a))) (q (q (w 0x16ac3044b0f8602 0x2c4e20784389623 0x9e258ac5d10bd1 0xbfc5434b179156) (w 0xd2c1c44a878c36 0xb3c06c894a8697 0x2c662e785e68713 0x189c128840315c9)) (q (w 0x2c6e2aa85f095cb 0x137c26d821f03d1 0x179c2a285ab0ba2 0x16442f24b1d8bd6) (w 0x2c7e2e885e48b23 0x2abc4ca8223151d 0x27740d24a8f960e 0x15942704b219386)))) (q (q (q (w 0x59c2a285e49647 0x285c5904b2583d2 0x2bba52ec89d14ba 0x1c1af4b278016) (w 0x222c0068aca9653 0x2cae0fd89c29597 0x26fa596c60b155d 0x28dc36386150446)) (q (w 0x91c11d81e88d8f 0x2c1e58382fe848f 0xcba597c5af04d9 0xd8421c4b31848e) (w 0x36c0074b3381be 0xb3c1384b3581b2 0x1db43638700966f 0x8f404a4b399082))) (q (q (w 0x1a0e58b86829677 0x2cd259ec0c70681 0xbbc58b4b35818e 0x12be29784ae967f) (w 0x15da555caab04d5 0x1cc0a74b418446 0x2d162a188b89687 0x8f45a3c07f0129)) (q (w 0x15a418c86029693 0x2c865328b209697 0x9aa5a6c3131479 0x2425a7c0d913b2) (w 0x2cac2f24b5180fa 0x182c2e68a651642 0x2cae5148b309643 0x2bc2598c3cf0af1))))) (q (q (q (q (w 0xbb413c4af1808e 0xeec1af4b5381c6 0x1f403686a896ab 0x1aa25abc0970132) (w 0x20325acc04d00ae 0x2d6e19e833b070a 0x2d7604b80170129 0x13725afc1af0505)) (q (w 0x17b426d83c38786 0xf4c21b837c96c3 0x2a409e44378076 0x2d96075842896c7) (w 0x1ea5b3c0ed0359 0x2da604a8097002e 0x2dae3d785c30f3d 0xe025b6c5bf0f75))) (q (q (w 0x16ec3d74b6f87a6 0x2dce2dc87ba96e3 0x9aa5bac5b90f71 0x18942f14b77924a) (w 0x2dee23e842896f3 0x178a5bec255050d 0xc145534b7f8a7a 0x1b441238aa4954f)) (q (w 0x1ee251dca3b058a 0x1ad42644b818b7a 0x11343dc4b838d42 0x2e1e4c387ba970b) (w 0x1a3a5c4c3cb06f9 0xbc527468f86ca 0x2e2e5ba87ba949f 0x132a5c6c89b0f61)))) (q (q (q (w 0x1ace2fb86e50d66 0x27fa553c611154d 0x189c51d4b8f8c22 0x2e46453889a9477) (w 0x2a8612a8a5f1541 0x2e4e3d484f10f61 0x12de01284b70349 0xd9444d8ab50991)) (q (w 0x2e5652b84be956b 0x2e5e13689df0349 0x1cfa5ccc4ed0f6d 0x15242f44b9b85ae) (w 0x2e7e2de879e973b 0x2e863cf892515b5 0x2e825d1c6110f79 0x2e8622a87b90b7a))) (q (q (w 0x1eec5d2c45516e9 0x2dca5d0cba1174f 0x67c25e4ba985a2 0x13e43db4bab8a82) (w 0x2e9e1688ba6975b 0x2ebe14884550f71 0x2e843d08ba70f3e 0x2e845d787a0974f)) (q (w 0x1bd40ba87609743 0x1ed419889af0616 0x2ec60758972975f 0x108401284b916a9) (w 0x9ac2d785b50bd2 0x1eec131892504e2 0x2e965d38453174a 0x2e865d28ba10f3d))))))) (q (q (q (q (q (q (w 0x22643cf825516ed 0x1e8c22a87b90536 0x141c2e54b779742 0x136c09084dc974b) (w 0x2e9e1b0864a8243 0x59c5338aa116e1 0xa6c44c879f124a 0x1e8c3da84550f72)) (q (w 0x12f244ccb771742 0x22645c54aa1895a 0x2dde28885ca9133 0x115444c4b8b8c26) (w 0x140425684ba9133 0x1fc10980909743 0x2ed606f84289767 0x22645dbc1890e31))) (q (q (w 0x298e1118a629773 0x2eee07f81050d2d 0x1a5a5deca5f130d 0x22725dfc0db018e) (w 0x2dda53dc25514f6 0x29942f34bc18c3e 0x26e25e1c5cd0c16 0x1cfc5e2c2c3048a)) (q (w 0x5f45d787610dea 0x1c643da8171030e 0x2ee43d186171132 0x238a5bacb75175f) (w 0x1ed41924bc785ae 0x2dd43dd88e30c22 0x1a5a192cbb90f46 0xa1414180a10072)))) (q (q (q (w 0x2dc25e4c25516eb 0xc0417d81e9033e 0x2b6c56f8aab1792 0x9545dc87a30f6a) (w 0xa743cf82970f42 0x1ee45b988990e32 0x1ee414e879f1752 0x2ee43d188990e32)) (q (w 0x140425681209793 0x2f362ab87b11797 0x2f3e3d080e70851 0x2ac25e8c5010b95) (w 0x7d41974bd385a2 0xd8c1e383c897ab 0x10b21e3c8a70ab2 0x18b42e543c99706))) (q (q (w 0x22ec50487b08ab3 0x2f362aa8bcc9707 0x160a266c8fb0999 0x24a62ab8a091252) (w 0x2ee43d18623170d 0x29242f84b879792 0x1c6408d843f0f56 0x1edc5c38bcd1132)) (q (w 0x2f245dc87a30c5a 0x28da08dc3250f7a 0x1cfc08d8325978a 0x1d840c386f502fa) (w 0x1ed444c871902e2 0x280208dcbb90f46 0xa7c3dc811b08ea 0x2e1e44c87190f46))))) (q (q (q (q (w 0x181c3028a631369 0x134c0e14bb9861e 0xc5c3038a7b0506 0x2ee40ef8b870ec2) (w 0x46c23887b50b96 0x1ee414c879f04aa 0x1c644fb87a3053e 0x2efc5de44d39132)) (q (w 0x1a5c269860b0f76 0x29ec12a88ff01fe 0xa7c3dc89f7062e 0x1c643d182990f3e) (w 0x10fc3dc44d39132 0x226438c87a3053e 0x134c3b084750f56 0x10fc50544d38236))) (q (q (w 0xa7c3dc84d313ef 0x46c44c87190f46 0x2e1e122832c89a7 0x27da5dcc2f50be5) (w 0x1d824fbc11b175e 0xc1418187bd08ee 0x1e7c5d484d2975f 0x1c644fb87b9053a)) (q (w 0x2dd44a54bbd9132 0x2ef45bac2551556 0xa5c3cf87a1175e 0x134c4fb87b9053a) (w 0x134e44c87190236 0x10aa347c0470d1d 0xd9421549f7914e 0x1eb45d48b84975f)))) (q (q (q (w 0xbec4a64ba989a6 0x2f1622687ac977b 0x2ef44e14bc989a6 0x27dc346838a977b) (w 0x1e8414b8b84979b 0x134c3d688990e32 0x1ee42f58b7297af 0xbec0f481fb089a)) (q (w 0x1ed45eb89c30602 0x2f5e26987ad1752 0x1ee414b8b750f41 0x226438c8bd71792) (w 0x18a45b94b759752 0x1eb45ba862f0f72 0xa745c24b7589a6 0x226438c8b750f3e))) (q (q (w 0x2732269c4d30f5a 0x2f243dc4b7585b2 0x1c6426987a3053e 0x35452f44d39132) (w 0x55e0ab81469133 0x10aa5d4c18d04ed 0x11c37e4bc981ce 0xcf41ef8405070e)) (q (w 0x2c3c5224bd78676 0x22ac3674a45865e 0x2f6e25685b697b3 0x2bba5eec2ef1065) (w 0x2bbe138826b04b2 0x2f7e002883106bd 0x2f863a3812f0ed1 0xb5c5f1c17d0e8d)))))) (q (q (q (q (q (w 0x6243fa86230bce 0x2bbc2104be588c2 0x2f9e06c82cf15df 0xd745f4c5bf1031) (w 0x2b143d28bdf0672 0x17043e18ac50842 0x117c1d08be5105e 0x2f96226881497bf)) (q (w 0x2f925eecbdd0fe9 0x22cc2174bdf97be 0x28c19c442f88fa 0x11cc17788b297d7) (w 0x182c3fa883317db 0x2fbe19e8bc90c46 0x1e925efc45117bd 0xe141f388270a36))) (q (q (w 0x1a4419d833d09ca 0x2fce35085cb17e3 0x1c825fac5c10f85 0x2f7e5ef8bf788aa) (w 0x20645fcc5551795 0x2ff619e8bc897f7 0x181a3fbc7f70d49 0x8940b24bff8ad2)) (q (w 0x2faa601c6071803 0x16f44154beb81a2 0x209a603cbdf180b 0x1043d2881912ce) (w 0xe1c27284f709f2 0x259e19d833d070a 0x1f0a604c5b9105d 0x13e44e84c0b8b7a)))) (q (q (q (w 0x2bba606c33b067a 0x16e441782d1158a 0x20ac22f8c070f86 0x2f24390445f97be) (w 0x203421e84531022 0x1b544538693181a 0x2032603c33d0d9e 0x16ec27c881906a6)) (q (w 0x303e2108c070b8e 0x2062608cac51815 0x305629e8c138b76 0x2f860bb818317c1) (w 0x11843128c150bc5 0x2f2451f85c6982b 0x1c8440884f9147f 0x112c227843b101a))) (q (q (w 0xa5419e8c15104e 0x2f865f08815105e 0x171c27c844b1019 0x306620284aa982f) (w 0xffc4064c1b8c4a 0x20ac5f087dc983b 0x117e22f87f517be 0x117a45fc33d117d)) (q (w 0x117e5ef882b0b72 0x16ec13781a11031 0x2c925efc5bd0f86 0x1734410860d17fe) (w 0xdb61b684da97c3 0x6641384c1f8ada 0x308e2b086009843 0x309615382dd0275))))) (q (q (q (q (w 0x20643d28c211062 0x2fac2de87c30b76 0x192c23988b297d7 0x2faa614c33d184f) (w 0x10ba5f5cc0908be 0x181a217c0eb067a 0x30b62b38c2b890e 0x1bf4093805f0f49)) (q (w 0x68a617c96707d2 0xb5c2f54c3183f6 0x30d609587469867 0xce261bc2d70bcd) (w 0x9c413581a104b2 0x30ee57d85c69873 0x1e9261ec4b90841 0x20bc1688ac51842))) (q (q (w 0x2b162dd88190b72 0x181a61fc1990f49 0x12643034c418916 0x229c5e44c438ace) (w 0xb542f24c458d9e 0x179a623c5490b9a 0x35c19c4c49854e 0x2b146054c4b8146)) (q (w 0x2f5e5eb8c1c958b 0x2b605680a312b5 0x2084592831917c1 0x1b3c60b495b8b9a) (w 0xa5c19e8bc9114e 0x2f8621d8810964b 0x305e0cc84ad1305 0x2b460ec17b0e8d)))) (q (q (q (w 0x2b143fa8beb0e42 0x30d43b440ad9812 0x2b60568c0a958b 0x3044210835d1825) (w 0x2f7c61287c297d7 0x2fac2da8c110b7a 0x2b4604845f0672 0xce6624813a815b)) (q (w 0x20525efc5cd0c16 0x4f418c8a250312 0x2f7c2f382a7133a 0x2896410860b0b9a) (w 0x30a45efc43f1021 0x2fdc512883305de 0x20ac3fa844d102a 0x28963ee845f015a))) (q (q (w 0x2fae07387f717f9 0x26e419882151291 0x20842f385d1027a 0x289422f82d70c46) (w 0x179a608c0ad1056 0xa9c1588c258c46 0x117c5128c110276 0x1082158c0ad1056)) (q (w 0x1812512c5e90776 0x20cc3b4860b0932 0x304617382ef05da 0x20cc21781831589) (w 0x179c310860b102a 0x2f245fb442f9822 0x2894217800c958b 0x204441080a3015e))))))))) (q (q (q (q (q (q (q (q (w 0x28e61287f5087e 0x113440a8c2717bd 0x2be419833d05de 0x1a842288bf11019) (w 0x188c19e85cb0c96 0x2f7c2e6883317ca 0x2be2e680af0fea 0x28a217c28f04f1)) (q (w 0x17c09340a3815e 0x4ac0b78768815f 0x5f45f24a25983a 0x28943fa82d70e8e) (w 0xac405184550e42 0x2b4415845f0fba 0xac6228880c8147 0x117e3a3817d1029))) (q (q (w 0x2fda512c5650b45 0x1154415445f88be 0x1e9260ec0ad1823 0x185c2e54c258a3e) (w 0x170461c87c2984f 0x2fd261ac5bf1032 0x1fd261acc35059e 0x1c8461a8c398312)) (q (w 0x312c40a882f183a 0x2b441580a308be 0x20645c588268147 0x132222fc4eb09de) (w 0x14343d24b8b8aaa 0x2fa65f4882e983b 0x2b4415844d0145 0x2b6612880c8147)))) (q (q (q (w 0x153a61ac5c1105d 0xcf44e84c498776 0x41c21c4c4b8676 0x313e29e84bc989b) (w 0x172a628c9150fe9 0x182c61a4c1d983a 0x13d45fd4c35983a 0xf9c17783850bee)) (q (w 0x187c31188270fea 0x1a4437485c1105e 0x11cc32586a1134a 0xcec19e8c351066) (w 0x1f7421f8c1d1022 0x30d63168c5097f7 0x20643d281b9119d 0xe141c384f50082))) (q (q (w 0x30d441383e718a3 0x1a844d286910dd2 0xcec19e84730c96 0xcec19e8c50986b) (w 0x1a344538ac498a3 0x184c41383e718a2 0x2fec3e18c351066 0x30742e48811067a)) (q (w 0xac43ee80a3087e 0x145c2e54ac597ca 0x18045a0860497f7 0x30761778c289683) (w 0x1e9461ac51f0b95 0x314e5fe8bf698a3 0x1bf4413824f0b4d 0xf7c1f483e70aaa))))) (q (q (q (q (w 0xcec19e83850992 0x13440d481d898ab 0x93c02685a70aaa 0xcf41ef83e90dfa) (w 0x2fc462a84ef104e 0x314c35086910d6a 0x1bf40c587f489a3 0x13bc413824f049a)) (q (w 0x266c19787f498af 0x7a43e182a70556 0x6a40d88199032a 0x117c0ec81db1066) (w 0x315c27588191042 0x315426883870082 0x19f434886b517e2 0x1e9462986a50d42))) (q (q (w 0xcec19e8c51101a 0x1f7421f88110146 0x117e5f28ac5103a 0x1fd4268c4731229) (w 0x2fc6309862d1066 0x2fc441384ef13a1 0x1a844d286910dd2 0x274619d833d1792)) (q (w 0x20cc325898f17e1 0x2fda4c7c33d0c26 0x11cc50449d193a2 0x117c4e882b097e3) (w 0x2044562881d17ca 0x20ba158c7dd087e 0xa542dc87f50c22 0x13e434986d50b8e)))) (q (q (q (w 0x1834604445f981a 0x117e406845f104e 0x2b8a4e8c05103b1 0x1a446068c1d0b72) (w 0x117c419864b0d42 0x1c8222fc33d101a 0x233a562c29708a6 0x20743d281b900a6)) (q (w 0x2b8c40c87c30aae 0x16ec2de84e50be2 0x1ba456285c70b72 0x192c45389a50d9e) (w 0x3022467c33d08e6 0x1fd446788330c22 0x62439048cf88be 0x117c4678453158b))) (q (q (w 0x1f74158882b0146 0x233e21e881088bf 0x2f9660684f91875 0xa5c2dc8ae315fe) (w 0x117c4088ac51056 0x2b1615887210fba 0x4ea57fc3750871 0x204261dc5d108c2)) (q (w 0x23341964c518882 0x117c6288ac498ab 0x2422e833888bf 0x34c09343398b9a) (w 0xa443d287c300a2 0xa9c4ad4ac581ea 0x255429e83390bca 0x2f9441988270b9a)))))) (q (q (q (q (q (w 0x29443fa4339983a 0x20643e180d30672 0x16e42dd85bd105e 0xce6229880d158a) (w 0xbe416888e31065 0x16f413c882f0f86 0x25c37e495b8b72 0xcc1ef83e9049a)) (q (w 0x30346178967104e 0x1440698453101a 0x256c148811b0f86 0x5dc33e86910fea) (w 0x11d445f86a50d42 0x204419c876901d6 0xac441580a30882 0x171a08dc45f0fba))) (q (q (w 0xb4461043398d9e 0x16e42dd882f1032 0xa9c155832e92b7 0x61c37e86c7026e) (w 0x209c4ad824d01b2 0xa5c4108be50f4a 0x107c157826a92cf 0x6c41cc89bf03d2)) (q (w 0x22f42018971007a 0xabe02988210a3a 0x1b3c45388bf119d 0xabc41384ed0b8e) (w 0x1b1c4b78769103a 0xabe14b88210496 0x203415781870df9 0x302c3d2800912ce)))) (q (q (q (w 0x302441542af8e42 0x20ac1578c388dfb 0x1f7422f811b0e42 0x209a08dc0a30562) (w 0x1c8460a82af964a 0x179c153813b089e 0x113c40a42a79876 0x2fac390845f8236)) (q (w 0xa9c307883305de 0x20ac0518009052a 0x46c40a87dd0562 0x18a449f8c0a854f) (w 0xac441582a70fea 0x2461d811b102a 0x2f745f540098146 0x28e14b86290c1e))) (q (q (w 0xbbc3e189551065 0x28c14b8beb0b7a 0x22fe4958c12854f 0xa9c3fa82af05ae) (w 0x2422f87210146 0x20543ee82b11056 0x46c40a8be10236 0x2d6c27c88268013)) (q (w 0x46e40683df17ae 0x2615880090df9 0x28c419848b0955 0x9e4417876905de) (w 0x39c14b85b916a6 0xcf45e486a50cfa 0x2f2435086910236 0x1f7419e843b1022))))) (q (q (q (q (w 0x9342d440a38896 0x204449582ae8237 0x1f0c314843b05a2 0x16ec2de882f1032) (w 0x1f7405187f50b72 0x28c22787208147 0xa9e20983428147 0x1542157c53d163d)) (q (w 0x30fc25f42b18402 0x1da625684be88bf 0x118a467c2ef0645 0x9e24aac47f0ba6) (w 0x7fc2a8496785de 0x28c226882a92df 0x28c62588148147 0x2b6056869109ca))) (q (q (w 0x1ac45f485cd1569 0x192c5ad88330d1a 0x145c40e843f1022 0x20341f387a50a1a) (w 0x139405686a1184a 0x172c0518815067a 0x15545e58be8815b 0x1ba45f885f1103a)) (q (w 0x11cc19e8427134a 0x185c41980a3102a 0x2fda55ac0ad0c46 0x20542f6863317de) (w 0x1f74056857d0146 0x314c3ee4ab5956a 0x12b43a48bf4958b 0x10440e87a51032)))) (q (q (q (w 0xe141c384ef09ea 0xf9c56286a10d22 0x182c4178451101a 0x208419e8ab51066) (w 0x2b405188150676 0xbbc2f940ad97be 0xcf628d85ca8677 0x1124408898f0f4a)) (q (w 0x28c40a80ad104e 0x107c13647498fba 0x263c5f98bfc903b 0x114440680ad104e) (w 0x1c843ee80a3102a 0x1cc04c40ad8e92 0x2b45ef474987fa 0x2b445f882a815b))) (q (q (w 0x20841688c0a9043 0x2b4415882f15c6 0x20ac2dc87f50afa 0x18345474821815a) (w 0x20540c48820905f 0x139422f48218146 0x303c2d88c070b8e 0x20341a985bd0f86)) (q (w 0xa5c410882717ca 0x20ac05188150fba 0x3645f1445f815a 0x20542de87c308be) (w 0x304c056882b0146 0x168222fc0ad1056 0xf5430048218ad6 0x66455043d387a6))))))) (q (q (q (q (q (q (w 0x1bf605686fc904f 0x205245fc0ad1809 0x23c43fa80a30306 0x263e45f87c30dfa) (w 0x2416e80cb0291 0x1f0c37e845f0e42 0x263c3a34009917e 0x2f9440640098012)) (q (w 0xb441988ae308a6 0x307461487f505ce 0x22fc3e180091066 0x176c22f87210fba) (w 0x20ac05188150dfa 0x34c3904009815a 0x1f7414887c308be 0x1f0c4ad80ad1056))) (q (q (w 0xa5414887a50fea 0x2b441587dd0012 0x117c22087208013 0x20c2004c0091022) (w 0x30c425d40a3817e 0x6dc0eb40ad897e 0x1bf6312892a88bf 0x173429e860d0bc5)) (q (w 0x1f7630788b88e8f 0x9b23fac1b7050d 0x9540cc880d81a6 0x16ec3e188190f4a) (w 0x243a3d2c0090b7a 0x1e94608481197aa 0x206628389e28f4b 0xaca419c4871605)))) (q (q (q (w 0x66433a48bf8266 0x256e20f84be921f 0x15e24c7c3111565 0x95c1344a8f8432) (w 0x8cc48f4ab38332 0x159411b85a0923f 0x76255ac5eb133a 0x68a562c1b3046e)) (q (w 0x12ec0fb8025804a 0x2b8e16e87448347 0x99c0ed821303ad 0x12b44854b0382ce) (w 0x29d61f78a74963f 0x9b208cc1190715 0x1bc2592c25501b2 0x26225adc18b02ee))) (q (q (w 0x267458a49898312 0xa6c2e34b1583d2 0x3436d4bd589f2 0x2f5e39880070016) (w 0x190e20980c70c85 0x2f7627884f910f1 0x9e25efc30f13fd 0x2f8e4558be181ce)) (q (w 0x7fc5f2c2a303d1 0x7425f4c5e70bc6 0x7425f5c01f002e 0x7525f7c0230032) (w 0x2fc602b81930482 0x15da58fc505163d 0x10aa5f9c22507b6 0x19f4453827b0056))))) (q (q (q (q (w 0xae07686d70d9e 0x2f225fac4730851 0x17043c14bf7934a 0x1e4428b878097fb) (w 0x1e42602c79b0b7e 0x10b2603c781121e 0x23ee1b28a2d11f6 0x17440fd8b0f03d1)) (q (w 0x179c2f58ab1039a 0x188c16885cb15be 0x16fc3c84b0f8f2a 0x9ac050868a9813) (w 0xa0c0d7816713ba 0x9543ca889d14f6 0x2fbe5f78a809817 0x30363c588fb0f25))) (q (q (w 0x147c286847d0f22 0x42c0ec878d0a2e 0x303e06f818d005a 0x63428f850d1819) (w 0x18840bb878e981b 0x304623e8c0d0b96 0x284418878d0f22 0x2fbc607868b0206)) (q (w 0x1d7c3ce878101be 0x86c10a83150f0e 0x2fbe1808a670626 0xc8418f8c111451) (w 0x4143af80df0f22 0x284345810b0f1a 0x59c4ee825504d6 0xc7e2f6879517de)))) (q (q (q (w 0xc7e18f8b0f0f0d 0x9a418781911641 0x9543ca8bef02ce 0x12bc1568a78961f) (w 0x6d40db81e90d16 0x29e612a87950322 0x1e7418f82870f02 0x9a413589dd161e)) (q (w 0x9543ca8bef02ce 0xc7c0cc8780863f 0x1e545f7816704d2 0x302c3c0431f84aa) (w 0x354345431f863e 0x5ec3af873d020a 0x1e72587c0a102de 0x6440e6830f181e))) (q (q (w 0x1d7c01c8a7b0f2a 0x145c6044b21820a 0x1e6c2df8c0697df 0x762587cb0f063e) (w 0xb401c8b21177a 0x9a4050868b14f6 0x9543ca89dd04d6 0x301e1808b5e9643)) (q (w 0x1e1c3c08b21137e 0x2c3e12a8795161e 0x22744ec80c71389 0xc7c5338795137e) (w 0x76a590c255161e 0x2c84345801917de 0x2714143879b036a 0xc7c4df825513b2)))))) (q (q (q (q (q (w 0xa8c0f481f703e6 0x1e545878a67113a 0x66453c431f8f02 0x277413582690f02) (w 0x22745338287063e 0x1c5a18fc255161e 0xc7e18f89dd88aa 0x1e4a537c18d14dd)) (q (w 0x141428a87971586 0x1ac4272818d0f02 0x36c5354a798d9e 0x2b0e085893294d7) (w 0xc7c587c5b90f31 0x2fbe2dd87909643 0x2c843cd8adf0332 0x1cf2604c31f0f32))) (q (q (w 0x9544ae873d8306 0x30243c38b210f36 0x734522495d8f02 0x18a416887950322) (w 0x1e6c56f895d0f1e 0x1e620e6c7811642 0x2916272831f0b8e 0x9a43ce860f14c9)) (q (w 0x9543ca819914f2 0x25743c78b210f36 0xc7c3cc8a4517de 0x33c540495d8f02) (w 0x29964878bee948b 0x34c18f87990f02 0x1e1c4ae829f0e2e 0x73618f8799039a)))) (q (q (q (w 0x31c4aeca6b0d15 0x2c8612a8287036a 0x30260cb801903ad 0xc3c3c38a710f39) (w 0x1d7c1338191177a 0x4143c681d703b2 0x3024345810b005a 0x37c0e687950502)) (q (w 0xe44ae41cd8142 0x2c8405081cd0506 0x8540e941cd84aa 0x2c860728a7092bb) (w 0xc7c3cc81cd14c9 0xc7e0dd8a2e839b 0x1e02331c6630d81 0x240c3cd41cd839a))) (q (q (w 0x101404b49038b72 0x1e6c29e8790945f 0x2a82532c5b90b76 0x1e443c981990a7a) (w 0x2ef627284f709e2 0x1e741738483155d 0xa540c689771752 0x302e2da826c9813)) (q (w 0x295c52980631605 0x14f45de84bd0f16 0x1e5a581c1990f2a 0xce25dec4f9177a) (w 0x30464bb8c0f9156 0x1e42609c18d052e 0x1e2c60ac793182e 0x13e460bc4ed09e6))))) (q (q (q (q (w 0x1e743c08c1309ca 0x183c3cc87970f0e 0x1e1431086250c52 0x304e2278717039a) (w 0x302413d80e70f19 0x1e02604c297031a 0x2ef43c04c15982a 0x171c225878b177b)) (q (w 0x304c60488ab0d9e 0x1e142278717052e 0x24bc3c04c09839a 0x16ec3c8893f0b5e) (w 0x30243c382d11826 0x247c0d981d2925f 0x1e4c0cc8ab303d2 0x15243cb84ed0f02))) (q (q (w 0x139416887950a7a 0x1e6460985ca9813 0x2fdc35b4c13925e 0x1e34516836517ef) (w 0x11143c587910f26 0x1e0428f85170a1a 0x1c5c49787991826 0x7343c2818d089e)) (q (w 0x19f4173827e8a3f 0x28b43ce86b9165a 0x30343c9847108e6 0x9fe0c685cb0a1a) (w 0x39c13f8bfb0f21 0x147c3c781cd0f0a 0x1ae621f878c84ff 0x30d43c5427f84fe)))) (q (q (q (w 0x27a213fc9dd04fe 0x274c466492f833e 0xb443ca83370662 0x9fe13f878093a7) (w 0x2ea43af82e71571 0x240a516c18d1602 0x27fa481c791095a 0x62c3794b018ac2)) (q (w 0x29942cf4c0d8806 0x15543c5851d181a 0x1ac40c684cb14de 0x2c0c3c844cb8d9e) (w 0x1e0426584e509d2 0x2ae43c680e70e2e 0x147c3c782ed0ebe 0x19f413d82e70f3a))) (q (q (w 0x1e1413f87990dae 0x2caa265c18d039a 0xb441978a4d049a 0x237c3c8459f8f2a) (w 0x13a453287810f16 0x237e2e384e5177a 0x167c3c382950996 0x1e640e6878505ce)) (q (w 0x132e3ce85cd04fe 0x17343ca8b070b3d 0x237c5ec8ba88b3f 0x167c3c382950996) (w 0x1e1413f87990f3a 0x240c3c544cb839a 0x171c2728bbd0b76 0x2ea445586cf1207)))))))) (q (q (q (q (q (q (q (w 0x132c3c98b0105ce 0x1e742cf8787052a 0x7343c2827f0f32 0x1e04168820e8997) (w 0x240c14a87870b3f 0x9fc3cc81cd0f0a 0x274c450875e94cb 0x1e3c26581cd0f0a)) (q (w 0x274e36788bb0a3e 0x29be0c6829512ed 0x19f453789d30f0d 0x9fc3cc84cb0dae) (w 0x274e53281cd0f0a 0x1e44532c0d31841 0x1e0414b87170b76 0x237a55cc1cd0f0a))) (q (q (w 0xa5453788ab0d9e 0x274c3c9859f0f0e 0x1e640e687850996 0x30543c544cb84fe) (w 0x2ef42cfc4ed09e6 0x132c3cb85c709ca 0x1e624e9c27f0f32 0x1cf2537c27f0b76)) (q (w 0x147c3c7873d85ba 0x29bc3c8878114ca 0xcbc559891e94cb 0x1e44532878705a2) (w 0x2ea4173878114de 0x1e544e986d70cfa 0x2ea24e9c1cd0f0a 0x17941738c09181e)))) (q (q (q (w 0x9a448f85af065e 0x1e143ca81991566 0xb4413f8799039a 0x1e0413f879917de) (w 0x39c516878c8f2b 0x6344e4827b0f3a 0x13945de8c169393 0x272445586cf0b8e)) (q (w 0x1c5c3ca87870f02 0x1e5c0e6878513a6 0x132e13f87990996 0xa543c382d11571) (w 0x1e1413f87990996 0x146452a427f839a 0x29e40a644cb8332 0x171c3c0819914a6))) (q (q (w 0x1e742dd8ab90f22 0xb4431186110f32 0x11cc35c414d84fe 0xa4c4ee46b9932e) (w 0x1e140c686b88f2b 0x1e5428f878f039a 0x1e143ce863505de 0x15f413f851f039a)) (q (w 0x125c0b246b98f0e 0x1a2c073807d0f1a 0x34c06d80c70e2e 0x1bcc3af819904e2) (w 0xb9c17680df0f02 0x19f45d4827b0316 0xa542e387910dae 0x1ae430587990b76))))) (q (q (q (q (w 0x1e3c0e68785031a 0x5343c3827f0a3e 0x1e3c0a687870e7a 0xa54608414d8a3e) (w 0x18343cc87870f3a 0x5343cb861f0c4e 0x9fc0e68785031a 0x237c4818792829b)) (q (w 0x9fc28f87990c6a 0x2fd407387168d17 0x1e3c21f878d08aa 0x25dc33d89a50a3e) (w 0x1a2c0e68785031a 0x6344bb88ab0d9e 0x1e740e687850642 0xa4c4ee87988a3f))) (q (q (w 0x7343c2851f052a 0x1e4460484ca8a3f 0x13e427987810f16 0x189c31187970f32) (w 0x167a265c27f05a2 0x182c3cb879909f2 0x132c3c3851f0c1a 0x53613f814d09ca)) (q (w 0xbbc13fc6770be5 0x147e30985ca8997 0x172a2cfc14d1809 0xa4c13d46778c5e) (w 0x16fc3cd468b81ce 0x63434546b9829a 0x11340c4878e831b 0x28245fc87928d17)))) (q (q (q (w 0x1e742398a490be2 0x11343c785cb0c2e 0x1e1421f878d01ce 0x1c5c3458787039a) (w 0x1ae43c8859f08aa 0x1ae623985f08d17 0x167c34585590f2d 0x2fd428f879c8de7)) (q (w 0x39c0c6867b134a 0x1bcc3c384550e2e 0x1e3c2cf868b0f2e 0x1e1421f878d089a) (w 0x6cc591418d839a 0x167e1608ab2839b 0x5343cd818d161d 0x13741ea837c829b))) (q (q (w 0x1a2e0288126831b 0x5345fe46f381f6 0x1cf61a984208e2f 0x137a3afc18d1215) (w 0x96c141478586e2 0xefc100854e8f17 0x1c5c4f2879a8f1b 0x1e4e2d684208e2f)) (q (w 0x1e3c38b81890f0d 0x2fb45fa4717889a 0x27723c7c0e70f0f 0x170c3c847178e2e) (w 0x1c5c0a687830a2e 0x8d450247178f02 0x291a3c8c05f0f03 0x2ed4144479584b6)))))) (q (q (q (q (q (w 0x16f43cc479788e6 0x5360a687830e2e 0x16a238bc6131749 0x253a3c1c54307f2) (w 0x284c504479985ae 0x1c863d287208f37 0x311a158c3bf0561 0x1834580479d8c22)) (q (w 0x1e6631387988f4b 0x73246fc50b1589 0x139c56341cd8a16 0x253e27a89529207) (w 0x2d4a412c5cd1049 0xe9410b49538526 0x23b657588ec842f 0x14ea411c0031045))) (q (q (w 0x186c583453b8a4e 0xf1e23d83c69393 0x1aa4e9c50b1569 0x102a034c0690006) (w 0x23ba035c40d073a 0x14c411440b8c16 0xf1e1f083c6881b 0x30f21f0c19115bd)) (q (w 0x179c2f58ae90b5a 0x27760068b269047 0x36416e8a39128d 0x1e363c6814e9427) (w 0x183c4ca4a2d8bd6 0x291e28d89e29473 0x187c2e5851b0f45 0xd94070842a94ab)))) (q (q (q (w 0x29961b284c881c3 0x48a537c9090d9d 0x2bd253cc29701ce 0xb6c2f54ab590da) (w 0x6d40eb4ab98a8a 0x16ec43a4ac580a2 0x2ba606d8b3c958f 0x23ea57ac38f0841)) (q (w 0x2a644494b0181be 0x16fc54c88709607 0x221a583c2d11606 0x2c1c1384b0f8b72) (w 0x14541584b23832e 0xd7432284c1004e 0x295c16884551646 0x34c02d819704e2))) (q (q (w 0x2c9e19f84209647 0x2222595c35f0841 0x11d442c4b3d8b7e 0x11cc3bf4b5388ee) (w 0x21c25a9cb530ede 0x2ef64498ba98b7e 0x210a583c455160d 0x2a4e549886f09ee)) (q (w 0x8cc48f8b0f1441 0x16d4593803903a2 0x2c1c051819904da 0x115459180d3024a) (w 0x1a2c5934b0f8582 0x28c0cc826d0b6a 0x2c1c5878b2301a6 0x2c1e2b784e08d17))))) (q (q (q (q (w 0x2c3e34c85bb1059 0x964610845513a2 0x2c9e11980d304d6 0x308422a81b1161d) (w 0x2f66069826b04b2 0x28d25f7c56f0c11 0x49c19681150446 0x2c9c0e7852118aa)) (q (w 0x2c8c0f2823317b2 0x308422a844108a6 0x9ac12c85b31296 0x34c34582710322) (w 0x28d62dd8886839f 0x95c0e781e91222 0x1a2c138819104d6 0x21b20e7c45501a6))) (q (q (w 0x34c3458c21146a 0x16740ec4b2388aa 0x2c0a34ec05f0d3a 0x5d43864b038b72) (w 0x1a74581877b164f 0x308419689790442 0x189c126845501a6 0x3154135825703d2)) (q (w 0x6440e7824d1646 0x1a7634580d304e2 0x83a4bcc39d1655 0x73e34581cf0d3a) (w 0x2dea107c5bb10b5 0x83c432468b81d6 0x73c0698c210d3b 0x16e44334b0388aa)))) (q (q (q (w 0x219458182d11647 0x215a0e7c455039e 0x60439d4b038b72 0x5d43774b7b8de2) (w 0x287a5bdcb7b02da 0x14ea50fc4e30a5a 0x14ee2c1858903de 0x1a0e17786830645)) (q (w 0x52411081fd17c9 0x7f60b0815f028e 0x2f661fd83f3000d 0x171a5f2c60f0411) (w 0x16c42104bfd89f2 0x18e60a68638980b 0x1902000c14d0001 0x53431f4641829a))) (q (q (w 0x19960a686648c7f 0x18f2333c14d0ccd 0x5340ee463d829a 0x5360a6893083bb) (w 0x24c639a844110a9 0x302621f84550e4d 0x115439949319262 0x18fc32e81ac981b)) (q (w 0x1f9c27487e89823 0x305645682869827 0x12b40db850509b9 0x30762e08892982f) (w 0x1aca612c5c310e1 0x1622359c55709ce 0x2c3714c2987ce 0x30be430800d000e))))))) (q (q (q (q (q (q (w 0x1caa618c6410735 0x16ec39a4c358b76 0x30ee0b687149873 0x157417b827f04ed) (w 0x6c0e94c3f8356 0x16bc2f14c4783b2 0x8040ff814e9897 0x314e4e384e098a3)) (q (w 0x11be32786a708dd 0xd8e23d8363084d 0xb860ef81e305c1 0x193e0dc837909bd) (w 0xa14353c1af1359 0x1a9c41a49ad8512 0xc3c30446a78512 0x316606d842098af))) (q (q (w 0x221a5f0c28f17c1 0x16e44444c5b8b7a 0x14ac29885e498bb 0x3186018837c98bf) (w 0x12f2631c4ff09b9 0x32c3984c658a0a 0x31361bc8c4c98cf 0x1a02634c5bd0fa1)) (q (w 0x1a02635c0f101f6 0x184462f468181ea 0x317e0f288891442 0x31b6298852b0bc5) (w 0x2102637c3650709 0xd842704c7188a2 0xa2c1b0890c98e7 0x16ec55a490d89c6)))) (q (q (q (w 0x31de1b084da98eb 0x9625e80250975 0x109a63cc0c9024d 0x2fc09d4c7b86c2) (w 0x2fb4216413b8196 0x244425e4bed88e6 0x14ac0f381e510da 0x19f413b4c7d8a5e)) (q (w 0x319c3aa4c7f8dae 0x320607b828898cf 0xa0a467c295119d 0x6243984c8384aa) (w 0x1cc2642c80308aa 0x3b42154c8788aa 0x60c633436986d2 0x2f407780ae98cf))) (q (q (w 0xbc0e581c29913 0x322e01e837e8397 0x319a646cc7d0f69 0x292435c4c678312) (w 0x13bc08c842c9493 0x31c408cc3e706ca 0x1ae4372898d1326 0x185c44584730aae)) (q (w 0x14b40908877190e 0x218431688830a5e 0x2142296c5cb0c5e 0x9aa296c52d087e) (w 0x203c2fb462f81a6 0x31c623980e705de 0x1884430852d1909 0x16fc646452d8b96))))) (q (q (q (q (w 0x14b444485c10fa2 0x32163588a648a5b 0x11cc5f684c7132d 0x39c177829318e2) (w 0x31c60c7826497db 0x1ae4372898d1135 0x11cc25146b988e6 0x31b459e4c8787ce)) (q (w 0x1724296851710da 0x532296c52d0f6a 0x28220a6c5390a6e 0xdfa29bc3651322) (w 0x14b462d4539806e 0x97407f8a0e9323 0x14b451a4a0f8826 0x2cf663e8c68946b))) (q (q (w 0x14b4443886d0a2a 0x21b63da8883146a 0x17a2441c2e90be5 0x28d6295853105ba) (w 0x200c3aa82d70bd1 0x14ac298818902fa 0x316e4c887d08a57 0x5ec3aa8a3518d1)) (q (w 0x31f601d837c946b 0x1ed427284f31679 0x13ce296888710da 0x1b3c436c8bb1411) (w 0x28d44014b3d8b8e 0x21844448c6d0c52 0x28d629688870e62 0x222451a852b0e61)))) (q (q (q (w 0x14ae29688870b72 0xba617882e90cc9 0x14aa178c3030669 0x1440464731889e) (w 0xe9c0f280af024e 0x267c0b0813b0a56 0x79c18e852b0756 0x155c532408d83ca)) (q (w 0x22263148c328277 0x31aa398c73110c1 0x218612a852b14d6 0x53a51ac5b918bd) (w 0x114c2954c5f8042 0x1b3c453889b1082 0x9543fa88770b8e 0x222c23987b510c2))) (q (q (w 0x210629688870e62 0x1a2c06f808d0eed 0xc8442087eb167e 0xeac1d3849f0936) (w 0x171c36788a70846 0x14b444387311116 0x73c401408d8f6a 0x14ac3da808d074f)) (q (w 0x23662d8731093e 0x1fac14a83a70f69 0x16ec488880c874f 0x79c0f2825509a6) (w 0x14b4443808d0a56 0x1f441d389910fa2 0x221c24f852b1322 0x23604687310a5a)))))) (q (q (q (q (q (w 0x31ac2db841312d5 0x14ac2978531148a 0x221c63487b504aa 0x16c63c41e58a5a) (w 0x322444f868083cf 0x319c3aa80af05ba 0x1c2429587310306 0x1ddc3e8818b0f6a)) (q (w 0x171c36b867d0fbe 0x221c0f287eb052a 0x200c62e87310a5a 0x1f4451a852d110e) (w 0x16f4046852d110e 0x14aa046c52d110e 0x13cc04688510882 0x7962458be4811b))) (q (q (w 0x25c1eb807d0701 0xb4457143a78732 0x126e1858acc8757 0x202a279c5831101) (w 0x14ae3ed87670412 0x9f2296c2dd122d 0x8bc2c5452f898e 0x14c60d08696845f)) (q (w 0x1f5c3e581e50fb1 0x19fa340c7bf0ec6 0x1cda0eec2bf03ba 0x1ca439c87130a5a) (w 0x2a243b842bf8e36 0x3f606580fc8cff 0xcda33fc67f0fc9 0x1c6a384c2d10c52)))) (q (q (q (w 0x234534473191e6 0x1dde0df84de8eab 0xa1417d830103d1 0x152426047b5811a) (w 0x1fae03e803e8fa3 0x200e3a182d70fb5 0xc3a420c08d17bd 0x144c261430f811a)) (q (w 0x23c443348518a7a 0x2022430c8690f96 0x31c4546487791d6 0x221e29e892b056a) (w 0x21a2445c3051599 0x183c3fe48eb8c52 0x23ac40548f38c22 0x3a404f48eb91e6))) (q (q (w 0x23ce074842a813f 0x2446256856118c5 0x1f2a4b5c3050c09 0x219c3f287fd15be) (w 0x28d607d86ae9323 0x297c4ef8a6d01e2 0x21cc3f8889704aa 0x291604687d70e6e)) (q (w 0x25aa33fc67f0e51 0x1f643df87c10b9a 0x29a62d584ba92d7 0x1c7c4058a890ecd) (w 0x1f04308896a959b 0x15bc51c496b8fb2 0x2b8e27f84ba9473 0x2b8a5efc0e904f1))))) (q (q (q (q (w 0x231c3e98ae3895a 0xbfa5f2c7cd0f9e 0x2340f442ff811a 0x233604688cc83d3) (w 0x26e21d6c08d0759 0x2344dd49b9811a 0x2676046899c9377 0x11a24ecc08d13b1)) (q (w 0x2344df4469811a 0x288e0468a22937f 0x253245ac08d1169 0x23451b494d811a) (w 0x44e0468112946f 0x59a368c08d0da1 0x2344d04167811a 0x29b60468a6c9343))) (q (q (w 0x20d230ac08d0c29 0x2340034835811a 0x2a8e0468aa2800f 0x25224d7c08d135d) (w 0x2341224949811a 0x2e046800a848b 0x2b92006c08d0019 0x2344174ae5811a)) (q (w 0x2c760468b1c905f 0x2ca2543c08d150d 0x2345a74b29811a 0x1b1e04686c6969f) (w 0x2f0a123c08d048d 0x2344e44bc3811a 0x28ee0468a3a9393 0x2e1a553c08d154d)))) (q (q (q (w 0x2341924b87811a 0x2fa60468be8864b 0x274a48fc08d123d 0x23458a49d3811a) (w 0x2f660468bd8962b 0x31520fec08d03f9 0x2344ee4c55811a 0x26b604689ac93bb)) (q (w 0x314a62bc08d18ad 0x2344e34c53811a 0x23604686a6938f 0x1d8c3e0849b0fb1) (w 0x1a9e07786ae8937 0x21a2566cacd0fb5 0x1c8a33fc7cb0cfe 0x4141444c5b800e))) (q (q (w 0x1cec544875c98bb 0x21843fe4c638e86 0xefc628854e90c3 0x319e0a78b090bd2) (w 0x31a6003800d0d99 0x319a635c00d0d5d 0x1b62633c2dd0b9a 0x31b6003800d0016)) (q (w 0xbfa015c2910055 0x6bc4df42cd859a 0x340058c5a98e3 0xcdc11f82fe98b7) (w 0x150425e4c798662 0x15042614c89832a 0x232646c515032a 0xcb2046c0f7062e)))))))))) (q (q (q (q (w 0x247a647c8cd123e 0x250463c8c91858a 0x24ea649c6110ec6 0x3434b49c99392) (w 0x247c19a4c95800e 0x31e416a82c505fe 0x18444e44c798c22 0xecc2c149c985a2)) (q (w 0x31540ca81da8767 0x32661198948992f 0x247a384c2d10e12 0x326e19b833105f6) (w 0xb14368891f1549 0xc645ff4aa59936 0x327618c81e897ff 0x2e52013c06d004d))) (q (q (w 0x1da25cac1990a32 0x2c63547698a0a 0xaec3324c6b800e 0x3fc34c42b7856e) (w 0x130a332c1050577 0x10aa64fc5150a7a 0xc646014ca186ce 0x1c4039854e9807)) (q (w 0x2fba651c14f0bd2 0x1d43664bef8632 0x524096812b03d2 0x3b46504ca5829e) (w 0xa7c14a871c9943 0x32a60cc8768994f 0x24f25afc30f16bd 0x32ae18a830f13b2)))) (q (q (w 0x54c4ce82350121 0x32b60368147029e 0x23ba657c07f0121 0x2fca658c60f133a) (w 0x3ec4a14cb3836e 0x8dc12181e89287 0x32964ce8ca4996b 0x1c465bc12d03d1)) (w 0x32e64ce814f0292 0x23f40b28cb30c11 0x82407b83170c1a 0xcb38b9a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(4,1491011),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(18,71335183677961894102401192),(19,59243416400319521383055493),(21,13909390014964360978439),(26,113260906135695),(52,900812294652559497),(53,1080987069898621072),(70,9408663730893022814361),(71,1144052860663316666),(79,15827698258648691277843),(81,1031423831812808851),(86,70126147164355531113824388),(87,761192459732680849),(112,12618036865012607426579),(121,689133764974657566),(126,1139511323186667673),(135,963870386419859607),(137,1153027619291496607),(140,6937396207270597364743598858903577),(141,77380144848956864553558185),(144,9187550532977523703905),(152,125356406186036),(157,108203546837467972772749385),(166,2292182188181463838263381710028846),(171,8227964015537009361036),(179,139100905971886),(198,574474002033391393989526339718),(206,99517413433477),(209,584377824689863841435209760933),(214,1324114368627269638),(224,4868332964281059952613237246247048),(229,1035925232752582793),(230,1085494517078286505),(231,1008912431551160473),(238,307041168638452088749129302044),(242,1148557008301383839),(243,761194658957279365),(244,12483674284),(254,8191070527389791600788),(259,210015244132399),(260,9445881522747390484639),(261,1396146674501804047),(263,125359358943328),(264,128452426897000134244352014),(267,68009752131199995640766599),(279,111225344855152482161532945),(290,106115355779217),(291,132504104681649),(297,8855301951524280041616),(319,170982581846078),(339,14161068164),(343,9445872508951535780027),(344,138554573168781),(347,14905446628856040955950),(349,68915523942520203527618660),(351,45943830283361617287807000),(358,1148524020670898357),(368,864795044384989340),(369,9298023808193998979227),(372,14905541226988472623148),(376,1153027619761291423),(377,1720444882482896927),(383,140200686117036),(391,140200551833772),(397,633902378470167539338148495518),(399,8781695141208258961583),(402,1153027618150523025),(412,226507516346424),(413,1720444884026400823),(414,140754200436905),(415,108311694327940),(416,109411205955716),(417,116008275722372),(418,124804368744580),(421,99135754586070623149162501),(422,1459221259950268420),(431,1026932878649892996),(433,1540300897388191817),(436,1540287703248461831),(437,12027736546106405347334),(438,8781695141208057831625),(445,1035945575865450695),(446,963883583378350214),(447,1035941177416278150),(448,1035945575865442438),(452,106115154485405),(459,8855486617253091852492),(461,15053020595190753755202),(463,112709740839044),(465,113809252466820),(467,38552277361872608571644550915734773896),(468,120406322233476),(469,1139514621720789020),(470,1040435979809554582),(473,111225344864159681416372293),(481,75264413966151874183225470),(483,15237582624165011775561),(484,33249297426092078395867158),(489,1153061709118300359),(496,9334921796642577686697),(517,140204713124028),(518,8523422693281852891271),(522,1139531116677685405),(523,7932901679850289528979),(535,11437260579116945711126),(539,122608969900183),(559,8560329682331811217544),(562,107764287570068),(564,76171182117838041390874820),(567,262472305979671133941301526556),(589,76472749255711228795715614),(599,15436906723),(603,1049447026616762533),(613,1400689310483095607),(614,1544791853705510950),(615,108202919607636519171989542),(616,14093884482798926438455),(617,1376313),(618,7674534665130284777605),(619,594278926303840326245927731336),(633,111230030337156604477898832),(655,140204444623080),(661,633901772863424455172675780638),(662,1148557008301367453),(663,767556375848779145243385061398),(664,8449424029661579591814),(667,4685981958111276752969),(668,1035941177416278159),(669,500916249433740747871160036878566971506754),(679,1080994217999302828),(680,1135039063399170220),(681,1135037413527748780),(684,136905372795073),(687,13503521126143398363182),(698,1144046262788341934),(699,1080995317645164718),(700,1144046262788145326),(701,1144045712428351662),(712,77380587633869978248642737),(719,1031430430090764457),(748,1144046262788087982),(778,1153027620231094417),(791,103366241173657),(796,1751936540138848260),(797,76776087826070366389534912),(798,1769972931565568044),(799,1823994134176776196),(800,1842008532686258180),(801,99516138307731),(802,1044961022799282309),(803,1544765462204956694),(804,3547445),(805,1540300898059345990),(807,8560329705974398263431),(810,2695449),(811,3547417),(813,3252519),(815,3350823),(816,14942340130748496445506),(817,3006791),(818,8412539543764673265764),(819,1842030525603495980),(820,3252585),(825,869299194304995473),(826,100617461989524),(827,136904768757953),(830,3547447),(831,67704494910301063121977368),(832,54406311020664021645164574),(833,38385793119740826197819414),(834,3547457),(835,999899734335545494),(837,1540300897387995167),(839,314470925933311835585707712529),(840,3481929),(841,3514697),(842,80273342496875),(843,92368775725188),(844,1026900988382969956),(845,900800198816596040),(846,136354744500320),(847,138550679355445),(849,188574767890526),(851,76168193389470842753155196),(852,864771401797632064),(854,3514721),(855,1134987379439861884),(856,3383655),(857,38387564200851427920691238),(858,3481959),(860,4685968447312595968073),(861,1143994578694602878),(863,968380035039142047),(865,1080944183911415920),(867,1153027619626934417),(868,3481969),(869,963850593599782998),(870,819735405523927094),(872,139101174472878),(876,1035908187637710950),(877,684627416702812184),(880,125354527137816),(881,1008886589873487968),(883,233104988815454),(889,824251650810216583),(894,1139543212245655740),(895,657604719426961424),(900,9445872500153026781353),(907,140204444623079),(912,548888),(913,810728206269186100),(920,7121127828872801714200),(926,125908175888532),(931,140204713058533),(932,8892253978219175354504),(938,9335183005420965167254),(943,4706091024657542299553403883536518),(948,1040457421158686884),(949,711649014467035166),(955,8560329705973257527431),(960,7674633757517367353480),(961,77380587593332632860598448),(962,8560329705973458714759),(963,4685909891719199383574),(964,8412530547011919970441),(965,104466155495590),(966,8855504633849214902420),(967,4685909891719199383577),(968,7674633757517367419025),(969,16845930644),(970,75564874335441879613825181),(971,103370168164048803864518743),(972,1139543210634780829),(973,1616862092798517342),(974,1148557008569901229),(978,1148557009375518910),(979,1117012568181407864),(986,869295345343234198),(994,887309742174822532),(1000,9335083949869669654692),(1006,140204713017569),(1007,11437373174605389684767),(1013,59847953106111429574983815),(1018,1040432131183288470),(1019,1544768760807088150),(1025,9334903781686459678748),(1030,99517749035161),(1031,1724912745901907990),(1032,77380661434330680401559725),(1033,5192923329040936208371049727074460),(1035,77380144857964065217847501),(1036,139104932995303),(1037,1153060609606918317),(1038,108314043498660),(1039,9445872513900076630220),(1040,77380144848956864486310063),(1041,9445872502351714492564),(1042,9408969986663605567636),(1043,8707908164913420738729),(1044,99516809379987),(1046,1116972980930379896),(1047,9408979020803646857375),(1048,1031423831812767891),(1049,9445881522748665897167),(1050,1148518522240204950),(1056,9445881522748464226476),(1064,9335137994714801275044),(1072,8264708866751091703860),(1078,1860056472676524126),(1083,77380661159573164745588800),(1089,1720444884026400827),(1091,6247616059698279057977395617636372),(1092,1139540463197888669),(1093,1148557008100139191),(1100,1031423832416821381),(1101,1540287703718486089),(1102,104465887043734),(1103,846776247090651269),(1104,1720444883153903647),(1105,7268863929193220677766),(1106,108313439240333),(1107,3383639),(1108,12654934849062871531528),(1109,3383607),(1110,1071984270166614182),(1111,1720444884228038718),(1112,72544293883936524698296489),(1113,188574767759422),(1114,68009604521225754697244822),(1115,11437373172956122243103),(1116,140754603188460),(1117,3383679),(1118,8892235973167320187016),(1119,75564874335441879278280851),(1120,572008835561537558),(1121,69824827285535),(1122,140204713124076),(1123,8744567407048492089396),(1124,1157564209166024768),(1125,1157562001754161216),(1126,106115691282591),(1127,96718751587136349269319728),(1128,136901277843508),(1129,98964100153396),(1130,136902083149888),(1131,105561169920064),(1132,136349710483528),(1133,8053653528),(1134,136899398795288),(1135,1085494515534733448),(1136,98966314745908),(1137,140204712665276),(1138,1157565308677881920),(1139,1157562001888608320),(1140,9445489639754243637348),(1141,1157564200911634496),(1142,7084117246034754437184),(1143,140754603188412),(1144,140204712665269),(1145,1540278906014588947),(1146,1148557008301367469),(1147,111225640025578959729721392),(1148,1157494381789249600),(1149,31133566520765789206003734),(1150,1148518521434792086),(1151,1148518522240098454),(1152,9335137996365948010692),(1153,13208440776058035019846),(1154,105563384512576),(1155,76171182140357687318487176),(1156,227055460081734),(1157,8560329705973257527465),(1158,56829324605287432133439569433671221335),(1159,1031424932129874068),(1160,1148550411634647206),(1161,100065826373686),(1162,1720444882952658999),(1163,140204712927420),(1164,8412724170455587283040),(1165,8560081976655388745861),(1166,84122639171612),(1167,106115355779241),(1168,1139548158437064845),(1169,93089686457302246463143956),(1170,92369245610036),(1171,900804048113434676),(1172,38387564223371075929227344),(1173,1153060609002873020),(1174,1143998427991883828),(1175,9335097462319832539309),(1176,8053768216),(1177,824256599686299783),(1178,103366241001619),(1179,12617949331),(1180,846764151657365651),(1181,9445818439365111021737),(1182,846776247359185044),(1183,1153060609606557877),(1184,1153061705292841119),(1185,855784545856987271),(1186,869295344739147911),(1187,1153060609606459549),(1188,1153060605445677230),(1189,103366375415956),(1190,105015844151461),(1191,111225787599526599590420497),(1192,8855464059666629992472),(1193,1396151622303997977),(1194,1148541614736162970),(1195,69822882570179408582328452),(1196,8781695141206178586793),(1197,1044961022799282325),(1198,8560149533948669903012),(1199,855784546259771542),(1200,9224371956382669463709),(1201,8449514112650317209748),(1202,140204713124072),(1203,11437553318590484504598),(1204,1139543209829433513),(1205,76472749255711228795732020),(1206,8560329678483520290951),(1207,1135039063399170237),(1208,8560158544446727987336),(1209,227055460081686),(1210,1153060605781213341),(1211,11437553318590484504614),(1212,8412661167346179801220),(1213,138548666081304),(1214,8486403092793753395252),(1215,9371954918370892693659),(1216,628941247698974383220349649038),(1217,1044961022799585444),(1218,1017933926738911410),(1219,15302197373),(1220,86871619936321),(1221,986391683158745236),(1222,3449175),(1223,77078245219249011094184093),(1224,67705896988974545163960372),(1225,3449161),(1226,1153061709319880926),(1227,4685896367175817945126),(1228,9335097462319832735940),(1229,11437553318590417379366),(1230,139100905914525),(1231,628940642424331266672783704206),(1232,9371810781190369230996),(1233,124258908332187),(1234,3514711),(1235,2810167),(1236,6494042135699504857224),(1237,210019539738718),(1238,855784546058444950),(1239,1153061705292939409),(1240,9445818464106941382829),(1241,7674638263315883761806),(1242,140204578291884),(1243,16711483464),(1244,1153027619291390109),(1245,633901471333153050184327233708),(1246,8191210155471250104470),(1247,106115557138606),(1248,77380661380311127124476073),(1249,103366375415972),(1250,76169411045732989051043988),(1251,1040433780048076967),(1252,9408979020801700700329),(1253,846779544954445964),(1254,1031427681043259565),(1255,1148542163887808659),(1256,8560081976655523029127),(1257,77380587593334832286212253),(1258,8560320698774472663204),(1259,139654889193525),(1260,103915996954781),(1261,1148538315596882077),(1262,981897982156251301),(1263,99517749108884),(1264,864791196093325337),(1265,139104932995304),(1266,139104932921537),(1267,846763051541733509),(1268,9335097462319832473764),(1269,864776896872185881),(1270,105563586043929),(1271,869298094457880735),(1272,3210048751589394792470),(1273,9482770505089715798069),(1274,9408965508355296051359),(1275,227054990180374),(1276,99136086640974748803276808),(1277,16912810037),(1278,1126024166086426771),(1279,1153061709319880894),(1280,16711483478),(1281,1157564209166614592),(1282,7674638264415529607304),(1283,105564391350297),(1284,1720444884228038750),(1285,1144031964371361887),(1286,137454121574547),(1287,100615985537171),(1288,824246153520529555),(1289,140754468380829),(1290,136905372795105),(1291,1144019871287582878),(1292,1121523316177813670),(1293,963857191877664901),(1294,846771848238760081),(1295,77077544414117043620905126),(1296,869298644079460476),(1297,106115557081245),(1298,72846488539946319787458735),(1299,38387564200843729929814038),(1300,1026924081684324520),(1301,109413689344135),(1302,77380587588826831726551188),(1303,8892344050210917433480),(1304,69520245214845787398537369),(1305,846776246755106969),(1306,76169078833186381616939132),(1307,1153027620096696465),(1308,9408979015306290380975),(1309,139104395731127),(1310,1040435979809603759),(1311,36573843357961518368350233),(1312,207264250781718),(1313,1139548159779283132),(1314,623966514704295407736429379608),(1315,139104932995241),(1316,4685968444013859758102),(1317,846779544954445972),(1318,9445872513900143747260),(1319,1044962122310688903),(1320,1153060605781254292),(1321,124807187701924),(1322,1139547611097202752),(1323,124806717800596),(1324,9445881521095975510191),(1325,8191210148874180280465),(1326,628942455813065196065067876502),(1327,1031423832416747653),(1328,1153061709118161007),(1329,131403921899695),(1330,13208364209916567281737),(1331,100617462079638),(1332,1130533264413204676),(1333,99517749076101),(1334,1148518522441531542),(1335,207264250781766),(1336,572004985794191382),(1337,1153060605445644453),(1338,71939277553794800009076881),(1339,792725353370058887),(1340,84629271876933285769805832),(1341,104465887043719),(1342,9187528014424328405016),(1343,6641539505101927538740),(1344,824258248953725061),(1345,1071984270167023814),(1346,869295344537821334),(1347,1148550411030372524),(1348,1148518522441425049),(1349,1153054008711487661),(1350,9445872506202756776100),(1351,1144046262788145329),(1352,125355601207437),(1353,1080989268317249641),(1354,1080990362527146085),(1355,138553766936697),(1356,16913301625),(1357,125356406153316),(1358,15302295673),(1359,8412616116501197168692),(1360,1062977070912282788),(1361,1153027620096893073),(1362,1153060605781270697),(1363,140204712665271),(1364,860283745827127432),(1365,103366241173637),(1366,99136086640987943144554504),(1367,1153061709319749822),(1368,9445872501801958678696),(1369,1031427681311695017),(1370,1026940575633997924),(1371,9150454357554480742416),(1372,1153060609002479789),(1373,869299739899117598),(1374,140754468438203),(1375,1148557007630377119),(1376,1026918033095172228),(1377,968374537145360519),(1378,8560113501852780404871),(1379,139653278580857),(1380,981897982156210240),(1381,1144034165945630846),(1382,58035117630345624288477208),(1383,6494033123002691993736),(1384,53199119352651849338519687),(1385,227057674731582),(1386,1026932878649893005),(1387,8228216236355917185054),(1388,869298644079050780),(1389,1139516820879220884),(1390,77380661380308928101482672),(1391,1139516820879220900),(1392,9482446177196128600118),(1393,1085497268072390852),(1394,626470506219228780348556173457),(1395,140754468438195),(1396,109413554888838),(1397,1157494381789184064),(1398,14430011540),(1399,945859287988732038),(1400,99135754568056224505602065),(1401,8412530531066719535204),(1402,115462211428500),(1403,14429618245),(1404,9297974246605583335548),(1405,3088713),(1406,118210654806173),(1407,8191322758109539254407),(1408,45640750174646680762785830),(1409,138552827387990),(1410,9445881522748665594029),(1411,9408884439712303276198),(1412,140204713058492),(1413,8892375605650314944687),(1414,981902380337037398),(1415,1117018061712441476),(1416,1148548762098712766),(1417,122060220711062),(1418,1139540459775164573),(1419,1860020734723022870),(1420,140754468692156),(1421,210022760964190),(1422,77380587593332633263194300),(1423,1040457421293019305),(1424,572004985794191385),(1425,138553498476640),(1426,100617461989533),(1427,1116971880478941215),(1428,8412697195593711812805),(1429,8412661165696912359556),(1430,1148557009912316094),(1431,138000857333908),(1432,1144046262788169902),(1433,999917328869679127),(1434,99515802632220),(1435,869294244891959444),(1436,77378632022259989718745104),(1437,8892267488467496321164),(1438,38387859393794253418905656),(1439,15237582597774652137494),(1440,77380661420845722727334094),(1441,923341288241266833),(1442,1153061709319905485),(1443,7674638264415529607308),(1444,8892267488468435869836),(1445,9445881521099398045855),(1446,1040432131183337631),(1447,99517749117085),(1448,6493970066010503446663),(1449,1144031963700273247),(1450,1067478469435760772),(1451,4219216619733235869011128433573952),(1452,7084310912915574169664),(1453,86871083065409),(1454,936845489248256133),(1455,9408663734191960457385),(1456,9408961004756541432034),(1457,981886983952621719),(1458,1540282755446136863),(1459,88859811269309688327757847),(1460,62871669684270893469147278),(1461,15302295720),(1462,16912810085),(1463,1035950524204638342),(1464,15302197369),(1465,16912810105),(1466,1031424932129906845),(1467,140754200436965),(1468,1139548160853377249),(1469,86871888756833),(1470,100617462005910),(1471,1153060609606951141),(1472,16644374581),(1473,15238046525165885333598),(1474,15100870776),(1475,869299194305134737),(1476,963885232645791878),(1477,1612420065218322502),(1478,12618608866696914198601),(1479,1148557009173881022),(1480,1860043277261791305),(1481,1035937876733272169),(1482,8449514117048363720852),(1483,8412530547011919970436),(1484,1080956277666685031),(1485,1139516821281767452),(1486,1139548160047677613),(1487,12080971897),(1488,1121526065091354820),(1489,1157564205408518270),(1490,140754200436967),(1491,1540340482491293783),(1492,136354743689336),(1493,8892375604550803300525),(1494,1080956277666685001),(1495,1540287703248609302),(1496,1860038328989442079),(1497,6457112614357020278920),(1498,188026622558295),(1499,92369178075201),(1500,1720444884026351671),(1501,824251101457080452),(1502,138555109965944),(1503,99517077823622),(1504,139104932995301),(1505,1148557009911996597),(1506,16711483488),(1507,140204712665245),(1508,1540278906014588953),(1509,1121527164602982497),(1510,31435281403777291066195976),(1511,12618392693914800414745),(1512,140754200355045),(1513,9445872501802294223016),(1514,13872496541111801094197),(1515,981897982155882520),(1516,1013429776952729733),(1517,1126026915805282482),(1518,1080990362527146057),(1519,11437373172956122243091),(1520,11437373172956055117849),(1521,15237402452140289875993),(1522,59244006547491298290204724),(1523,945862036767875206),(1524,1153060609606541486),(1525,792726454290980997),(1526,38387195238940657437827097),(1527,9408965504507206557855),(1528,8560068465856640852101),(1529,131957436235919),(1530,1540300898059345942),(1531,1616840099679887385),(1532,1121523316177100897),(1533,140754200338601),(1534,1693419987928686648),(1535,9445881516150320652447),(1536,8818543570815791915158),(1537,9445881505701805940886),(1538,15235317908),(1539,869295345343258793),(1540,16710811672),(1541,116010624778388),(1542,136905304703000),(1543,170982179143736),(1544,30830043577577798159613956),(1545,8486529194685113376822),(1546,8781695141205171814550),(1547,1071983720276615337),(1548,1153054010859307153),(1549,1139543211977195665),(1550,138555109081141),(1551,9408884439714182586569),(1552,1031427680908943508),(1553,9445881521099398504670),(1554,136354743648309),(1555,140204444549313),(1556,111225344864159682557190192),(1557,9445881514501254799550),(1558,9445881516150522241214),(1559,1008926177124515936),(1560,262470492037476332790507159556),(1561,1153060608667033757),(1562,125354527105048),(1563,1153060609606557853),(1564,136349643218968),(1565,711652310518046744),(1566,1067479019862401172),(1567,572013781283430447),(1568,9445881514501254660255),(1569,9445881516149314142367),(1570,1697904892972556313),(1571,1044931881915957381),(1572,1080994217999245484),(1573,140754468831411),(1574,8523395679382683246727),(1575,9335137996365948010660),(1576,130303739011220),(1577,71939646596761015184359593),(1578,869298093988085919),(1579,9408965508355497320620),(1580,115461875736709),(1581,981897982156111924),(1582,855784545655709831),(1583,887312491222302853),(1584,963883583378350217),(1585,54709649410832983379918876),(1586,8707903660214080315556),(1587,9408979013654069616788),(1588,8043708269823003770934),(1589,1135026966690889852),(1590,1035947774888738918),(1591,99135754595085519656919108),(1592,7121294493398921978023),(1593,1071984270166507591),(1594,1026940575633997945),(1595,1071984270166999111),(1596,140204712665257),(1597,188029843783767),(1598,963883583378350231),(1599,1697891148137685030),(1600,855784545655709849),(1601,104465887043750),(1602,15237506058024617959497),(1603,106390158108042179981795401),(1604,8892375604550803234985),(1605,1035941177416278183),(1606,1085493417432424617),(1607,7121289991447958069407),(1608,1139516821281841321),(1609,77078355922227602391466014),(1610,981897982156013702),(1611,574473396352879371023644090504),(1612,9445872482560505159849),(1613,1153027620096893097),(1614,1148522920823586975),(1615,9335137994714465509540),(1616,1540278906215915527),(1617,626473226597592412882631557265),(1618,626452672423377981039677849654),(1619,819738703185846329),(1620,1040457421158785193),(1621,77076068480927015890034836),(1622,5131868101517745363237142298427525),(1623,6494042131301458346120),(1624,1148557008301310109),(1625,77078356052833640853528729),(1626,132503634845865),(1627,783720903834050715),(1628,9334836215053907296401)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722803,get4 s2722803 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722803 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8265dcb1f1001 0x32f63dd87a103ca 0x7a265fc1991385 0x21fa660c313061a) (w 0xb5c64d4cc3963e 0xbc664882f0998b 0x9c42d781991945 0x1c7a648c2dd04d6)) (q (w 0xf4c1c04ca38e62 0x1cfc07e879e8703 0x21401f40fd8f42 0x31442f443d38362) (w 0x7de0fb85ea998f 0x33263e5890f10b5 0x1b6a0fec12b03f9 0x332e38980c301aa))) (q (q (w 0x24ca666c3df0719 0x14742d3493384aa 0x28d43f843ff87fe 0x333e02883d2946b) (w 0x1fd2668c02d03a1 0x90c2d04cd384ba 0x325266ac50b0ac2 0x2c6344c958016)) (q (w 0x335e17d81e898d3 0x7a266cc2550fe9 0x242a525c99d1496 0x143c66dc7f50b66) (w 0x1e42d7892099bb 0x53c1358c910322 0x323a490c89f04e2 0x32460a48c8f825a)))) (q (q (q (w 0x1c2266fc32d047e 0x6d462e47098c52 0xbc61788c9a98bb 0x74264dccb503b1) (w 0x18a46624ce18082 0xbc631482f0998b 0x167c28c891f03b5 0x3d40934ce38332)) (q (w 0x3bc0fe4ce580a2 0x6bc0db81ca83fb 0x3dc640832d024e 0x8fc46641cb8606) (w 0x44a673c331066e 0x44e16a82c5123e 0x74266bc30119ad 0x1682674c1b100a2))) (q (q (w 0x1f4c3e688c70a2a 0x3fc08286e2918f 0x257c07f86da99d7 0x277c0b38cc118ba) (w 0x95439b8a811296 0x33046404ced8e2a 0x270c0c88cc09903 0x59c10a81d099df)) (q (w 0x33be0b38cee99e3 0x305a664ccc90fc9 0x316a679cb1f0bb2 0x329267ac4810912) (w 0x1382652c1b30372 0x96c64d4cf78b1e 0x6dc66e87f50722 0xfc42554c9b8a3a))))) (q (q (q (q (w 0x26f40f44cf98c4a 0x156c2c24cfb9982 0x33044ce8cc68b0b 0x16ac2d9828b0626) (w 0x17641898c00998f 0x109a600c90b09ba 0x336a454c3651152 0x14f45344cdb8a16)) (q (w 0x3372534cb7f0a2a 0x14434d495792ae 0x33f6123833299bb 0x33fe08280ff1059) (w 0x636286818d09bd 0x109a680c5d909b9 0xb9c4594d0392fa 0x2682683c4291a0b))) (q (q (w 0x1ed612a89df0f6a 0x33c2603cc07137d 0x33440864cf184ce 0x3426315833c99a3) (w 0x512603c255180d 0x31840ec4d0b80ea 0x7a41218c9b1a1b 0x242c11185d907aa)) (q (w 0x16cc144850d115a 0x172a64dc28704b6 0x34463108d0f8a1a 0x28242f88bf90f9d) (w 0x344e0ca89e897f3 0x345607780f51059 0x24f6167893d1921 0x1e9a68bc56509b9)))) (q (q (q (w 0x263a68cc3f307f6 0x2f224c7c1e9136a 0x6c40ec44cd899a 0x12243d34d1b846e) (w 0x347e2448cf89a3b 0x207c2f183b70955 0x34862e6860f0916 0x1c32691c4910f4d)) (q (w 0xbc4164d25830e 0x2b460268ad09a4f 0x21ea694c62516fd 0x12f2513c1a9144e) (w 0x28ca695c53d0a2a 0x15240f44a3385ba 0x34be4f481e89a5b 0x34ba538c0eb14e1))) (q (q (w 0x84c0b38ab314a6 0x1464559c1d703b6 0x1b32697c19900c6 0x15bc5b04d3181de) (w 0x1443574d338a1a 0x27641384d3580b6 0x6645594d378196 0x6cc11a81d29567)) (q (w 0x34ee2ab86b89a73 0x17cc022855b1821 0x237c1c881cc9a7b 0x95c0c881e89a7f) (w 0x27646a0c26b04e2 0x1b8c014863e9a87 0x2b461208ad08c7f 0x3516400861710fd)))))) (q (q (q (q (q (w 0xcfa6a3c5bf0ffd 0x69a418cb951062 0x293c0c64b958006 0x1d0416b87c09a93) (w 0x35362b986089a97 0x34ac02d80510689 0x66405185151566 0x14fc1a884c29a9f)) (q (w 0x354e2568d2a9aa3 0x345a691c4991a45 0x2eba6aac1e9138e 0x32d468647f78fee) (w 0x336c12d88ad07aa 0x1b0a66dc1b70fea 0x8ac2c24d5780a2 0x1a9e07a86a68b0b))) (q (q (w 0x326a6acc55509c1 0x2fcc3044d5b836e 0xd5c2614d5d82ca 0x30c26afc5190336) (w 0x6dc0c64c3186ce 0x358e66089ac9ac3 0x22b2698c0f51a61 0x6dc3fa82890bf2)) (q (w 0x28ae51583409acb 0x1aba6b3c50d1ac9 0x5226b4c0ff020a 0x2f3266fccdf02aa) (w 0xac40a74bcd86ca 0x247c194878a9ad7 0x26f618889bc8653 0x1a6a6b6c3130515)))) (q (q (q (w 0x51a6b7c0f101f6 0x311c0d34d71825e 0x35661b08d589ae7 0x32040ca824103a1) (w 0x8d40f44c8180be 0x92c4f74d758482 0x5c4386877b13df 0xa344b34d77830e)) (q (w 0x35e61be84e292cf 0x35ee2b7831913fd 0x34aa089c11319cd 0x3262673cd290b56) (w 0x7a26bec97505ae 0xa2c2d9825b1a2e 0xfe44ee4d7f9982 0x204c53485cf07e2))) (q (q (w 0x2252409cd2919ce 0x1dec23884730412 0x335c1974ce788ea 0x32b26c0c24d0a8a) (w 0x34c602f8d310192 0x3be07780f50d51 0x2c721d3c061074d 0x31a258ec1cd133a)) (q (w 0x179a6c1c4910932 0x191c2144d85933a 0x361e10a89488c8f 0x136c0d4836113e1) (w 0xdc1be4d8989ba 0xf641ed899e9b17 0x260450c499f8ae2 0x15e410f8223044a))))) (q (q (q (q (w 0x1e763ce82fe9b1b 0xf645574d8f8c0a 0x36326c8c5cd0c06 0x2334199499f933e) (w 0x364e05082869b1b 0x2a8c19a82c50489 0x1843c04d958606 0xcbc2a288cc9b2f)) (q (w 0x2140f445e58bca 0xd5c0d084be9b33 0x27741f685a89b37 0x12ec2e7824706a2) (w 0x247c0ec4d9d897a 0xabc2d58d9c9b3f 0x2e3a6cec53d149a 0x15bc26e4b8f8ade))) (q (q (w 0x354e0cc8d529b43 0x344c48f89c703a5 0x368e256859f0332 0xf2c39589d106f9) (w 0x169c2d08c530a7a 0x271c12686d10aca 0x1da24e8c2c505aa 0x1dca1abc3570336)) (q (w 0x21926d2c76d1b3a 0x340426f4da79a76 0x36a666b82829a03 0x1b4416a82ff171d) (w 0x36ae2a785e8971f 0x335a6cec5131b39 0x233467e43e187c2 0x1c005869a99fb)))) (q (q (q (w 0x32641994dad801a 0x216c17887729933 0x36c617887629b5f 0x36ce43784ed10d5) (w 0x3352157c2af048d 0x271c6d04cd58a8a 0xd444cc4da183d2 0x271c2b884dc9333)) (q (w 0x173c2e88ac903d2 0x1e8c697871e9b6b 0x36de2a281e89a5f 0x16ac2e88b0b0bd6) (w 0x8f45024db98bce 0x35fc082837c9b77 0x26740dd8d1f09c2 0xdb62b1836c9b7b))) (q (q (w 0x1ce23cac79503d1 0x348c1044dbf92ca 0x37060bd874e8413 0x35626e1c5cf0bd1) (w 0xc4464e4dc58352 0x174458581e88623 0x15946de4c9d8b56 0x2a826dec99d05be)) (q (w 0x15bc4204aa189fe 0x372666083ac9b8f 0x1e52696c5d11a59 0x1e562f485491982) (w 0x36b26e5c5470bc5 0x2f2a6e6c4910932 0x35ec4ce499f933e 0x31b62488c6c9af7))))))) (q (q (q (q (q (q (w 0x207a6bdcd7b0bcd 0x34b42f54dcf876e 0x178a696c99d0bce 0x6ec6b64dcf9b9e) (w 0x136c0df837c9adb 0x27a26e8c57909ba 0xf020fbc54903ee 0x151c1a883f700e6)) (q (w 0x32606489e686a3 0x22404282251af1 0xf0612a8a6a8113 0x20ca4f3c5131aa1) (w 0x18943c148338c1e 0xdb6284836c8f07 0x263a284c5db17c9 0xa34341498f93b2))) (q (q (w 0x536293814c8d07 0x368a5f2c6271b01 0x8740444d518a0a 0x248616e89208113) (w 0x336a6c0c6111549 0x16ac6da4cdb8a16 0x32960db8ca49b47 0x153a58ec50b1639)) (q (w 0xd7c1ca83931a36 0x69412b81e90776 0x12e4577800303f6 0x16bc2f485b50842) (w 0xb7406c827104d6 0x29962758a648727 0x44a05ec0bd03f9 0x3dc69841fd8c52)))) (q (q (q (w 0x1e564ce879495df 0x28e65578a3917d1 0x36da557c50112c9 0x346e2f385eb0ba2) (w 0x26343254d31933a 0x4146b14db58dca 0x36de1b783989ac7 0x1e9a6e9c1991a55)) (q (w 0x6dc6004dd58ae6 0x375e2d7828a9803 0x2c1268ec4811a39 0x26f460181e9133a) (w 0x16ac2f449bd8c1a 0x336c1ea8c7c960b 0x33ea601cc17163e 0x157a52dccc114b6))) (q (q (w 0x122c41746638cc6 0x60c0c4871298fb 0x126418c8d4c99f7 0x14042b68b609a9b) (w 0x34742554b61895a 0x376e1f987a69bb3 0x7626cbc4031b2d 0xb240b38cb5035e)) (q (w 0x8ac3334ddd9296 0x59c6a0422b845a 0x199e2b8837c845b 0x377e3d484f70f5d) (w 0x17da5d6cbad0f51 0x11cc3258c7f1b8a 0x371636788bb114e 0x16cc1424de185de))))) (q (q (q (q (w 0x12b40d18aa09bc7 0x1e9466a830e8347 0x13a443f4cd58c1a 0x13a43e74de590ea) (w 0x21726f3c5bd0f9a 0xb9c2fb49199232 0x13842d985550516 0x10a41b080df09be)) (q (w 0x11cc45388bb0c96 0x37ae14f871a9bd3 0x183448881c71381 0x300a4e0c53d1542) (w 0x274a3e2c7c512ae 0x1cb24abc6250a7a 0x8b24e9c72b09d2 0x7a2550c06311be))) (q (q (w 0x20f255ec167157a 0x21aa6f6c4f709d2 0x37b66f6883b09e2 0x159446f8c6118a5) (w 0x1c1a248df83c6 0x36ca6f7c00b001a 0x16ac2f34a95952a 0x37c61118cf29b67)) (q (w 0x1f3a6f5c29b1bd5 0x37ce2de87d309da 0x2af40d7895d0505 0x9540cc84c30bc2) (w 0x20f24aeccbf05b6 0x1ee26fac84309da 0x113441c4df78c3e 0x113442d4df9908a)))) (q (q (q (w 0x2f143dc4dfb90e2 0x37fe07f87229bfb 0x182c6bd4e01820a 0x6246fe4e038b9a) (w 0x126a702c7191bfb 0x126e238847308ea 0x1bd2703c44d0f95 0x5c40c387611b2a)) (q (w 0x1e8c311844d0f5a 0x1c4a702ce050f42 0xcc437682d70302 0x2a8a6cac3031b2a) (w 0x5d438986ed05ae 0x2a8e6ca871502da 0x1c625c7cb8f11c5 0x15942d34d959c0a))) (q (q (w 0xccc11c89489c0b 0x382622588649293 0x22e26cacd950f71 0x365240dc5cd1036) (w 0xd4c3e348b9973e 0x16ec2de8a9d0a12 0x382e0dd81e89b2b 0x3836312860d10d1)) (q (w 0x383e03680d7029d 0x1226244808102c9 0x384625685031305 0x2040b283cd012d) (w 0x151c1ac84c09c27 0xcc46c383368983 0x6dc6b38c9a9b0f 0x339e6878ce69c2b)))))) (q (q (q (q (q (w 0x14346b0803b1215 0x311c0fd81a69ac3 0x5c43b34e1783a6 0x385c0fa8cc11312) (w 0x16cc25685e90506 0x38542288d610b56 0x385e0db84230a1a 0x225270ccbf51129)) (q (w 0x155447784270d46 0x21c458f8c1706c2 0x201a477cce71a1e 0x23bc70b8ce78312) (w 0x752477c8b90b86 0xf546308209151e 0x305c6958e110982 0x1dec2568505163e))) (q (q (w 0x201c2e1816f10e2 0x63c0db84231a1e 0x8540f4420984ca 0x16cc14182a3042b) (w 0x11440e98d6103e6 0x385e0db850d1c2a 0x170c43884ad18c9 0x63c10485e11c2e)) (q (w 0x108c47782b504ca 0x343c67342099172 0x6246f488f891df 0x1162632c1b70a1a) (w 0x31946734e178a1e 0x176c104866f11de 0x2fc466042099172 0x5bc3b848ef99d6)))) (q (q (q (w 0xa0c0c2870511de 0x114464d8d610b66 0x21943fe850d12ca 0x22e40db84230412) (w 0x23be0c487ca8413 0x8261048c658f82 0x3fc6608bf10d51 0x61c3b386fb020a)) (q (w 0x35842d9828302e2 0x143468784511c2a 0x6240db8423100e 0x1f2c14c87fc9937) (w 0x82645c82091936 0x1f9470dc1890fb5 0x35b42ec42098412 0x36cc2d784dd1216))) (q (q (w 0x207a70ec1b70bce 0x12ac2d584ad07f6 0x2d1a70fc1e51802 0x1d644ce8073046a) (w 0x387c68e83fb02f6 0x387e70e81850e1a 0x3092710c5051849 0x36e42258dbd1026)) (q (w 0x204e68887d50846 0x387e68881e51c3d 0x1d623afc1b70ebd 0x108406b8e2382f6) (w 0x16c4256881f06b6 0x41467f875f0b56 0x108c409844b1c3e 0x1dec7108d11100e))))) (q (q (q (q (w 0x34443ea880702de 0x35c663875e9027 0x1c32663c1b70006 0x1e046e84e1f830a) (w 0xa2c24484a70b66 0x2b440268cc114b6 0x6dc5088cc7105a 0x388c244c6250c1e)) (q (w 0x34440c2870d0846 0x15e41be84e0998f 0x153c254839d0f02 0x15c2d584ad0bd2) (w 0x41467f875f17e2 0x112c0c2870d198e 0x189430781b70846 0x33cc6124bf19a22))) (q (q (w 0x1c34211848905c2 0x1894307844b030a 0x34444038bf10faa 0x1e044ce8e228913) (w 0x122467f80570952 0x201c5f881850e1a 0x344471044899a22 0x17a4010879297e3)) (q (w 0x331e06b878d029e 0x1222656c0d71959 0x122668887d517e2 0x12245f8c16f0ef5) (w 0x122668888071026 0x8242448d110fdd 0x188c68742099172 0x247c70b8c468913)))) (q (q (q (w 0x2a141418cff04b6 0x1dea409c1b70606 0x21944098dd182e2 0x1dea409c4890846) (w 0x7f43ac8e1782d2 0x204e2448813198a 0x82440984890fdd 0x16f43e042099172)) (q (w 0x38962dd87cc9027 0x389e40985bd11dd 0x38a624c849118b5 0x1912715c5471c49) (w 0x1f34716c4ad0336 0x41407f85bb0e46 0x389e71382089c5f 0x3fc3548b591959))) (q (q (w 0xd044854cad820a 0x64c22f4e31868a 0x41407f8e311982 0x37c66f88c1688bf) (w 0x112c0bd8dbd0e81 0x10826dec6251b72 0x22d40ae83bb0282 0x22b4625890b044a)) (q (w 0x33046b685b30b6a 0x5060db82df133a 0x38740a0817b0e81 0x129c60048b583ca) (w 0x61437b8781116a 0x38bc679844b18c2 0xf5425681e51b7a 0x1f1a253cc17163e)))))))) (q (q (q (q (q (q (q (w 0x312e5fe88b58896 0x16f421184a71539 0x129c0b78762894f 0x101470244a78b7a) (w 0x36f63128d31049e 0x183c658881b1b8d 0x82425388129c3b 0xd7a253ce271172)) (q (w 0x141454e4e27876a 0x129e10488b9094e 0x192a717c6291549 0x305c1b085550d46) (w 0x126c3ec8a9d163e 0x38bc19085bd0f96 0x82445c84a71b02 0x183c2458a38894f))) (q (q (w 0x16f43df46a38b9a 0x82610484a71473 0x1c6a253c04d0fd5 0x38be1048d818b7a) (w 0x3fc37680570db5 0x1c540c5845f020a 0x1c7c2d981770506 0x122470a87291ac2)) (q (w 0x14346878d1108a2 0x1c740db8e2f0e6a 0x82621188b90412 0x9f45ef8d3d14f1) (w 0x19f432b88bb06ce 0x2ff436b86cf188a 0xa5c07382730012 0x2f7e14b8be29173)))) (q (q (q (w 0x6143a08dbd0ded 0x6243e5850b02f6 0x1f0417788b90fa6 0x1d8a69ec4c50b7a) (w 0x6240b787cb0d46 0x34f42de87c10fb2 0x62422587ca9a7b 0x16f43e08dbd8f8e)) (q (w 0x44269ec2091a7a 0x1ec0b280050006 0x1e0404883fb19ea 0xb5c16a86d100fe) (w 0x446314824b1292 0x4443e5849b0851 0x1d8c37b8bdf05ce 0x29e43458041008e))) (q (q (w 0x1b5c3678657114e 0xc8407382730846 0x44610485bd1a7a 0x15944ee86d11631) (w 0x189c12688c70ac6 0x1f4c2568d2b06b2 0x16ec5fe8a9d0a12 0x1f62463c4c50bb6)) (q (w 0x231c08889dd971e 0x34f410482970b7a 0x2c6606287228223 0x1ba42f885551b11) (w 0x1f2c24d8429134a 0x39c54e84ad0896 0x143c69e8321052e 0x44410485bd0f8e))))) (q (q (q (q (w 0x2e7c69e85bd13ba 0x1ba606289388223 0x20b249cc50d1c41 0x6cc0dc8a4b018a) (w 0x12b46898e2d09c2 0x10ac438855506c2 0x1dec22685c30be6 0x1bac49c844d0eb2)) (q (w 0xbbc33d867d134a 0x4444b3816f02f6 0x201a215c20901ce 0x44421589399a22) (w 0x15542568d888857 0x14342e185f31bf6 0xbbc33e88650dd6 0x39c14789670312))) (q (q (w 0x3446073897293bb 0x63401d80371301 0x6a42568a1905ce 0x10a432387ff1166) (w 0x11cc0b887670b86 0x108c4ee88070ffa 0xe0c073828f0bda 0x10ae10481110856)) (q (w 0x34ae3bd86a31129 0x24e649c816f089a 0x21943b88e0310d1 0x5bc0bd81890e9e) (w 0x36260c488649a7b 0x10ac69ec9391a79 0x35ec3b34e038222 0x202c2e689ed02e2)))) (q (q (q (w 0x24e470188f90ffa 0x10ae08885db0856 0x37e249cc44b1089 0x4444ee893908ae) (w 0x34f410481890856 0x11cc68849dd8222 0x10ac4ee88d69a7b 0x376c04c442b8222)) (q (w 0x23342e782010a9a 0x18a44a485eb0bce 0x21c428281d493bb 0x9944e385c3031e) (w 0x376e15a82d5058a 0x37e633e86eb0be9 0xb9c3bd8be108fa 0x2776314894913ba))) (q (q (w 0x30440b18129013d 0x9ec23888cd00fe 0x5a44558d110ef6 0x1d64102866f0ce2) (w 0xb5c16a86d11bb6 0x1314386824b13ba 0x48c02082730012 0x11402380e7051e)) (q (w 0xa3c07381230086 0x1dea04fc6291a1e 0x194c453868b03fa 0x24e43148d0f013e) (w 0x58a04fc6291a1e 0xf3c1e68227196e 0x13f4334866c8253 0x99410281ed0462)))))) (q (q (q (q (q (w 0x15542bc85870b06 0x12c433786c5031e 0x153c69e81d509c2 0xe0c28783710a66) (w 0x4a400584071b86 0x1cc1ef8627111a 0x233404880971932 0x20b40dc8ad100fa)) (q (w 0xb5c70786e90496 0x5c43ac870d0ef6 0x48c020817d030e 0xc8414780e7098a) (w 0x13f604f88650bda 0x13f42a7cd3d0ca5 0x225204fc09f10ca 0x10ac244809f171e))) (q (q (w 0x319204fc2090222 0x1f54244842b889a 0x1eb204fc111013e 0x27c6fe44fd8312) (w 0x19a604f87a30222 0x44604f81110f71 0x2e3c3de466d889a 0xb9c6fc8be08ce3)) (q (w 0x1bd439f82d71292 0x39c091804702fa 0x188c2a7847309a6 0x82404f87ad0ce2) (w 0x26dc33681110cd2 0x27c3cf8111013e 0x4462688738813f 0x1c6c2a7c5bd0e69)))) (q (q (q (w 0x2862336c09f0cd3 0x26342e1872b174e 0x19f44cd81a90dca 0x1ca438f84d10dd6) (w 0x27c38d866d089a 0x122438c42098412 0x82604f866d0412 0x1c6c2e18a7d1b7d)) (q (w 0x27e04f866d0412 0xf2c2048bd906bd 0x34c43a14209876a 0x1382268c1b70366) (w 0x166c2c781d518c2 0x163e28584ab19f2 0x158c5948cb50f05 0x17442e784dd0842))) (q (q (w 0x166e28585ab0b5a 0x271c59483cf09c5 0x12ac16f83b50412 0x2e541be4209945a) (w 0x12ac67b8cf90b1e 0x82421043b58a16 0xb2c2d585ad0b9e 0x8262558a2d1b9e)) (q (w 0xdf22c7c44b0e96 0xb84679466d8016 0x33fc0a042e18e86 0x1fbc3bd85051c5a) (w 0x1d7c01d8c008ce3 0x263628284ad163e 0x19c24cdc4f90b05 0xf5433646718b7a))))) (q (q (q (q (w 0x271c1ac84df09ba 0x16b42e885cf0842 0x1db2336c505095a 0x163c22587e1131a) (w 0x16b457a890a8b1f 0x2e224eec50f0b56 0x30142d38105071e 0x2c2c11b85651afe)) (q (w 0x36e458e8d3105be 0x219253ec1b70a16 0x2c6c4864af58b7a 0x22ec4d585ab0b5e) (w 0x16f4438490d914e 0x112c33685e69357 0x141425681f705c2 0x2c6e63d8b1e85c3))) (q (q (w 0xe0c33686710bcd 0xb8428284ad03ee 0x17b405b85c31356 0x19c6211809f0166) (w 0x50258ec44b0cd9 0x1f843b68b1f086e 0xb84338858f0a0a 0x2c742f385ed016e)) (q (w 0x108c28284ad03ee 0x2cc2e189ab0896 0x104461e4141813e 0x864527800b03aa) (w 0x305c679875f07aa 0x163e28284ad163e 0x5042c78b210fb5 0x372c16589c70896)))) (q (q (q (w 0xb8458e85e70bc6 0x26ac256850503ee 0x17b405984230b86 0x1d620a0c09f016e) (w 0x112c2cd41f78b7a 0x120453e8c6885c3 0x179c16f8d1f076a 0xb8617085e30a86)) (q (w 0x108c17085c30ee5 0x16f4590880685c3 0x7dc4ab844b05c2 0x2dc059814109a2) (w 0x1cfa0a0caf5013e 0x2e7c3dc42e1816e 0x2c006833e8903 0x1082268c35d06b2))) (q (q (w 0x1c594800d0686 0x4146bc458f8016 0x2d346e48d1f0b66 0x166e2b281bb03be) (w 0x339a0a0c1410901 0x6dc6f444818b7a 0x50624081408ce3 0x3012338c50b0ce1)) (q (w 0xd24618475f868e 0x1e4a1a4c38d0716 0x53c03b85e906be 0x26745258cc70f1a) (w 0x3094252898c80ef 0x2fc422585ed0846 0x18d42de87ef100e 0x137a3c6c1410bda))))))) (q (q (q (q (q (q (w 0x16cc45681050cce 0x199e0dd8b4d0d0e 0x21c0df8105007d 0x134419f806906ee) (w 0x1ba4210807500e2 0x292c2d685cf029e 0xcfa034c795133a 0x974082842106ba)) (q (w 0x1a45a686870b6a 0x1494333807680d3 0x2e02034c4a500d2 0x189457a40878f1a) (w 0x17a2043c141010e 0x1374292c99d0b1a 0x199e2d685b11a2e 0xe3c0e6852509c1))) (q (q (w 0x199c210845913ba 0x108c0db85bd0eb2 0x11621c7c50b093e 0x16f43f74525893e) (w 0x18d405b80b3071e 0x21c5c085ed093e 0x2c72043c09f0282 0x22242f38a2d0a92)) (q (w 0x229466b89488283 0x108416b814f18a2 0x30cc1c7c5e70b5a 0x16f43f7875905ae) (w 0x21c04f80b70166 0x1e3666f8a848ccf 0xb5c3dc8d7710c9 0x18a42de87ef0eb2)))) (q (q (q (w 0x27c05b80870cce 0x1d040bd87c0810f 0x26341044667810e 0x55c2da8d6c8413) (w 0x178c1dd83bf0842 0x33d458d890d00ee 0x1b3c453820908e2 0x6dc22587c717fa)) (q (w 0x1e7c3e985ed0846 0x37ac3df809f0166 0x1f543e08b210ec6 0x166a104c667010e) (w 0x199c1048d310896 0x2c843b187bf0846 0x1f0447780870f82 0x1346ff4209810e))) (q (q (w 0x1fc3c08a5b16ba 0x61425486f7046a 0x112c4c6807703be 0x17b421184a50166) (w 0x5ec3a08b210ec6 0x1dc225806880ef 0x108c31a817b0e82 0x1efc2f6809f0166)) (q (w 0x21c3e08b210ec6 0xe0c22c40698412 0x13142118d9500ef 0x82403486250afa) (w 0x1f2a034c0870faa 0xc8424d847d1b62 0x39452088c68413 0xbc422587630f8e))))) (q (q (q (q (w 0x47c0be87cb0412 0x1f543df809f0f3e 0x1d8a104c08700d2 0x1e343e584a582e2) (w 0xb5c05981b7198a 0x18a41c788888b37 0x166c3cf438f85ae 0x1efc04f82090e82)) (q (w 0x2582034c069010e 0x2f22043c5cf0822 0x1cc3d3857118e6 0x292c11a807f012a) (w 0x309425685051a26 0x1dec23880871a32 0x1bac33d89a505e6 0x1c343ac89670cfa))) (q (q (w 0x6cc43280e7030a 0x1dec0c2870d1972 0x259c33e86eb05e6 0x2694214875901ce) (w 0x2fd407389670cf6 0x201c4b3867b134a 0x2cc5c080e70b7a 0x39c5fa4209816e)) (q (w 0x2ff459f86ce8b37 0x199e3e98dbd01ce 0x166c3e58b1d1a51 0x12b4689867b134a) (w 0x108c2858a9d04f2 0x199c3cf82ef01ce 0x278410487d50f82 0x1a4139809f0166)))) (q (q (q (w 0xae0158c108413 0x50616b86290281 0x39c2f688b31c31 0x383c692466788e6) (w 0x191c6088029105a 0xbdc17c877b0dd2 0x9cc00480e70cce 0x5044328473051e)) (q (w 0x50616b84c50846 0x199e16b86291b0d 0x16f43ac81410f71 0x2dc03482090166) (w 0x50604f80b50172 0x1e9c1b68c5f16a9 0x179c2d685cf0842 0x1e64619892b1b66))) (q (q (w 0x189c2de875905ae 0x27c05980b70282 0xb9c5ef41418412 0x1f1c46386cf1932) (w 0xdb631482970896 0x1e3614b8be30d9d 0x5342f1866d0f99 0x12ac1ef899b0a66)) (q (w 0x108c23884790bde 0x8143c682f50f8e 0xdb422582d50da2 0x1b4c3648d1108f6) (w 0x2cc3148c4b0d9e 0x1f4c14b82730012 0x104c3c28722829b 0x12b439e83570352)))))) (q (q (q (q (q (w 0x1f1c54e84e50c8e 0x1b3a1abcbfd0b8e 0x1f2c24d83571a7a 0x39c05987d3029a) (w 0xed20a6c2970642 0x173c4e38b791a52 0x326462d82d5058a 0xb9c3b1844b1a3e)) (q (w 0x34445ef868b08e2 0x1e0c3138423114e 0x36521abc50b049a 0x1f2a1b6c4c5118e) (w 0xdb43678d3d06ae 0x1e7c14b814d0afa 0x1a410481410faa 0x38542e54069813e))) (q (q (w 0x170c6fd41418a1a 0x5042288d61095a 0x53622685c50fca 0x1a424485c51935) (w 0x1224211814d1c36 0x2f14034414d80d2 0x5345034209829a 0x2e6c6c342098412)) (q (w 0xb5c6c343578c46 0x82405b835686db 0x5360a6809f00d2 0xe2c42d83611431) (w 0x17ca104c85f0692 0x16042f943498afe 0x11ec23c83490412 0x383c374863e8413)))) (q (q (q (w 0xade42f82b5056e 0xadc341811d0411 0x1c1465c82050366 0x2d405c80b3030a) (w 0x2dc3a782730012 0x1a2c3b886790d22 0x269433e86eb0852 0x1ff417789670cf6)) (q (w 0x20e2104c0e70912 0x5343d6820908a2 0x1134431809f00d2 0x1d7c1c3420980d2) (w 0x30440148367031a 0x166c352867d04f6 0x1d9c65c82050366 0x27b40c481710df6))) (q (q (w 0x2cc21183e7023a 0x1224139800901ce 0x34f40c383830d1a 0x1e1c402411d898a) (w 0x39c05a80b9023a 0x122446a8489051e 0x1e8a08ec0e70f0e 0xade08e80e70f0e)) (q (w 0x2f2c26885711a59 0x16b42e78421145a 0x2cc39f82d70bce 0xadc311811d016e) (w 0x53404f80690412 0xdb208ec0691032 0xc1c4a4414d8c46 0x188c16b8cb90413))))) (q (q (q (q (w 0x61c3e087630dee 0x1f2c3a0818902e2 0x1f2c0be80b3089a 0x47404f8069089a) (w 0x1d3c0f2873a80d3 0x387444a411d8eba 0x108c0fb84590b7a 0xe0c04f80b700d2)) (q (w 0x1a8c0b78764856f 0x1a415b87f30fca 0x1d1470e880a856f 0x1a415b87db0ffa) (w 0x1d7215bc09f016e 0xe3c3f94349971e 0xd5e1a48bc710d2 0xada08ec11d0e85))) (q (q (w 0x2dc03480b306ae 0x2e401542b7813e 0x9ec1398009016a 0x2f8417580e7051e) (w 0xae5ea86d70cfa 0x34aa1abc8951016 0xae262816f0056 0x19f430182e7116d)) (q (w 0x1a8c36b856f0ece 0x17344038bfd1962 0xd5c147802b0c1e 0xbac608402b898a) (w 0x229c6508be104f6 0x2f5436b86cf0cfa 0x7dc01588650ffa 0x2e405b8069098a)))) (q (q (q (w 0xa3c073809f016a 0x21a2015c2730012 0x2d61a48bc70cce 0x2d401585bd1119) (w 0x27c05b8069056e 0x2d62e68d7a8057 0x173440d8dc71b09 0xade22588488173)) (q (w 0x2bd422585bd1089 0x16f444a402b8056 0x11fc2c742eb80d2 0x308c41987470a86) (w 0x2cc17585cd0fba 0x1a404f802b1c1a 0x112c2c743498706 0x20cc3a3854308fe))) (q (q (w 0xadc2e687dd1846 0x27c0598af50692 0xae034802b1c1a 0x1de24f842300ed) (w 0x89a0fbc0b703ed 0x6cc11a807f0632 0x32e2113ccb90ade 0x2f1c24042b7969a)) (q (w 0xac04f82eb03ee 0x4a609484068057 0x202c0fbc18910d1 0x1ef4226848905d7) (w 0x1ef21a4c0690056 0x2e417043579a1e 0x1d3a05cc60b1a1e 0x2e3c4f642e1816a))))))))) (q (q (q (q (q (q (q (q (w 0x113430582e1016a 0x5c439d40b5816e 0xe8424e42e18e9e 0x206440f438f873a) (w 0xb2c18d838f155e 0x2d41708bc70bce 0xd242e6860b0172 0x27c05b8423089a)) (q (w 0x12b454e402b8056 0x4d439140b5983e 0x1084231840d06aa 0x2d462d84110e7a) (w 0x2a7205ace290a1e 0xd3c7158c050976 0x1f1c2e6850f016a 0x27c05980770f3e))) (q (q (w 0x1a43ec86a30f96 0x2fa203bc02b0faa 0x173430687a51696 0x2e60b787c0816b) (w 0x1d8c03487d9171e 0x1f2a03bc02b00ee 0x343c3cf42cb82e2 0x1dc03487d90c16)) (q (w 0x7404940698056 0x2ea03bc35f0042 0x2ee39086390ca2 0x1a433442e18022) (w 0x1bb415b87128637 0x16cc4c481830316 0x12240a0871f1ac2 0x113439483830846)))) (q (q (q (w 0x27c059831b0e32 0x356432542b780d2 0x22ec4bb85f70352 0xbbc23988ab114e) (w 0xe3427a872a8693 0x2ec00a8011133e 0x1c541a4868d0306 0x37c07680eb013a)) (q (w 0x1434244871f0f0e 0x1ca41f387390846 0x1c6438e8733089a 0x1c7c24484d28023) (w 0xadc38e8011051a 0xc6c034871b013e 0x2064034831b11ba 0x343c38c40118636))) (q (q (w 0x1a418d80110c16 0x2760788cd2802b 0x27e00a844f15e9 0x27c3e5844f0029) (w 0x2ee50b8252813f 0x2302129c07d0125 0x20b215bc2f901d6 0x335c1d6431b8b7a)) (q (w 0x17442a28cfc8693 0x27a1a7c5e70bd6 0x1b4204fc01508aa 0xd5619a83370436) (w 0xcbc2d4854519ad 0xe3e1c7881e876b 0x68e29e84ff0345 0x384c0ae897f02c9))))) (q (q (q (q (w 0x1d1c54e440d80fe 0x16ec3f3448185a2 0x17345268a9c8937 0x27245b8449d8902) (w 0x12042e68a4d093a 0x284c0b6875c8903 0x16ec43b449d8fb2 0x16ec3ff44f58bb6)) (q (w 0x7a42488bfe8a1f 0xb4416a82c518b6 0x2d14471830b1886 0x151447887d28a8b) (w 0x15fe0c882688a8b 0x24ec2f288cd0b5e 0x1ef42c0c2d1049a 0x1f7a2a2c5450fb2))) (q (q (w 0x11c422459b9156 0x2fec3cf45e58e1a 0xd0c06e84208bdf 0x134400680070016) (w 0x29413040dd8a8e 0x2fa2052c5b70842 0x2c02130c5cd0632 0x180e14182850352)) (q (w 0x2dfc53485cf09a1 0x13442e78b7e8c7f 0x14f45e58ba10ac6 0x194622a87188c8f) (w 0x199e52a8bc117a5 0x19a621080b3110d 0xfc467c83d90b49 0x1a0e23f8c228cf3)))) (q (q (q (w 0x692345c7470f79 0xb4412a8adf1556 0x15f42ed88e8834b 0x1b4468d46918962) (w 0x14741f683b48d47 0x16f43e543b5849a 0x32d441081e887db 0x14f42d585d11a26)) (q (w 0xc2461546a58a2a 0xa7414f87c08613 0x140638b2a853b 0x31d42088955026e) (w 0x78c5098b4518fa 0x165638ab9157a 0x141ff8569158d 0x1655c8abd046e))) (q (q (w 0x4de6608c5d0d51 0x2b1a1ffc65b0d81 0x2b540a345699066 0x1a9431f465b8842) (w 0x1b064788a9c8d4b 0x138a184c5730611 0xdde2b881bd06ee 0x17b42ed85bd0e61)) (q (w 0x15545fb84c88ae7 0xbfc3e7897d0c0e 0x23c440d85bd171e 0x1bac2de896a8dd7) (w 0x1bae47885ed0642 0x2e3c3afcbdd1be9 0x11fc22585730dd6 0x23c422786c101ba)))))) (q (q (q (q (q (w 0x9a223fc7dd178e 0xb4449f81990b5e 0x245c18486d08ae7 0x1bae0d786d08613) (w 0x20023c2c00b0685 0x1e3640287f909de 0x1b423c9cab91579 0x126463647958476)) (q (w 0x1e665a287cf105e 0x1dfa1a7c2d7069d 0x12762be8545093a 0x15163a9817d0e59) (w 0x13d23d2c17d0e85 0xdaa3efc57d11e2 0x131c10683c50cc6 0x3b42fb82770c96))) (q (q (w 0x9de2398bf505de 0xdae45588a71176 0x24ac1e2c2d1173d 0x192e5b884c78f46) (w 0x16ac16a82d10049 0x198e29e8b7f1256 0x208654682670841 0x284c419c1830e7d)) (q (w 0x1bb243bc5bd0f3e 0x29ba443c7130302 0xf143d1488986ca 0x22961d58d4a878b) (w 0x22ae3b684530e29 0x34b23cbc1bb0f2d 0x249452842098412 0x1bd2459c5bd0f3e)))) (q (q (q (w 0x61c3b0873f0412 0x82638c817102fa 0x82245bc3770015 0x1e8c1e28b711166) (w 0xf1622987a88413 0x3252104c8770411 0x2af42e78bbf06ee 0xdde25685e71046)) (q (w 0x1eb2411c0d30841 0x229c3cb42098412 0x25a193c3270da2 0x1cc025800b07ea) (w 0x53c374812f0d2e 0x1e5e06681490192 0x2e1a43bc0d918cd 0xc0c193828504b6))) (q (q (w 0xc9e2298848850b 0xf961f2846b0945 0x12c21084130d75 0x1cc036809700ee) (w 0x32e411e8b4900fe 0x1d743bf8711019a 0xff41fa858e8097 0x62c22987110096)) (q (w 0x12e3ae80cd02ee 0x104409784530cb5 0x5dc025877f0742 0x2892025c75d019a) (w 0xe4c3cf4077847a 0x2eb2235c73f0b7a 0x95c5c344a388a6 0x1e7c168862f0cb7))))) (q (q (q (q (w 0x171c2de8c7f05ce 0x18be0c086f50f46 0x6b431782850f41 0x109c214836701be) (w 0x1bd43b0855b0cba 0x6040b6853b0cc2 0x12c42ed83e508ce 0x1b4c36488a716e2)) (q (w 0xf1c3d981170e42 0x1ab464383e70d9e 0x14dc3d885c70daa 0x282c31387b70f7a) (w 0x127c10487a30c22 0x1eda142c46b0846 0x127c10483678c4e 0x541c48bce878f))) (q (q (w 0x5f408c873f0f62 0x229c21187191416 0xf1c36a86930d9e 0xa142e382090c22) (w 0x1e8a08cc7a3093e 0xa1624f820906ce 0xd9e1fb83ef1595 0x1c621c4c1190789)) (q (w 0x37c70943c782fa 0xc1c11c84290016 0xf962108cb90822 0x109e24f8ba30411) (w 0xf9406c80111705 0xd447078697009e 0xb5c3b086f50dd2 0x1c6439f8171030e)))) (q (q (q (w 0xa142138353114e 0x2dc408c83c70f52 0xe2424f82090c22 0x15d2008c5c70d9e) (w 0xe6453a82390a06 0x204027836f012e 0xd447078acb0d76 0x21c38886e906ce)) (q (w 0x1ce43ae818705ae 0x44238847316a6 0x189c1e387a906a6 0x127c10484230c22) (w 0x1e8c1c4811916e2 0x104445b83428023 0x1ba406c84211496 0x24bc6cd873f0ec2))) (q (q (w 0x5f40b8899905a2 0xd4c38c84ad002a 0x2e645d684a30f62 0x139424f82090c4e) (w 0x465b880110f46 0x33465c84ff00ed 0x1d743bf871110fe 0x68c5c640778a7a)) (q (w 0x2dc411e879705ba 0x1ea42e386cf114e 0x33465c807f08a6 0x5dc3b081830e7e) (w 0x466008818b0dea 0x7042108055054d 0x12440de821309a2 0x12b45f78a1f1a9a))))))) (q (q (q (q (q (q (w 0x29bc1b083650f62 0x1fc08c86350b9a 0x32e43d481df03c6 0x1d8437a80cd08a6) (w 0x127c10485c50e7e 0x5dc2e3832116e2 0x466008818b0306 0x1c441fe83f51595)) (q (w 0x46438c407780ee 0x12ea08cc0110312 0xd1c04b8c050b3a 0x8f41c583850082) (w 0x1dc65c836500fe 0x1d743888087019a 0x183429e8b53064e 0x1de23984710846))) (q (q (w 0x5943d880df175d 0x32e403f831917de 0x3342e687610dea 0x11c436788a70e7e) (w 0x46425080770c6a 0x1a4c0bb81830316 0xc845b885c70daa 0x127c10485c50022)) (q (w 0x440c48719078a 0x466419801080ef 0x4fc53885bd01f9 0x9416e879681fb) (w 0x32e40ef807f047a 0x3f43b0818b0dea 0x82430680110f7a 0x114c5c984ad093e)))) (q (q (q (w 0x139429e8119019a 0x1dc2518b7100ee 0x945db8010804b 0x120424e401189a6) (w 0x1d8a012c5bd0c4e 0x73c54e40778226 0x21aa07ec011093e 0xcb208cc7e70ce2)) (q (w 0x92c02f840d0da2 0x166c27a880a8347 0x2d605a8798837b 0x20ba104c4530ed9) (w 0x2d1422987c71b9a 0x202c0c1804a847b 0x60c509873a8097 0x2d2142c7670ec6))) (q (q (w 0x6f402582851112 0x15f407e85c70d9e 0x183402540b58b7a 0x32e205ac0fd016a) (w 0x1d7438880cd1b2e 0x166c0c1818b0efe 0x176c3068aeb1092 0x8f414242a78afa)) (q (w 0xa9c2de81bd064e 0x171c3678011016a 0x32e205ac57d01fa 0x2ba0dec0cd0f22) (w 0x1f0437d80ef01a6 0xdac482423d8ece 0x6b41ff855e854f 0x3b4106889b06c6))))) (q (q (q (q (w 0xbbc59f8c7f0bee 0x1b3c45d88a70a1e 0x2d42be80fd0b8e 0x171c36780b5054e) (w 0x143a05ac57d01fa 0x2bbc4de420d81fa 0x23437c8d830e86 0x18345a282851036)) (q (w 0x5dc0c1818b0096 0x3f4008820d0b7a 0x16ec08c404b816a 0x12c2e386cf1722) (w 0x3772025c0b50022 0x334057408d81a6 0x3dc22987010e96 0x60c0c582091226))) (q (q (w 0x12c482811982ee 0x12e07e8011016a 0x2d638081bd0e95 0x6f622985bb1075) (w 0x2ba142c0af0e01 0x1c043b682a781ee 0x143a1a8c4530fc2 0x2ba1b1c0fd02ee)) (q (w 0x1f04069836b976a 0x60c0c086fb0b7a 0xe262e386cf114e 0x25f411389150fb1) (w 0xf163b187410dee 0x25c1dc8beb00f5 0x8d40d9805f0122 0x1cec3a981df00fe)))) (q (q (q (w 0xf14490822d0dde 0x22ec53783650b7a 0xe0c1b183890d9e 0x171c00880fd0096) (w 0x2a72025c20d0316 0x143a025c04b01a6 0x284435443898306 0x33437980f703ce)) (q (w 0xf163b387450fb6 0x1d0c37782a70e75 0x229c1b58b5a854f 0x2bbc057436b8d9e) (w 0x2740f386fe878f 0xf1c37c870701ee 0x62c153836b19ca 0xdae0088a6f06ca))) (q (q (w 0x6d407d8c7b094d 0x3c3a186ef0e76 0xdac06880c1019a 0x12c1c483c50316) (w 0x1b3c453801106c6 0x2412025c0fd0b8e 0x12c0de40fd8306 0x46e313811a8097)) (q (w 0x353c31385bd00ed 0x204c03bc0110096 0x12c0dec0111a9e 0x1b421b1c16d0306) (w 0xdae64b81d90366 0x1f6429b87cf0a0a 0x1bdc649824b00be 0x73c2de87d30ec6)))))) (q (q (q (q (q (w 0x5b40258011093e 0x31621b1c3630302 0x8f41ae8a6b0b6a 0x6041b185bd0f82) (w 0x12c008818302da 0xadc01288ec847b 0x962be85db02ee 0x6f602584b1037a)) (q (w 0xd942c98c5310fd 0xfd4537863f06c2 0x32e40ef81e30f02 0x1d7438880cd00be) (w 0xd8e28a87470efe 0xbbc2de8dc51a05 0x940de818b06c6 0x229c00885151a9e))) (q (q (w 0x12c25885c70d9e 0x1c8a0dec23d0706 0x339466f86e903ce 0x30843e087410ec6) (w 0x2ec42de891d114a 0x171c367804b047a 0xd9443c41e78022 0x24843e9436394de)) (q (w 0x141455943898eae 0x1bbc3a0875300be 0x14146f087d8878b 0x1d8c37b897d044e) (w 0x29bc1b283c51242 0x79c0c585bd123a 0x4411e81bd1762 0xe0c02585c70d9e)))) (q (q (q (w 0x1efc60187ce837b 0x229c211889b0b7a 0x353c1c185c70d9e 0x79e0de804b0022) (w 0xd8a1f2c3c70e0d 0x229c00887ed1636 0x6f402585c70d9e 0x2c6c3a941e783ce)) (q (w 0x1d14553875d0a6e 0x32ec3ed43638e86 0x109e66187f287ff 0x4560dc80a90229) (w 0x17c28284e1024e 0xcb2214c6f90fd2 0x1c1c125807119ae 0x5440ba8429163e))) (q (q (w 0x1d941e386f88853 0x2c7c0e5877488cf 0x141465284e08397 0x10a40e587650fd2) (w 0x52421385f10aaa 0xffc5e382d7029e 0x334537836106ca 0x22ec21181e706c6)) (q (w 0x229c0de823d0096 0x72e00885c70d9e 0x34406081b5001d 0x1cec37782a71902) (w 0x88c20641e78e86 0x32e457784e1046a 0x1414652822700be 0x3343b287e90df2))))) (q (q (q (q (w 0x2c7c1f2877486c7 0x29bc1b0836506c6 0x5dc0c581e7019a 0x108c0de823d0396) (w 0x12c2e38011093e 0x72e2de87c6837b 0x2b4a11ec5bd11c1 0x8f21b1c32d05ce)) (q (w 0x4424f80fd039e 0x1d1c19340fd837a 0x9403b890504ee 0x12c0de84b10afa) (w 0x19f436788a71176 0x1d2a012c5c70dae 0x1d434d404b88a6 0x53c0a486e9191e))) (q (q (w 0x33416b845319ca 0x129a03ac2090096 0x2f41d180f50362 0x2441e683cb00da) (w 0x32e403f82350382 0x114c05a870100be 0x24140c5804b019a 0x945b2820900ea)) (q (w 0x229c008849f01fa 0x960de85c70d9e 0x34406081a30dfd 0xd4418180f7128a) (w 0x2a9c08b84231156 0x5b40c08913120a 0x1b46b74077893e 0xa140a787e10e02)))) (q (q (q (w 0x12c06682d708a6 0x241403b807502ea 0x440de80250232 0x1f4c3138112804b) (w 0x1ffa025c1cf0ec6 0x2a742dd8075839e 0x4424f829500ef 0xe4c3a840b5804a)) (q (w 0x1bda07ac5bb01a3 0x3f61c98763078e 0x62c14d891d054e 0x2d410681770306) (w 0x1f0205ac0250022 0x44e2be8d4f0096 0x46c2d083cf0c7d 0x70208cc627049a))) (q (q (w 0x1c8c09e8033074a 0x49c19680a90556 0x383c02f824b0c4e 0x1d0437b8d7d0292) (w 0x24744528c210f82 0x127c0a8816d02ea 0x12e0258804827b 0x141402f824b06d5)) (q (w 0x229464887408347 0x68c37b8181123a 0x1f3c25685051a26 0x1f0464987d90a6e) (w 0x4f4089804b0ec6 0x3162025c49f0706 0x33942da86a906ba 0x34c051876704da)))))))) (q (q (q (q (q (q (w 0x4f402581cf0332 0x4424f8291052a 0x16f409e41138706 0x2d41c1801102ee) (w 0x34c33a87da827b 0x16f402581cf0332 0x2d40898011093e 0x3f40f3404b804a)) (q (w 0x60c0c5829b123a 0x2d4089813d0096 0x1fe2025c0250022 0x114c07ec7c7039e) (w 0x127c14882950227 0x4f602580250022 0x12c008849f0225 0x243c3f041138b7a))) (q (q (w 0x114c3e38927037b 0x4f4089829b016a 0x9602580250022 0x12e0e78c930fb1) (w 0x2d6293852909e5 0xd32089c5bb0ee5 0x4f61c583850026 0xcfc1bd80ef199d)) (q (w 0x11945f78d4d06ba 0x34c05185cd045a 0x1f0440587670332 0x706566896a81df) (w 0x1d4a0f3cc790ecd 0x82640081831b0a 0x1d8c0c183930e75 0x3443e641e783ce)))) (q (q (q (w 0x16f410681830b76 0x1934479800081a3 0x2ffc10440018092 0x1262e6860d1846) (w 0xe141c580130001 0x6390836506d2 0x248437b82270f9d 0x1a4c00083c50092)) (q (w 0x171c36786d5114e 0x60c0c58295123a 0x16f402580ef03ce 0x4424f842301a2) (w 0x11d42398471022e 0x601284a10706 0x202c1c981830eb9 0x42de804b0fb2))) (q (q (w 0x11d42398011093e 0x32cc3ec4001804a 0xa9c1c984670ec6 0x7040c1818b123a) (w 0x127c00085bd0096 0x11cc23881170022 0x1da000c02508ea 0x3f402587c11a5e)) (q (w 0x45c008849f0b7a 0x4012847508e6 0x1f1c1c9874a8027 0x16f40c18453004b) (w 0x1cea000c0010026 0x1c543b3817d178e 0x1260738bae8027 0x2f1c199824b0ddd))))) (q (q (q (q (w 0x1162025c30b0c22 0x364633807792c6 0x4c02587450f82 0x5f40b88187114a) (w 0x108c2ed85bd1946 0x4008849f0b8a 0xb7403b404b8bda 0x1c6c389887701b2)) (q (w 0x12c2de81890306 0x4424f85c50846 0x189c2c0404b8002 0x3be125836280ef) (w 0x2b920e0c5bd0fb1 0xd3c4438d970da2 0x221a0f3c6270a3a 0x1c6c168839301de))) (q (q (w 0x442e386cf0b7a 0x12c39c84730e3e 0x8042f440ef8002 0x1b6c026807d0122) (w 0x15fc06d80c70b5e 0xcb418388cd045a 0x221c0b6824b0e2a 0x1c6c16883930e26)) (q (w 0x4438f80ef0522 0x36449e40ef8002 0x1dfc405875d0fb2 0x171c68886ce8403) (w 0x4a2104c0ef052e 0x24431383670772 0x1f40d48949012e 0x9ec173804d15a2)))) (q (q (q (w 0x92c7078be10d76 0x80416b86e9010e 0x2d4c405875d0e22 0x19f4104847108e6) (w 0x5c40c385c70dae 0x3bc14b80e702fa 0x12c008849f0846 0x22ec025811081df)) (q (w 0x3bc65385c70d9e 0x3bc0c4800104e6 0xb4465f8c348097 0x1c74008871f0e36) (w 0x3be2de80010096 0x44628c83530731 0x30d2094c5191565 0x2d7c0b342098002))) (q (q (w 0x822113c25505b6 0x1c740088227197e 0x1b6a104c04b0002 0x22a43924277818e) (w 0x2acc1a383530082 0x1cac0cc8515193e 0x442de871b0b76 0x341a13dc0010e66)) (q (w 0x33640db828301be 0x954008827b0e5a 0x82439c804b0e3a 0x9ee00085bd0e36) (w 0x1bb403081291869 0x4a629b87250316 0x6dc1418df11869 0x9ec2be81290e5a)))))) (q (q (q (q (q (w 0x1c6c12a82090e72 0x438e80110b7a 0x3602077c0ef0096 0x317413b41298002) (w 0xc5c09483c119da 0x11cc23a87390e2a 0x1c7400885db01de 0x1d12077c04b0002)) (q (w 0x16f43e74129954e 0x9de00387848413 0xb441f086271275 0xa1628c898284f7) (w 0x21aa148c19915bd 0x89c58442a78b76 0x1b345688c54864f 0x1be470786e90496))) (q (q (w 0x1f6c3a188030eca 0x5f40c4804b0022 0xd36077818702e2 0x6240948bc71025) (w 0xd461a680ef02fa 0x1c2a1b1ca3b0ead 0xb5c4b4877913de 0x226c3fc436386c6)) (q (w 0x165c58a43679b2e 0x1aa45ac8b5715a2 0x32e469880d7018a 0x93c36788a706ce) (w 0x1d9c37d88050b8e 0x441b1829d0e8a 0x61c0b8817d0312 0x22921b3c34d01de)))) (q (q (q (w 0x2aec33943698b7a 0x27bc37b436b8e22 0xda61b485bd0ec6 0xda414e8b3d1015) (w 0x624008835106ce 0x3bc0c3817102fa 0x2bac2954351869a 0x35721b1c5db06c6)) (q (w 0x222c18b86fb195a 0x4e2e680130252 0x1d7440582d706d5 0x11cc1b1857d0026) (w 0xb5c4f7401388e2 0x151440087070eea 0x4400a801306a2 0x5f40c4804b0002))) (q (q (w 0xd34077818702e2 0x1cec4a28b348003 0xeac1c9894b13da 0x5f40b8834d0002) (w 0x600880ef0312 0x1202009c4f11225 0x114c549404b8c22 0x4a627c890481df)) (q (w 0xd3622984f90f8d 0x1caa1a8c60d0fbd 0xb44529407580ea 0x353c0cc8dd30e3e) (w 0xd4c428407580ea 0xd8e6a781990e4a 0xd8c39584531bd9 0x13c427484c50022))))) (q (q (q (q (w 0xadc6d243638002 0xb4403b862708e6 0xda63ff887506cf 0xd4c3fc83671091) (w 0x441b48199193e 0x36721b3c00109ca 0x304c57087e105a2 0x176c1a883670fb6)) (q (w 0x13c427484c50afa 0x3f439243678002 0xda60698aa081fb 0x1dc23982b70ee9) (w 0xa1215bc80110fe 0xdae0cc82d114a6 0x13b454a875f100a 0x4a4402437b898a))) (q (q (w 0x2a541b5875e8253 0x20121b5c37b1002 0x35443fc437b9aa2 0x664708837b09f2) (w 0x13b4399437b86d6 0x355c55943ab8e5a 0x2aca1e2c7330146 0x13e439280a319ba)) (q (w 0x16da1e3c4e5078a 0x368416482571162 0x13a43ff43e18b9a 0x379c00043e59002) (w 0x427881ca87ff 0x30cc2018b7a8397 0x1c7c0f386270236 0x139410481cb08a6)))) (q (q (q (w 0x441ff853d0002 0x109e3138c328397 0x1512214c7f90e96 0x1bba213c801084e) (w 0x189c08d8c330806 0x93c20183a68237 0xd4c08d87670df6 0x61c21384f10852)) (q (w 0x72c08b817d02e2 0x4421183ff0a7a 0xada08dc00109ca 0x4408d835106ce) (w 0x1c7461987a48237 0x1fa460980130a7a 0x176c08d87db15c2 0x1fe2009c57d0002))) (q (q (w 0x1c4a08dc7ff09ee 0xda438f81e71876 0x1d427b839301fa 0xcda03ac49f04c6) (w 0x204c126862713a2 0x108c54e84530962 0x403a801509ca 0x1ffa03ac0130022)) (q (w 0x16ec03bc77300ee 0x45c03481711aa6 0x4e008801300ea 0x1a66f6845313a5) (w 0x824278823d1b01 0x1d600980010312 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1139477233158332503),(2,42540427911503047814773085157563809913),(3,119860593524869),(4,1491011),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,1139503072822435927),(9,76473450240990482449227840),(10,1139537711398584407),(18,1139520661719777308),(19,59243416400319521383055493),(21,76473081297118850762317849),(26,113260906135695),(36,12618036865012607672345),(37,1148557009375207545),(52,1035953266741813272),(53,1080987069898621072),(58,626470506145356228509475545175),(59,626470506071564742566286458910),(67,1139532766213562525),(68,69823804974946434722029711),(70,626470506219147708956918620296),(71,1144052860663316666),(78,1040432130579177619),(79,1139537711398125655),(81,1031423831812808851),(82,75566202600099326507532468),(86,70126147164355531113824388),(87,761192459732680849),(90,1657456611449176144),(92,864790087991549977),(93,76775644847480476873769104),(94,999886538988003475),(100,846763051877277829),(104,9335079406132834082903),(110,626469297182805269617078141080),(112,12618036865012607426579),(119,1080989265163133033),(121,689133764974657566),(122,1139536062197997596),(135,963870386419859607),(136,8449545644995675234440),(137,125354929758238),(138,571992982396571112651369963671),(140,76473450484245894081814697),(141,8412616123098266935360),(142,76470314042282625911210012),(144,9187550532977523703905),(148,8855301930629800468544),(152,125356406186036),(155,475424289788274551960091263040),(157,108203546837467972772749385),(158,812186592599971416576866459718),(160,9187518997881305768086),(166,139104932602013),(171,8227964015537009361036),(179,139100905971886),(198,616563963369094323334083297414),(206,99517413433477),(209,626467483793963237340257394833),(210,76472970675218252400263336),(214,1324114368627269638),(222,69218382685811455291883574),(224,139650057355385),(230,1085494517078286505),(231,1008912431551160473),(238,307041168638452088749129302044),(242,1148557008301383839),(244,12483674284),(251,1144037459110666265),(254,1139534413736255647),(256,76773025112514607332966428),(259,210015244132399),(260,126455917781094),(261,1396146674501804047),(262,76472970495040176807141440),(263,125359358943328),(264,128452426897000134244352014),(266,105015844151468),(267,68009752131199995640766599),(275,9408978992213727289513),(277,15089945617330784911409),(278,1139510223205376148),(279,111225344855152482161532945),(290,106115355779217),(291,132504104681649),(297,7674561686727914750087),(304,1153061709319495839),(315,981900731069595794),(317,9335137974922383892649),(319,170982581846078),(322,1031448572972048548),(328,9335083931726855446697),(334,864790092622274585),(339,126459139006566),(343,77380587593330981445533873),(344,138554573168781),(349,68915523942520203527618660),(351,45943830283361617287807000),(357,1008905276067405849),(358,1148524020670898357),(368,1033125766064871907334),(369,9298023808193998979227),(372,14905541226988472623148),(373,1144037463540351001),(376,9335065917328345866399),(377,1720444882482896927),(383,140200686117036),(388,9445881522747592007873),(391,140200551833772),(392,140200551743647),(397,1116972980930379829),(399,8781695141208258961583),(402,1153027618150523025),(403,9408979020801029611689),(404,9482495749231985631398),(412,226507516346424),(413,1720444884026400823),(414,140754200436905),(415,108311694327940),(416,109411205955716),(417,116008275722372),(418,124804368744580),(420,1040437629076996246),(421,99135754586070623149162501),(422,6641516983806463909940),(423,9445872508949119623325),(426,1153060605781213351),(427,1153061159295574142),(431,1026932878649892996),(433,626470504337300547375861522456),(436,76473450461710850293309593),(437,626470203913896815205240610880),(438,140754468479133),(443,5192923326018621641317879324704936),(445,626470203877003327057821507648),(446,963883583378350214),(447,1035941177416278150),(448,77380661420840224095264902),(452,76473413288970384287629340),(455,5192923331761425220963174599803038),(457,16980025501),(459,8855486617253091852492),(461,15053020595190753755202),(463,112709740839044),(465,113809252466820),(468,120406322233476),(469,8855473066865884733464),(470,1040435979809554582),(473,111225344864159681416372293),(474,5192923329040124520107159408009385),(480,100617462030469),(481,75264413966151874183225470),(482,5132043911068876561469307408482328),(483,42041703712039831843652078579980509208),(484,33249297426092078395867158),(489,59848285192545700758487175),(496,347130055963089089278365805808703210094761),(498,8486529200182671515712),(502,123157382897760),(517,140204713124028),(518,42207532655818064223487422192606650504),(522,1139531116677685405),(523,7932901679850289528979),(533,1121501872411541529),(535,11437260579116945711126),(539,122608969900183),(559,574474000741979680196294533256),(564,76171182117838041390874820),(567,262472305979671133941301526556),(575,5192928284428276713674549576540247),(580,1139547610426122409),(589,125356540370998),(594,810734800855269401),(599,15436906723),(603,1049447026616762533),(608,1139536614974398628),(611,77380587593330979767263296),(613,1400689310483095607),(614,31435871731111196889497625),(615,108202919607636519171989542),(616,125908712800453),(617,1376313),(618,7674534665130284777605),(619,594278926303840326245927731336),(638,123156577132569),(644,76471790025011701868167220),(647,125357211459648),(655,140204444623080),(658,1117010368755073121),(662,1148557008301367453),(663,767556375848779145243385061398),(664,8449424029661579591814),(667,4685981958111276752969),(668,1035941177416278159),(674,1035913686403563617),(679,136349642825752),(680,1135039063399170220),(681,1135037413527748780),(684,136905372795073),(692,76473450448213247295209593),(697,9445872502352050036905),(699,1080995317645164718),(700,1144046262788145326),(701,1144045712428351662),(706,111225861386506744799698991),(711,8412697195593711812756),(712,77380587633869978248642737),(717,15237402453789557317663),(719,1031430430090764457),(748,1144046262788087982),(754,9150485859658302169097),(759,1153058409173909556),(769,470472529852196690280275697737),(778,1153027620231094417),(796,1751936540138848260),(797,76776087826070366389534912),(798,1769972931565568044),(799,9445872508951535927465),(800,1842008532686258180),(801,99516138307731),(802,1044961022799282309),(803,77380587629366378084737121),(804,3547445),(805,9445872508947441590336),(807,8560329705974398263431),(808,16711483416),(810,2695449),(811,3547417),(813,7121298999747328499857),(815,3350823),(816,14942340130748496445506),(817,77380587593332633128935592),(818,8412539543764673265764),(819,77380587629366374728794176),(820,6247616059698279057985101594296373),(822,5132071145447509533567530713817236),(825,869299194304995473),(826,100617461989524),(827,136904768757953),(828,77380587593334831883870384),(830,3547447),(831,67704494910301063121977368),(832,54406311020664021645164574),(833,77380661420846272550281435),(834,3547457),(835,999899734335545494),(837,1139543212245188734),(839,314470925933311835585707712529),(840,9445872508951535616126),(841,3514697),(842,80273342496875),(843,92368775725188),(844,1026900988382969956),(845,900800198816596040),(846,136354744500320),(847,138550679355445),(849,1153060609002578094),(850,9445872514449899561129),(851,9297875169613139968124),(852,864771401797632064),(855,1134987379439861884),(856,3383655),(857,38387564200851427920691238),(858,3481959),(860,4685968447312595968073),(861,1143994578694602878),(863,968380035039142047),(864,1148557008502792313),(865,1080944183911415920),(867,1153027619626934417),(868,3481969),(869,963850593599782998),(870,819735405523927094),(872,139101174472878),(876,1035908187637710950),(877,684627416702812184),(880,125354527137816),(881,1008886589873487968),(883,233104988815454),(884,103364764606611),(885,9334921799941246754983),(894,1139543212245655740),(895,657604719426961424),(900,1139534413736353961),(907,140204444623079),(913,810728206269186100),(920,7121127828872801714200),(926,125908175888532),(931,140204713058533),(932,8892253978219175354504),(938,9335183005420965167254),(943,1080990367828877417),(948,1040457421158686884),(949,711649014467035166),(955,8560329705973257527431),(960,7674633757517367353480),(961,9335137996365679403184),(963,4685909891719199383574),(964,8412530547011919970441),(965,104466155495590),(966,8855473093258928529472),(967,4685909891719199383577),(969,1153060609002479790),(970,1139543209829441713),(973,1616862092798517342),(974,1148557008569901247),(978,819740900598399001),(979,1117012568181407864),(986,1144014922813980820),(994,4888632711997101684569102143922308),(1000,9335083949869669654692),(1006,140204713017569),(1013,59847953106111429574983815),(1018,1040432131183288470),(1019,31133049917342388127719446),(1030,99517749035161),(1031,1724912745901907990),(1032,77380661434330680401559725),(1033,105565196853312),(1035,77380144857964065217847501),(1036,139104932995303),(1037,140754603188397),(1038,108314043498660),(1039,9445872513900076630220),(1040,633901773380099968611103776949),(1041,115461875736729),(1042,9408969986663605567636),(1043,8707908164913420738729),(1044,99516809379987),(1046,1116972980930379896),(1048,69218419579299602711494788),(1050,1148518522240204950),(1056,9445881522748464226476),(1064,9335137994714801275044),(1072,8264708866751091703860),(1078,1860056472676524126),(1083,1148557008502694045),(1089,1720444884026400827),(1091,702645114417979416),(1100,1031423832416821381),(1101,1540287703718486089),(1102,104465887043734),(1103,846776247090651269),(1104,1720444883153903647),(1105,7268863929193220677766),(1106,1139514613868953628),(1107,3383639),(1110,1071984270166614182),(1111,1720444884228038718),(1114,123707138310196),(1116,21103948884452861031427615557324840980),(1117,3383679),(1118,8892235973167320187016),(1119,75564874335441879278280851),(1121,69824827285535),(1122,140204713124076),(1124,1157564209166024768),(1125,1157562001754161216),(1126,106115691282591),(1127,96718751587136349269319728),(1128,136901277843508),(1129,98964100153396),(1131,105561169920064),(1132,136349710483528),(1133,8053653528),(1135,4888635188481643205678709427503273),(1138,1157565308677881920),(1139,1157562001888608320),(1141,1157564200911634496),(1144,140204712665269),(1146,1148557008301367469),(1147,111225640025578959729721392),(1148,1157494381789249600),(1149,31133566520765789206003734),(1150,1148518521434792086),(1151,1148518522240098454),(1152,9335137996365948010692),(1153,13208440776058035019846),(1155,76171182140357687318487176),(1156,227055460081734),(1157,8560329705973257527465),(1159,1031424932129874068),(1160,1148550411634647206),(1162,1720444882952658999),(1163,140204712927420),(1164,8486529217774857560160),(1165,8560081976655388745861),(1166,84122639171612),(1167,106115355779241),(1169,93089686457302246463143956),(1172,38387564223371075929227344),(1173,1153060609002873020),(1174,1143998427991883828),(1175,9335097462319832539309),(1176,8053768216),(1177,824258248953741447),(1178,103366241001619),(1179,12617949331),(1180,136354542321736),(1183,1153060609606557877),(1184,1153061705292841119),(1185,855784545856987271),(1186,869295344739147911),(1187,1153060609606459549),(1189,103366375415956),(1190,105015844151461),(1191,111225787599526599590420497),(1192,8855464059666629992472),(1193,1396151622303997977),(1196,8781695141206178586793),(1197,1044961022799282325),(1198,76473118411307575621886121),(1199,855784546259771542),(1200,9224371956382669463709),(1202,140204713124072),(1206,8560329678483520290951),(1207,1135039063399170237),(1208,8560158544446727987336),(1209,227055460081686),(1210,1153060605781213341),(1211,11437553318590484504614),(1212,8412661167346179801220),(1213,138548666081304),(1214,8486403092793753395252),(1216,628941247698974383220349649038),(1217,1044961022799585444),(1218,1017933926738911410),(1219,15302197373),(1220,86871619936321),(1221,986391683158745236),(1223,9408654724793481027741),(1224,67705896988974545163960372),(1225,3449161),(1226,1153061709319880926),(1227,4685896367175817945126),(1229,111225640025578960065265737),(1230,139100905914525),(1232,9371810781190369230996),(1233,124258908332187),(1234,3514711),(1235,2810167),(1236,6494042135699504857224),(1238,855784546058444950),(1239,1153061705292939409),(1240,9445818464106941382829),(1241,7674638263315883761806),(1242,140204578291884),(1243,16711483464),(1244,1153027619291390109),(1245,633901471333153050184327233708),(1247,106115557138606),(1248,9408979020804251230377),(1249,103366375415972),(1250,76169411045732989051043988),(1251,1040433780048076967),(1253,846779544954445964),(1254,1031427681043259565),(1255,1148542163887808659),(1257,8486529178192438960152),(1258,8560320698774472663204),(1259,139654889193525),(1260,103915996954781),(1261,1148538315596882077),(1263,99517749108884),(1265,139104932995304),(1266,139104932921537),(1267,1085493418036633764),(1268,9335097462319832473764),(1269,864776896872185881),(1270,105563586043929),(1272,3210048751589394792470),(1273,9482770505089715798069),(1274,9408965508355296051359),(1275,227054990180374),(1276,99136086640974748803276808),(1277,16912810037),(1278,1126024166086426771),(1279,1153061709319880894),(1280,16711483478),(1281,1157564209166614592),(1282,7674638264415529607304),(1283,105564391350297),(1284,1720444884228038750),(1285,1144031964371361887),(1286,137454121574547),(1287,100615985537171),(1289,140754468380829),(1290,136905372795105),(1291,1144019871287582878),(1292,1121523316177813670),(1293,963857191877664901),(1294,846771848238760081),(1295,77077544414117043620905126),(1296,869298644079460476),(1297,106115557081245),(1299,5030607084601024522464945716666390),(1300,1026924081684324520),(1301,896316943107244164),(1303,8892344050210917433480),(1304,69520245214845787398537369),(1305,1139510222534189209),(1306,76167972019532010070442038),(1307,1153027620096696465),(1308,100067638714422),(1310,1040435979809603759),(1311,36573843357961518368350233),(1313,1139548159779283132),(1314,623966514704295407736429379608),(1315,139104932995241),(1316,4685968444013859758102),(1317,9334836222200867168404),(1319,1044962122310688903),(1321,124807187701924),(1323,124806717800596),(1324,9445881521095975510191),(1325,67102135271649454511538321),(1326,628942455813065196065067876502),(1327,1031423832416747653),(1328,1153061709118161007),(1329,131403921899695),(1330,13208364209366677250121),(1331,100617462079638),(1332,9445872508951535845545),(1333,99517749076101),(1334,1148518522441531542),(1336,572004985794387999),(1337,1153060605445644453),(1339,792725353370058887),(1340,84629271876933285769805832),(1341,104465887043719),(1343,6641539505101927538740),(1344,824258248953725061),(1345,1071984270167023814),(1346,869295344537821334),(1347,1148550411030372524),(1348,1148518522441425049),(1349,1153054008711487661),(1351,1144046262788145329),(1352,125355601207437),(1353,1080989268317249641),(1354,1080990369707925609),(1355,138553766936697),(1356,16913301625),(1357,125356406153316),(1358,15302295673),(1359,8412616116501197168692),(1361,77380587377132907812102168),(1362,1153060605781270697),(1364,860283745827127432),(1365,103366241173637),(1366,99136086640987943144554504),(1368,9445872501801958678696),(1369,9335097462316812542088),(1370,1026940575633997924),(1371,9150454357554480742416),(1372,1153060609002479789),(1374,1153060604975890604),(1375,1148557007630377119),(1376,1026918033095172228),(1377,968374537145360519),(1378,8560113501852780404871),(1379,139653278580857),(1380,981897982156210240),(1383,6494033123002691993736),(1384,6383334645262242160775),(1387,8228216236355917185054),(1388,869298644079050780),(1389,1139516820879220884),(1390,77380661380308928101482672),(1391,1139516820879220900),(1393,1085497268072390852),(1395,140754468438195),(1396,109413554888838),(1398,14430011540),(1400,99135754568056224505602065),(1401,8412530531066719535204),(1403,14429618245),(1404,9297974246605583335548),(1405,3088713),(1406,118210654806173),(1407,8191322758109539254407),(1409,138552827387990),(1410,139104060465340),(1411,9408884439712303276198),(1413,8892375605650314944687),(1414,981902380337037398),(1415,1117018061712441476),(1416,1148548762098712766),(1417,122060220711062),(1418,1139540459775164573),(1419,1860020734723022870),(1420,6641535013599545688116),(1423,1040457421293019305),(1424,572004985794191385),(1425,138553498476640),(1426,100617461989533),(1427,1116971880478941215),(1430,1148557009912316094),(1431,138000857333908),(1432,1144046262788169902),(1433,999917328869679127),(1434,99515802632220),(1435,869294244891959444),(1436,77378632022259989718745104),(1437,8892267488467496321164),(1440,77380661420845722727334094),(1441,923341288241266833),(1442,1153061709319905485),(1443,7674638264415529607308),(1444,8892267488468435869836),(1446,1040432131183337631),(1447,99517749117085),(1448,6493970066010503446663),(1453,86871083065409),(1454,936845489248256133),(1456,1148554809681158351),(1457,981886983952621719),(1459,88859811269309688327757847),(1460,62871669684270893469147278),(1461,15302295720),(1462,16912810085),(1463,1035950524204638342),(1464,15302197369),(1465,16912810105),(1466,1031424932129906845),(1467,140754200436965),(1468,1139548160853377249),(1470,100617462005910),(1471,1153060609606951141),(1474,15100870776),(1475,869299194305134737),(1477,1612420065218322502),(1479,140204712976577),(1480,1860043277261791305),(1481,1035937876733272169),(1483,8412530547011919970436),(1486,1139548160047677613),(1487,12080971897),(1488,1121526065091354820),(1490,140754200436967),(1492,136354743689336),(1493,8892375604550803300525),(1494,1080973873006977129),(1495,1540287703248609302),(1497,6457112614357020278920),(1500,1720444884026351671),(1501,824251101457080452),(1502,138555109965944),(1504,139104932995301),(1505,1148557009911996597),(1506,16711483488),(1507,140204712665245),(1508,1540278906014588953),(1509,1121527164602982497),(1510,31435871731116695655464968),(1512,140754200355045),(1513,9445872501802294223016),(1515,981897982155882520),(1517,1126026915805282482),(1518,1080990362527146057),(1519,15237555588271918473241),(1522,76473450488728050480898217),(1523,945862036767875206),(1524,1153060609606541486),(1526,38387195238940657437827097),(1529,131957436235919),(1530,1540300898059345942),(1532,7748497031952146794148087038984244),(1533,140754200338601),(1534,1693419987928686648),(1538,15235317908),(1539,869298644213735593),(1540,16710811672),(1541,116010624778388),(1542,136905304703000),(1543,170982179143736),(1546,8781695141205171814550),(1547,1071983720276615337),(1548,1153054010859307153),(1549,1139543211977195665),(1550,138555109081141),(1552,1031427680908943508),(1553,9445881521099398504670),(1554,136354743648309),(1555,140204444549313),(1556,111225344864159682557190192),(1558,9445881516150522241214),(1559,1008926177124515936),(1562,125354527105048),(1563,1153060609606557853),(1564,136349643218968),(1567,572013781283430447),(1568,9445881514501254660255),(1570,1697904892972556313),(1571,1044931881915957381),(1572,1080994217999245484),(1574,8523395679382683246727),(1575,9335137996365948010660),(1576,130303739011220),(1577,71939646596761015184359593),(1578,869298093988085919),(1579,9408965508355497320620),(1580,115461875736709),(1581,981897982156111924),(1582,855784545857036423),(1585,54709649410832983379918876),(1589,1135026966690889852),(1591,99135754595085519656919108),(1592,7121294493398921978023),(1595,1071984270166999111),(1601,104465887043750),(1602,15237506058024617959497),(1603,106390158108042179981795401),(1604,8892375604550803234985),(1605,1035941177416278183),(1606,1085493417432424617),(1608,58337607546889627782848660),(1611,574473396352879371023644090504),(1614,76473819441645366543835308),(1615,9335137994714465509540),(1617,5608377720134768689176),(1619,819738703185846329),(1620,1040457421158785193),(1621,77076068480927015890034836),(1623,6494042131301458346120),(1626,132503634845865),(1627,783720903834050715),(1628,9334836215053907296401),(1630,9408852879875328360478),(1631,1031427681043259561),(1632,105015642783903),(1636,67706081564503874487107636),(1637,6678405983748827086872),(1638,12102005421855090442248),(1640,4340871461158526861009240978546834),(1642,9408979020804250853545),(1643,106115691372716),(1644,1040432131384615062),(1645,72846303991423745291264150),(1648,792726454291169289),(1649,8449514115399096279176),(1651,1116998268758007833),(1652,6494042136800291659911),(1653,8264965591174996852832),(1655,76471605571119701638324383),(1656,626455393059973521956687487112),(1661,85772108308545),(1663,9150409306713055330424),(1664,76775645027646455489609894),(1666,188579062997086),(1668,136905372737705),(1669,6936754980772325261445),(1670,574468863360725217921069293734),(1671,140754200354985),(1673,9335097462319832473769),(1674,9150301217023463555192),(1676,9150598490336890331256),(1678,9150598493085333971064),(1680,9408979020254294057119),(1681,9408956492908697215096),(1682,1116971880478941209),(1683,9150337241971252297848),(1684,1139548160853319905),(1686,1153060608197116061),(1688,1153060609002422429),(1689,9408961000907847622825),(1690,9297920205609078169724),(1691,815247201072816281),(1692,8560329677933764706449),(1693,4685981958111478079561),(1695,1085494517279613097),(1696,846776247426293908),(1697,815247201408360596),(1698,9482747976646218530880),(1699,125357211492416),(1700,5050894465311299326956853083291785),(1702,1148555357825917087),(1703,9335137994713458876569),(1704,9335092958717990576297),(1705,9335137995816191828137),(1706,72846340961487380228178089),(1709,76775977064526833899610262),(1710,631424986754742959875395149974),(1711,1062975419631083653),(1712,616563963369094323335022846103),(1713,824253301151490183),(1714,77682892794679635771465878),(1715,77682892871240829436764310),(1716,9297983259302731743356),(1717,9298240007364928577684),(1720,986375740105851020),(1721,574473093641755076055350427813),(1722,102266461036689),(1730,1153060609606402205),(1732,1117015860943790105),(1733,963883583378350223),(1734,9445602263833278513311),(1735,77380661434362019100475585),(1736,1153061709319626942),(1737,824256599484965011),(1740,837764099362381959),(1741,8560320698774204096645),(1742,77380587593330981982445756),(1743,8560158547195238596744),(1744,77077581330138582339649705),(1745,5132071145749814730407088525484096),(1747,614085964017460524390579626057),(1748,869295345343234214),(1749,76473782543651418662207660),(1750,981897982156275784),(1751,626466575771387917061055053854),(1754,1724948482781536326),(1755,70125372315538792245166215),(1757,8892267488468435869832),(1760,1008892084880941081),(1768,1116979577060335641),(1769,9335137994716478873769),(1770,77078171661973341225738360),(1771,1130507972356915350),(1772,77380403053821106177958008),(1774,626470506219147708956918579336),(1775,1026930677478531177),(1777,124807321936022),(1778,9371981942711529709673),(1782,1035953272043544681),(1783,124809201172684),(1784,76775645023141754001875113),(1785,1080990366486700137),(1787,1157564208629743736),(1792,6752319066331931508788),(1794,77380144830941916288123055),(1795,136901278040116),(1796,136352931709024),(1797,1040433780786299047),(1799,103364630290565),(1800,127008962584740),(1801,62568921720526025079791752),(1803,1116979577059778585),(1807,1116971880478679065),(1809,1116978477548445721),(1810,125356406153268),(1811,1026935627428962436),(1814,1044962122512277637),(1816,70126220757662196286144644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722803 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d41b18d4f0e59 0x624000801100d2 0x36d448a40698026 0x78c2b28c5306c2) (w 0x1f643a08473162a 0x14f42568d130b7a 0x13940088a9d1382 0x4c51c81830002)) (q (w 0x13dc3a8407580d2 0x98c1b48393004a 0x1d46a98c351aa6 0x4c0c4818300d2) (w 0x37ca009c0010022 0x4c000801106d6 0x25440be80f4804b 0x4034c20d002a))) (q (q (w 0x1de203ac0250026 0x1db207ac70b0346 0x3d427c87010346 0x1d5a07ac16d0302) (w 0x76207ec74b09f2 0x92c0938c97022a 0x17a42a3807900be 0xb5c336814f0292)) (q (w 0x4a407a80fd019a 0x38b400a8d1308a6 0x9403a837b095a 0x427280110846) (w 0x114c1d540258026 0xd341c440758ebe 0xf1c07e80cd0b7a 0x13940778e2d08a6)))) (q (q (q (w 0x940c480750306 0x1e600880010026 0x6647168e11078d 0x1d403c801512a2) (w 0x4400980250312 0x1682009c00109ca 0x1b445f283b50af6 0x934313804b035e)) (q (w 0x37b41f28063117a 0x4c008800109ca 0x12e29e8118804b 0x12c40084f10ff1) (w 0x1394008802508a6 0x9ec54e40258002 0x4c000801107ca 0x1e62e284588097))) (q (q (w 0x335c14186eb1b39 0x12ec2d988130c4e 0x1e41a98c8d12ba 0x108c012804b0a7a) (w 0x42728011093e 0x93408d40258026 0x336c07d8e31188e 0x114c04e81b709ca)) (q (w 0x1e4c11b8e048097 0x1d140be871e80f3 0x541c9827b01df 0x9400084230096) (w 0x52025c0110026 0x38b46a984bb0f8a 0x12c07ac53d095a 0x13940088423004a))))) (q (q (q (q (w 0x2a72012c0130002 0x13940088063011a 0x12e0008ded0026 0x257c031cc5d0575) (w 0x23655c87931982 0x6bc0da8af30459 0x199414341158782 0x9541e08773022a)) (q (w 0xc9c6f28b210b76 0x4402589d3153a 0x12e01280130002 0x4663e784f10f8d) (w 0x378a08dc0010b7a 0x2c843b18cc11c02 0x1d1c0e085bd0e36 0x114c6af8c8d0976))) (q (q (w 0x4272811b06a6 0x12c29e80250026 0x6bc0e9411b8022 0x32fc1648167196a) (w 0x44025811b0332 0x12e009800109ca 0x5422985bd153d 0x38c208dc04b0002)) (q (w 0x4a6272809d01f6 0x33c464e85950b21 0x285c27081d91bba 0x38c4082803b005a) (w 0x9541418cd919aa 0x34fc11641a3836e 0x11641e081a3018e 0x46c1e08cd90252)))) (q (q (q (w 0x139424f85c50846 0x12c01283210002 0x12c07a80110026 0x427280110846) (w 0x25746f940258026 0x4454a875f06a6 0x94009800109ca 0x367c17d878a8097)) (q (w 0x4034804a81eb 0x6244a84069804a 0x94000806901a2 0x3461878df080d3) (w 0x384422981990029 0x5406889428237 0x46c1be803b19b2 0x2c7c25683d51a26))) (q (q (w 0x940258069182e 0x4400084e50026 0x463d680018846 0x4e00886250c95) (w 0x13441fc866918b5 0x8a423886790956 0x192445d88cf122a 0x171c36b86cf0d0a)) (q (w 0x173c31285eb056a 0x1e8429e8b790b5a 0x112c5c984d30d16 0x96009801116e2) (w 0x189446782290cf1 0x1e842e386d70d0a 0x94348882109a2 0x173c2258b930026)))))) (q (q (q (q (q (w 0x17ac5bc82b50b5a 0x14f400884d30c4a 0x6943d1401396e2 0x4c5cf86251572) (w 0x4431284c70022 0x15ac10985a4804b 0x2eec3c98cc11bae 0x13441f88ab90ec2)) (q (w 0x173c41082f306ba 0x1bf469486910b5a 0x1b3c45d8b710a7a 0x2e4c0128b9f0b8e) (w 0x4431284d30026 0x1ef2009c0110896 0x3944fb40258276 0x1b3c2ed8c45197a))) (q (q (w 0x1b3c35887b7004a 0x113c38c402586ca 0x1ea426985c7004a 0x1ec40088013175a) (w 0x422587ac8027 0x10444ed40138026 0x12e4968738804b 0x30d2034c001041d)) (q (w 0x21d2068c069089e 0x23c403b87e71186 0x16f42dd87cd04f6 0xce203bc50f0026) (w 0x4a6073829713ee 0xd9423e8daf0fce 0x21bc41d88750a6e 0x68e00086c10b76)))) (q (q (q (w 0x4c0d1844b00d1 0x143c03b8a9501a2 0x18942b4800480ef 0x36c36d4005953a) (w 0x6962258dec8347 0xbbc622852f0be5 0x1b5c33e829f01ce 0x8b20e5c6cf1176)) (q (w 0x33ac371895f018e 0x33ba0f3c3c118ba 0x79e0f3820d8626 0x16009800500d1) (w 0x23211ec0450695 0x1dcc3f38a9b0782 0x1459081cb0b76 0x4c2e380690c4a))) (q (q (w 0x1603b80d1053e 0x400281a51231 0x5bc0bd811c800b 0x284c0bd8750811b) (w 0x21d430785bd0f9a 0x34400085bb10b6 0x5ec3ab41a580ee 0xaee3e98393056f)) (q (w 0x45410680630511 0x1f9c2de87cd0782 0x2c840e585bb0ee6 0x1454a85c7034a) (w 0x4c03b80d1053e 0x18e3528d28800b 0x18a03bc30908fd 0x114c39440638c4a))))) (q (q (q (q (w 0x1d427880631072 0x1b8c10c8ce880eb 0x1084248835d0c12 0x45618c8d4d185e) (w 0x1dc408a813b10d1 0x171c36786b102d6 0xa543a785af0b6a 0x33241c9826d045a)) (q (w 0x218c52b84c10ffa 0x6640e780d31072 0x1f2c05184531a9e 0x1d42de84b10e52) (w 0x4560008013000a 0x4520d2c5571909 0x18a42b9420d889e 0x160c1ef84aa845b))) (q (q (w 0xc6424586070aaa 0x1b4c364816b0e2a 0x14cc55e873317fa 0xafc3ee860f11ea) (w 0x1c6c00085db0e72 0x171c36781a5052a 0x1c5215fc733052a 0x1ce429b847d1ac6)) (q (w 0x31c16d82270db6 0x1c7448783c1197e 0x1c7c2258725057e 0x834399871b045a) (w 0x1d42de811500c6 0x1d600280130002 0x133453c81a919c1 0x20e436b83650cae)))) (q (q (q (w 0xa5c05982850b8e 0x264448f8c2114a6 0x1f2c0cc859f05a2 0x42ed87fd0b7a) (w 0xd9414f8a3e822b 0x89e1138cbe841b 0x5ec3a780d91809 0x83441c8353050a)) (q (w 0x66408a82270fca 0x83600085bd0f96 0x79e3b881e70fc9 0x8344348b210396) (w 0xa7c2e385bd0f96 0xfb208ac001022a 0x20e41a98c9f0332 0x45427684f110c6))) (q (q (w 0xd9409441158002 0x1dc11687d8841b 0x8343fc407780c6 0x202c113844b0fb6) (w 0x447580770f82 0x1403a85bd022a 0xbc453f40778026 0x8b43e987bf0a6e)) (q (w 0xb6c09b8766841b 0xf0465f847d018e 0x1f043ed8537121e 0xd94094820d100a) (w 0x4de2de811500c6 0x22d2106c44b0ff1 0x1dc09b820d045a 0x1403a81150b7a))))))) (q (q (q (q (q (q (w 0x112c3af40778026 0x4540318077026f 0x1de009800500ea 0x2eba024c8a70091) (w 0xe4c08e422781ca 0x124113868102f6 0x1b3c45380010bb6 0x1d2a08ec29f0b8e)) (q (w 0x112c3e388490a5a 0x47608a811d02f6 0x6f622581bd0f8d 0x1f1c37b84010221) (w 0x364225874a844f 0xd840208185044e 0x2cc4fb817b0246 0x1324212886c844f))) (q (q (w 0x155c0d281bd044e 0x16f408e81cb0576 0x1b5c36786570d62 0x1408a80630b8e) (w 0x1d403b829f0026 0x1d408a8063026e 0xa9c002c013000a 0x2174227872c80eb)) (q (w 0x82203bc001000a 0x1442e8075045a 0x1d4a009c0130002 0x16f43e7817b0726) (w 0x1403b80131002 0x25dc5b38278800b 0x1d61778bde8027 0x1de0b38a731579)))) (q (q (q (w 0x143a08ac17b0e7d 0x2dc454e80690e12 0x1e41f888de823b 0x189455c850b0f26) (w 0x2a7403480050846 0x4a09bcb7100f3 0x5ec39d401385de 0x1d720dec2dd034b)) (q (w 0x34843ae41cb82f6 0xb740b781bd02f6 0x6f448b8ac6837b 0x47409b8a9d00d2) (w 0x171c367807501a2 0x4de068811d053e 0x1fca046c2dd0119 0x23604689171296))) (q (q (w 0x6920dec17b0e85 0x271c0de8c831982 0x2c8416d82c905ba 0x6944a5849a834b) (w 0x140008137011a 0x4745b88a9d00d2 0x16ec3a8408d81a2 0x6dc641413782f6)) (q (w 0x23406c8136834b 0x112c08e8a9d01a2 0x1e4549408d80d2 0x1a4225808d1bbe) (w 0x17a425c826e80d3 0x1ff46a883ec80f3 0x2360008069000a 0x1b8a068c00107d9))))) (q (q (q (q (w 0x4760518ab300a2 0x21a4590807503cd 0xa7c2e386cf07c2 0x12f427c811d0e52) (w 0x354c0cc8ca910c6 0x38b4689808d01a2 0x441c80110a0a 0x2360028069095a)) (q (w 0x60028001013d 0x17ac2a3854906ed 0x43d1862905a2 0x27e0028069011a) (w 0x113c1c981150e31 0x27e046809f0002 0x752068c0411999 0x293c45681158432))) (q (q (w 0x1aa408ec9c703d2 0x9b209bc25904ae 0x10742db41e78332 0x38b46d1813703ce) (w 0x13041168ca91a26 0x428284ad0332 0x14034808d013e 0x7640688b68826f)) (q (w 0xc8c376822900fe 0x1c54342869302fe 0xbbc53886d70daa 0xf1c39c87130b8e) (w 0x3f2068c2dd056a 0x1d436785c702f6 0x32a41a380d10396 0x344c16489c705ba)))) (q (q (q (w 0x1c72068c4ad0a0a 0x59c06881bd837a 0xcfa068cca705ba 0x47612c8257023a) (w 0x243c33680d100f1 0x4dc22784c10846 0x23403184bd07c2 0x40cc8ca9023a)) (q (w 0x27c2828e2d1a26 0x3460028069095a 0x47425e85df0b6d 0x141468981991952) (w 0x1340ea41e7895a 0xc8c0bf82290dda 0x8262e386d70d0a 0xae431e86590025))) (q (q (w 0x1b242c28209057a 0xbbc36b86d30cfa 0xf1402587130b8e 0x664131872f078e) (w 0xbbc45c82b68027 0x141426280130396 0x329c0de81b90166 0x107419f81e7197e)) (q (w 0xf8406880c701b2 0x32a46898e2d00c6 0x12b40cc84bd0a66 0x27c000844f0a0a) (w 0x4dc0028069011a 0x12e0bd874a8027 0x108c336807905ba 0x113c3928e2d023a)))))) (q (q (q (q (q (w 0x2340cc822d041a 0x465485051a26 0x1403484ad013e 0x36402540798026) (w 0x4c392820d00f2 0x27c000822d089e 0x42000c069011a 0x1a400280010236)) (q (w 0x201a000c0010896 0x2012002c61f0c4e 0x43dc40118a6e 0x200400887f88027) (w 0x14dc3de401188e6 0x1eb43d88a0b0f6e 0x1ee2025c60b0846 0x1e600080698ca2))) (q (q (w 0x1e400984fd0ccd 0x172c009407996d6 0x37dc03cc0790a46 0x12c009408d8002) (w 0x12e3d48079011a 0x12e025844d0025 0x1e60c1818b0ddd 0x1a2046c4550029)) (q (w 0x1a63d680010312 0x4a04fc39319f5 0x1e8a068c0691406 0x344034801517a6) (w 0x113400984550096 0x12e00087b90027 0x87c26c83d50aed 0x181c2d68dd70872)))) (q (q (q (w 0x26a40e840698c0a 0x1b40cb8d37046a 0xf9c05a40d180be 0x359c2e540b59102) (w 0x36c52f411b8a1a 0x6f62b18a82826f 0x191a0e3c1c7065d 0x9240f441cb8c3e)) (q (w 0x82600087fa83cf 0x1f22106cb330715 0x16ec42642278b7a 0x926111831c845b) (w 0xa1614f82970fb5 0x17aa01ec03d0515 0x113442a42a785aa 0x1ee215cc5bd056f))) (q (q (w 0x4314844d154a 0xaec21d87aa8577 0xafe21d8854857b 0xafc21d8291044d) (w 0x89e22682bd0576 0x1134148c5bb10a9 0x10ec11382bb109a 0x12b470584e2844f)) (q (w 0xaf62de87228577 0x136a15fc4ef18dd 0x18d2164c56d06e6 0xbc62f585e90b9a) (w 0xbce256850109b5 0xbee51b82d51199 0xb162e882c5117d 0xc260d08a570c89))))) (q (q (q (q (w 0x305218ec501097d 0x77c0dd83ad0446 0xc9e050810c8647 0x90e62382431981) (w 0x38c219cc01d120d 0x6dc0eb8ac500b6 0x26fc6a0434b813a 0xd462a985a2869b)) (q (w 0x2b21b1c0010f91 0x143434b40ad8a22 0xda62e1872286cf 0x1a621b5c5c30d31) (w 0x141434b43778b76 0xe262df869886f7 0x1b9a1d3c3cb06fd 0x173430443ab8d6a))) (q (q (w 0x20b21d6c6070c6e 0x19ac11843b58b72 0x138c36c43c58c7a 0x9f42aa85570352) (w 0x37c08486cd0be6 0xd0c1a083450872 0xf1e2208bd684fb 0xea421d8c2f0312)) (q (w 0x1e9a1f0c39f0746 0x16e435743e5887e 0xffe65f869687db 0x9e2212c5170711) (w 0x10ec6174427853e 0x111c23b8c2e8853 0xd041d4843901e6 0x108c1a1839f0746)))) (q (q (q (w 0x19ac0c38230888f 0x30a42c181ef0c7a 0x2ff436986c907ce 0xf8434a84290aae) (w 0x1b6c1cf83a90746 0x8c617b82f50882 0x137c26d821f0af1 0xdec1b38b0e85eb)) (q (w 0xd141a085ed05ea 0xfb21b3c3a30afa 0x2b24222882d0c52 0xe7c1d483a307c2) (w 0xa0c0e389c286f7 0x1a6a0e3c255180e 0x1b3414b84430462 0x20b4276837b038e))) (q (q (w 0xf845648697088a 0xb9c1cf83a90746 0xd9c36c84410db6 0x1b1c0c386fe8463) (w 0x71c36682f90ed6 0x1b6c17383e11592 0xe8c1188c2f0882 0x71e34b83a9073e)) (q (w 0x1bfc16885d1170d 0x15f42e281870c62 0xb9c2f683e11592 0x8c461784410db6) (w 0x71c1d4839f0746 0xdee234838886cf 0xcfc1a2857d0b92 0xf8456486230d5e)))))))) (q (q (q (q (q (q (q (w 0x1e9c1cf83a90746 0xd0c1a285b706ce 0x71c1d4839f0746 0xb445c386fe86cf) (w 0x95c21f8631030e 0x2b242be81c706ce 0x1b6c17385ed07c2 0xe8c1188c2f0882)) (q (w 0xf9415e83a9073e 0x71e1cf83a90746 0xb44357843f0769 0xea41d183e11592) (w 0x13946074231873e 0x1dac36c84db04fa 0x11c423b85550aae 0xd041a285f50be6))) (q (q (w 0x20b421d8c2f038e 0xea41d1839f087e 0x71e0e385f484fb 0x1b3414b844717ad) (w 0x11c423b876b0d7e 0xf84564827d038e 0x10ec617843f105a 0x71e1d4839f0746)) (q (w 0x139427682f50db1 0xe8c1a083450afa 0xa5c1ff86cc84fb 0x16ec55a84410db6) (w 0xe7c21f882d0462 0x9f2118c3a90746 0x9f621f882d0bda 0x1b3c45d81c70579)))) (q (q (q (w 0x9f421f882d0b8e 0x71c11882bc838f 0xfb20e3c43f105a 0x2b240b8876b157e) (w 0xe7c1d483a307c2 0x71c35d843f105a 0xe7c1d483a3078e 0xea41d1839f0852)) (q (w 0x8c60388144838f 0xe8c1d484511b59 0x41f6427d873e 0x2c3413e82bd905a) (w 0xe7c1d183a9038e 0xd142be837a84fb 0x1094357839f067e 0x145c23443678d5e))) (q (q (w 0x30bc0be800e86f7 0x1b6c1b3844d0726 0xea41cf83a308aa 0x1a641b483678d2e) (w 0xcfc1cf85db06f6 0x207a1b4c57d068a 0x1aec2e6860b17f6 0x15f42268c2f1a76)) (q (w 0x2c341b3808d0db2 0xea41cf83a3038e 0x1a5c1b486af04fa 0x71c58682bd04fb) (w 0xaf61d483a3073e 0xdcc2db84610019 0x104c4d14367895a 0x6d40e843698c86))))) (q (q (q (q (w 0xed607d893286f7 0x1f24069890f0459 0x1c9c14a87e30536 0x94a1e3c4d3053e) (w 0x115444a43e1809e 0xfb62df88f887cb 0x6240b8817d0401 0xffe026896c8403)) (q (w 0x1ce4226820110d1 0x6f2100c89508aa 0x8043de41bd86e6 0x2641e880908403) (w 0x10963168b7687a3 0x21d2214c53f0975 0x23e2221c5170b86 0x110c2e544478b82))) (q (q (w 0x22543de84470887 0x111c0c489f2888f 0x1ce43de88950886 0xa2a100c20107ca) (w 0x28340db81e9055a 0xf960818b0b04ba 0x702221c5b9112d 0x70610087bd0332)) (q (w 0x2b1a058c5af0161 0x53a0e0c2010382 0xc72100c14705c6 0x123c26842e3895a) (w 0x12b41e182f2863b 0xf0e30c8adc85e7 0x111e09885170f3d 0x37c07389ad0f7d)))) (q (q (q (w 0x1f3c4be84eb0792 0x1154009871b002a 0x155440d88d308a2 0x171459689ff08e2) (w 0x10fc3e487d70c16 0x2e43b144658f9a 0x1c6c40d826105fe 0x11943eb860b08aa)) (q (w 0x2e63eb860b0bde 0x1f3a130c22303d1 0x11963e98d3b011a 0x234405c87d91782) (w 0x291c23244678fae 0x2e43ec84670026 0x4e3eb88d10706 0x4c05cc43f0f91))) (q (q (w 0xc8c2ec8c148027 0x4c7034323886a 0x4a232c5bf0027 0x982223c677088e) (w 0xa8c2d485a703fe 0xcf6316833c84c3 0xce2233c24b1235 0x66c25e84bf0776)) (q (w 0x1f2c23980b88673 0x1c6a234c7d5088e 0x34ec3e481870892 0x119c25686f70f9e) (w 0x1f3428b819b0672 0x1f4c00985db08ca 0xce622387cb067a 0x1f3205ccd3b0171)))))) (q (q (q (q (q (w 0x1aac45d85bf17f2 0x632224c013190e 0x271c69c835f096a 0xb4c1618a2300e6) (w 0x4ac3748421028e 0xffc13e8413018a 0x5c437b87630496 0x11242368741030e)) (q (w 0x10fc22a87c90e36 0x4c1c180b90f9e 0x1f3429a89288173 0x139428685170f9e) (w 0x4c23483390172 0x1f2c19e87d307ce 0x4c205cc7d5088e 0x1f64009861717f6))) (q (q (w 0x23443cf87d50172 0x203c2fa40138faa 0x4c60978c5a8173 0xd8c13ec5b90fad) (w 0x8ec36882ae8587 0xabe09681448477 0xce638d81010949 0x123c09a80b108c5)) (q (w 0x2c6207841f09a2 0x129209ac50904f9 0x13c427b81350162 0x38b43918339037a) (w 0x1f4c3cf84e50c9e 0x46425687c709f2 0x110438d843d153e 0xce64e78da08233)))) (q (q (q (w 0x46608c843b0f95 0xf642bc84970949 0x10c426f84db0366 0x316a218c505095a) (w 0x4f412f83af130a 0x18e426e8689138e 0x266c02280430aaa 0x1b4c34986c90716)) (q (w 0x12c408c87c30daa 0xd8404d87d307ce 0x12ec2998769032a 0x103c21c83730162) (w 0x10c40b887630202 0x110438d843b0f96 0x38b4391843d0f8e 0x1e7c28284ad0c9e))) (q (q (w 0xa5c1a487be8087 0x65402185c7053a 0x10e41b980b10ed2 0x10c40b887630202) (w 0x14143278e2d0e46 0x10ec38d87cb0f3e 0x12b408c840f0882 0x11608080b08087)) (q (w 0x4d402288a10ec5 0x1314258843b0f96 0xce43ec81bd0afa 0x171c36788bb081e) (w 0x1c8c1f287bf052e 0x13fc644864f1c5a 0x1c6c08c84ad0086 0x10e2021c79f0882))))) (q (q (q (q (w 0x10c71240458212 0x123c24a8c5a8137 0x4d608087228163 0x364209ec6270475) (w 0x18446c741bd8f3a 0xce631386a28477 0x16e43eb844106c5 0xebe2dc801286c7)) (q (w 0xa1a1f2c4230585 0x1082218c25d0206 0x111e1a98413018a 0x1f52224c0d71631) (w 0x41c09a44638136 0x4ce0998416826b 0x2b441e98cb702bd 0x59220bc10700fa))) (q (q (w 0x1f04511807f060e 0x1c6c57688a30312 0x112421d87cb0882 0x92c0a9809088cb) (w 0x62403687c1028e 0x110438d8465026a 0x105c224843b0f96 0x1bdc0b8876302a7)) (q (w 0xd841c6804115e2 0x1b54349879f070a 0x46421d87cb0b8e 0x110438d843f0faa) (w 0x1d021c6c43d0f8e 0x1c6c1c6841782fa 0xe3621d87cb0882 0x1f2c220817d0e35)))) (q (q (q (w 0x2bdc1c644658876 0xdd4098815e871b 0x11240a9810700fa 0x10402386f7071a) (w 0x5c43b1843d0f8e 0x10ec3e584410e36 0x48a023c4650e82 0x1f1c2078047041a)) (q (w 0x1a4c36b8657087a 0x1c6c08c85c70daa 0x1e7c21f87d50882 0x1b40208092808f) (w 0x54e06f81350246 0x2d740f3cb4903cd 0x4b41ba872300da 0x54c0af84390256))) (q (q (w 0x110438d840f0102 0x4642e386d70cae 0x57a106c43f0faa 0x1c46b8415382a6) (w 0x1f403f844903d2 0x4bc4b085d702a6 0x1c6c207820d18b6 0x171c36b86570882)) (q (w 0xf7c21f87d50232 0xfa437b83e70fa6 0x1f1c21d87cb008e 0x110438d8417087a) (w 0x1c6c252843b0f96 0x11e21d87cb0882 0x110438d843b0595 0x592106c76302a7))))))) (q (q (q (q (q (q (w 0x25140db837f07ae 0x1140848a850606 0xa7414b87bf041a 0x1c6c207804709a6) (w 0x10fc3ea843d0882 0x110408f871a808f 0x35c41e88c5a823f 0x92c0be874100da)) (q (w 0x1d8c09a80570166 0x10ec3e5804702e2 0x109a09ac4410e36 0x171c36b867d05de) (w 0x1bdc09a879e8597 0x1efc16587c1030e 0x10d40b88763008a 0x110438d840f01be))) (q (q (w 0x10ec3e58047023e 0x47e21f87d50232 0x5940b080810261 0x1c4169814e8263) (w 0x1d8c3a08131119a 0x6240b8817d0f82 0x110438d81870dee 0x10ec3e580470166)) (q (w 0xb5c13e4047823e 0x1cc0c4814f0f82 0x4c621f8462823f 0x57c0968d750f3d) (w 0xdc018820d0122 0x10f421a813106fe 0x11943a08073073a 0x22bc3e94037808e)))) (q (q (q (w 0x79c04a41318f9e 0x4b4173813107fa 0x41c03e815f02ca 0x112408f413180e6) (w 0x171c36788bb0262 0x103c02287bf052e 0x1f2c08c84410e36 0x1d0421f87d50876)) (q (w 0x26c01b804708ca 0xde21f87d5041a 0x1c6c01b81870ded 0xde21d87cb0882) (w 0xa744af86d10ce5 0x1292022c2970f7e 0x16e43eb80450606 0x134c14e82970f7e))) (q (q (w 0x1f5438d81870dee 0x53c5a48a22808b 0x252023c44900e6 0xff4128804700fa) (w 0x288c4e5404780e6 0xcb204dc239048a 0x47e04d814b02b2 0x28243e680430f9d)) (q (w 0x47c45287d70b7e 0x1d0403980470fa6 0x2c40c4817d0f82 0x1b3c45d81530ec6) (w 0x61c37b80450b8e 0x46401b84710866 0x10fc21d87d50f96 0x2bb201bc4410e36))))) (q (q (q (q (w 0x18345a2404386ba 0x2fa41118994808b 0x1834023c5cd0c0a 0x46611185788163) (w 0x47e25685051a25 0x4c615181f30429 0x1d3209ac3f707c1 0xd420a7c727016e)) (q (w 0x73446f839d0796 0x4842d98b4f046e 0x54e228851b087e 0xa2a0acc3710eed) (w 0x57e0dd831f0446 0x22720e6c2a31295 0x29e05381cd0156 0xab44a580a11139))) (q (q (w 0x12b405385b70552 0x7fc4e140a784aa 0x6ec0f4819f097a 0x364a055c0a7095a) (w 0x9ba0ddc0ab04aa 0x7360cf84bd03fe 0x6ec0e68a6303d1 0x12b405380ab09ba)) (q (w 0x38c434b40a784aa 0x1344214800a8157 0xa2c15685b70822 0x95426c837d0076) (w 0x12b45858bab03d2 0x191419f41bb8ac6 0x2c7c34b41e7897e 0x137c0df81e70342)))) (q (q (q (w 0x6ee25680a70376 0x6fc1a081a103cd 0x29c25684dd09b6 0x83615e86c283e7) (w 0x12fa0d0c1e70342 0x16dc0cf81cd083a 0xa2c2ec85ff061e 0x6fc26f803b02be)) (q (w 0x29c12a84ad0342 0x366c055415f83e6 0x7cc0af81bb02b2 0x14c2055c0a7095a) (w 0x12b405381e70332 0x29c1bc8776814f 0x2022053c4ad0156 0x45b940ab8b72))) (q (q (w 0x141428087b902b3 0x29c28287ab014e 0x6ee1ac842082bf 0xd04081864306ce) (w 0xde42078ae90086 0x6ea0afc25502be 0x2b6c17841bb881e 0x23c09c82df0a92)) (q (w 0xf6424984950576 0x118421d81bb001a 0x40c32183690872 0x57c053850109fe) (w 0x12b412a840f0b6e 0x6ee0e386c28273 0xa2c1ec85fd0231 0x42c0df843909c6)))))) (q (q (q (q (q (w 0x71e06d8042837f 0x71c0dd80c70271 0x12b420785b7037e 0x57c05384ff04aa) (w 0x57e2dc888e8273 0x14140ddc1590f55 0x14043dc8139014e 0x2732053c0a70a0a)) (q (w 0x1cea09cccd7137e 0x20d44d041bf82de 0x8320e3c25513be 0x1f420e6c0c301aa) (w 0x5cc3b841e7833e 0x134425d41f38e0a 0x215a122c54b042b 0xef45d042518b82))) (q (q (w 0x31c0d1429d877e 0xa9e2a682a68347 0xab62d585d51b41 0x11a15dc50105e5) (w 0x97c09942cb8c1e 0xbce180895e8267 0xc220d1c0d30345 0xbf4162430981b6)) (q (w 0x4e61808138858b 0x4ea17ec627069d 0x4c4130413b89de 0xc7e313866284c3) (w 0x21f21a7c4ef1799 0x8021a8c84709e2 0x1cda100c2b118a2 0x16e43f842b18b72)))) (q (q (q (w 0x18642e9868286cf 0x26d410984dc86d3 0x1c10643718b56 0xe36097812b06eb) (w 0x1f9a09ac0730269 0xf863f883bd8b7e 0x12fa1f4c4051675 0x48a1fbc35d180a)) (q (w 0xa4c3fb43fd8caa 0x247c0e9441785de 0x1c3a20ec1990b3e 0x6643eb4427830e) (w 0x271a214c5bd1532 0x76a219c1d912e2 0xec4c044498336 0xf54044822306fa))) (q (q (w 0x124430240898bb2 0x34ec42344618ba6 0x3c451a446390fa 0x119613987b51502) (w 0x219c0e781831011 0x119e3dd875b089e 0x1eec69a80a31531 0x11a651089c28147)) (q (w 0x49a235c44f10cd 0x224c06980a38146 0x16d4411447f88aa 0x1df2240ca6b06b6) (w 0x120405186a702ee 0x224c23580d30f76 0x353463540a388aa 0x29ac44b85af004a))))) (q (q (q (q (w 0x11fc06f86a717ea 0x11ac453859b0efa 0x224c14a844110ae 0x1eec6a180a308aa) (w 0x472051c46701a6 0x12b43b4826d0612 0x2a6421484e506a2 0x77c05186cf0b8e)) (q (w 0xa5423387bb1a86 0x1154449845301a6 0x20240e787ba8147 0x28e235849f0146) (w 0x1fc406984650f75 0x16ec522411d8146 0x98c08b811d0bda 0x34c05184551126))) (q (q (w 0x1abc016837a8147 0x10a44c1411d85e6 0x119e16a881088cb 0x178a07ac1b701e9) (w 0x8ec0de848d01ba 0x18442e68bc70882 0x1f5c54e80370fb2 0x10aa06ec013075e)) (q (w 0x4e38d85c50026 0x2c7a0a0cd610281 0x4a08dc11b086a 0xd8c3ea401388aa) (w 0xb0a0dec71b0026 0xde00987d5006e 0x6f63e581890379 0x1f6424182cb04f9)))) (q (q (q (w 0x4c3ea81bd006e 0xde00987d50586 0x4e00983e50fa9 0x18620180610221) (w 0x1f0400980dd0f91 0x1742244013806e 0x37601781c4806f 0x160c2c481ef0789)) (q (w 0x7be1eb8538837b 0x2aa404b83b900f5 0x91a03dc1df0472 0x934168813d1452) (w 0x8e64958ab0827b 0x4a11dc9bf0025 0x31c668424785a2 0xf046b48233035e))) (q (q (w 0x1fc4234890f05e6 0x2a6414f82971012 0x16e405187370852 0x11a4063811c84fb) (w 0x167c48f890f0782 0xd3449b8af8823b 0x146420e42c3937e 0x1fc2165c0011532)) (q (w 0x10a413e811d147e 0x28c39b84231532 0xb2c423836506a2 0x107208ec00110fa) (w 0xb0a13ec11d0a0a 0x21f4165c1b90366 0x9f40d489f106ca 0x28c39b829701ce))))))))) (q (q (q (q (q (q (q (q (w 0x454c42f38002 0xb2c13e8a9886a3 0x31c1a2427d8002 0x146423280371062) (w 0x6c41a882f3108e 0x9f408e80010466 0xbcc6718846806f 0xdc1618351005e)) (q (w 0xde13e811d0002 0x1fc40d781b50585 0x413e811d006e 0x4760638af8806f) (w 0x9f625684ff1755 0xb0e529895b04e1 0x26e511809b195d 0xb2e210845106bd))) (q (q (w 0x85e1f98217012d 0x4a179c4550e55 0x209400943638b82 0xf162df886e875f) (w 0xcda1f2c33d0f51 0x9aa09ec2d1027a 0x10a606c82cf0cb6 0x832215c4511085)) (q (w 0xaea062c0d7018a 0x86c0e242bb8ac2 0xf9622883e4838b 0x81c108442b8856) (w 0xbdc105855d0356 0x214c000815e8357 0x210a0afc42b111a 0x2e20afc15f087a)))) (q (q (q (w 0x38c14b82f908ee 0x846638841c8417 0x26a17bc5bd0025 0x83202cc05900da) (w 0xa2204dc10b0206 0x211a085c02f005a 0xb4411c441d8b72 0xbdc11cc62704f6)) (q (w 0x32fa13dc15f083a 0xdc3dd42118422 0x84454c403790ae 0x57c2dc87bb0a3a) (w 0x1cda108c01304f6 0x8e4108427b8146 0x213a108c15f0026 0x442542398002))) (q (q (w 0x1076000884c85a3 0x1fc41b1c19906c5 0x119620f82e28893 0x1192234c69f0025) (w 0x11940cc808d0892 0xd642a8408d8fc6 0x140425682e3097a 0x15e41ed89b28893)) (q (w 0x1c72232c1df1662 0x11fe22a846b8312 0x140423f89e50fb5 0x120622687e488ff) (w 0x87c511447f88fe 0xffc2328c91031a 0x1be43b287430496 0x2340c3817102fa))))) (q (q (q (q (w 0x4845fd86170c5a 0x1c7428084ad0902 0x63621f845108aa 0x18cc2c683630979) (w 0x48424f847f0fe2 0x63428084ad0902 0x63623f84688243 0x350425e81ff0891)) (q (w 0x1c5c699818d0332 0x1404256808d0242 0x14042e5843f08fe 0x343c3dd408d8f42) (w 0x63622a87368243 0x29c009814113f5 0xd8e21f8451095a 0xc8a224c3cf080d))) (q (q (w 0x6dc58f81410236 0x543d58501095a 0x114421f80a706c6 0xd8c5e0808d08aa) (w 0x914564408d811a 0x18ca08dc9b50ba6 0x219a122c84b002a 0x10d40a04323889a)) (q (w 0xa0c0a0c5b31216 0x172c0db8d650bf2 0x50414443638a1a 0x50628681b70506) (w 0x1fec232c1890e4d 0x11a63198245002a 0x11a413481f11b55 0xca4098844d0c66)))) (q (q (q (w 0x16ac2d9843f036e 0x4641ce85d91216 0x172c0a083630446 0x11a6286808d08a2) (w 0x350204ac1f90129 0x2540f481a70546 0xb40328e310142 0x11a462381d303b2)) (q (w 0x4641ed8b31036e 0x176448585b30fea 0x11441b181410446 0x1352032c50d011a) (w 0x76471880bb003e 0x3dc09280fb01ea 0x1fd4032834b013a 0x2cc41ed890b0b66))) (q (q (w 0xd8c11181190bb2 0x11440a0850d036e 0x7c04980ba80cb 0x49451580f503b2) (w 0x6dc1a5809d01ee 0x11344c48244803f 0x6dc28685cb0652 0x5422686328127)) (q (w 0x2844a580930ff6 0x14342e58329021a 0x11440a08131036e 0x1d140bc86fa8127) (w 0x1e412240958e3e 0x277c0a28095089a 0x28ac00c8057002e 0x3fc0aa845f1982)))))) (q (q (q (q (q (w 0x6dc19481310126 0xf2c1eb801f0b96 0x50401d843506fa 0xb2a00bc50d08a2) (w 0x5c62383410142 0xdf41ce85b1036e 0xec228850d086a 0x662e08322802f)) (q (w 0x7e228897906f9 0x1e650d81930695 0x1e41a080a1003d 0x16c400b8c57062e) (w 0x10dc01d84350b56 0x256426e8c15115a 0x6dc228814100ca 0x2c1a00bc50d011a))) (q (q (w 0x1ba415e401f8366 0x35cc69c40659c1e 0x1941698a230366 0x1434319824b07fe) (w 0x24e30b8d0e80f3 0x25600b808d07c1 0x5c244846b0fb5 0x5c3f2809508aa)) (q (w 0x2341de4017889a 0x2761dc8448812b 0x28f2050c08d130d 0xc1423340bb862a) (w 0x11440258b6c81eb 0x23421f87ab0f5e 0x16fc1914017802e 0x23442d8a47021b)))) (q (q (q (w 0x141c50a87ad002e 0x15940a94119802e 0x1fc440c8016828b 0x2e9400b4095812a) (w 0x2e5c5a68a1a82a7 0x95406c8b4f038e 0x20240468d46834f 0x5c0a9862d0c3e)) (q (w 0x5041218e3083f3 0x356c3b780ff020a 0x5c0a986130a0e 0x5dc21f8095036e) (w 0x28605081f90232 0x187c050843f10ad 0x632050c01702a6 0x5c0a9861f0312))) (q (q (w 0x5062e0811903f2 0x2c945a781910289 0x187c08c808d034e 0x25412a81530c5a) (w 0x4c22a8cfb002e 0x46405084230282 0x156200bc45103f2 0x31c137408d8a0e)) (q (w 0xbac39c409584b2 0x275a050c44d08aa 0x74a08cc0a10912 0xd340a0c1b30466) (w 0x143420f81190026 0x28605081c10f7a 0x4c08cc0d9166d 0x1ce422681f682a7))))) (q (q (q (q (w 0x21d41ab83ed08aa 0x17140e080a105c6 0x350c52b8d328143 0x25bc16141a781b2) (w 0x12b425e82e306b2 0x353411a8d0c83ef 0x350c15681b3003e 0x14340d380d90322)) (q (w 0x16dc152814a803f 0x8040f4841b025a 0xb8c654829d03f6 0x46c2688ac9042a) (w 0x12b415d8b611a66 0x351c05080250a1a 0x1bec00f80151012 0x5c44f681870ece))) (q (q (w 0x46e08b84230142 0x171408d838311ad 0x7e622888468237 0x46a0fbc19903ed) (w 0x46e05080930312 0x1b82100cca90dc1 0x14cc41342239796 0x11b42df85dd0e56)) (q (w 0x350c6a08713056a 0x88c2b78201083e 0x253c37642018a1a 0x1c540cc801f0e56) (w 0x1b2467d8177034e 0x170400982010dbe 0x24c38f84230e4a 0x127c31d401f88a2)))) (q (q (q (w 0x80628685db0afa 0x9ea111c1990585 0x91624482438b7e 0x10fc393801f0401) (w 0x9ea00fc44d0e52 0x1134394801f013e 0x90a00fc2450e3e 0x143400f873313c6)) (q (w 0x16342f0896e803f 0x6641118359097a 0x1cac2568bcb1952 0x1ca4687850d003e) (w 0x544bd401f889a 0x10fc393801f0026 0x97c5ed401f88aa 0x45426e409f8ba2))) (q (q (w 0x1cda08ac9c703d2 0xb3430a42018dc2 0x27541714243935e 0xa761358012848b) (w 0x1942151c60b008d 0xc640b1401f803e 0x276411842ad80fe 0x30c09582ad131e)) (q (w 0xab600583748463 0xab2086c10d10b5 0x1b420442ad801a 0xe001838d028e) (w 0x51e28084ad0489 0x6646aa82a51039 0x12b413e82231952 0x11342ed810c848b))))))) (q (q (q (q (q (q (w 0x4c2838245021b 0xaee2268863178a 0x218c15d88190645 0xe4c6e042bb889a) (w 0x7c22687fd0026 0xb362df885a8597 0x5ec00f42d38332 0x69a175c44d0ffa)) (q (w 0x14342e5863305a6 0xb2c19182bb0afa 0x1d3a0d3c013089a 0x1eb422681a705d6) (w 0x14343d641a7889a 0x137c04484dc8577 0x4c04681f68113 0x31c0dc820c83ef))) (q (q (w 0x294c1a68d0101b6 0xb320a0c141137e 0x279446587ad03ee 0x69c19082bb0b96) (w 0x293c21941a7889a 0x8340f182330b66 0x36449a834d04d6 0x24c0a08197059e)) (q (w 0x2132046c08d0a1a 0x10fc0fb88570b7e 0x24e500850d0912 0x1d420a0c17d0eb5) (w 0x5042df82bb82fa 0x143424481f7011a 0x2360d3801f0026 0x5f439f84290de9)))) (q (q (q (w 0x11cc05c82e7030e 0x39c0098c270142 0x23426981a70126 0x1cfa049c017003e) (w 0x69c00f817d011a 0xb2e4a6833683ef 0xcbc0f884b70841 0x9ac51485b50596)) (q (w 0x7dc16780d90232 0x23404985010b92 0x281c0d3408d8026 0x18cc12281448127) (w 0x46c6a185ed03be 0x364046850d0b96 0x69c24f801f0726 0xe4c00941198026))) (q (q (w 0x23421f87fa828b 0x36606c801283e3 0x7c0c4811903e1 0x23400f8093034e) (w 0x69c00f808d13da 0x114421f8836811b 0x4660c488d68127 0x45c131802b0125)) (q (w 0x2132049c08d003e 0x98c01581a78b86 0x7c6046801f022e 0x7de20885cf17b5) (w 0x2a3c17a821f1a19 0x104c04f421f8af2 0x28640f481b90746 0x66c10f83d50ae2))))) (q (q (q (q (w 0x2f4430587ab023e 0x140425680930706 0x113442581cb1796 0x234131802b03e2) (w 0x1eaa08fc01f022e 0x7a404f833f0372 0x2f2c1ea85711432 0x98c015844d1096)) (q (w 0x191400f8117011a 0x1064256850113d2 0x27e0f8811f05c6 0x234131802b0f55) (w 0x15e2122c01f022e 0x9ae0f182a50816 0x9ac4e38d490229 0x27c58681f7048a))) (q (q (w 0x72c08f814713d2 0x1404226884b1796 0x98c01581f1095a 0xe0c00f8117011a) (w 0x232049c43f0126 0x24c42b809f8b82 0x288c0324115887e 0x1d6c38785710372)) (q (w 0x61c3be821f0112 0x1e1c40488c302fa 0x2f2c3dd811b0bda 0x5c07384ad0a02) (w 0x454211844d0afa 0x114404f8323003e 0x1e438740898126 0x5f40c3877d0eb6)))) (q (q (q (w 0x46c2f688c31a1e 0x15f400b808d04c6 0x27c191801f089a 0x1eec04481150126) (w 0x1eea03cc093013e 0xc8c08a85ed0236 0x482044c093003e 0x2843c388090c5a)) (q (w 0x24c191888f0112 0x5c00f811501ce 0x5e04685c100f2 0x1aa200fc0c71051) (w 0x4a03cc101020e 0x90c0094089859e 0x23e154808e811b 0x24e2df84250f5d))) (q (q (w 0x1eec1c1804b1401 0x1eba04fc3e50962 0x24c3dd809f1782 0x26dc69d8a008127) (w 0x11343d680170f62 0x1d82049c0930f6e 0x61c0b886f5064a 0x1cfc04987bd0c2e)) (q (w 0x1eb422a871902fa 0x23c40094093889a 0x2865558012813f 0x6ea08ac43b0375) (w 0x24c3dc811b887a 0xcd43ca8330823f 0x51e1c982f68243 0x19e04b8b5d00cd)))))) (q (q (q (q (q (w 0x26cc0488031074d 0x4820ddc1ef00e2 0x163a0e5c339060e 0x2bb4021835b1ae2) (w 0x51c3dd41ef80da 0x1b3c45d833a828f 0x19440498a0683e3 0x32e06580128127)) (q (w 0x4a0fbc89d0025 0x81c2c4421f84b2 0x13c409442078ab6 0xb64009412986ca) (w 0x6460c880128487 0x4a122c2690025 0x674009425984da 0x9a61608012833b))) (q (q (w 0x4a069c0d30025 0x9c4009426b84de 0x9be44f801284db 0x4a06ac0d50025) (w 0x2fc00940c38186 0x31e0638012817f 0x4a067c0cf0025 0x65c00940db81b6)) (q (w 0x95612a8012832f 0x4a12bc2570025 0x6640094271858e 0x67e0cf80128333) (w 0x4a133c2670025 0xb6c00942a585ba 0xb064e180128553 0x4a163c9d90025)))) (q (q (q (w 0x2a2c00942cb8cea 0xb3e5448012859b 0x4a169c9df0025 0x59c00942d9938a) (w 0xb6e536801282cf 0x4a16eca670025 0x295c00942e394a6 0xbd6540801285d7)) (q (w 0x4a17bc7890025 0x2bf4009430595be 0xca656c8012864b 0x4a19ccb4f0025) (w 0x251c009433b966a 0xd3653d80128697 0x4a1abca5d0025 0x2f0c00943639672))) (q (q (w 0xdf65ba801286eb 0x4a1c6c93f0025 0x2f9c00943939132 0xee64068012874f) (w 0x4a1dec90f0025 0x284c00941cf839e 0xf061e0801287ab 0x4a1f0cc590025)) (q (w 0x2df400943e58eaa 0xffe3da801287db 0x4a204cc070025 0x332c009440b99c6) (w 0x106e65480128833 0x4a212c98f0025 0x32fc0094429926a 0x10d638480128867))))) (q (q (q (q (w 0x4a21bccab0025 0x34dc009444998c6 0x119e519801288bf 0x4a234c92f0025) (w 0x98c015446b9ba6 0x29613180a48057 0x4a0d2c1a50025 0x21dc009407780ee)) (q (w 0x11fe3c9801288db 0x4a068c0d10025 0x98c05643098612 0x561318014815b) (w 0x4a131c8230025 0x24dc00943b5876a 0x4e609c80128913 0x4a0e3c1c70025))) (q (q (w 0x2eac00941a18342 0x68e0d18012891b 0x4a0e6c1cd0025 0x79c0094137826e) (w 0x29e053801283cf 0x4a051c0a30025 0x302c0094491965e 0x9ee13d80128927)) (q (w 0x4a09ec13d0025 0xb0c0094037806e 0x25604a80128587 0x4a08ec11d0025) (w 0x9f400942238446 0x8c6118801284fb 0x212a009c01f0025 0x95c2db401f8572)))) (q (q (q (w 0x287421242b98baa 0x9c4135449d858e 0xbac25f426b84ae 0x317409881d28943) (w 0x14540cc81b50866 0x129661a87348947 0x215a253c4f10b8d 0xda25ac8670876)) (q (w 0xbe435944b78b7a 0x2adc567447788ee 0x3d20f0c1e10e1a 0x101403340f58c22) (w 0x486313812080cf 0x12e628c81990985 0x1fec3d5844f039d 0x72e31381ca898f))) (q (q (w 0x287a26ac45510a9 0x5dc42544d984ae 0x212a26ec4c7089e 0xf8226fc44f0316) (w 0x138e0cc849306ba 0x3cc05784df0e05 0x131c06987ab09c6 0x86430440f389ba)) (q (w 0x131e29e8b728433 0x1c0a213c4270e6d 0x109c0008727030e 0x12e62de84b8884f) (w 0x10f420185b9084d 0x104413b440388a6 0xb4459142778826 0x100c213c43d05a3)))))))) (q (q (q (q (q (q (q (w 0x112c21344038896 0x13760298db6884f 0x137e230858d13e9 0xe64017802d0515) (w 0xf601d803c8517 0x67e2a0819f0985 0x138e29e843d1605 0x21f45f680371011)) (q (w 0x16e439b85bd0836 0xd4c29e84c709c6 0x106e213843d08a6 0x1e8a25cc3530972) (w 0x1c6408f87b117da 0x106c57184b90f56 0x109c21e845306a6 0x21643a38b02823f))) (q (q (w 0x1df220dc11f087a 0x31c60244b98b72 0xe6402e83a30b7a 0x12b421e8b1116de) (w 0x144c201811b09ba 0x88a271c56706a6 0x100c2fd82610b7a 0x22a111c11b0a26)) (q (w 0x137403083dd0442 0xe4411183530a26 0x323418885670806 0xe02030c3530236) (w 0x1841cc81d50b32 0x10f426e84e3038a 0x16ac08d82730806 0x144c1a984c3095a)))) (q (q (q (w 0x12e40b882b080c3 0xac2045c0010622 0x5c420d800108a6 0x37bc26f84b9084e) (w 0x144c4f384c300c2 0x106c04585ab0002 0x114c213811b191a 0x16f40cc406186a6)) (q (w 0x110c08d80610117 0x18620d8001023e 0x46c289808b1305 0x41b3406180c2) (w 0x186030843d0fc6 0x12ea01ec03d0515 0x144c60283bd098e 0x22e03085bd06a6))) (q (q (w 0x16f403084a316e5 0x225c187803c8237 0x202408d877d1642 0x114c39b8857023a) (w 0x144c0cf8403087a 0xe0c2be821106a6 0x22c03085bd04aa 0x12ec1338b04807b)) (q (w 0x144c1a9853d10a2 0xf2030c08b0b7a 0x102a01ec0610b72 0xf422887b900a6) (w 0x21941c188db0232 0x186228803d0896 0x22e2d980c704b1 0x18404583091059))))) (q (q (q (q (w 0x144c4c18451007a 0x1840cc87b880c3 0x236a030c03d08a2 0x112c43283830232) (w 0x466228803d0117 0x307418f862714d1 0x184228803d0a26 0x1ee201ec11906a6)) (q (w 0x30fc0ee40618222 0x1b14132858703da 0x29415089730cde 0x21ec29984b30aae) (w 0x18c42ed802b0bd2 0x7540a1818f0666 0xe5c3dc824b0122 0x1fbc147806107be))) (q (q (w 0x41401c803b08b6 0x3640b1847301be 0x233444a815d0166 0x7844ed812f0e7a) (w 0x4d402782ad04ee 0xf4446835300fa 0x127c0458321110a 0x5c43bd81870e1a)) (q (w 0x1cd4704817d0eb2 0xe621e885508a6 0xee106805900c9 0xe41f7836f00c1) (w 0xf4446803b009e 0x1dec0c3870d0116 0x38240be875902e2 0x1d6422384530e6a)))) (q (q (q (w 0x114c39a8e0902fa 0xee30c8c2c8073 0x13e2e38afb15e1 0x1eb202cc5b9028d) (w 0x16439f811502fa 0x164220871880b3 0x2e1402cc1590f56 0x18404987ac80c3)) (q (w 0x81a02cc0590f72 0x1b4c36486cf1176 0x1f6119805880c3 0x2dc0a780010eb1) (w 0x34640bc870c8117 0x5a43bd8d1d0956 0x18a41d2839d0eb2 0xd3a049c5bd089a))) (q (q (w 0x22341ef8d190bca 0x21ec3bd82fd1bb2 0x2254073802b1186 0x2f1c2de884510aa) (w 0xe941ce844b0126 0x113421d8629089e 0x24e21d87268057 0xac22687350002)) (q (w 0x18fc612402b889e 0xac02c8629148e 0x36343bd40a58b7a 0x225402588c3123e) (w 0x151c2e8844d10aa 0x112c2f589170bce 0x2de31482a70b7a 0x12ac0918d190bc9)))))) (q (q (q (q (q (w 0x14dc4fb84710ca6 0x2234045887b06ca 0x39c2268015108a 0x16f4052844b0c52) (w 0xa3c05b82d70742 0x1f742a38c248117 0xadc226808b112a 0x16f422687350b7a)) (q (w 0x1640fe8e168117 0x30dc2de87350eb2 0xac04582ad0b9e 0x10ec22680a50c52) (w 0x10d402c402b889e 0x2fec02c402b8056 0x1c9c00087348117 0x201a052c44d089e))) (q (q (w 0x2de1ea80011c46 0x2dc088c2911099 0x296052844d0056 0x1cd440381451c45) (w 0x188422781110002 0x3092052c02b014a 0x2942de80a5089a 0x2de0738416814b)) (q (w 0x60c088c44f10c9 0xf4a08ac0cd0eb2 0x104c1a182770796 0x1cc7138d150842) (w 0x8d43c0809100da 0x32e403f804b00be 0x2be05780588233 0x113c432818b0e1a)))) (q (q (q (w 0x16b410c411b822a 0x55c0488aa9112a 0xd7403687870842 0x3dc68a81250fde) (w 0x1fc08c811b01be 0x1d643bd870d1972 0x21940c181770316 0x45608a8383089e)) (q (w 0x16208cc79b1205 0x134416411b8c9e 0x7ba08fc05900ae 0x45442a412381ae) (w 0x27f207cc8d901f2 0x12bc0c886db07ca 0x59c21982c10142 0xb7412a8ac30fea))) (q (q (w 0x49600082b0822b 0x10dc141412f8e4e 0x16fc39b413584aa 0xa6c1de8c348287) (w 0x51e269871f194e 0x51c0d18ac3025d 0x329c269829b04aa 0x69402c41478e3e)) (q (w 0x17ac311854e829f 0x65402c41578da2 0x4e4180815682b3 0x30e20abccd70a92) (w 0x55e0ab872b0c46 0x1ca20b1ca4700b1 0x55e0ab82271546 0x1cca0a1c72b0286))))) (q (q (q (q (w 0x170409c41959a76 0x50e0ab87370286 0x1cd20abc5c511b5 0x145402c419f8b72) (w 0x7162198058834b 0x1620dbc1b700b1 0x1a945bf41dd80be 0xac11387e283c3)) (q (w 0x5140be874c83db 0x1c9c226884b03df 0xc9a0fec5c509aa 0xd340fb820d01fe) (w 0x171426a8464840f 0x86613f82788423 0x1643118bfb034d 0x7c10887fb03fa))) (q (q (w 0xfac117401f83fa 0x8b40f08058834f 0x18c02c41e18c4a 0x7f6285805880c7) (w 0x162108c51d00b1 0x65c02c41cf839e 0x76e0ed8058832f 0x162111c19100b1)) (q (w 0x145c02c405180a2 0x6e60dc8058845f 0xa720ccc19900b1 0x87c12c42338b66) (w 0x4f2132c0bf04c3 0x95c159413d8c4e 0x7460e8805884cf 0xa720d9c1b300b1)))) (q (q (q (w 0x296419742778b5e 0x1d6213fc2ff03d2 0xa3e3bd828b82da 0x73a14dc33d00b1) (w 0xe443841cf889e 0xa9e20480588543 0x162156cd3b03f1 0x123c61741d783ae)) (q (w 0x13e443d42b3892a 0x6bc16342b789de 0x24217ec2550506 0x8743b5806d00aa) (w 0x28c414180fb01e2 0x71c163830f05fa 0x1bc4065829d05a6 0x95413982cf0892))) (q (q (w 0xbdc04840558bda 0x109403f81af0426 0x1b6c0ce839300da 0xa0c08280ff0832) (w 0x33ec18b825511fe 0x62c02a89890dda 0x156190818302ee 0x67a10ec3c100b1)) (q (w 0x1ca40f2827b089a 0x90c50e42f780aa 0x1b6c054826685ff 0xbfc137827703d2) (w 0x4d40fb82fd035e 0x99e3898419086e 0xc3c120819106f5 0x99c0da804d0506))))))) (w 0x5ac0b986ed00b2 0x99e12a82f70e2a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,4868295826080029073245071322808453),(2,1157564208629350464),(3,119860593524869),(4,1491011),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,594280739471172763566899650624),(9,11007057972),(10,1139537709519003701),(11,2040039),(12,138555175993397),(15,139104932773974),(18,140202430685341),(19,59243416400319521383055493),(21,139103321989175),(26,113260906135695),(27,9298122889581065871412),(28,136354811420792),(29,1148550411231813822),(30,16175112393),(33,125908510998661),(34,140204713058509),(35,140754603188446),(36,15237474523479364001817),(37,1139536063473451095),(39,299612925157369157343735128081),(40,10268778631),(42,77077507326918578766512152),(44,168),(48,13909417050859064918063),(49,139104396026081),(50,6936691930376937980017),(51,4888617847950515984628706677211270),(52,633902377990552206066352316566),(53,1080987069898621072),(58,124826276893188572544688153),(59,1153060604506054708),(60,7932964730244871258176),(61,477902587829106451718490620036),(62,12953460911),(67,1139532766213562525),(68,106115556941876),(69,17181909221),(70,1153061705292587060),(71,1144052860663316669),(73,123705259376664),(74,103365100068916),(77,1080982120351064196),(78,8855513638850856026253),(79,140204712665140),(80,103366039478324),(81,138548733771828),(82,1139536065151549495),(83,127008962437172),(85,138551350992960),(86,616566985794377865345715175477),(87,84122707067025),(88,140204713058526),(90,13577884560991651110985),(91,38387195193896964582727705),(92,4685896367175817945110),(93,1148544910854865071),(94,999886538988003475),(95,84122639949876),(97,86321663205428),(98,131951932645510),(99,10000425012),(100,846763051877277829),(101,86321931657268),(103,84122639835188),(104,6235706646177697013812),(105,10268876852),(106,86321663090740),(108,10537312308),(109,10000310324),(110,1035927981531652233),(112,12618036865012607426579),(119,864776900563443776),(121,1031441972680376372),(122,1148557006153900205),(124,76473708391842318763622465),(126,8855337961076086874140),(133,104465886683271),(134,136904499503200),(135,963870386419859607),(136,136349710483552),(137,125354929758238),(138,626462646393476228304769286168),(140,4685981958111746572358),(141,1044962122311327879),(142,1134989028707237940),(143,1116972981668618360),(144,139104395731134),(145,64987363763652033661509765),(146,83571004596248),(148,4464575984432985858073),(151,117657945710616),(152,12819341489),(153,968376734893375635),(154,77075773269963194611433524),(155,125906027847732),(156,1031430430359216180),(157,13208440776058034905161),(158,139104395730996),(160,1134992876326625305),(161,869299743725125656),(162,16979828788),(163,864774699459485720),(166,139104932602013),(167,127006345191476),(169,106113879220276),(171,16710696984),(172,15369347237),(175,131954348261448),(177,16980582641),(179,139100905914420),(198,138555176222744),(200,95119098552372),(202,594257162724064806676216750104),(203,11074052148),(204,15369281588),(206,95118292983860),(207,136349643415576),(208,72544109497576520995094580),(209,81922609283096),(210,16175145189),(211,111225344855152481691770897),(213,1052364497245899770231645462575),(214,1324114368627269638),(217,15503581351),(219,15503646887),(220,15503515783),(221,69520614221783755847344273),(222,61146779990770191806619569453269368848),(223,711654507393810457),(224,17047003262),(226,125906699345972),(227,864791743836618804),(229,139104395731103),(230,1080950232232017972),(231,12953264180),(232,96768164659336),(235,127554490237064),(237,127555161325704),(238,10268844169),(240,9335137992516649820246),(242,1148557008301383839),(243,9335083949869669654580),(244,12483674284),(246,1139534415145738326),(247,9335016324949376139289),(248,1697926885889548343),(249,1008893187614048321),(251,104465886789684),(252,138555176222792),(254,16175145191),(256,138553767165976),(259,594275903398918904926748835892),(260,1139528366354800704),(261,4686017983607143129113),(262,131951194325124),(263,125359358943328),(264,16175145161),(266,8707908163813708087502),(267,557135586046644744229106024583),(268,4685968424769855873046),(270,12282011700),(271,12013690932),(273,11611185204),(275,139103321989303),(277,15089945617330784911409),(278,125358687854678),(279,16712016101),(280,77077212070959999209316404),(281,124807187431476),(284,1139537163924217958),(285,106115557081140),(286,99135754586070623149301765),(289,103915459944500),(290,103366039732276),(291,139101174472756),(292,9372022455321329352886),(296,138552827101237),(297,7674561686727914750087),(298,12282388532),(299,12550823988),(300,97867541938228),(304,90169886793780),(305,115461875507252),(306,90170222338100),(307,77077507326948815336275992),(308,106115557187636),(309,842263300809064500),(310,103365100077108),(312,103916399468596),(317,138546787024920),(318,1085494519158644788),(319,77380661420819881385214124),(322,864791192133902361),(325,1116978477548707871),(327,1116979579476443233),(328,136353803968598),(333,16712081601),(334,103366039601204),(336,136352931709028),(337,140204713124062),(338,139100905775156),(339,106115557154868),(340,139100905906228),(342,623997040118134172420624097367),(343,6936818032266821402764),(344,138548666638360),(345,8265145765949974241376),(347,1117019159009239113),(348,1148542163887808564),(349,1026906483659120665),(350,80273342496881),(351,99136086636478846428848196),(352,103366375276596),(353,1044961020249145396),(354,9334921798841399500947),(355,103915527053364),(356,9408884439714182652111),(357,100616321007668),(358,1153054008711422004),(359,1148518520964980788),(360,123159664599136),(361,97868145918004),(364,76169411045731338307141684),(365,1148518521837371444),(366,100617059221556),(368,1033125766064871907334),(369,124807187562548),(372,14905541226988472623148),(373,124805576818740),(376,76473708756679523212722364),(377,136904499298328),(378,824251650474549300),(381,9445872482560706338961),(382,7010614028955859263540),(386,1139516820879081524),(388,127558717841460),(391,140200551833772),(392,140200551743647),(397,1116972980930379829),(398,8449613206687204286623),(401,138555176222816),(402,118210654609460),(404,869298640253255708),(412,97868213100596),(413,81922609283100),(415,108311694327940),(416,109411205955716),(417,116008275722372),(418,124804368744580),(420,1040437629076996246),(421,1153060609606262836),(424,15301812311),(426,1153060605781213351),(427,628942455813065188917571141684),(431,1026932878649892996),(433,77378632022200064992854032),(436,1148550411634614491),(437,1026900988382969909),(438,140754468479133),(440,77078282337941882249027756),(442,1148557009911996468),(443,1026900988382969977),(446,1031424931592904756),(447,1035941177416278150),(452,1026900988382969981),(454,1153060609606557748),(455,5192923331761425220963174599803038),(461,15053020595190753755202),(463,112709740839044),(465,113809252466820),(467,945862035157073972),(468,120406322233476),(469,197370860912734),(470,631424382291869182459486142654),(471,9408969986661927780404),(473,111225344864159681416372293),(474,824251650810110004),(476,97867541979188),(480,100616656429108),(481,77077913376038260135559344),(482,131956697178224),(483,963836846482661433),(484,33249297426092078395867158),(488,932341889620869256),(490,140754468184116),(496,115461875343412),(500,8892344049661161619596),(502,100616455241780),(507,1044961018638401669),(510,12138209815825389617160),(511,1144014920733589556),(518,42207532655818064223487422192606650504),(522,1139531116677685405),(524,5608481308422950846488),(526,1139536064412590180),(530,9408623198495705374772),(532,103364630306868),(533,136902150586440),(535,11437260579116945711126),(536,118209782268051),(539,77076068480920418014887988),(559,783716505653289012),(560,1153061707037786271),(561,623991300413729154540505931863),(563,1139500876215558196),(564,9335097462319832473652),(565,9335137994716478775348),(566,1148557008502497332),(567,262472305979671133941301526556),(571,314470925933374899175100301343),(575,1153060609002422324),(576,136901412257846),(580,12617670708),(582,8892375604550803234868),(584,137999716352052),(585,116009483796532),(589,125356540370998),(590,77075441183528923159470132),(592,8560320682279046381620),(594,136354743910424),(595,1693419987257598008),(599,15436906723),(602,138546787385430),(603,1135024766794563705),(608,1139536614974398628),(613,1400689310483095607),(614,31435871731111196889497625),(615,108202919607636519171989542),(616,125908712800453),(618,117658012811350),(619,594278926303840326245927731336),(620,631419243840446817494164095028),(655,140204444623080),(658,1117010368755073121),(667,4685981958111276752969),(674,1035913686403563617),(680,1135039063399170220),(754,9150485859658302169097),(769,470472529852196690280275697737),(800,1842008532686258180),(802,1044961022799282309),(815,3350823),(816,14942340130748496445506),(830,3547447),(831,67704494910301063121977368),(835,999899734335545494),(839,314470925933311835585707712529),(841,3514697),(844,1026900988382969956),(846,136354744500320),(852,864771401797632064),(855,1134987379439861884),(856,3383655),(858,3481959),(860,4685968447312595968073),(861,1143994578694602878),(868,3481969),(869,963850593599782998),(870,819735405523927094),(872,139101174472878),(876,1035908187637710950),(877,684627416702812184),(880,125354527137816),(881,1008886589873487968),(884,103364764606611),(895,657604719426961424),(920,7121127828872801714200),(932,8892253978219175354504),(943,1080990367828877417),(949,711649014467035166),(961,9335137996365679403184),(963,4685909891719199383574),(966,8855473093258928529472),(967,4685909891719199383577),(978,819740900598399001),(979,1117012568181407864),(1006,140204713017569),(1013,59847953106111429574983815),(1035,77380144857964065217847501),(1037,140754603188397),(1046,1116972980930379896),(1050,1148518522240204950),(1056,9445881522748464226476),(1072,8264708866751091703860),(1089,1720444884026400827),(1091,702645114417979416),(1101,1540287703718486089),(1105,7268863929193220677766),(1106,1139514613868953628),(1111,1720444884228038718),(1117,3383679),(1121,69824827285535),(1122,140204713124076),(1124,1157564209166024768),(1125,1157562001754161216),(1126,106115691282591),(1133,8053653528),(1138,1157565308677881920),(1139,1157562001888608320),(1147,111225640025578959729721392),(1149,31133566520765789206003734),(1150,1148518521434792086),(1151,1148518522240098454),(1152,9335137996365948010692),(1156,227055460081734),(1160,1148550411634647206),(1166,84122639171612),(1169,93089686457302246463143956),(1176,8053768216),(1180,136354542321736),(1184,1153061705292841119),(1190,105015844151461),(1193,1396151622303997977),(1202,140204713124072),(1207,1135039063399170237),(1210,1153060605781213341),(1213,138548666081304),(1216,628941247698974383220349649038),(1217,1044961022799585444),(1220,86871619936321),(1221,986391683158745236),(1225,3449161),(1227,4685896367175817945126),(1230,139100905914525),(1234,3514711),(1235,2810167),(1240,9445818464106941382829),(1241,7674638263315883761806),(1244,1153027619291390109),(1245,633901471333153050184327233708),(1259,139654889193525),(1266,139104932921537),(1268,9335097462319832473764),(1269,864776896872185881),(1270,105563586043929),(1275,227054990180374),(1276,99136086640974748803276808),(1279,1153061709319880894),(1282,7674638264415529607304),(1286,137454121574547),(1287,100615985537171),(1293,963857191877664901),(1297,106115557081245),(1299,5030607084601024522464945716666390),(1303,8892344050210917433480),(1313,1139548159779283132),(1315,139104932995241),(1316,4685968444013859758102),(1317,9334836222200867168404),(1319,1044962122310688903),(1325,67102135271649454511538321),(1328,1153061709118161007),(1330,13208364209366677250121),(1339,792725353370058887),(1347,1148550411030372524),(1351,1144046262788145329),(1352,125355601207437),(1353,1080989268317249641),(1355,138553766936697),(1356,16913301625),(1366,99136086640987943144554504),(1376,1026918033095172228),(1377,968374537145360519),(1379,139653278580857),(1384,6383334645262242160775),(1387,8228216236355917185054),(1395,140754468438195),(1400,99135754568056224505602065),(1407,8191322758109539254407),(1417,122060220711062),(1419,1860020734723022870),(1424,572004985794191385),(1425,138553498476640),(1427,1116971880478941215),(1440,77380661420845722727334094),(1441,923341288241266833),(1443,7674638264415529607308),(1448,6493970066010503446663),(1453,86871083065409),(1454,936845489248256133),(1457,981886983952621719),(1467,140754200436965),(1477,1612420065218322502),(1479,140204712976577),(1480,1860043277261791305),(1486,1139548160047677613),(1492,136354743689336),(1495,1540287703248609302),(1497,6457112614357020278920),(1500,1720444884026351671),(1502,138555109965944),(1504,139104932995301),(1507,140204712665245),(1508,1540278906014588953),(1517,1126026915805282482),(1518,1080990362527146057),(1526,38387195238940657437827097),(1529,131957436235919),(1534,1693419987928686648),(1540,16710811672),(1542,136905304703000),(1548,1153054010859307153),(1549,1139543211977195665),(1550,138555109081141),(1553,9445881521099398504670),(1554,136354743648309),(1568,9445881514501254660255),(1570,1697904892972556313),(1572,1080994217999245484),(1574,8523395679382683246727),(1575,9335137996365948010660),(1578,869298093988085919),(1595,1071984270166999111),(1605,1035941177416278183),(1617,5608377720134768689176),(1623,6494042131301458346120),(1628,9334836215053907296401),(1632,105015642783903),(1651,1116998268758007833),(1653,8264965591174996852832),(1661,85772108308545),(1663,9150409306713055330424),(1666,188579062997086),(1668,136905372737705),(1669,6936754980772325261445),(1674,9150301217023463555192),(1676,9150598490336890331256),(1678,9150598493085333971064),(1681,9408956492908697215096),(1682,1116971880478941209),(1683,9150337241971252297848),(1686,1153060608197116061),(1688,1153060609002422429),(1693,4685981958111478079561),(1698,9482747976646218530880),(1699,125357211492416),(1702,1148555357825917087),(1710,631424986754742959875395149974),(1717,9298240007364928577684),(1730,1153060609606402205),(1732,1117015860943790105),(1733,963883583378350223),(1740,837764099362381959),(1747,614085964017460524390579626057),(1748,869295345343234214),(1757,8892267488468435869832),(1760,1008892084880941081),(1768,1116979577060335641),(1770,77078171661973341225738360),(1772,77380403053821106177958008),(1800,127008962584740),(1801,62568921720526025079791752),(1807,1116971880478679065),(1809,1116978477548445721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722803 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64612a81910771 0x34639d80d10ed5 0xe8c1278035145d 0xd602f820d0dc6) (w 0xd402fc0cf05e9 0xc3c16d828301e2 0xb3c02a82550322 0x1daa01ac267076a)) (q (w 0x71a02ac6ff02e6 0x17c02a80f1017e 0xd41da82cf0642 0x7da01ac05904ce) (w 0x5ec0b7873b062e 0x30c3b54055806a 0xb6c21b81b5033a 0x1640fb88ff050e))) (q (q (w 0xd40b7825500aa 0xce40d7813480ab 0x17e12a805901b2 0x41407f821d001d) (w 0x5ec02a805f0e76 0x53a01ac03502de 0xce202ac035062e 0xd601a82550176)) (q (w 0x17e0bd816b0e29 0x17e02f81bf0e25 0x15602a8035089e 0x26243b8816f0e51) (w 0x60c0bb873a8177 0x19fc0b5874e817f 0x9cc08b82cf017e 0x2fe01a80550bda)))) (q (q (q (w 0x4d667d8dc10e51 0xd602a8035017e 0x1daa02accc103ed 0x7ca05fc6e302ee) (w 0xbd43d6414f96b6 0x3c405f80cf02ee 0x2fe22780f701f6 0x1dc40c180d10ec1)) (q (w 0x3ec078814f017e 0x71a05fc44f01ee 0x2bc38240d18196 0x2fc068874f02fe) (w 0x162057c44f0642 0x34c05740d19586 0xffc0c1891c815f 0x2be01a80bf015e))) (q (q (w 0x54405d81250125 0x1df2049c16f015e 0x95406840bf828a 0x24c2dc80be81a3) (w 0x2fe56880588127 0xbc12941259982 0xc4c17e8058829f 0x95406c8339053a)) (q (w 0x62438240938126 0x62c394416b8dda 0x253453b417f830a 0xb1c03886e30582) (w 0x330418680d50186 0x7dc1ff828705ba 0x2b04160419184aa 0xdf40388ad114ee))))) (q (q (q (q (w 0x330406a8419058e 0x7dc1ff828705ba 0xd412a81910312 0x5fc0b580bb027e) (w 0x2ecc1414191815e 0x1b466082c70036 0x6e169829d04b2 0x4fc12a84190db6)) (q (w 0x33ac06a801a837f 0x41407f81bf0312 0x2ec0bf816b0322 0xa00dc0af04aa) (w 0xfa41f983fb0802 0x1fc06a806d16ba 0x83422b80668007 0x6bc109800319fe))) (q (q (w 0xa0c03f80ff020a 0xce2001c2550626 0x1cd2001c00304aa 0x1134033c77b02de) (w 0x2bc049801b0006 0x64617a80588007 0x41407f84190db6 0x2bc37681730e2a)) (q (w 0x1c320b9c003027e 0xc0b98185089a 0x162001c01b0126 0x30c37f8173836a) (w 0x6141ff828701aa 0x6d6001803504aa 0xffc14381730831 0xd412a81b5037f)))) (q (q (q (w 0x6d6001813f015e 0x2bc01a8255037d 0x83209fc003027e 0x30e06180d502e6) (w 0x70c1ab8a91029d 0x10143158d0916ee 0xb7416382c10186 0x95400b83ff050e)) (q (w 0xc00d80350642 0x10a4416401b836a 0xc4c66082c7033a 0x4940fb403583ee) (w 0x5bc00d877b006a 0x24c00181b5027e 0x1d640bd87348007 0x9540b982868037))) (q (q (w 0x2bc001805f020a 0x3fc1e0800e806b 0x2bc02f805903ee 0x3e001817b006a) (w 0xb02049c0010e99 0xcec16c40c38446 0x5ec007843b0126 0xc09a832104aa)) (q (w 0x1c62007c035015e 0x4242dc827b022a 0xc02f800f025e 0x113409a400f815e) (w 0x2bc001800f0036 0x3e23583768007 0x240201ac0010fc5 0xec4237405f8a2a)))))) (q (q (q (q (q (w 0x3fe0ea8058815f 0x16208ac1a50419 0x2b418d41258a36 0xcfc1a2820d00be) (w 0x291c106405f86d6 0x2b45e0804a815b 0xea400087a708a2 0x1abc106839f0746)) (q (w 0xd1400780588097 0x1abc106843f105a 0x1abc02f804b0d96 0x12e0e78730801f) (w 0xb1202fc0171a89 0x121415940ad84be 0x4fe0bf816a825f 0x85a0a7c2551b51))) (q (q (w 0x88403d40838106 0x5ae00b83ac80f7 0x1620bfc23f00b1 0x64c02c419d8482) (w 0x6d612580588327 0x1620dfc24d00b1 0x146402c41c38a0a 0x7ce127805883ab)) (q (w 0x1620fbc23700b1 0x16c02c4213846a 0x15e02b805880b7 0x162026c04d00b1) (w 0x6bc02c405380a6 0x6c60d88058835f 0x1620cdc19b00b1 0x72402c405d80ba)))) (q (q (q (w 0x74e0e980588393 0x3a02cc1d900b1 0x66425f41d98b72 0x8762e0800e842f) (w 0x45419f8345042e 0x12fa08ac00f0712 0x11544164235834a 0x6641c441d983b2)) (q (w 0x8de00785c1001e 0x136a11fc1a5042d 0xd1410685610682 0x6dc14442418d76) (w 0x8340fe82408497 0x26ec0fd81d283fb 0x23ec2aa81a90b42 0x6fc215862d0d72))) (q (q (w 0x1aec5f684730d52 0x49411f851f0d32 0xd1419f820d057a 0x1b6410e800f0bb6) (w 0x76436d80e7002e 0x8fc22686e2847f 0x90609285ca847f 0x8dc160424d841a)) (q (w 0xd0c1d485b7011e 0x1b3412a824d0c26 0x176c1a2820d047e 0x3e10e882d001e) (w 0x3c365843f1059 0x67402b8098801f 0x15bc0b5408f80de 0x90c68542378632))))) (q (q (q (q (w 0x35606a831102aa 0x5c0aac4550e59 0x14fc1ac84c2847f 0x1c342f289f8849b) (w 0x37c52d424f908a 0x226c5d787ef08e2 0x2d1a129c3651792 0x70c25e425f8426)) (q (w 0x439b4267895a 0x9de113871c84df 0x3c607d80f10229 0x70c256819b0c89) (w 0xbe4071821881f7 0x65c13640e3852e 0x7cc3a440cf819e 0xa240d781e88433))) (q (q (w 0x96e41a830f04b6 0x23f412e8173001d 0x366400742b391fe 0x5840b2812b025a) (w 0x5860cc82ca825b 0x1154432842305a1 0x147c5908868857b 0x1ca414f8865024a)) (q (w 0x33ac02a42c5857a 0x45202ac1970446 0xa1c0b982cf818e 0x154165825519d6) (w 0xa4c3f282c50ee2 0x36c15e87290532 0xb143b880550596 0x1ca414c82930fca)))) (q (q (q (w 0x107c26142c5857a 0xc24103830f03fe 0x6640e285cb0c66 0x16fc42d822f02c2) (w 0xc8421185db058a 0xa4c3f2829f10ca 0x7fe15e87290532 0x33ac16082dd02cd)) (q (w 0x36c16542c580aa 0x11f43b88055058a 0x58c43180558a6e 0xdd443484511072) (w 0x5c42e81ff10ce 0xa4c14f87e510ca 0x7fe15e87290532 0x21741ba805510d1))) (q (q (w 0x20e40b18863002e 0x35c09a405588a2 0x8bc1fb40d7857a 0x35c2e1885b0336) (w 0x33ac159405580aa 0x35c1c782a281af 0x25942e6860b045e 0x15421181630b8a)) (q (w 0xa660268b5081af 0x283c52d80bf001d 0x6146758705026a 0x14dc238847d0ee2) (w 0x20e402a80d710d2 0x1ca40b1845110c6 0x5c42e85c5057a 0xa0c09881d2801f))))))) (q (q (q (q (q (q (w 0x2fe0df897480ab 0xbc0f4822303b5 0x2b9c12240d78362 0x3408a42b3848e) (w 0x1f82003c0070016 0x205a005c02b044e 0x26c41b8400d89fe 0x74a162c5610786)) (q (w 0x27404840d781ae 0x2fcc47b8229012e 0x674101409d8aaa 0x12f2165c15900e2) (w 0x8720acc54902b2 0x20fa028c05100b6 0xaa406140b5816a 0x87615e884a8187))) (q (q (w 0x125c18b810900d1 0x42614f814680d3 0x1482115c22b0735 0xa7e0e880590332) (w 0x274154c05700f1 0x201440086091aba 0x624001871c85a3 0x76c02d811485a7)) (q (w 0x117c13581f701ae 0x66413281a50196 0xec23080068197 0x204003403b8c32) (w 0x5fc03e842484d7 0x1cda16cc30b065a 0x1524165427784ee 0x2840d781668597)))) (q (q (q (w 0x20d4187809b0506 0xd2a16dc2550186 0x4c40e842dd8b9a 0x5c439b42818502) (w 0x6d419642f58efa 0xb6604482d885ef 0xf4410183b7080d 0x1ca2101c0710132)) (q (w 0x13e439242f9843a 0x41c3f542fd8e66 0xbfe1bc81b9009a 0x25ba0e6c1cd1971) (w 0x151c3ee43018776 0xae615c81e8861b 0xc4e56b81710e3d 0x1c7216ec60f05b9))) (q (q (w 0x127218dc7db039e 0x73c39543198632 0x34003431f8ffe 0x362b0861906d2) (w 0x2bfa193c5b904f5 0x2674032833d820e 0xcfe2e6840f1a9a 0x11043f282d30fb5)) (q (w 0xcfc26842d38b7a 0xc962368325004a 0x62c37681350176 0x18dc2de81890e66) (w 0x2ea19fc4410b8a 0xcfe220833f092e 0x125c09a8325027d 0x218c39489530ee2))))) (q (q (q (q (w 0x171c36b867d067e 0x16f43af84410212 0xb4e2e2863705a6 0x3643b3831905a1) (w 0x27b40b883130df6 0x171c36986c9030e 0x1fe438f83e7050a 0x16f416988050ffa)) (q (w 0x17b42e286370b9a 0x33ea168c75f0882 0x110416885bd07aa 0xc440ce89b285a7) (w 0x18143008081079e 0x15c10640819682 0xb4c1584319809a 0x2c8a158c1890882))) (q (q (w 0x4d409f80810b9a 0x1ca44a98771092e 0x1b5c33e82b10fca 0x1d7c22081090b8e) (w 0xaa40b2408185a2 0x20043038bf3013a 0x1ff43fc880507ce 0x1e421780d4813b)) (q (w 0x6740dd8b1301be 0x1d9c04e82e70622 0x27b40b883130df6 0x1b4c33e86c9030e) (w 0x1c7c14285c70dae 0xb4404087fd0fb6 0x10f422085ed0ebe 0x2062de82da80f3)))) (q (q (q (w 0x27603c85c50c6e 0x27403484410175 0x20403c406980f2 0xc9a034c0690156) (w 0x1cc14c40798162 0x2060918007022a 0x62403485bd00f1 0x6640d280fe80f3)) (q (w 0x1e40588b22813b 0x64404d407980d2 0x3562de83268137 0xa7a034c43b00d1) (w 0xc61bf8c8b0062 0x16f4025c5b90095 0x135a091c5ed00d2 0x48a019c033005a))) (q (q (w 0x1844023419182e2 0x219c0c8877c8377 0x16e403481bb0876 0x48c0a088668323) (w 0x64416c81bb0876 0x1a62dc80690b7a 0x4d2091c0bb0e3d 0x48c11b8c4d039a)) (q (w 0x1ca438f818b0dda 0x16f4034840f0882 0x17b402585bd064e 0x45c05d404b8b7a) (w 0x88c0f441238096 0x4ce0638133012a 0x62441c81a70e09 0x6462e386d30d92)))))) (q (q (q (q (q (w 0x1c2c4318af11085 0x3124203808f0322 0x3ec1f0835b068e 0xbc4299813303fa) (w 0x48c11b8c4d02ce 0x10f420785ed0b8a 0x1b5434985bd00d2 0x23e02582850b8e)) (q (w 0x8a420380990df5 0xd6c010801d030e 0x14cc0fe858b07c2 0x31340b382f10266) (w 0xf9c0b88767046e 0x23c3fc88050ffa 0x10f420785ed0b8a 0x1b4c36485bd00d2))) (q (q (w 0x7602582850b8e 0x2ac02581891645 0x674048401d803a 0x7f4035805700de) (w 0x56c188810107ba 0x10e42b685ed067a 0x5ac091802186e6 0x1a421e801d0ada)) (q (w 0x5c43fe4057881e 0x5ac01080570ece 0x10f4207801d0ada 0x136200ec04b00d2) (w 0xa7411981b906f2 0x22406c83a70446 0x16f4034840f02a6 0x2e3c2dc81408043)))) (q (q (q (w 0x12c59180690042 0x76034801d171e 0xfb408a80db0135 0x860db80d10862) (w 0x2f6c10f811b03f9 0xb2425f84d10ba6 0x2a4c07d8199095a 0x8421d801d09ca)) (q (w 0x17b4034843d0b7a 0x1e4404401d881e 0x862dc801d0162 0x8430d82cd150d) (w 0xae2010c5bd003a 0x2444256827d0366 0x103c01085bd1532 0x7621d801d0162))) (q (q (w 0x7424b84830175 0x8418988608043 0x120c2f6809f0882 0x28c17a4021803a) (w 0x125c241802110ce 0x762dc85bd003a 0x25a010c627017d 0x1a025c74904d6)) (q (w 0x7cc3a4804b07ea 0x1c4188812c8097 0xe4612405780da 0x11040c4873480d3) (w 0x60c3ac406b887e 0x139c150884480df 0xc7203cc87b056e 0xb7c165408f892a))))) (q (q (q (q (w 0x45401182028123 0x52c14c812b0632 0x67416f81df1972 0x10ec432407180e2) (w 0x1ae21f806b0133 0x26e08b84231261 0x32ba055c1dd0431 0xc1c19940b18426)) (q (w 0xb5c696807d1ba2 0x2fe0358c25100e 0x10e06280430229 0xc644668e130101) (w 0x349420a8091036a 0xb5c3748043020e 0x144038dd10072 0x3094432806b017e))) (q (q (w 0x1d640be88648087 0x10fc39a80430103 0x452021c43f183a 0x2fe2078c4d01f6) (w 0x48e01582270fdd 0x10c0358807183a 0x10e04d8043088a 0x384c0f4807f09ad)) (q (w 0x56408a88cd015a 0x6d40e184ad01f6 0x26e0be875880d7 0x4ae3ac8183100d) (w 0x3092096c18b0e19 0x8c03d4133807a 0xcdc09381d10da2 0x6fc0ee83550242)))) (q (q (q (w 0x1ee46683308047 0x2c44ce82af03d1 0x6740c982028243 0x1b40588121133a) (w 0x26e40bf807a8297 0x56e5dc81bc80f7 0x76a0b5c6170115 0x21ea06ec1d301ba)) (q (w 0x215400a81231b4e 0x1a442241918086 0x224c40381910327 0x6a0c8c895111a) (w 0x1adc0f589a504a6 0x2214457813b05d2 0x67639a804310aa 0x3141ae819b004d))) (q (q (w 0x283c18c810519fe 0x9c0488a5a804f 0x1a3c0ce870c804f 0x6442ab88830456) (w 0x11ec330847d0ef6 0x223439a88450a6e 0x2154449801510f6 0x20ac44288950086)) (q (w 0x93c013801a8123 0xd9404886e51326 0x1e405b87ef08e2 0x14dc23e877b0322) (w 0x21ec4468735108a 0x10c42a8893002a 0xafa013c871112a 0x1ac434986c50766)))))))) (q (q (q (q (q (q (q (w 0x1324048c3e30d6e 0x1e41b28557004e 0x224c00a887b108a 0x10c42a888d112a) (w 0x64a013c0690b86 0x21ec01384790a6e 0x22544468893002a 0x9e2e0804310aa)) (q (w 0x224c5e381230101 0x170439a8807004e 0x1a402185248103 0xc340128dd4818b) (w 0x5ec05287591a5a 0x206c1888c410086 0x30740b7877b0c1e 0x9c04087ef0e6a))) (q (q (w 0x24e2040c0c510ca 0x10c42a83c906ca 0x11c2aa80e508e2 0x1e440d88410ef6) (w 0x5430781e510f6 0x1cd4446804310aa 0x9c04080c510ca 0x48c22c4027983a)) (q (w 0x30744038043008f 0xe741f88dd880f3 0x9c09980788103 0x316099802680f3) (w 0x12a072c04308b1 0x306c70f4105823e 0x1cd401380e508e2 0x2943f7413380f2)))) (q (q (q (w 0x4ce09988928323 0x1e9a0c9c01b00f1 0x2252043cd1d010e 0x21c40228a650756) (w 0xfe42d281a50aaa 0x7dc04385430f06 0x21140c98d310102 0x21ec01380e50c4a)) (q (w 0x10c42a8893002a 0x170403c80670266 0x1b441984015818a 0x18444a0830b00fa) (w 0x7a4056820c804f 0x13844f481b30372 0x1160e180fb095a 0x138468a81c9024d))) (q (q (w 0x1160e180fb008a 0x11d444a80270ef5 0x9c147407988e6 0x6e40ec4081978e) (w 0x70c02284e10182 0x1554524404581f6 0x544498079008a 0x10c42a8d3b10f6)) (q (w 0xf5c6c54079911a 0x233403c80879302 0x3ec2568d1502b2 0x34ec43d849f0386) (w 0x544498081112a 0x2114446804310aa 0xca03cc807184a 0x2a45b1882d074a))))) (q (q (q (q (w 0x6d417b81270556 0xb5c0a481dd0192 0x5d43ac870d019a 0x5403c877b02da) (w 0x1a44498807093e 0x1dec010828a8067 0x224c01988070396 0x1ec03e8a228067)) (q (w 0x170401940799372 0x20606681268067 0x3ac3f780f504b5 0x224c06f80270ef6) (w 0xcd403e86d0804f 0x117410a40a98662 0x8942b8816502ba 0x2b625686d10bc2))) (q (q (w 0x2a3c1ed83d902c9 0x11405480ad065a 0x70c0ac88cd010e 0x3ac3bd8c25095a) (w 0x223444a8d3b10f6 0x37c4498855004e 0x21140218015093e 0x1d640fd8202808b)) (q (w 0x5b42f480510e1a 0x1dec2d7825d02ea 0xc0c14382d502fe 0x1fbc0db824b0692) (w 0x223469d887b008a 0x224c24f884501be 0x215400a8027112a 0x8c59340278086)))) (q (q (q (w 0x140e580210ef6 0x37c4038893004e 0x1a42e080150066 0x862068cb8800b) (w 0xf343f580bd0419 0x6cc04b84d70796 0x1fc0ee814b0426 0x60c3ac80cd1972)) (q (w 0x21ec3bd80df0e1a 0x34ec0bb87870316 0x224c44a8015108a 0x14446804310aa) (w 0xe1a011c069093e 0x19bc346892305c2 0x265a013c3651722 0x1a32019c2ef051a))) (q (q (w 0x1af427d83851212 0xd8401981ad0cbe 0x63c013887b09c2 0xd7c25881a501fe) (w 0xf7c2088421068e 0x12c124821b00da 0x78c10280b11b76 0x32e405581dd0042)) (q (w 0x45c0c5870d03e6 0x8c2be827308e6 0x1e1c07680e901be 0x60c3ac8893019a) (w 0x127c461877b108a 0x14190804310aa 0x4b2010c015112a 0x1ba44c580510096)))))) (q (q (q (q (q (w 0x3340118021056a 0x230c3bd81830eb2 0x2254002804310aa 0x862e08069002a) (w 0x1dec0ee80f70101 0x1d640c581770e1a 0x1fbc00280150306 0x60c00240218042)) (q (w 0x33402b81208047 0x9e0ee80f900e2 0x33469180730241 0x30740ee802700e2) (w 0x5dc3bd818b0e1a 0x127c0028021002a 0x12a013c0230eb2 0x8400a802503ba))) (q (q (w 0x1c3401380230eb2 0x140bb877b0316 0x70c513400580d2 0x52010c1db03a2) (w 0x160028865089e 0x564498123100d 0x7e443e8d3b112d 0x8e00b8857111e)) (q (w 0x76c25e817f0aa1 0x1d7469d874a804f 0x1f92019c7570ea6 0x118c4474045816e) (w 0x94400280170b82 0x12025c9d70086 0x6542a2405188aa 0x10c00f803302fa)))) (q (q (q (w 0x1c9202bc005002e 0x7c019805702fa 0x15e00280170086 0xcc02b817d0e71) (w 0x14021801f002e 0x1a617d80a880af 0x5e43fe88c90e0a 0x14dc23e877102f6)) (q (w 0x20e4434885d0e9e 0x7c02b82f910c6 0x15e00280170086 0x1402b80190096) (w 0x15e008880a8097 0x1c52025c0510095 0x5b4443871f00d2 0x14305817d0306))) (q (q (w 0x1a4377406d8096 0x27b40b881870e76 0x14305806d0e26 0x5f43a5406d8096) (w 0x146028806c80e3 0x5a438280690ee1 0x182c0bd87fd02f2 0x10c02882f90e9e)) (q (w 0x25ea025c04b000a 0x14025817d08aa 0x1442e0875a80a3 0x12c00c40518096) (w 0x1ce200cc051000a 0x1144002404b88aa 0x14226801900a3 0x1a626a87268033))))) (q (q (q (q (w 0x22ec2678275115d 0x215a036c5570d62 0x5c43ba401f803e 0x8fc400862300f2) (w 0x1ce00b885d10fa 0x34ec19188cb06d9 0x534423407f803e 0x239c1b6407f80fe)) (q (w 0x1fe039807f112e 0x5c03f80570ff9 0xbd41914057803e 0x239422a8bc700f2) (w 0x160c1888a6080f3 0x27dc0b886c50ece 0x1fe2e6836507ce 0x37c073825b0fb5))) (q (q (w 0x115438f407f80fe 0x231440d853300fe 0x1ff43fc88090f1a 0x1cc02b88e500f2) (w 0x1400f8019002e 0x15e00284510086 0x15c402814d111d 0x55202bc0050032)) (q (w 0x1ce00b885d0312 0x62441c800f0089 0x62402b404580e6 0x1ad45c589fe80f3) (w 0x10b43b886a10622 0x1f9423880e702de 0x13bc30582a31036 0x20e4434800f06ca)))) (q (q (q (w 0x15c039804500f2 0x3e0218005003e 0x1400780790645 0xa8c025400f80a2) (w 0x14600788da808b 0xefc12f8455027d 0x9424c8007076e 0x17343058d85118a)) (q (w 0x1e422a80ba80f3 0x14469d80450096 0x1400c801f00e6 0x15c021800f05f2) (w 0x3e002800f031a 0x3c02b818910c5 0x3e002800f181a 0x3e007844d0009))) (q (q (w 0x6602e80530229 0x3a021c3fd0715 0x14120800f8b82 0x187c3168808808b) (w 0x1704002800f008a 0x15e0c4832280a3 0x3c022861f00a2 0x20ea028c5c1000a)) (q (w 0x1440c6405d88a2 0x170400780050c3e 0x4040354005808a 0x2fc62686ef0082) (w 0xd1c047804f155a 0x70c256873b097e 0x1d743a980fd0416 0x103c1c187570e8a))))))) (q (q (q (q (q (q (w 0x162de8004801f 0x1fea022c23910f9 0x6bc141404f83da 0x13e027885680a3) (w 0x1ae01582270fe5 0xae13b802b0e6d 0x1ce44b801d10ad 0x1e6405801d0ff5)) (q (w 0x1fe425801d10d1 0x1fc2040c00110cd 0x8244044035806a 0x13e027884a810f) (w 0x13c00e806b10d1 0x74426406b80e6 0x84c502407390ea 0x1fe40058838811f))) (q (q (w 0x13e000804e8017 0x20da035c06b00f1 0x743a640798002 0xb1461140a98eba) (w 0x186400683f1090e 0x262c5a18006801b 0x1415285e8800f 0x28c00080f28157)) (q (w 0x1ba056c0050882 0x444002819908ce 0x115440340b188aa 0x73c05180ad0162) (w 0x62439b40a3800a 0x311425340ad8146 0x2b425a40b186ca 0x155463b8bc88177)))) (q (q (q (w 0x9e433d84cb134a 0x211c0948045095a 0xbbc211803d034a 0x2ec07383210212) (w 0x171a05ec0a30e6e 0x2fe276855703e2 0x1d442386cf17f9 0x223c05f80451c22)) (q (w 0x108c1908109017a 0x66405187370176 0x2c40224075800a 0xf40d28847001a) (w 0x2b443383210212 0x28c39b80bb0846 0x211a01ec075112e 0x171c36780490896))) (q (q (w 0x3fa024c86709da 0x2540d081b9149e 0xeec2a8896f03ea 0x12b40e18267042e) (w 0xf44478049008a 0x28c08487370332 0x2ec21180ad0642 0xc01a403d800a)) (q (w 0x1405d8423007a 0x4741308114807b 0xc240e981db005e 0x140cc81a5037e) (w 0x5f421d8866808b 0x6640a9875b0e6e 0x28c01e880910ae 0x108c01b4049800a))))) (q (q (q (q (w 0x1401e88090092 0x1c7c31382b2806f 0x313c2d580ab026a 0x66421d853d034a) (w 0xf600280010e4e 0x171431a83d50269 0x4393801d0e3e 0x4393843b000a)) (q (w 0x2ee40c081bc8093 0x1b3c45d855700c2 0x1861f386d30d92 0x18439681c30235) (w 0x51417181a30e26 0xac123872904da 0xbf45fe80490642 0x1cbc0cc803d0e66))) (q (q (w 0x10f4392801d0e72 0x28c01b80010e4e 0x68c0b0403d800a 0x1c9c01e871d01a2) (w 0x1401b80010146 0x2542ef8bda807b 0x62441c4049843e 0x1c2030c43b087a)) (q (w 0xdc030800b028a 0x2e002843d007a 0x4d4452817d0ff9 0x17a412380ab0876) (w 0x14f40d28c4f0b56 0x1d3a030c0050332 0x10ec002863507aa 0x742e2817b0312)))) (q (q (q (w 0x1402440758642 0x12408d81a08093 0x13945ee84ad04ce 0x126002840f0332) (w 0xdc051806100e9 0xf9c0ad4075807a 0x3c3ab85570356 0x2d40a2818702fa)) (q (w 0x10f400e8199093e 0x1b3c45d86d70cfa 0x1b4c36486d50d26 0x3e00280490b8e) (w 0xc40f3807d03d1 0x41c19e8439083e 0x155c0718771025e 0x10f420785c510ba))) (q (q (w 0x95c17184c110c6 0x9b406d8115048a 0x140cc8247012a 0x6e452781d6803b) (w 0x36c08a801d0386 0x91c04a82e304da 0x10ec00281990ffa 0xdc0518061001e)) (q (w 0x2e03a803d0016 0x1ac0a2817d0151 0xdc00080750016 0x272005c005007a) (w 0x140fb81b1009a 0x58409b82ce801f 0x76002825501a2 0x10ec3f281450f49)))))) (q (q (q (q (q (w 0xf401b800b003a 0x91c171400b800a 0x112c42581890412 0x66403c81d51306) (w 0xdc000800b007a 0x78422c4031800a 0x42e2800b0146 0x1260188383006e)) (q (w 0x1361c185c50a49 0x12a41098085012d 0x32e437480650632 0x1c0c06c82a507aa) (w 0x214c0bd81850126 0x13442580050002 0x1b5c33e89530ede 0x136000885317fa))) (q (q (w 0x12402681ef009d 0xdc00080a30062 0xc6002800b007a 0xd418280030411) (w 0xdc0cc800b0062 0x2e74466400b800a 0x5b40da8715065a 0x16bc0a28713110e)) (q (w 0x141238199048a 0x28c0a3802b0e52 0x1f92015c00b006e 0x9142d78a4302fa) (w 0x741428743048e 0x51401582970332 0x7600280370016 0x8240cc83050069)))) (q (q (q (w 0x7439383c7052e 0x28c01b80010016 0x10fc449400b800a 0x2c498401d8016) (w 0x51404d402b8846 0x10fc015801d0016 0x2c21f8099000a 0x59c67f8686803b)) (q (w 0x1dec12a81c5026e 0x2dc238847d0fde 0xe4422887b0a6e 0xae0028063111a) (w 0x1c52583190105 0xa9437488a30292 0x1c3400d80d9000a 0x11a446181850ef6))) (q (q (w 0x29c0e187ef042e 0x2194031802b095a 0x215405187350312 0x140058893003a) (w 0x28c01c8524800f 0x388a015c00b003a 0x2254015886505ba 0x224c0518735000e)) (q (w 0x11c002800b100e 0x2c05188930072 0x1040eb4007803a 0x5ac011400b8352) (w 0x7402b8809008a 0x1c19180a30e6e 0x1ccc69d81568057 0x259417c87391782))))) (q (q (q (q (w 0x5c396822f089a 0x1c00e801f0146 0x86c02a40318056 0x7140b0820702ce) (w 0x14117819904aa 0x2fb44f287f8806b 0x5c41e88390fc2 0x17b40be8032806f)) (q (w 0x1ff412382c28067 0xcc42e87e5016e 0xc242288035006e 0x6641178bc1028a) (w 0x7c01880170146 0xac003844d003a 0x5f43ae401d800a 0x14117814512ca))) (q (q (w 0x1c0158031003a 0x21a4305808a8063 0xac00e844d0062 0x443fe4007800e) (w 0x1407987268023 0x74220819e803b 0x1234172402b800e 0xc600281a50196)) (q (w 0x62c093811f0e19 0xbbc2dc80b901be 0x16e4403403588e6 0x1c0698265006a) (w 0x1c0cf80050332 0x113c0cf40358056 0x108c003803505f2 0x73c0cf402b8056)))) (q (q (q (w 0xae00280070056 0x70c1338301097d 0x140cc80070bb6 0x223469d887a806b) (w 0xd40088295108a 0x3cc10e82570062 0x113c175826d04b2 0x73c22981990882)) (q (w 0x1400385db01a6 0xae003802b033e 0xc66a684d104c5 0x117a01bc5b9000d) (w 0x124424980250062 0x23a018c00501a6 0x364118849d0632 0x1ba01ec0050916))) (q (q (w 0x22540bb877b0062 0x113c10e85b9100e 0x1c0e781990882 0x1c0cf80050056) (w 0xc600281528057 0x12b413380351ad5 0x3640cc80070bb6 0x6240154035800a)) (q (w 0x272022c03710ca 0x1402085e503e6 0x201c018809a8083 0x6640158865008a) (w 0x10ec022c005006e 0x12601b8855008f 0x74a009c0050025 0x6fc18481db1a4e))))))))) (q (q (q (q (q (q (q (w 0x140cc8013034a 0x225401d877a809b 0xee17382ef05da 0x36404a898b0209) (w 0x269c129404f800a 0x6c027824304f2 0x614386811700ce 0x12400280e7108a)) (q (w 0x93401d802b0072 0xdc02281a50332 0x2bc1c34055800a 0x2c5c36e868d0bba) (w 0x6cc02084e106c2 0x13c2c682b5058e 0x6c0bd870d1832 0x11ec23c877b030a))) (q (q (w 0xd1c05c88c308e2 0x3411a8533112a 0x15443d84ad04ce 0x1c0d2824d0076) (w 0x66408b82730012 0x1240738845110a 0x127c01580370072 0xf2004c005008a)) (q (w 0x2dc44a80251a32 0x6c386803510f6 0x45c004818500ce 0xdc01c8049108a) (w 0x9a004c0450056 0x85c0d083bb149e 0x176c25681c304ce 0x140cc8013000e)))) (q (q (q (w 0x6d408f81d0801b 0x5e4266870d0352 0x3415b887b06ca 0x1340098759111a) (w 0x12400488070062 0x66401b8039108a 0x82004c0050056 0x1a3412781b5023e)) (q (w 0x2154073806d06ca 0xadc0cc8013008e 0x21ec01c8845111a 0xa4c403804d001a) (w 0x140158009052e 0x1430e808c801b 0x5e40be870d10ca 0xc43ac800d112a))) (q (q (w 0xa5c14988070332 0x26002802b0012 0x74c184802f0229 0x4c4085400d83b6) (w 0x6e0b981d303ae 0x4c0d281bf0019 0x742006c0050332 0x4e411d810b00fa)) (q (w 0x140b981c50332 0x2400187ee8043 0x20b2001c005006e 0x4dc0cc80210026) (w 0x201c00487ef04aa 0xe00280370006 0x10fc00140099812 0xd644b784bc8043))))) (q (q (q (q (w 0x1c2ed84a105d6 0x6244254007800a 0x240108003089a 0xcac13480d68013) (w 0x8ec03e80d68043 0x454161802584d2 0x8bc00987fb0612 0x140018199087e)) (q (w 0x3c00340098012 0x4d409f80d9058e 0x664009811508aa 0x14001822f0612) (w 0x9c40fb80d6801f 0x3a013c005058e 0x8bc0cc82c3089a 0x1c7a007c0050006))) (q (q (w 0x3c0018455001a 0x5ac69d804a8057 0x1154228871f0e4a 0xac6068003047e) (w 0xae00780030012 0x454161802713d5 0x66400680130612 0xc288802b001e)) (q (w 0x54c0384027800a 0x664015800f0ff2 0xbe002800308a2 0xd6402816b1121) (w 0xf9c266800b0085 0xd94019803509de 0x39c0078017005e 0x2cc22880090056)))) (q (q (q (w 0x9c161800701b2 0x140018199045e 0x2c019805e8017 0xb0c00380d90116) (w 0x5c0cc822f08a2 0x24015800f0006 0xa005c005004e 0x943fe402f88a2)) (q (w 0xb0c184844d022a 0xc0cc822f0026 0x3c0058025800a 0x2c00687da8017) (w 0x5ac3f9400d801e 0x1fb401787e11a76 0x5c3f48009001a 0xc007800b0fb6))) (q (q (w 0x26001800b0902 0x714009801b0229 0x1412a81370332 0x24005c003045e) (w 0x7414987e28013 0x360048003087e 0x22c4f680050041 0x454013800701b2)) (q (w 0x8bc00982c30612 0x1401580030332 0x3422681fe800f 0x9400380090006) (w 0x912001c00b000e 0x1412c4007800a 0x2e002829c8013 0x362006c00504d9)))))) (q (q (q (q (q (w 0x14063400f800a 0x7600280da8037 0x95a010c00504a9 0x141234025800a) (w 0xae00282c0804f 0xeba017c00502cd 0x1404f4035800a 0xe60028328806f)) (q (w 0xd8a01dc0050671 0x14050403d800a 0x10e002838c8083 0xffa022c00507a9) (w 0x146514047800a 0x12e00280768093 0x512026c00508fd 0x14244404f800a))) (q (q (w 0x15e00281c680ab 0x9ea02fc005029d 0x1409e4061800a 0x196002833a80c7) (w 0x73a033c0050111 0x140cb406b800a 0x1c6002822280db 0x30a03ac005019d)) (q (w 0x140684077800a 0x1f600282a680f3 0xc6a041c005063d 0x19c0054005800a) (w 0x21619188928017 0xaf403fc07f10c9 0x110425240898e52 0x8b4034408b8006)))) (q (q (q (w 0x2ea2034c0030116 0x236001808b8b72 0x44c001820b0935 0x24e0c48068811f) (w 0x24c3ff85bb100d 0x24e001869d0006 0x10602a80410229 0x25600d801d0229)) (q (w 0x2600e806d0011 0x6bc0b9802f0081 0x8403b8cc10512 0x6c0818056812f) (w 0x8403c8009022a 0x15e0338c548037 0x454006c06d0019 0x1e403e804080db))) (q (q (w 0x16ec04140418042 0x23a03cc0030642 0x15a03ec0030082 0x1ec0388631037e) (w 0x15e01c875b0062 0x233403dc07101b9 0xbfc1968521060e 0xc0c386ef036a)) (q (w 0x23c032806c811f 0x15402b804f0396 0x3201cc0410072 0xe2006c115003a) (w 0x1f42f6843d02fa 0x762dc809300f2 0x32005c00f0015 0x74107400d80aa))))) (q (q (q (q (w 0x76001822d0006 0x13c00e80031779 0x1ac0be87348073 0xe43ac809310ca) (w 0xe621f801d803a 0xc42685bf003d 0x35200ec01d0072 0xe600188710002)) (q (w 0x7402780010255 0xe42df804180c2 0x1e3c0434039803a 0xe467385b90846) (w 0xc54b4057803a 0x166402c40658002 0x13400685e900a6 0x32026c211005e))) (q (q (w 0xbe0d78173005e 0x1360f485d10099 0x25420983950841 0x7dc02c80530032) (w 0xbc22c8211009a 0x223444987ef00ee 0x45c02b842300ca 0x16e400cc01d0072)) (q (w 0x6600180191752 0xe603081631819 0x1360b181891011 0xe402681891009) (w 0x115437040398032 0x13601c80190006 0x74026878f1a8d 0xa0a026c0030072)))) (q (q (q (w 0x37c0d7842d1a0a 0x8402383650076 0x17b443587e71076 0x11cc2df8003001e) (w 0x1d42007c451002e 0x3c2df80030306 0x64001801d1a8e 0x2022007c04d0072)) (q (w 0x1cd200cc8070002 0x12dc449403984de 0x742118063008f 0x1164007838302be) (w 0x74007806b0846 0x2792026c0030116 0x77c03d4053824a 0x15540df81251376))) (q (q (w 0x5c13980530d72 0x14e001862d047e 0x1401081430c05 0x8fc606808300a6) (w 0x10ac035832108e6 0x13c01940058006 0xe0c00b829b111e 0x13400e80050856)) (q (w 0xc1e24005801e 0x3c02680050536 0xbc03b805e800b 0x640c48040801f) (w 0x10744394019803a 0x62017c00310e2 0xc02e4019811a 0xc00b886b1a76))))))) (q (q (q (q (q (w 0x7469d88da8067 0x5c0aa80050b8a 0x4622880108083 0x42020c0410031) (w 0x15f400e80410312 0x4600c8017000a 0x5c0ab8d3b02a9 0xce2df80328033)) (q (w 0x11c000804f0135 0x1ac00e84230072 0x88402540418022 0xd840e8832f007e) (w 0x6d418c810f0352 0x1c040a884770232 0x154228803d1076 0xab40138623001a))) (q (q (w 0x11cc2118d3b030e 0x64139806b0afa 0x13c2a240198006 0x5c035801910fa) (w 0x114400787e08033 0x3c3f440238046 0x640118d3b10fa 0x108c2f68041002e)) (q (w 0x44002857d003a 0xcc001808b001f 0x16002801d001e 0x114007c2bd0269) (w 0x7404088650c3e 0x1ff2008c00510ce 0x219443180110536 0x46002801d0102)))) (q (q (q (w 0x74433804f001d 0x384320400f800a 0x1a4c4d2839b047a 0x11e435b80910052) (w 0x4ec1b2800d08f6 0x9c22888390a6e 0x155c273800f0ffa 0x219400b885d0022)) (q (w 0xbe442d808110ce 0x217c40a801d0846 0x216c2df8003000a 0x1134002c003000a) (w 0x12007c871001b 0x113c00240118876 0x6667f8096802f 0x44426801f0521))) (q (q (w 0x4442685bf0006 0x16ec01740118006 0x17140088423003b 0xc007801f8b72) (w 0x142268190801f 0xc00f80110846 0x2142df800e8047 0x7c002849f0046)) (q (w 0x8e2df8084801f 0x42014c01f1751 0x2400c877b1642 0xe400a800f0042) (w 0x1424f8085002e 0xc0148011003e 0xd440394005801a 0x36002800310e2))))) (q (q (q (q (w 0x1bc044400f8b76 0xe4000844f009e 0x6002806100d2 0x421d818900fd) (w 0x46002800f10aa 0x4421180a51b11 0x400787ef1126 0x600685bf0006)) (q (w 0x3608a80351419 0x4190801b0039 0x8418a80508023 0x3604a800c802b) (w 0xaa008c5b90021 0xb418780710502 0x340b982870506 0x5401080090076))) (q (q (w 0x13142578001112a 0xc00280110642 0x16c14080748013 0xb4140400d81e2) (w 0x840098007022a 0x1c4006801b1436 0xa1c141830f062e 0x4444a887b036e)) (q (w 0xc8400480010042 0x2622a8001800a 0x36226804f0269 0xc00482010002) (w 0xc8a008c1890013 0x2408b8011001a 0x4408640098002 0x600180090002)))) (q (q (q (w 0xc0028ac71129 0x2401b88928013 0x21c42df8001100e 0x9fa004c003001e) (w 0x19c01885af00e2 0x13c077400d8016 0x4004880908aa 0x43fe87ff0b7e)) (q (w 0x3e004844d0006 0x9c00385af0085 0x2400088e7112e 0x16fc00281c1001e) (w 0x1e001800510ea 0x32008c037001d 0x3c30b800b004a 0xaec42d400b8012))) (q (q (w 0x1c005800905e6 0x16fc02440038006 0x14007806b0002 0x2c00881408003) (w 0x16fc00380030002 0x4400180230006 0x113400480070b8a 0x12)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h20 h44 h58 h64 h81 h92 h106 h108 h110 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2722803 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4072,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2055,(R Z3258 u123 123)⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,Z1384,Z2412,Z3613⟩,⟨Z551,Z1584,Z2675,Z3906⟩,⟨(R u16 Z792 16),Z1817,Z2869,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4092,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3302⟩,⟨(R u65 Z434 65),Z1447,(R u16 Z2444 16),Z3721⟩,⟨(R u16 Z582 16),Z1606,Z2694,Z3926⟩,⟨Z929,(R u101 Z1891 101),Z2907,(R Z4018 u20 20)⟩⟩,⟨⟨⟨Z141,Z4109,Z141,Z141⟩,Z1220,(R u108 (R u106 Z2253 106) 108),Z3327⟩,⟨(R u106 Z489 106),Z1527,(R Z2592 u122 122),Z3821⟩,⟨Z703,(R u101 (R u65 Z1698 65) 101),Z2792,Z3944⟩,⟨(R Z983 u81 81),(R Z1957 u110 110),(R u58 (R u57 Z2953 57) 58),Z4035⟩⟩,⟨⟨⟨Z186,Z4136,Z186,Z186⟩,(R Z1282 u81 81),(R u101 Z2322 101),Z3519⟩,⟨Z516,Z1547,(R Z2645 u123 123),Z3880⟩,⟨(R Z773 u80 80),Z1765,Z2837,(R Z3963 u20 20)⟩,⟨(R u85 Z1062 85),Z2017,Z3199,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2060,(R Z3263 u123 123)⟩,⟨⟨Z346,Z4159,Z346,Z346⟩,(R (R Z1392 u92 92) u123 123),Z2417,Z3632⟩,⟨Z557,Z1588,Z2679,Z3913⟩,⟨(R u16 Z796 16),(R Z1842 u44 44),(R Z2884 u64 64),Z3990⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,Z1182,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3306⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R u108 Z2478 108),Z3756⟩,⟨Z618,Z1641,(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨Z936,(R u101 Z1898 101),Z2911,(R Z4022 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4113,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1224,(R u108 Z2259 108),Z3339⟩,⟨Z496,Z1533,(R (R Z2615 u49 49) u59 59),Z3829⟩,⟨(R (R Z720 u80 80) u110 110),Z1724,Z2797,Z3948⟩,⟨Z1018,Z1983,(R u108 Z3095 108),Z4040⟩⟩,⟨⟨⟨Z192,Z4140,Z192,Z192⟩,(R (R Z1336 u92 92) u122 122),Z2343,Z3540⟩,⟨Z528,Z1557,Z2649,Z3885⟩,⟨(R u16 Z778 16),Z1785,Z2841,Z3967⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2029,(R (R Z3209 u110 110) u122 122),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1154,(R u121 (R u106 Z2096 106) 121),Z3294⟩,⟨⟨(R Z400 u80 80),Z4164,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1398,Z2424,Z3656⟩,⟨Z562,Z1595,Z2684,Z3917⟩,⟨Z920,(R u108 Z1853 108),Z2889,Z4001⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1203 u20 20),(R u108 Z2201 108),Z3311⟩,⟨Z455,(R u85 Z1493 85),Z2541,Z3784⟩,⟨Z650,(R (R Z1655 u80 80) u92 92),(R u101 (R u85 Z2746 85) 101),Z3935⟩,⟨Z968,(R u37 Z1907 37),(R u121 Z2942 121),(R Z4027 u20 20)⟩⟩,⟨⟨⟨Z175,Z4128,Z175,Z175⟩,Z1228,(R u108 (R u106 Z2263 106) 108),Z3412⟩,⟨(R u106 Z500 106),Z1539,(R (R Z2620 u49 49) u59 59),Z3861⟩,⟨Z724,Z1750,Z2803,Z3953⟩,⟨(R Z1036 u92 92),(R u101 Z1988 101),(R u121 Z3138 121),Z4045⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,(R (R Z1340 u92 92) u122 122),Z2382,Z3569⟩,⟨Z541,Z1562,Z2655,Z3897⟩,⟨(R u16 Z784 16),Z1801,Z2851,Z3972⟩,⟨(R u85 Z1103 85),Z2045,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4087,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R u108 (R u106 Z2145 106) 108),Z3298⟩,⟨(R Z405 u80 80),Z1406,Z2428,Z3670⟩,⟨(R u16 Z570 16),Z1599,Z2689,(R Z3922 u20 20)⟩,⟨Z924,Z1867,Z2900,Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4105,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1216,(R Z2222 u123 123),Z3317⟩,⟨Z473,Z1503,Z2586,Z3792⟩,⟨(R Z668 u69 69),Z1659,Z2766,Z3939⟩,⟨Z972,(R u101 Z1935 101),(R u58 (R u57 Z2947 57) 58),(R Z4031 u20 20)⟩⟩,⟨⟨⟨Z180,Z4132,Z180,Z180⟩,(R u121 Z1271 121),(R u108 Z2274 108),Z3500⟩,⟨(R u106 Z504 106),Z1543,Z2639,Z3866⟩,⟨Z766,(R u106 Z1755 106),Z2814,Z3958⟩,⟨(R Z1040 u92 92),(R u101 Z1998 101),Z3155,Z4049⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4150,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1364 u25 25) u59 59),Z2394,Z3577⟩,⟨Z545,Z1572,Z2664,Z3902⟩,⟨(R u16 Z788 16),Z1811,Z2856,Z3977⟩,⟨(R u85 Z1108 85),Z2051,Z3246,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2056,(R Z3259 u123 123)⟩,⟨⟨Z336,Z4155,Z336,Z336⟩,(R (R Z1389 u92 92) u123 123),Z2414,Z3614⟩,⟨Z554,Z1585,Z2676,Z3908⟩,⟨(R u16 Z793 16),Z1818,(R Z2880 u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4093,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),Z2170,Z3303⟩,⟨(R u65 Z437 65),(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3722⟩,⟨(R Z589 u44 44),(R Z1628 u64 64),Z2696,Z3927⟩,⟨(R Z930 u81 81),(R u101 Z1894 101),Z2908,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z150,Z4110,Z150,Z150⟩,Z1221,(R u108 Z2254 108),Z3328⟩,⟨Z491,Z1529,(R Z2593 u122 122),Z3823⟩,⟨Z714,(R u101 (R u65 Z1703 65) 101),Z2793,Z3945⟩,⟨(R Z985 u81 81),Z1958,(R u58 (R u57 Z2955 57) 58),Z4036⟩⟩,⟨⟨⟨Z187,Z4137,Z187,Z187⟩,Z1288,(R Z2325 u110 110),Z3522⟩,⟨Z518,Z1548,(R Z2646 u123 123),Z3881⟩,⟨(R Z774 u80 80),Z1770,Z2838,Z3964⟩,⟨(R u85 Z1066 85),Z2023,(R (R Z3205 u110 110) u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),Z2062,Z3291⟩,⟨⟨(R Z347 u69 69),Z4161,(R Z347 u69 69),(R Z347 u69 69)⟩,(R Z1393 u123 123),Z2418,Z3645⟩,⟨Z558,Z1589,Z2680,Z3914⟩,⟨(R u16 Z797 16),(R Z1843 u44 44),(R Z2885 u64 64),Z3993⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4097,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1191,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3307⟩,⟨(R u65 Z447 65),(R u85 Z1487 85),(R (R Z2485 u80 80) u110 110),Z3758⟩,⟨Z645,Z1647,(R u101 (R u85 Z2736 85) 101),Z3932⟩,⟨Z954,(R u101 Z1901 101),(R u121 Z2939 121),(R Z4024 u20 20)⟩⟩,⟨⟨⟨Z172,Z4124,Z172,Z172⟩,Z1225,(R u108 (R u106 Z2260 106) 108),Z3341⟩,⟨Z497,Z1536,(R (R Z2616 u49 49) u59 59),Z3830⟩,⟨(R (R Z721 u80 80) u110 110),Z1728,Z2798,Z3949⟩,⟨Z1021,(R u101 Z1985 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4041⟩⟩,⟨⟨⟨Z193,Z4141,Z193,Z193⟩,(R (R Z1337 u92 92) u122 122),Z2344,Z3546⟩,⟨Z531,Z1558,Z2650,Z3886⟩,⟨(R u16 Z780 16),Z1788,Z2842,Z3968⟩,⟨Z1076,Z2030,(R (R Z3210 u110 110) u122 122),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u121 (R u106 Z2100 106) 121),Z3295⟩,⟨⟨(R Z401 u80 80),Z4165,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1400,Z2425,Z3658⟩,⟨Z563,Z1596,Z2685,Z3918⟩,⟨Z921,(R u108 Z1858 108),Z2893,Z4003⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4101,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1213,(R u108 Z2203 108),Z3314⟩,⟨Z459,Z1496,Z2574,Z3787⟩,⟨Z656,(R Z1656 u80 80),Z2753,Z3936⟩,⟨Z969,(R u37 Z1911 37),(R u121 Z2943 121),(R Z4028 u20 20)⟩⟩,⟨⟨⟨Z177,Z4129,Z177,Z177⟩,Z1232,(R u108 (R u106 Z2264 106) 108),Z3432⟩,⟨(R u106 Z501 106),Z1540,Z2627,Z3862⟩,⟨Z761,(R u106 Z1752 106),Z2804,Z3954⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),(R u121 Z3143 121),Z4046⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,Z1341,Z2388,Z3570⟩,⟨Z542,Z1563,Z2658,Z3898⟩,⟨(R u16 Z785 16),Z1808,Z2852,Z3973⟩,⟨(R u85 Z1104 85),Z2046,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u108 (R u106 Z2147 106) 108),Z3299⟩,⟨Z406,Z1407,Z2429,Z3680⟩,⟨(R u16 Z571 16),Z1600,Z2691,Z3923⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z2901,Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4106,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1217,(R u108 (R u106 Z2250 106) 108),Z3318⟩,⟨(R Z481 u42 42),Z1511,(R Z2588 u122 122),Z3795⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2778,Z3940⟩,⟨Z980,(R u101 Z1937 101),(R u58 (R u57 Z2948 57) 58),(R Z4032 u20 20)⟩⟩,⟨⟨⟨Z181,Z4133,Z181,Z181⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3501⟩,⟨(R u106 Z505 106),Z1544,(R Z2641 u123 123),Z3868⟩,⟨Z767,(R u106 Z1756 106),Z2815,Z3959⟩,⟨(R Z1041 u92 92),(R u101 Z2000 101),Z3158,Z4050⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4151,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1365 u25 25) u59 59),Z2399,Z3578⟩,⟨Z546,Z1580,(R Z2669 u20 20),Z3903⟩,⟨(R u16 Z789 16),Z1812,Z2858,Z3978⟩,⟨(R u85 Z1109 85),Z2052,Z3247,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4075,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1129,Z2057,(R Z3260 u123 123)⟩,⟨⟨Z343,Z4156,Z343,Z343⟩,(R (R Z1390 u92 92) u123 123),Z2415,Z3619⟩,⟨Z555,Z1586,Z2677,Z3909⟩,⟨(R u16 Z794 16),(R Z1839 u44 44),(R Z2881 u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2188,Z3304⟩,⟨(R u65 Z440 65),(R u85 Z1478 85),(R u108 Z2467 108),Z3724⟩,⟨(R u108 Z600 108),Z1634,Z2699,Z3928⟩,⟨(R Z932 u81 81),(R u101 Z1895 101),Z2909,(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z156,Z4111,Z156,Z156⟩,Z1222,(R u108 Z2255 108),Z3333⟩,⟨(R u106 Z492 106),Z1530,Z2594,Z3826⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1704 65) 101),Z2794,Z3946⟩,⟨(R Z988 u81 81),(R u37 Z1970 37),Z3052,Z4037⟩⟩,⟨⟨⟨Z189,Z4138,Z189,Z189⟩,(R Z1309 u25 25),Z2332,Z3524⟩,⟨Z519,Z1550,Z2647,Z3883⟩,⟨(R Z775 u80 80),Z1773,Z2839,Z3965⟩,⟨(R u85 Z1068 85),Z2025,(R Z3206 u122 122),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1142 21),Z2063,Z3292⟩,⟨⟨(R Z349 u69 69),Z4162,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1395,Z2420,Z3652⟩,⟨Z560,Z1591,Z2682,Z3915⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1844 u44 44),Z2887,Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4098,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1197,(R (R Z2195 u44 44) u59 59),Z3308⟩,⟨(R u65 Z449 65),(R u85 Z1488 85),(R u121 Z2516 121),Z3762⟩,⟨Z647,(R (R Z1653 u80 80) u92 92),(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨(R Z959 u20 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121),(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z173,Z4125,Z173,Z173⟩,Z1226,(R u108 (R u106 Z2261 106) 108),Z3352⟩,⟨(R u106 Z498 106),Z1537,(R (R Z2618 u49 49) u59 59),Z3854⟩,⟨(R Z722 u110 110),(R Z1737 u42 42),Z2799,Z3951⟩,⟨Z1028,(R u101 Z1986 101),(R u121 Z3132 121),Z4042⟩⟩,⟨⟨⟨Z284,Z4143,Z284,Z284⟩,(R (R Z1338 u92 92) u122 122),Z2345,Z3547⟩,⟨Z532,Z1559,Z2652,Z3895⟩,⟨(R u16 Z781 16),Z1797,Z2849,Z3969⟩,⟨(R u21 Z1078 21),Z2043,Z3211,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4085,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),(R u121 Z2102 121),Z3296⟩,⟨⟨(R Z403 u80 80),Z4166,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1401,Z2426,Z3661⟩,⟨Z564,Z1597,Z2686,Z3919⟩,⟨Z922,(R u108 Z1859 108),Z2894,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u108 Z2205 108),Z3315⟩,⟨Z462,Z1500,Z2577,Z3789⟩,⟨Z657,(R (R Z1657 u80 80) u92 92),Z2764,Z3937⟩,⟨Z970,(R u101 Z1932 101),(R u121 Z2944 121),(R Z4029 u20 20)⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,(R u121 Z1265 121),(R u108 (R u106 Z2265 106) 108),Z3436⟩,⟨Z502,Z1541,Z2630,Z3863⟩,⟨Z762,(R u106 Z1753 106),Z2806,Z3956⟩,⟨Z1038,(R u101 Z1996 101),(R u121 Z3144 121),Z4047⟩⟩,⟨⟨⟨Z290,Z4147,Z290,Z290⟩,Z1346,Z2389,Z3572⟩,⟨Z543,Z1566,Z2659,(R Z3900 u20 20)⟩,⟨(R u16 Z786 16),Z1809,Z2854,Z3974⟩,⟨(R u85 Z1106 85),Z2047,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4089,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u106 Z2152 106),Z3300⟩,⟨(R u1 Z408 1),Z1410,Z2430,Z3716⟩,⟨(R u16 Z576 16),Z1601,Z2692,Z3924⟩,⟨Z926,(R u101 Z1889 101),Z2902,Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4107,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,(R u108 (R u106 Z2251 106) 108),Z3319⟩,⟨Z486,Z1514,(R Z2589 u122 122),Z3800⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),Z2790,Z3941⟩,⟨Z981,(R u101 Z1938 101),(R u58 (R u57 Z2950 57) 58),(R Z4033 u20 20)⟩⟩,⟨⟨⟨Z183,Z4134,Z183,Z183⟩,(R u121 Z1277 121),(R u101 Z2317 101),Z3505⟩,⟨Z506,Z1545,(R Z2642 u123 123),Z3873⟩,⟨(R Z771 u80 80),(R u106 Z1758 106),Z2824,Z3960⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R (R Z3182 u61 61) u64 64),Z4051⟩⟩,⟨⟨⟨Z331,Z4152,Z331,Z331⟩,(R Z1366 u59 59),Z2401,Z3579⟩,⟨Z547,Z1582,(R Z2671 u20 20),Z3904⟩,⟨(R u16 Z790 16),Z1813,Z2859,Z3979⟩,⟨(R u85 Z1110 85),Z2053,Z3251,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4076,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1131 21),Z2058,(R Z3262 u123 123)⟩,⟨⟨Z344,Z4157,Z344,Z344⟩,(R (R Z1391 u92 92) u123 123),Z2416,Z3620⟩,⟨Z556,Z1587,Z2678,Z3911⟩,⟨(R u16 Z795 16),(R Z1840 u44 44),(R Z2883 u64 64),Z3987⟩⟩,⟨⟨⟨Z87,Z4095,Z87,Z87⟩,Z1180,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3305⟩,⟨(R u65 Z441 65),(R u85 Z1481 85),Z2469,Z3742⟩,⟨(R (R Z612 u80 80) u92 92),Z1636,(R u37 (R u21 Z2710 21) 37),Z3930⟩,⟨(R Z934 u81 81),(R u101 Z1896 101),Z2910,(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,Z1223,(R u108 Z2256 108),Z3337⟩,⟨(R u106 Z495 106),Z1532,Z2613,Z3828⟩,⟨(R (R Z719 u80 80) u110 110),Z1712,Z2796,Z3947⟩,⟨Z1016,(R u37 Z1971 37),(R (R (R Z3077 u44 44) u59 59) u64 64),Z4038⟩⟩,⟨⟨⟨Z191,Z4139,Z191,Z191⟩,Z1331,Z2333,Z3525⟩,⟨Z522,Z1553,Z2648,Z3884⟩,⟨Z776,Z1774,Z2840,Z3966⟩,⟨(R u85 Z1073 85),Z2028,(R (R Z3207 u110 110) u122 122),Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4080,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1143 21),(R u121 (R u106 Z2093 106) 121),Z3293⟩,⟨⟨(R Z352 u69 69),Z4163,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1397,Z2421,Z3654⟩,⟨Z561,Z1592,Z2683,Z3916⟩,⟨Z883,(R u108 Z1846 108),Z2888,Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,(R (R Z2196 u41 41) u59 59),Z3309⟩,⟨(R u65 Z450 65),(R u85 Z1490 85),(R Z2537 u81 81),Z3763⟩,⟨Z648,(R Z1654 u92 92),(R u101 (R u85 Z2745 85) 101),Z3934⟩,⟨Z967,Z1905,(R u121 Z2941 121),(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z174,Z4126,Z174,Z174⟩,Z1227,(R u108 (R u106 Z2262 106) 108),Z3408⟩,⟨Z499,Z1538,(R Z2619 u59 59),Z3858⟩,⟨(R (R Z723 u80 80) u110 110),(R u106 Z1749 106),Z2802,Z3952⟩,⟨Z1031,(R u101 Z1987 101),(R u121 Z3137 121),Z4043⟩⟩,⟨⟨⟨Z285,Z4144,Z285,Z285⟩,(R Z1339 u122 122),(R Z2351 u42 42),Z3563⟩,⟨Z539,Z1560,Z2653,Z3896⟩,⟨(R u16 Z783 16),Z1798,Z2850,Z3971⟩,⟨(R u21 Z1080 21),Z2044,Z3231,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4086,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),(R u121 Z2106 121),Z3297⟩,⟨⟨(R Z404 u80 80),Z4167,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1404,Z2427,Z3668⟩,⟨Z565,Z1598,Z2688,Z3920⟩,⟨Z923,(R u108 Z1861 108),Z2899,Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4104,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,Z2214,Z3316⟩,⟨Z471,Z1501,Z2583,Z3791⟩,⟨(R Z665 u69 69),(R (R Z1658 u80 80) u92 92),Z2765,Z3938⟩,⟨Z971,(R u101 Z1934 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4030 u20 20)⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u121 Z1268 121),(R u108 Z2266 108),Z3439⟩,⟨(R u106 Z503 106),Z1542,Z2636,Z3864⟩,⟨Z763,Z1754,Z2811,Z3957⟩,⟨(R Z1039 u92 92),(R u101 Z1997 101),(R u121 Z3150 121),Z4048⟩⟩,⟨⟨⟨Z293,Z4149,Z293,Z293⟩,(R (R Z1363 u25 25) u59 59),Z2392,Z3575⟩,⟨Z544,Z1571,Z2661,Z3901⟩,⟨(R u16 Z787 16),Z1810,Z2855,Z3976⟩,⟨(R u85 Z1107 85),Z2050,(R (R Z3236 u59 59) u64 64),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4090,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R u108 (R u106 Z2158 106) 108),Z3301⟩,⟨(R (R Z429 u25 25) u41 41),Z1413,Z2435,Z3719⟩,⟨(R u16 Z577 16),Z1603,Z2693,Z3925⟩,⟨Z927,(R u101 Z1890 101),Z2906,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z139,Z4108,Z139,Z139⟩,Z1219,(R u108 (R u106 Z2252 106) 108),Z3325⟩,⟨Z488,Z1524,(R Z2591 u122 122),Z3816⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),Z2791,(R Z3943 u20 20)⟩,⟨Z982,(R u101 Z1941 101),(R u58 (R u57 Z2951 57) 58),Z4034⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u121 Z1280 121),(R u101 Z2320 101),Z3506⟩,⟨Z512,Z1546,(R Z2644 u123 123),Z3877⟩,⟨(R Z772 u80 80),Z1761,Z2829,Z3961⟩,⟨(R u85 Z1060 85),Z2011,Z3193,Z4052⟩⟩,⟨⟨⟨Z334,Z4153,Z334,Z334⟩,(R (R Z1367 u25 25) u59 59),Z2411,Z3602⟩,⟨Z550,Z1583,Z2674,Z3905⟩,⟨(R u16 Z791 16),Z1814,Z2866,Z3980⟩,⟨(R u85 Z1111 85),Z2054,Z3252,Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
