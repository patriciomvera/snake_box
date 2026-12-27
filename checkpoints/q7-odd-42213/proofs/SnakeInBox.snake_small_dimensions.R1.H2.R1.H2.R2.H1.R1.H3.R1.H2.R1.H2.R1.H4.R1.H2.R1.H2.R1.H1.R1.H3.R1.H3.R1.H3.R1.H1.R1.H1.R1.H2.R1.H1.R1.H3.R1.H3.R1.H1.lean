import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2721609 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683755) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819243183) (lf 119311441649815) (lf 3326251)) (node (lf 113811198828687) (lf 66524816023605) (lf 140202699514015) (lf 9664225296)) (node (lf 972865490711134356) (lf 1153027620231151792) (lf 69826572574823) (lf 1376291)) (node (lf 99517413531813) (lf 1695939) (lf 208915598770236) (lf 126456722931776))) (node (node (lf 11074183301) (lf 97318524493969) (lf 15101272265) (lf 3490121)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 129757741858980) (lf 12080840756)) (node (lf 10805813403) (lf 112713432342661) (lf 140203773255855) (lf 12215189558)) (node (lf 10847144907794593103878) (lf 7449731143) (lf 1153061708313116862) (lf 1925187))) (node (node (lf 1122313) (lf 12282405043) (lf 16980386011) (lf 3457383)) (node (lf 10537312389) (lf 69823350956063) (lf 1071983720075411622) (lf 86871887822876)) (node (lf 8191210140077751713934) (lf 127007486189767) (lf 1085498367919390896) (lf 105565196386356)) (node (lf 96768366002340) (lf 62127843385361) (lf 141304224555201) (lf 138551887888456))) (node (node (lf 110512261243017) (lf 34638441930791) (lf 69825498701911) (lf 3416479)) (node (lf 118207768879239) (lf 140200551833775) (lf 2056427) (lf 11275583518)) (node (lf 106113677910169) (lf 12101424440460528091144) (lf 827445) (lf 13087719478)) (node (lf 12685025453) (lf 1794259) (lf 3547567) (lf 139653010145376)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 972895731106496662) (lf 3359031)) (node (lf 7674566190327676371080) (lf 12819325083) (lf 193520556818512) (lf 123154966773776)) (node (lf 1269787) (lf 1153027620096835744) (lf 110620845065368920025317422) (lf 1597475)) (node (lf 125906229469349) (lf 1925339) (lf 16980484285) (lf 138551351017536))) (node (node (lf 1105927) (lf 132503030849681) (lf 14564270233) (lf 3424599)) (node (lf 86321931657363) (lf 106115557073053) (lf 1892455) (lf 1597592)) (node (lf 10537312397) (lf 15369609413) (lf 1974385) (lf 13423149128)) (node (lf 100616656707719) (lf 14966972615) (lf 141304359002337) (lf 16644595832))) (node (node (lf 92918464454791) (lf 12282388627) (lf 2072801) (lf 3342703)) (node (lf 1237015) (lf 106115691405471) (lf 66528037642343) (lf 100066027552796)) (node (lf 53328528793629) (lf 127007083520135) (lf 2056419) (lf 117659824472116)) (node (lf 96768365985928) (lf 114912858284177) (lf 141303419248833) (lf 126458199326806))) (node (node (lf 112711552868493) (lf 1396149973103861782) (lf 69825498701855) (lf 3383707)) (node (lf 118209782145171) (lf 9371810785588751483038) (lf 62129722662957) (lf 10603749406)) (node (lf 88521223381137) (lf 110514274869385) (lf 17181909208) (lf 125356540198966)) (node (lf 11611185293) (lf 14698569875) (lf 3211535) (lf 136354743648356)))) (node (node (node (lf 4630585349) (lf 8781505959783715618958) (lf 14564384969) (lf 3408193)) (node (lf 10134659219) (lf 1548349) (lf 193520556703776) (lf 131951059927056)) (node (lf 102815008792731) (lf 1614019) (lf 132507192058063) (lf 15301640227)) (node (lf 125905692565637) (lf 14027432133) (lf 210015244632126) (lf 14362001475))) (node (node (lf 13355786375) (lf 106114751766673) (lf 136904298930329) (lf 3375457)) (node (lf 10537312403) (lf 139100905971885) (lf 1612345848116068390) (lf 15302066276)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 13577312604388730732592) (lf 15436415078)) (node (lf 127005875298439) (lf 14966972559) (lf 141304358969537) (lf 17047249022))) (node (node (lf 84122371432581) (lf 11363464596172608667668) (lf 1679517) (lf 3252619)) (node (lf 10256777031044682629126) (lf 140200686117047) (lf 62129454227529) (lf 109961632350236)) (node (lf 35736342732817) (lf 127008023044231) (lf 1859763) (lf 12080472116)) (node (lf 1925293) (lf 114912724066449) (lf 3162371) (lf 138552827412566))) (node (node (lf 918828892453707908) (lf 104465887019174) (lf 140202833862871) (lf 3539327)) (node (lf 118209782145159) (lf 11806208975238511067168) (lf 139104396091565) (lf 123155906297886)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 17181909208) (lf 138550679928886)) (node (lf 1433647) (lf 1613973) (lf 3522847) (lf 131956831289446)))) (node (node (node (lf 11074084997) (lf 62126769446957) (lf 136904298930391) (lf 3547567)) (node (lf 12013723795) (lf 106115557187765) (lf 1053968771944571074) (lf 10470227996)) (node (lf 981886983818403986) (lf 1613893) (lf 132507191861423) (lf 16643981347)) (node (lf 1026919682631049348) (lf 1679557) (lf 140204578824383) (lf 15301640259))) (node (node (lf 11208417415) (lf 132503030800529) (lf 2056411) (lf 3514795)) (node (lf 99516071190661) (lf 35738356244535) (lf 130857387704518) (lf 16107372656)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 141303419347153) (lf 16644374648)) (node (lf 97318121824421) (lf 53331750395977) (lf 141304224751857) (lf 126457259802696))) (node (node (lf 110512261111941) (lf 99517749035156) (lf 53332690034775) (lf 3473785)) (node (lf 87421443301511) (lf 105015911309471) (lf 909419) (lf 136349911810076)) (node (lf 88521357631641) (lf 8486466157489704943750) (lf 991333) (lf 138550545711156)) (node (lf 128655344124076) (lf 132506252353681) (lf 3293443) (lf 15772418144))) (node (node (lf 113810124972175) (lf 855784546461073558) (lf 140202699612319) (lf 9663963152)) (node (lf 119307817394327) (lf 141300197744801) (lf 8855504637150434525356) (lf 131951999451166)) (node (lf 303139) (lf 972891882211803272) (lf 17114816731) (lf 109964048269376)) (node (lf 4228243495) (lf 188022797295686) (lf 3309863) (lf 16108052592))))) (node (node (node (node (node (lf 1106053) (lf 136355548954736) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 122609976533143) (lf 3211569)) (node (lf 927837191354310790) (lf 12819341499) (lf 9371954918371161194702) (lf 13087408144)) (node (lf 972861642219094152) (lf 1153027620231151776) (lf 62129856897103) (lf 12080021539)) (node (lf 95119098552453) (lf 1794255) (lf 17249050861) (lf 15772155968))) (node (node (lf 13221666949) (lf 132503030849705) (lf 16711950553) (lf 3195211)) (node (lf 1220629) (lf 106115557138605) (lf 125909249589412) (lf 12215058486)) (node (lf 10537361549) (lf 15369576645) (lf 8855513644349823500462) (lf 12886278208)) (node (lf 100617059377319) (lf 14027448519) (lf 1148555359906676926) (lf 16107044931))) (node (node (lf 40133315338245) (lf 12550840499) (lf 2072795) (lf 3211631)) (node (lf 12147990677) (lf 69823216705591) (lf 62129454243941) (lf 10469269532)) (node (lf 1318945) (lf 113812943986823) (lf 9445818464107209818288) (lf 12080144436)) (node (lf 792726454291169416) (lf 62128917192721) (lf 141303956250849) (lf 139651399532616))) (node (node (lf 7379382255801213173892) (lf 34638441930775) (lf 53332690001951) (lf 3473789)) (node (lf 118209782161559) (lf 140200551833759) (lf 1941613) (lf 98966650126366)) (node (lf 123705863954585) (lf 12101532526851584983048) (lf 2039929) (lf 109963377180726)) (node (lf 11879686285) (lf 1728659) (lf 3383707) (lf 126459138850916)))) (node (node (node (node (lf 1597575) (lf 139654620758136) (lf 1597575) (lf 1597575)) (lf 12819226767) (lf 999917878962077846) (lf 3424567)) (node (lf 7674638247921714299016) (lf 16845889723) (lf 193520556818464) (lf 125353990062096)) (node (lf 32437673631771) (lf 1597507) (lf 110621361578709332567638062) (lf 13422362659)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 1153060609606910140) (lf 139650862661696))) (node (node (lf 2617434119) (lf 106114751766697) (lf 16711884953) (lf 3473751)) (node (lf 99516071190675) (lf 139101174472877) (lf 61029808136231) (lf 13423018056)) (node (lf 12684861581) (lf 13758931077) (lf 62129856716849) (lf 14362673238)) (node (lf 127005875314855) (lf 16040714439) (lf 141304359002305) (lf 16912449603))) (node (node (lf 92919001325703) (lf 12550824083) (lf 1843357) (lf 3375473)) (node (lf 47832446984211) (lf 140200686117051) (lf 62129454243913) (lf 105563585773596)) (node (lf 35736342749201) (lf 127008023109831) (lf 2056403) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 132505178595473) (lf 9482770506746634698944) (lf 15772336214))) (node (node (lf 112711552835717) (lf 1396146674501730326) (lf 69825364418639) (lf 3441023)) (node (lf 100615985488007) (lf 1581121) (lf 139104396091621) (lf 13087522846)) (node (lf 106113677893785) (lf 114912455614601) (lf 2097401) (lf 126456051843126)) (node (lf 15906218149) (lf 14161584277) (lf 3522833) (lf 138553766936676)))) (node (node (node (lf 2483134469) (lf 1450033) (lf 16711885015) (lf 3440961)) (node (lf 10403094675) (lf 35738222026781) (lf 17248821409) (lf 136349106503696)) (node (lf 102815008776339) (lf 1630403) (lf 132507192058031) (lf 15435874339)) (node (lf 125906229436549) (lf 1712333) (lf 210015244501054) (lf 14362894422))) (node (node (lf 10134610055) (lf 132504104607917) (lf 136903761928345) (lf 3440993)) (node (lf 12147925139) (lf 139100905971869) (lf 13208364209916567142438) (lf 15436284006)) (node (lf 86441664369572614550765582) (lf 47834058006599) (lf 141303419363565) (lf 1376363)) (node (lf 819750800968704134) (lf 16040714383) (lf 141304358904033) (lf 117661166649416))) (node (node (lf 92918464454789) (lf 103915996881045) (lf 2072733) (lf 3375481)) (node (lf 87421443301523) (lf 106115691307167) (lf 66527500738633) (lf 123155772080156)) (node (lf 53328528777233) (lf 8486466157489772093634) (lf 1728691) (lf 15772057652)) (node (lf 1532079) (lf 132505178579089) (lf 3187075) (lf 139652339056726))) (node (node (lf 9961593105863934074886) (lf 104465887019158) (lf 140202833862815) (lf 10201726992)) (node (lf 7895918115861830975622) (lf 11806208974138999439392) (lf 132507057627309) (lf 125354929586206)) (node (lf 8264866511433774596240) (lf 936859236700815496) (lf 17114833147) (lf 139650191573046)) (node (lf 3288719399) (lf 118761350267028) (lf 3227941) (lf 136354877866086)))) (node (node (node (lf 13221568645) (lf 62126769446929) (lf 123709622509721) (lf 3227975)) (node (lf 14161207443) (lf 106115557187741) (lf 1876069) (lf 10604445726)) (node (lf 981886983952621714) (lf 55530236715013) (lf 140203773452495) (lf 16912449571)) (node (lf 1368103) (lf 1941709) (lf 1153061709118554334) (lf 15302418532))) (node (node (lf 13355901063) (lf 132504104607889) (lf 1794203) (lf 3539297)) (node (lf 10268876933) (lf 35738356211759) (lf 130857387704486) (lf 16644243576)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 132507057660081) (lf 16912810108)) (node (lf 92919941079177) (lf 62128917192781) (lf 141304224751841) (lf 13422649416))) (node (node (lf 92919001391241) (lf 846776247694688404) (lf 69825498701915) (lf 3506553)) (node (lf 100615985504407) (lf 140200551866551) (lf 1941739) (lf 138548935098396)) (node (lf 88521357631633) (lf 1646665) (lf 991285) (lf 139650057355316)) (node (lf 1417261) (lf 8855446076609906966728) (lf 3350935) (lf 131956428636256))) (node (node (lf 113811198713999) (lf 35737953558581) (lf 140202699579599) (lf 11275468816)) (node (lf 119307280507017) (lf 106115557105825) (lf 9298240007368015970476) (lf 136350046027806)) (node (lf 319523) (lf 12175328519692063703106) (lf 17114816699) (lf 117660629778496)) (node (lf 7449468967) (lf 188022797295638) (lf 3195179) (lf 16643981419))))) (node (node (node (node (node (lf 1204357) (lf 138554572243056) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 999917878962176198) (lf 3391797)) (node (lf 82209907429036952849072136) (lf 12685107355) (lf 8265145767599913156766) (lf 109960827043856)) (node (lf 972865490711134344) (lf 9445602264933595480224) (lf 69826572574799) (lf 12214255651)) (node (lf 125905692598437) (lf 1925327) (lf 141304224653501) (lf 131954281152576))) (node (node (lf 13221798021) (lf 106114751783057) (lf 15101272217) (lf 3293515)) (node (lf 29139004465171) (lf 106115557138589) (lf 1062975421309026468) (lf 12886147136)) (node (lf 12684861595) (lf 13490495621) (lf 9372026984762365821102) (lf 1376323)) (node (lf 96218610196615) (lf 14966989007) (lf 141304359002361) (lf 16107724912))) (node (node (lf 1188959098322862084) (lf 12148170899) (lf 1794205) (lf 3244399)) (node (lf 12147925125) (lf 69823216672799) (lf 66527500755045) (lf 11275567132)) (node (lf 18144022470673) (lf 127008023060679) (lf 1153054011731607728) (lf 13087703092)) (node (lf 92919873962120) (lf 123709085573321) (lf 141303956250817) (lf 123159664394326))) (node (node (lf 86321394720901) (lf 31339772698647) (lf 69825498701903) (lf 3506557)) (node (lf 100615985488019) (lf 140200551768223) (lf 68727060930661) (lf 100066161770526)) (node (lf 106113677910161) (lf 12101532530700077023240) (lf 8121032761) (lf 117659958689846)) (node (lf 15906250925) (lf 14698602707) (lf 3178761) (lf 15772450916)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 16040583343) (lf 999917328870719638) (lf 3522871)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 1585320401457250336) (lf 126453501706256)) (node (lf 50029859676187) (lf 565315) (lf 110621361574202983892762670) (lf 14362001443)) (node (lf 99517413499013) (lf 1679437) (lf 2089087) (lf 13422362691))) (node (node (lf 10134560903) (lf 97318390276241) (lf 136904298930377) (lf 3539287)) (node (lf 10268876947) (lf 139101174472861) (lf 1612349146718330950) (lf 14362542166)) (node (lf 6936696433977169445004) (lf 15369543813) (lf 13577312605488510992464) (lf 15033761888)) (node (lf 127004935774343) (lf 13893165199) (lf 141304358969585) (lf 16913031292))) (node (node (lf 110511187370119) (lf 837769598330101906) (lf 16980385997) (lf 3457393)) (node (lf 47832447049751) (lf 106115691372719) (lf 66527500755017) (lf 10469531676)) (node (lf 53328528793617) (lf 118211393151111) (lf 2056371) (lf 125356405981236)) (node (lf 1433773) (lf 123709085556937) (lf 9482770504547611443392) (lf 131955757547606))) (node (node (lf 918828891648401540) (lf 1396149973036613654) (lf 69825364418591) (lf 3473791)) (node (lf 118208171532423) (lf 11806208975238779568160) (lf 132507057823949) (lf 109961766567966)) (node (lf 106113677861009) (lf 119310502125705) (lf 17181909208) (lf 131953610063926)) (node (lf 12684992653) (lf 1777813) (lf 3277079) (lf 139653278580836)))) (node (node (node (lf 9463472261) (lf 62126769446959) (lf 14564384921) (lf 3506497)) (node (lf 14161191059) (lf 35738221977629) (lf 141302345441441) (lf 138548129792016)) (node (lf 981871590655615122) (lf 1728707) (lf 140203907735759) (lf 1925155)) (node (lf 810742502202318980) (lf 15906513101) (lf 1720444884026638398) (lf 15033172035))) (node (node (lf 11208351879) (lf 106114751733905) (lf 9150593986187843141784) (lf 3473761)) (node (lf 99516339658901) (lf 9298023808194401632412) (lf 127008828350631) (lf 1245291)) (node (lf 88521357615255) (lf 56630687899719) (lf 132507192107185) (lf 1925288)) (node (lf 1035923583082487942) (lf 1712209) (lf 141304358904001) (lf 123158724870216))) (node (node (lf 92919001325701) (lf 103366241173668) (lf 1135030266031079580) (lf 3424633)) (node (lf 100615582834835) (lf 140200686117039) (lf 66528037642313) (lf 125354795368476)) (node (lf 53330676293661) (lf 7896134315035445444742) (lf 137454121795762) (lf 131953475846196)) (node (lf 1925295) (lf 132506252353737) (lf 3195139) (lf 125359358771296))) (node (node (lf 87420906365063) (lf 100617260679318) (lf 140202699612375) (lf 85771570872336)) (node (lf 7896026205551422750854) (lf 141300197744829) (lf 139104127590605) (lf 126454441230366)) (node (lf 8265006124671624773784) (lf 972888033719779464) (lf 16980599003) (lf 12885450816)) (node (lf 4228259887) (lf 1761367) (lf 3211559) (lf 138553901154406)))) (node (node (node (lf 10000375941) (lf 11215908654132681342992) (lf 119311441666201) (lf 3375433)) (node (lf 12013756563) (lf 139101174472891) (lf 130307497435301) (lf 1245219)) (node (lf 1286173) (lf 13758963909) (lf 140203773452463) (lf 17046683683)) (node (lf 56628540203047) (lf 1679501) (lf 1153061709118554302) (lf 15435874371))) (node (node (lf 13356032135) (lf 8855301943827497320616) (lf 14967070875) (lf 3359079)) (node (lf 12147957909) (lf 35738356211743) (lf 127008761233574) (lf 16912679036)) (node (lf 8191210140627843104910) (lf 98531217785703672605851654) (lf 1153054011731837136) (lf 17047027838)) (node (lf 97318121808009) (lf 62128917192777) (lf 141304224751809) (lf 131954818023496))) (node (node (lf 110511187435657) (lf 103366241058964) (lf 53332690034719) (lf 3539321)) (node (lf 118208171548823) (lf 140200551866527) (lf 1958123) (lf 139648446742556)) (node (lf 106113677910173) (lf 57729796874311) (lf 1024101) (lf 105565330604086)) (node (lf 7315267629) (lf 8855446076609906966672) (lf 3449251) (lf 136354475212896))) (node (node (lf 96217938911367) (lf 66524279136309) (lf 122609976598687) (lf 98965710602256)) (node (lf 720660063086346376) (lf 141300197728417) (lf 9298226494919463764140) (lf 138549069316126)) (node (lf 1351717) (lf 1695949) (lf 16846119099) (lf 123158187999296)) (node (lf 7449468943) (lf 188022327394326) (lf 3244331) (lf 16644923512))))) (node (node (node (node (node (lf 1597573) (lf 139654083887216) (lf 1597573) (lf 1597573)) (lf 11745419407) (lf 999917878962176150) (lf 3522869)) (node (lf 6493974569610265067656) (lf 16845873339) (lf 1843297) (lf 117657408552976)) (node (lf 972865490711117960) (lf 1153027620231053472) (lf 69826572574767) (lf 12885426211)) (node (lf 99517145063557) (lf 1794243) (lf 17249050813) (lf 136352327729216))) (node (node (lf 7231862348606289805445) (lf 132504104607919) (lf 16711885001) (lf 3359063)) (node (lf 29139004465157) (lf 139101174472885) (lf 129757741613220) (lf 1245251)) (node (lf 12684894365) (lf 125907571875973) (lf 9372022478413690945710) (lf 1597608)) (node (lf 127005338443943) (lf 16040730831) (lf 141304359002353) (lf 16643981379))) (node (node (lf 84122371432583) (lf 12550856883) (lf 1843405) (lf 3285391)) (node (lf 6641530511650192507012) (lf 106115691405495) (lf 57731273498697) (lf 98966515908636)) (node (lf 35736342749213) (lf 118210990497927) (lf 1153054011597390000) (lf 109963242962996)) (node (lf 96768366002312) (lf 132505178595529) (lf 141303956119745) (lf 125358687682646))) (node (node (lf 95118293082253) (lf 1396149973103861798) (lf 53332689936415) (lf 3359103)) (node (lf 118208171532435) (lf 7084410014100092207262) (lf 62129722662989) (lf 105563719991326)) (node (lf 123708011454623) (lf 12101532530700077006856) (lf 206716307046456) (lf 123157516910646)) (node (lf 12684992677) (lf 14430134419) (lf 3211529) (lf 131956697071716)))) (node (node (node (lf 106662426886276) (lf 16040452239) (lf 15101272279) (lf 3375425)) (node (lf 7674638256168252850312) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 9664552976)) (node (lf 87421711769747) (lf 581699) (lf 140203907735783) (lf 15033172003)) (node (lf 125906229502117) (lf 7315497029) (lf 210015244632158) (lf 13423370312))) (node (node (lf 11208302727) (lf 132503030833321) (lf 123709622395033) (lf 3318163)) (node (lf 99516339626131) (lf 103915996946589) (lf 1612349146718330918) (lf 15033630816)) (node (lf 1302559) (lf 8412634141899923931268) (lf 13577312605488242360368) (lf 15302197348)) (node (lf 127005875364007) (lf 16040845519) (lf 141304358969569) (lf 17046683715))) (node (node (lf 110512261111943) (lf 1482805) (lf 2072781) (lf 3482023)) (node (lf 47832446984199) (lf 106115691372703) (lf 66528037642341) (lf 13087506460)) (node (lf 53330676293663) (lf 127007486173319) (lf 1859795) (lf 126455917625396)) (node (lf 1532077) (lf 132505178579145) (lf 9482761497348356702400) (lf 136353804124246))) (node (node (lf 918828892453732493) (lf 105015642742935) (lf 123710025162959) (lf 3506559)) (node (lf 118209782210711) (lf 11806208975238779502624) (lf 132507057823917) (lf 117658348077086)) (node (lf 123705863905425) (lf 972891882211819716) (lf 2040024) (lf 136351656640566)) (node (lf 15906349229) (lf 14564237461) (lf 3522845) (lf 15435915366)))) (node (node (node (lf 10000343173) (lf 35737416605713) (lf 123709622509769) (lf 3522881)) (node (lf 10403111059) (lf 35738221912093) (lf 15504023779) (lf 139647641436176)) (node (lf 981886983952629915) (lf 1859779) (lf 140203907735727) (lf 16107044899)) (node (lf 1026915284316102788) (lf 14027432077) (lf 141304358887615) (lf 15033983072))) (node (node (lf 13355835527) (lf 132504104607913) (lf 1827035) (lf 3490145)) (node (lf 10537345173) (lf 1564735) (lf 131407143297191) (lf 1925272)) (node (lf 122606352326807) (lf 47833655336967) (lf 141303419363505) (lf 16107503728)) (node (lf 1035927981531652230) (lf 53331750412361) (lf 141304358772929) (lf 125357748158536))) (node (node (lf 110511187370117) (lf 103366241173652) (lf 1826911) (lf 3449251)) (node (lf 118207768879251) (lf 140200686117023) (lf 893035) (lf 131951865233436)) (node (lf 53330676293649) (lf 8486430125394151096454) (lf 1024121) (lf 136351522422836)) (node (lf 1925307) (lf 132505178546321) (lf 3260675) (lf 126458870415456))) (node (node (lf 96217938927759) (lf 104465886920854) (lf 122610245099679) (lf 86871082516496)) (node (lf 88520954929289) (lf 141300197744817) (lf 139104127590573) (lf 10604077086)) (node (lf 8265006124671624773776) (lf 972891882211819656) (lf 16980598971) (lf 13087801408)) (node (lf 7449485359) (lf 52232641372183) (lf 3227943) (lf 139653412798566)))) (node (node (node (lf 11074117765) (lf 106114751783081) (lf 136903762043033) (lf 3424585)) (node (lf 14161240211) (lf 103916399665309) (lf 129757741859012) (lf 1376408)) (node (lf 10478020867438799912972) (lf 125907840344261) (lf 131407143362735) (lf 12080971828)) (node (lf 56628540137479) (lf 1695823) (lf 1153061709118423230) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 8855301943827497320592) (lf 1843419) (lf 3424615)) (node (lf 99516339626117) (lf 69823350956087) (lf 130857387475110) (lf 17046896766)) (node (lf 8191210140627843072142) (lf 118211393167559) (lf 1153054011731837104) (lf 100067638165556)) (node (lf 792726454291169416) (lf 53331750363153) (lf 141304224686273) (lf 136352864600136))) (node (node (lf 110512261177481) (lf 1499191) (lf 53332690001999) (lf 3219847)) (node (lf 100615582834823) (lf 105015642808479) (lf 1925347) (lf 10603487262)) (node (lf 88521357598865) (lf 12101532530700077023300) (lf 1024053) (lf 12214362166)) (node (lf 11879686309) (lf 1761491) (lf 3514795) (lf 138553498501216))) (node (node (lf 113810124955783) (lf 66524816023607) (lf 140202699579551) (lf 105562780467216)) (node (lf 7969714099905612644488) (lf 869299194305052832) (lf 1957999) (lf 139648580960286)) (node (lf 10773348923200854310916) (lf 1679555) (lf 2072701) (lf 125357211287616)) (node (lf 11879702695) (lf 1540282755446259734) (lf 3309867) (lf 16913358972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203e0a382bd05d9 0xfe2408c27f0e41 0xabc12e4813866a 0x9ca0c6c0bf031a) (w 0x61c12e48158482 0xb142c94817817e 0x79c0f4812c9033 0xb2c16a81d89037)) (q (w 0xb5615282568597 0x189a40ec47b0809 0x208630e881f8cd2 0x2062411c6690c11) (w 0x154425d482588d2 0x20a62808590904f 0x164a2a5c54b0b35 0x177631485dd0cd6))) (q (q (w 0x101a415c0cd04d1 0x19a4333482d81ba 0x34c06c800e905f 0x20ce06683fc9063) (w 0x11b441ac5dd07f5 0xc941f94837819a 0x13ac3a64839818a 0x76241dc7550eb2)) (q (w 0x41241ec2c905a6 0x109c3a3483f82c2 0x10a43df48418eae 0x109c35548438856) (w 0x129a422c8430d76 0x1e22423c3230312 0x1e2a424c5b10b4a 0x2126424880d0b7a)))) (q (q (q (w 0xdec2f4865f0c45 0x212e33486308bd3 0x213624786678cce 0x123a427c5a50ad1) (w 0x18dc24748518c62 0x1e1a2efc6150bbe 0x2124404880b0b56 0x1904327862a9093)) (q (w 0x2156171827690a7 0x127a42bc2e304e5 0x216e191885989d6 0x189a42ec4290ef1) (w 0x18c4248485f9096 0x218e31383f890c3 0x217c1fc48658bc6 0x21a60d584bc90cf))) (q (q (w 0x185431bc6390c6d 0x177e2ef82ee90d7 0x164a436c3450811 0x15cc2c5486f909a) (w 0x11fc1a3840a90e3 0x6243f281d890e7 0x10a43b148758302 0x21e615f859290ef)) (q (w 0x76243dc8230c1d 0x2f4363487d8302 0x220611581d890ff 0x1c7a441c2370611) (w 0x2f43a34885817a 0x222605e873e910f 0x123a445c0bd0ead 0x2f43ad488d90ce))))) (q (q (q (q (w 0x224605e8754911f 0xdec2ff862f0c49 0x6a413a48938396 0x225e1228256912b) (w 0x2cc00748998166 0x227611b83009137 0x97244fc347001d 0xb5c18348a18302)) (q (w 0x176c30048a382c2 0x6a413b45db8396 0x20b623f882c8c03 0x95a43fc0b710fd) (w 0xe441bb48a58482 0x77c0ec439186ea 0x18163308604914f 0x1f3a330c7a9001d))) (q (q (w 0x1eca3d4c41d0866 0x1ea63d487bf083e 0x22a635c84cf0d61 0x12fa455c249001d) (w 0xacc12b48ad8356 0x22c60d18276915f 0x15aa459c2db03b1 0xc4c44f48b58b4a)) (q (w 0x195632b8654913f 0x19a431e46138c26 0x19a62a982748c7b 0x72a45bc4eb0a7d) (w 0x6b40e345ff8bfe 0xd2445582749173 0x6040e448ab8356 0x189c1fd48bb8456)))) (q (q (q (w 0x22fe31888bd8bc6 0x87c0e348c1891e 0x90c07a81d90072 0x41a04cc8bb0132) (w 0x3a461c16b016a 0x38406b86eb8dd6 0x20c437748c581ba 0x22ba418c8c50f26)) (q (w 0x118446048af8482 0x231e11b81c6918b 0x23260b582ad0611 0x226a465c87b05d9) (w 0x10e42aa489b818a 0x233602e80fe8873 0x412246c1530919 0xcb41f948cf80ba))) (q (q (w 0x234e15f826691a3 0x232e15f88cb04cd 0x120a46ac55f0d79 0x4fc09c83a9087a) (w 0x235e19184a28907 0x1a822bec57d0aa9 0x168c35f48d98abe 0x109c2b748db88c2)) (q (w 0xfe415b88da91bb 0x189e304862704ce 0x18a246dc14f0d35 0x237e33586298cae) (w 0x195c30f48e187f2 0xd94471c6330c3f 0x239e2b9859a91cb 0x99c33586570c15)))))) (q (q (q (q (q (w 0x1184431460b8b26 0x23a6318848890c7 0xef423088630bc6 0x128c0f584fa90c7) (w 0x7ac0e448eb893e 0x23a2476c4fb03ca 0x218c35548e9877a 0x104c356833111ba)) (q (w 0xac40ec48638ade 0x23c62c3825c91df 0x21e2477c2a111dd 0x1a7c0d586a311c2) (w 0x218c35c85c50d4a 0x104c356856b08c2 0x1822431c3310ade 0x118c136848f1096))) (q (q (w 0x962304c14f057a 0x6ac34f484b90fa 0x12840c488d890fb 0xd84020869f11da) (w 0x23ac18c86bd0c3a 0x15ec313461d8d6e 0x61435081d904f6 0x2362313c6b70312)) (q (w 0x128427d81ef04ba 0x1af40cd81a70c4e 0xef430e85e30d6e 0x21f4351869f0d72) (w 0x12dc19888eb07de 0x96225ac6b7096a 0x157435845e38482 0x1af435284b50c3b)))) (q (q (q (w 0x1afc2d285b10b5a 0xdf41d4856b10c6 0x15bc20986ad06aa 0xf418988dd0d56) (w 0x189e23083f8896b 0x164a431c27b04cd 0x11a4437487d8cce 0x79c0ec486f8582)) (q (w 0x205412c825705b2 0x91c2aa48d98482 0x19bc31b848891db 0x225e057889691e7) (w 0x76247ac2b70b25 0xafc43148f7848e 0x122c43582ec90c7 0x219e433848a91f3))) (q (q (w 0xe2a47dc3bd0921 0x151429f83a309e6 0x217c24548fd8626 0x2406209856891ff) (w 0x1882481c57b03b1 0xaa441e46218c72 0xaa60ae8309060e 0x76441e829b0605)) (q (w 0xa6e0ae82a90456 0x13f2154c3c3091d 0x18e629f8545072a 0x9ca2bec3e50af9) (w 0x95247bc1af11ee 0x178430649058482 0x124447183608c1b 0x205c122800e86c3))))) (q (q (q (q (w 0x69c0ec490784ae 0x17862f086069213 0x1242303c18f1209 0xefc1b048e391c6) (w 0x242e1de835e86c3 0x7622fec5fd0395 0xa7c0ec490d8532 0x241e483890f855e)) (q (w 0x13842a682871095 0x1936327864c9097 0x124429889118c6a 0x24560f382569227) (w 0x15aa48bc5b90ad5 0x27412649198b7a 0x246e27b84a0849b 0x17462e985d10001))) (q (q (w 0x240a2e9c5cb0ad5 0x241c0d944e189c2 0x118447f86268367 0x240e2b9859c91ff) (w 0xe0c1c281b308a9 0x104c213835506fa 0x226c0d581a70ade 0x1cba0d9c313007a)) (q (w 0x18c424543858aba 0x241e19684a29137 0x15ba48ec2e30b45 0x217c247491f8826) (w 0x157c39d492187fe 0x1cac230873c9247 0xf8c1248554924b 0x2c408780a0924f)))) (q (q (q (w 0x24ae1de84889253 0x1242496c42b0add 0xef4490492f90d6 0x12d649684b49263) (w 0x15ba499c0510111 0x16c04744338866 0x20de1628836926b 0x122249bc3df080d)) (q (w 0x81c043493990be 0x24f603081069277 0x243249fc21b05dd 0x79c15a490d8546) (w 0x24d611c893483cf 0x1d2a4a0c42b0ad1 0x10b42b449438abe 0x251e218856e928b))) (q (q (w 0x1f844a4c4230add 0xf7c1f9494b896a 0x1cb42d281b2929b 0x12d42b5894b0b5e) (w 0x253e1f385548367 0x16943ef81b31285 0x12d42b5894b0b5e 0x11b416085928367)) (q (w 0x20e10380829287 0x162c2a681df04a9 0x1dc047494b83ca 0x254e280858e92a3) (w 0x15aa4aac4230ad9 0x73c17449578b86 0x125c25e4959839a 0x1400180f292b7))))))) (q (q (q (q (q (q (w 0x257e28e81d892bb 0x10224b0c46f0809 0x3a4330496387ce 0xc240ef825c92cb) (w 0xa9c3ff890c92cf 0x10b6216856e8fff 0x73c121819704a9 0xec01e827492d3)) (q (w 0x25b61d5852492d7 0xd8a4b7c025032d 0x125c25d48219042 0x41c00c825892e3) (w 0x8cc41e49738172 0x19024bac3030612 0x37c0da46418c9e 0x6d6138827303fe))) (q (q (w 0x193e27f83310981 0x25de08280170201 0x96412b828303cd 0x25e605a825c83cf) (w 0xc0c18482311079 0x25f60d7827092f7 0xfea4bfc111051d 0xb4413848df91be)) (q (w 0x260e27f84b89303 0x229a4c2c4eb0b15 0xc425e48a78402 0x259e1518966930f) (w 0x95c12e8243114d 0x2f41f949898612 0x26362a882549317 0xf041b3498f8942)))) (q (q (q (w 0x264e2a882589323 0x9d24cac3df1315 0xcd425949978362 0xba614182e89333) (w 0xad2459c2e11165 0x64c12c499b83a6 0x267e1048270933b 0x26862b982e10b3a)) (q (w 0x90440a820504e9 0x26962bb81d91347 0xba640a89a305d1 0x3d248ac91504b1) (w 0x185a4d3c0050006 0xf0429846178c32 0x26ae45988149353 0x250a4d6c3350961))) (q (q (w 0xba24d7c46d11be 0x90412b89a311b2 0x9044d088ee85d3 0xfcc191819691b3) (w 0xd404349b184b2 0x20f418349b3805e 0x195c31f416782ce 0x195e10184e08c7f)) (q (w 0x26d6155829d03b1 0xfca4dbc4970971 0x18642f849b98036 0x167c28b84e08be3) (w 0x36c42b49bb8b42 0x8cc18449bd8482 0xb742cf49bf8546 0x162a4e0c4e103b2))))) (q (q (q (q (w 0x95c4c4854d09b6 0x3d24c4c2a70606 0x65a4e1c241048a 0x20a4e2c01f03d2) (w 0x13742934035806a 0xd6618983588107 0xd4a291c4dd0a45 0xc4c1ab43538626)) (q (w 0x126618b849886af 0xcba1aac31306a9 0x1374292432f8622 0x13e626d84f88a4b) (w 0x13f227dc4db09f5 0xa3412644fd89b6 0x149e20a8994849b 0x25124b6c4dd12d9))) (q (q (w 0x2d416a49458b86 0x6860bd81a085ab 0x142a19ec30f0679 0x1364286450b89b2) (w 0x142626c85088a1b 0x21ca0bcc17902fd 0x13c45c417f81da 0x22e626389ac90e7)) (q (w 0x23f24a5c2b11295 0x5944bd41d183a2 0x22ae18988aa91fb 0x22ecc5d90001) (w 0x175c00045d58baa 0x72e2fd81ca8003 0xdea2ebc62306f5 0x18642f7437b8c4a)))) (q (q (q (w 0x17ae30c85ea8bdf 0x72a2eac65f0ba9 0x197c2eb41cb8cbe 0x17ce32885f28baf) (w 0x186a2fbc6510bed 0x191c00045fb8ca2 0x176631785d88003 0x3a1bdc62f06f5)) (q (w 0xc5400743818702 0xc46188800e862b 0x3a30cc709001d 0xc4c007430b8616) (w 0xc5e18b800e8627 0x3a1bfc37f001d 0x1c9c0074387870e 0x188e3cd800e8c37))) (q (q (w 0x3a312c78f001d 0x1eb4007462f8eee 0x19463d8800e8c8f 0x3a32fc7a5001d) (w 0x1d8400747098f26 0x1d863cf800e8e4f 0x3a354c6a9001d 0x1d1400747778f2e)) (q (w 0x1a0e341800e8e8b 0xe2a007c6cf001d 0x1c1c5400d801a 0x2e005838a800f) (w 0x21ba1c5c8f704ed 0x90404c46cf829e 0x182606686088133 0xf543c7c32306f1)))))) (q (q (q (q (q (w 0x245400c81968f27 0x34330479784b2 0x1e6e3fe80070016 0x1e7e06f80d50621) (w 0x1e9606f80d50cc1 0x9a23d6c2bd1055 0xad23d8c6710c1a 0x964250824309de)) (q (w 0x20ae0c4899304ba 0x66211fc201047d 0x6b443981c503be 0x245415a825690df) (w 0x96247bc54d0af6 0x26560c4897b848a 0xbb24e3c8b304e5 0x2ec30d49c98c26))) (q (q (w 0x13944d449cb815a 0xa0439f44e58436 0xcd43a749a984fe 0x143c29f49cd8e8e) (w 0x167c10682e6939f 0x9624e8c57311ce 0x275612089d3830e 0x275e3aa84cf0e99)) (q (w 0x27663b484cf0ed9 0x276e3e184d30fd9 0x277637984d30dd9 0x277e26784d50f6d) (w 0x27863b484d30ec5 0x278e26284cf0fe1 0x155c4f2c5590fd5 0x15642ad874c93cf)))) (q (q (q (w 0x1d1c269874c93d3 0x1fac26987c093d7 0x37c06a861a93db 0x27c60d584ba93df) (w 0x167c2d081e10cad 0x10441f946578606 0x804105808693e7 0x27de010825493eb)) (q (w 0xd9a4b4c9690486 0x238c1b349f9877a 0x238e2b9859e86cf 0x25a6121896904ad) (w 0x27ee118822503b1 0x14b24fec45b0b25 0x90c4bf49ff89ce 0x2806333848a92ff))) (q (q (w 0x238a501c45b0915 0xe6c27c4a0588fe 0x282623a879a940f 0x65a505c20303b1) (w 0x941974a0d83be 0xb142348594941f 0x284e1a183709423 0x1e6a50ac33f1039)) (q (w 0x1e6a50bc44f0886 0x18ba50cc47d08ee 0x286e003800b001a 0x287603a8067010d) (w 0x164a50fc5f10261 0x11f42054a21905e 0x259607889649447 0x7d60fa81f70b21))))) (q (q (q (q (w 0x1012512c5ab10e1 0x169c4734a27868a 0x28ae17188e29453 0x2412516c2a71149) (w 0x16fc3b64a2f854e 0x1dd2518c7710eba 0x28ce3d587a30b7e 0x1e1251ac4f11079)) (q (w 0x12e251bc5a70b56 0xc4251cc50f068a 0x143c2e74a3b804a 0x196a51ec59f0b46) (w 0x184c2b34a3f8c42 0x1e0c50d461385e6 0xfcc1cc84548f07 0x290627888709437))) (q (q (w 0x48c0464a438562 0x19d422986948247 0x291e0068312948b 0x151a324c6490a11) (w 0x12ea182c305146a 0x1c2251ac513035e 0x1f2c00680070016 0x2cc48a89b08f97)) (q (w 0x167a4d8c839048a 0x15cc2d38a431166 0x239647284909493 0x26ea525c82304d1) (w 0xc124ddc5b50596 0x16fc11d83d702ca 0x10441ef8a26860b 0x293627f858e944f)))) (q (q (q (w 0x162a527c3310815 0xd141bb45358a6a 0xf1c1e7879a94a3 0xfcc1cc832e94a7) (w 0x1600280b314ab 0x164a52bc5770b15 0x8344e04a019402 0x296652188e311ce)) (q (w 0x162a52dc513097d 0x29760ec88ef09e2 0x12e252fc00b1475 0xdea530c59b0a92) (w 0x122a22dc46508b6 0x1694438486b90d6 0x8cc11381d894c7 0x290e52182ca8467))) (q (q (w 0xc02532c54d04b1 0xa9412e4a678466 0x8ee11d830894d3 0x291e19f8347148d) (w 0x1fe4006800b0cbd 0x29b6525860e94d7 0x20e2537c0b30625 0xc841bc4a7187be)) (q (w 0x29ce15f8a4a8643 0x29d61bb839107b9 0x126253bc3a506ed 0x6c1b7449989be) (w 0x2cc1f94a7986ee 0x27de4fb825694f7 0x298a53ec20d0a45 0xf9c18a4a7f8736)))))))) (q (q (q (q (q (q (q (w 0x122c333858e9503 0x1672542c5011507 0x25f2543c51705ca 0x243c12b4a8985be) (w 0xfc412d4a8b8186 0x25a64b48a66951b 0x142a533c3a70a49 0x68c1384a8f8c86)) (q (w 0x2a4e23a84049523 0x12ea54ac50f0971 0x6ce2c684b90366 0xec1d4840306a9) (w 0x2a5e04b811a8807 0x122c54cc6370cb5 0x2a7606683fa9537 0x15c254fc05d0e51))) (q (q (w 0x540384aa1884e 0x150200ac08d011e 0xeb41ac4a4d949a 0x1cbc2b0871e9547) (w 0x2a9e2ae873a954b 0x741ce812900e1 0x76044808f03c6 0x41a094c5590e5d)) (q (w 0xb2a0f1c0570172 0x1cea4b3c5b712ce 0x2aae2248aa98aae 0x1ce22e0c5c11311) (w 0x221412b4aad8aae 0x11b623683fa955f 0x1ce2558c24104e9 0x154c4c54ab38ab6)))) (q (q (q (w 0x25ce4b9801b156b 0x251e55589470e71 0xd5255bc3850e75 0xbc4c34ab98746) (w 0x2aee556873a930f 0x15b255ec5b10ad9 0x24b439c4abf8b7a 0x2b0e42685949583)) (q (w 0x1b12460c3bd1181 0x22fc2454ac588a6 0x21364268a10958f 0x1654335863f095d) (w 0x2b2607184069423 0x2aca565ca99091d 0x16ac4814ab3925a 0x2b3e0288106959b))) (q (q (w 0x15b2568c81f1025 0xc430d4ad38b72 0xfec131859295ab 0x14c256bc81f105e) (w 0x13418a4ad98786 0x2b761e1891295b7 0x26744f74adf8436 0x249456349ef8482)) (q (w 0x118c19a892095c3 0xea41ab4ae3877a 0x364028861a95cb 0x2b9e080810701a6) (w 0x3640824ae982be 0x2bb6023815f15d7 0x186a577c5010b29 0x2bb457480b90156))))) (q (q (q (q (w 0x14bc488849095d3 0x2bce064810295e3 0x5b41098add0cf5 0x2b7618183010286) (w 0x54c3708ae90cf5 0x13343984ae98292 0x2b843954af58e52 0x26844d180c901c6)) (q (w 0x1b140aa88110482 0xa9c15988ef0e46 0x1ce44a3872d0e6a 0x2686559871f0ada) (w 0x262c0f5849d12dd 0x9742a685530b16 0x1c7c05e89a104ae 0xf0c462449d9566))) (q (q (w 0x5b439e87370cf6 0x22a4b7c5ab0b7e 0x25bc0bb89a18792 0x36407080330e56) (w 0x13408181070192 0x27140cb832f03be 0x2b5a4b7c0250e5a 0x40c070872b124a)) (q (w 0x12441b386310082 0x1cf439b83bd09aa 0x204439185ab0b7e 0xc8c394892d0e72) (w 0x1b140058ae912de 0xc6451d8443089e 0x9044c584530e42 0x95c12e8553048a)))) (q (q (q (w 0x2f44a3872d0e6a 0x161c24e8ab30e3e 0x41a24ecaa9093a 0x2b024b7c101005a) (w 0x264c251449d893a 0x96448a8196938b 0x2ace2648736832f 0x1c7a560c4290939)) (q (w 0x22145164ae18ab6 0x10ac39c855b0e3e 0x10ac24e4a2d893a 0x2bde39d8aad15d3) (w 0xa9c5544a2d945a 0x90c50585a295f3 0x95c12e81df0a9a 0x1c7c05e8af905fe))) (q (q (w 0x28b4390873504fa 0x16c432b88a29417 0x58416b8a0b0e72 0x1cb439584630dc2) (w 0x127420a8457128e 0x13bc0c784a08caf 0x195c20a89249417 0x195e24e89470e5a)) (q (w 0x1cda57ccad70c61 0xa9c57b4afb89aa 0x2ab62158aac95ef 0x10ac39c4afd8e76) (w 0x2bdc38f827d15ff 0x2bde5168721093a 0x13dc39b82cb15b9 0x15642b2872f09d6)))))) (q (q (q (q (q (w 0x15cc2c584e30e6a 0x1274556873b0b56 0x2bfc57b89470e5a 0x5b411d4565893a) (w 0xefc1de867b0e6e 0x58440c86e08477 0x20662448631105e 0x20bc40c88f50605)) (q (w 0x1cb411d84890c62 0x195c5608729128e 0x1cf457b8a2d0e42 0x1054395423b8aca) (w 0xef4244863115ae 0x251c39685bf0e6e 0x1c8432b8ac10e52 0x8ec57e849d145a))) (q (q (w 0x8ee24e85650e7a 0x204438f8241155d 0x1c8c57487390502 0x12d425d45658476) (w 0x2be424744b58972 0x53c231848e8caf 0x23d619886269033 0x23bc4d189ef0251)) (q (w 0xa04408871f110a 0x127439a842b0e72 0x8ee2b2823b0e46 0x2aea24ec4970941) (w 0x16b42b5423b8476 0x8ee574823a8acb 0x21a408c497093d 0xfea4a3c07703fe)))) (q (q (q (w 0x8344cf49ef8192 0x28b61ef8408933f 0x972556c4370909 0xcd41ff4aaf87da) (w 0x2b762d8856a9583 0x1cea574c4970969 0x16f44804af79232 0x2bf60f2830095f3)) (q (w 0x254a57fc5c50ad5 0xb0c2c848f391e6 0x2c0e20989369603 0x25522d8c5b10b3d) (w 0xb1c45345c78b8e 0xabc3034b05920a 0x8ee11d869e960f 0x2b1a584c0bf1339))) (q (q (w 0x5ec1334b0b88b2 0x2c3e4118652961b 0x28ea588c4970aa9 0x2c4e12e8257048a) (w 0x1d0a58ac0930615 0x145c2d04b178abe 0x2c5605d8b149633 0x1d0a58dc5570f55)) (q (w 0x13544854b1d8ab6 0x1e62485c30d061e 0xc3c4194b1f8ab2 0x146c1a084b89067) (w 0x2c8e0c4825c9643 0x462592c50f0b35 0x2c8c4ca82850566 0x1d0c2ac87990e4a))))) (q (q (q (q (w 0x2c6c21d8b150ab6 0x33450f862c964f 0x20b2316c83308c6 0xc2a416c3df082a) (w 0xd8a419c00d000e 0x11243d543638082 0x58408a4a1f8aae 0x7ac0ca4b2982d6)) (q (w 0x2cb60b081009657 0x1b32597c0610205 0x28fc2b3410f821e 0x2cc619183f2947f) (w 0x2cce28a84810b41 0x13dc2b982ab0b15 0x24c060830a966b 0x2cde14282568127))) (q (q (w 0x62459cc49711ad 0x2c9e59386a69677 0x1a087c10f0dd1 0xa144e08a7f0902) (w 0x46408a81cf03a6 0x18b259ec5a50f42 0x50c0ac86e9057a 0x2bcc134462d820e)) (q (w 0xa54176860f1046 0x28ec12d874304f6 0x10ac18580bb0036 0xf7c47f87908dd3) (w 0x1ebc15f86e907e6 0x46459e8155050a 0x2ec21584530d9a 0xc3c22487950d4e)))) (q (q (q (w 0x15cc54346e98616 0x1e9c3748774950f 0x1ba63af843b164e 0x46415988170e49) (w 0x10ec374824d051a 0xa6c392424d8616 0xc0c14482010236 0x16f43d081210612)) (q (w 0x1e9c126843b055a 0x2ca4181429b964e 0x46414282890d4e 0x10ec12685bd0536) (w 0x1022126cb270f4e 0x1a9a142c4070752 0x1d0a14dc5bd1282 0x107c14246e984ae))) (q (q (w 0x27c3d0800d0d4e 0x233220fc44f012e 0x213c3d748cd82be 0x43a579c30f11fe) (w 0x43e579814f02aa 0x43e08784490f29 0x43c579c42b0d4d 0xa6c3ba841f0f22)) (q (w 0xa6e2158abe821f 0x107e0af805b01f9 0x1e9c21d810f0499 0xe641f9410f964e) (w 0x40c09a8106849b 0xd84340413580aa 0x10402b80510f1a 0x1c921b0c30d061e))))))) (q (q (q (q (q (q (w 0x27c18a8115026a 0x1a9c58a842b1436 0xd840ab8680813f 0x24c084862d00a2) (w 0x2c9c3d3842b0616 0x4263af83df0f22 0x4562a982d5162d 0x1dd209ac01b020d)) (q (w 0x43c3d581150212 0xfcc09081348213 0x2c9c3d3842b0212 0x2072084c30b0126) (w 0x42435341158696 0x1e9c087809f0f2a 0x1ba2084c43b164e 0x42404e81250abe))) (q (q (w 0x1e9c21d809f0126 0x24e08787ab164e 0x122a04eca6d05d9 0x2524049409f829e) (w 0x20a2049cb270f4e 0x16bc2b54109857e 0x101401d8406821f 0x4961a6840a8243)) (q (w 0x170c2b4413581da 0xd8627584a085ab 0x15ba2b4c0390811 0x29f42cf45af95e6) (w 0x118443c45c38b36 0x1ba602581c68c5b 0x20a619183df13e5 0x242e48584d5147d)))) (q (q (q (w 0xbfa4f9c34d0819 0xa3459b4a3f907a 0x2f421d80090232 0x1eac229855b0e86) (w 0x16bc3d380930aae 0xa3632985668127 0x1eac3cc82a71645 0x1a9a3d5c5570ab2)) (q (w 0x8dc2a340938126 0x9141f380a094db 0x20ca050c0d70156 0x81418348338016) (w 0x13ac52b4a7d8382 0x1e863d0883294af 0x2cc2092c0e10249 0x125c251483387c6))) (q (q (w 0xe941d385a095e7 0x2c5e1a284be962b 0xf0610d83c10a5d 0x1e9a593c1ef09f5) (w 0x482594ca1f0ade 0x2b41854b3787ca 0x1e9c2118b28967b 0xf9c4364a1f943e)) (q (w 0x164615f85909653 0x151259fc0c904d1 0xe9c29f4b41878e 0x169c5434b438a8e) (w 0x29662d38a58950f 0x2d162d785590f4d 0x2b41c0804d06e9 0x1e641918b310176))))) (q (q (q (q (w 0x242c3c6833f168a 0x16bc3d38a1f0f2a 0x2d1e1ef86a7082a 0xf1c5a4c32306dd) (w 0x149c58e4b4b867e 0x2d3635385af0f4e 0x10225a7c5190a7d 0x1d0c050838101c2)) (q (w 0x16bc3d380930ab6 0xa543094b518d4e 0x28cc266874302aa 0x14f43ce80a10426) (w 0xe8c1a5830b0a82 0xcb45a8834d0756 0x13ac5a5878d169a 0x1e9c50f87950126))) (q (q (w 0x114c366857f0b5e 0x1e8c1ef86a7082a 0x113c22187a1168e 0x24c5a287988127) (w 0x169c28a853c8127 0x189c1af87af076a 0x194c32d881f0c42 0x1e54186830f0ace)) (q (w 0x13ac2d787a7143e 0x2c72185cb450f32 0x1e7424b84a10312 0x13ac18584cd0e4a) (w 0x16bc3d38b450f32 0x2cf4598430b8f46 0x153c1a18019061b 0x127c253836f06f2)))) (q (q (q (w 0xdda1a6c4290646 0x13ac1a6479d8682 0xc2c3c68b1f078e 0x1a9c2d787a70f46) (w 0x1e8e0aa82ec8617 0x2cc400c804d1679 0x129c1d1854f06ea 0xc8c214834d093e)) (q (w 0x15c2a5830c869b 0xdd41d283a7009a 0xc36191842906de 0xea4519c3ab0b35) (w 0xde2186c573061a 0x54c340805d0792 0x160c18687af11fe 0x2d143cc8323069a))) (q (q (w 0x242c3c68429061e 0x1b3404987910616 0x113c22187a108a6 0x16bc3d38a1f0f2a) (w 0x2f43d540938d4e 0x9f439287750e86 0x16bc3d3809304fe 0xdc2049c6a70ebe)) (q (w 0x2ec468430b874a 0x1e9c0498b1a861b 0xd5c20240938b5e 0x11541c18437061f) (w 0x2c542a1434d849a 0x1a060c4849c8b5f 0x127a366c3e5080d 0x2ac4ca475f8a9e)))))) (q (q (q (q (q (w 0x128c595849e8eeb 0x7123c8c54f0f1b 0x2b441947958356 0x37c02681048f43) (w 0x1ebe0ab86128f57 0xde2419c2d104ed 0x6ac13a48d180c2 0x287e05e82589217)) (q (w 0x8e00d80230205 0x2c561208189143d 0x15643a187990e4a 0x21c23a1c0930ab6) (w 0x24b43d3479995fa 0x18408247438e86 0x44e089828e95fb 0x128a58dc1890bc5))) (q (q (w 0xb744bf4b1d87de 0x101c1a88a8092ff 0x80c2924a818816 0x6241218254963f) (w 0x220610f88809657 0x2cf60d38223038d 0x6525a2c50f097d 0xacc3654025804a)) (q (w 0x7240ff81c4832b 0x21a25a3c8ef04a6 0x30c12c4b4d892e 0x53c33b4b518482) (w 0x343544b5382ae 0x2d5635b80070016 0x2a144c2890231 0x1fc21e2c3c5079a)))) (q (q (q (w 0x240a1e6c4cd09aa 0x114c36b4b579166 0x1fe40038a6a96b3 0xf961f28a928ff3) (w 0x41a09dc2890275 0x123a144c0610852 0x70a535c3bf029a 0xecc2914a93845a)) (q (w 0x11841fd4b5b841e 0x2d7e0af80fc96bb 0x86c33c805b0e01 0x22e442983fe96c3) (w 0xfb455f4853866a 0x2d8e2308ac6957f 0x23925b2c1ab04e1 0xb345484b67877a))) (q (q (w 0x2dae234848a96d3 0x262a4d6c17b1359 0x24b434e4b6d8856 0x274e06289d296df) (w 0x29c25b8c0f11129 0x155c38c4a718822 0x2c6c2ac871096e7 0x2ac05c861896eb)) (q (w 0x2de64e9861896ef 0x90413a81a90166 0x61c00b81c496f7 0x1c1c4d7871c96fb) (w 0x94c0c08b051166 0x1c340e281c70dbe 0x1864078802d01d6 0x32438a826f16fa))))) (q (q (q (q (w 0xe45bc46198122 0x2dec048861904e2 0x2dbc38c8b750482 0x2c1621488388c33) (w 0x19124b8c1af12e1 0x186438045fb8bf6 0x155c42d871a8c33 0xf640b7808e90b7)) (q (w 0x1c6c275871087b3 0x12725bac5570ab2 0x1c4c5bcc18909d6 0x2dee26984cd0e22) (w 0x9625bec4af0e25 0x2ddc5894b7f8aa6 0x1845a34b8191de 0x12843858993131a))) (q (q (w 0x62438a84eb16f6 0x69c0d68b80968f 0x2e0624b81c50946 0x2dee26a8b7b0e2d) (w 0xa3646988230519 0x1c043898b3b0e21 0x2dee5bd87009677 0x76444081a70381)) (q (w 0x1c0438981891656 0x13ac27b87170992 0x246a5c1c2a70e2a 0x5841814b85831e) (w 0xc0c4a5883c970f 0xa9c38a81610612 0x1c4424b885a9713 0x2e2e287890290b7)))) (q (q (q (w 0xf5c24781570cf1 0x2dd429e4b8d876a 0x13fc1fb870b171a 0x5ec25784b1135a) (w 0x196c31b86530c7a 0x13145a3871087ef 0x1c3434e870107ee 0x1c3c15e86df140a)) (q (w 0x9ac15b871d0892 0x15ac38c865d0c1a 0xfde0bd86190e0a 0xc044c2823712d1) (w 0x1c42258c715054e 0x2dd4380870b108e 0x1c362b38b7b098a 0x12c4383827f07ee))) (q (q (w 0x1c6430c8705056e 0xfde38e85730ad6 0x15cc38a8a430961 0x1c345878b0c8963) (w 0x12c4383827f07ee 0x1c142b587190e3a 0x216c38543f78c32 0x211e2b38b7b0ab2)) (q (w 0xadc58688230ca6 0x9fc1fb87131716 0x1c6438e84b10e0e 0xfde30c87050ad6) (w 0x2ddc0ec824304ad 0x1844398b3d1176 0x29aa258c2370e2a 0x11a4258870b10fa))))))))) (q (q (q (q (q (q (q (q (w 0xc0436f8679056e 0x220c11b8b8902da 0x1c1c34e8701054e 0x1864382884704fe) (w 0x1c3c2b5871907ee 0x209436f44b18892 0xfdc30c87051712 0x194c41784490e1e)) (q (w 0x5ec13f88d2904b 0x1c1c412869c90b7 0xfdc32e860d10b6 0x1864382856b0e32) (w 0x2f459144b18962 0x1a742ac8711104b 0x220e38c88738e02 0x1c3245dc2a70ad6))) (q (q (w 0x9fc42d88230ca6 0x12c438988bb0e0e 0x1c6430c870507ee 0x2cec38543f78ad6) (w 0x2dec258c4c9099e 0x1c641fb87170ace 0x6245c0485b8ad6 0x1c04389871100c2)) (q (w 0x2dec26484cf0e16 0x1c5c2b587190e2a 0x156438c470b87ee 0x2ddc20f48bb8ad6) (w 0x86c0df8679034a 0x554309821316c2 0xa4447782b30d86 0x1c5c224870f0e2a)))) (q (q (q (w 0x5ec13580c907ee 0x22ec38881890e16 0x2c3415e86df0e02 0x1c6442d865d0c1a) (w 0x209430c87050ad6 0xfde45d87110e02 0xa9c1808b2b1101 0x22ec38883f70e0e)) (q (w 0x183458682b70e02 0x1c1438a885b0cba 0x21ca1fbc69d0c32 0xfdc13f8707054e) (w 0x1864382856b0e32 0xf0c0ab849087ef 0x1c2e0c4898e8d3b 0xfdc15385bd1105))) (q (q (w 0x216e5b785cc904b 0x21ce29483f70892 0xfdc43985a51105 0x14745be4873904a) (w 0x1242441c17b09fe 0x69c38984af0a56 0xadc03b88830422 0x19e440782ed0dbe)) (q (w 0x185c31e86370e02 0x194c32d82130436 0x9fc2b386130cba 0x5540bd85a50e32) (w 0x23bc15986c310b6 0x209438388730522 0x1c3c30c87050e2a 0x14ae29483f70892))))) (q (q (q (q (w 0x1c1c38e827f0519 0x16e42df85a70e32 0x1c140bd852b0e2e 0x1c4a146c3f70c32) (w 0x1c642e6870d108e 0x194c5b783f70892 0xbac0bd88d31046 0x5ee38e86190e0a)) (q (w 0x5ec13f8b6f0e31 0x1c2a0bdc6190e0a 0x133c38087111706 0x16fc2de87170e32) (w 0x12c2295c3f7054e 0x169438b871909aa 0x14ac383817b0b4e 0x163a0bdc3f7051a))) (q (q (w 0xefc248428d88c2 0x12c60d38a5a87ef 0x14ae0b880bd0511 0x28fa30cc3e31361) (w 0xa64595467982c2 0x1c6c5b78b728d87 0xeac1aa417b82f6 0x14545a046df8976)) (q (w 0x1c1612382708e03 0x2552217c42f1279 0x8844a845bb8b76 0x1c2e16082ec8e0f) (w 0x1c62386c3b5091d 0x5ec3818b6f0ab6 0x1c0e06b8b2882f7 0x2cd2353c7430d4d)))) (q (q (q (w 0x169c5c5470f8b56 0x1c4e21487a08e23 0x1e4a381c41d0e05 0x10445a544218842) (w 0x139626884e48e2b 0x21ba38bc57311ed 0x16d452147198006 0x1c7610f8a7c8e37)) (q (w 0x1c62002c3e30009 0x13143464719809e 0x2444b1468d8d16 0x1e4e0c08a2e8e87) (w 0x239a3d0c00d14bd 0x7dc25748258b52 0x12be19a84ac83ef 0x712423c8650ca5))) (q (q (w 0x1fb242dc04b0352 0x314537486f8ab2 0x5040ac811890e7 0x2e45674119827e) (w 0x35c05581008283 0x214e06488529107 0x22ee2128171020d 0x6fc48681a70699)) (q (w 0x58417d8389134e 0xc08381031436 0xa94153824100aa 0x2c1405e818704ba) (w 0x20221a6c9d30aa6 0x279c3f448f793ce 0x23de15388f70aba 0x97249ec5570ff9)))))) (q (q (q (q (q (w 0x10ac483818711ee 0x2f40c38993069a 0xdfc1c38454869b 0x11a423187d292ab) (w 0x1bbc23086fe92c7 0x15743f446ff92c6 0x23da4b4c80912c7 0x134c3de48f78856)) (q (w 0x279a4c7c9df0fce 0x24f43ff49ad854e 0x6fc10f88810fff 0x1dd40c489550072) (w 0x10ac1a680fb11ee 0x24f61528299054e 0x6fc0d287ff1219 0x255402580fd05f6))) (q (q (w 0xd3405e87750312 0x24f415282a70856 0xd4e1a9803e8fff 0x12fa3ffc7ff11ed) (w 0x54c34948f78a3a 0x188c2ac8660927b 0x2c8c21586e91363 0x87c05e8257048a)) (q (w 0x10ac0d289b093bf 0x2f412b82451646 0x281628e85a29363 0x1f1c37980cd158d) (w 0x277a517c5590ed2 0x26c63ff834d1362 0x21d44efc5590ff9 0x95c12189b103b2)))) (q (q (q (w 0x2f43ff825d0302 0xe0c22a47ff8856 0x1bfc51749b186fa 0x217e42f83fe945f) (w 0x11b251fc5590fa9 0x28fc3ee446d819a 0x296e0d281be9487 0xa9c52fc5570fbd)) (q (w 0x1ddc3ba800494df 0x29f605e896f0512 0x15c43ef85570fb9 0x91412b82a705fa) (w 0xd343ff8a7d017a 0x29bc5918a3e959f 0xbf44a04a6f817a 0x2c1404c8256960b))) (q (q (w 0x40c0708a6f0fba 0x58456787770096 0xd3405e87d914fa 0x15744044a6f8ffe) (w 0x584070809894fb 0x10cc14481030ffa 0xfcc197831100c2 0x95c2a98245049a)) (q (w 0x255204cc0bd1646 0xa94153834d0dd2 0xbec0de8106865f 0xcbc030800485f7) (w 0x1ffc17d8189038e 0xd6453a432f817a 0x286c31c838314eb 0x1406b8209034e))))) (q (q (q (q (w 0x1ff433081d907c6 0x5b417e80390ae2 0xcbc0dd81070206 0xa8c05e818905f6) (w 0x2641528299054e 0x76217dc34d0ffe 0xe24025888114b6 0x154c1228a1b12aa)) (q (w 0xa9417d8259065f 0x26415182a70532 0x2663ff834d017a 0xa9c14c82a5065d) (w 0x2f412e82590546 0x29d217dc7ff069a 0x76410481a70c72 0x35c50d83890706))) (q (q (w 0xbf44aa83e3000a 0x6241a682a70532 0x5b446181b90302 0x6ec0818039020e) (w 0xbf63ff80bd05f6 0x95c58985271385 0x40c0b0803905fa 0x1ffc05e81bb020e)) (q (w 0x6244f342fd85f6 0x28ba197c09905f6 0x13e4070832f144a 0x231c0a181610206) (w 0xfcc188896f0096 0x22942a98245049a 0x1ffc1a680bd04ae 0x6040c4809914de)))) (q (q (q (w 0x1f4217ec2fd05f6 0x26b404c432f8aae 0x26617d82fd0312 0xbee33b81530d81) (w 0xbec0a4814d0ce9 0x130426e895e85f7 0xd362d288e685fb 0x7ce0f981fb0a5d)) (q (w 0x9a4133802b01a1 0x2cc4ca80048057 0xb4018840a81a3 0x13762d48a2a8713) (w 0x17423ffc4d50acd 0x5ec00045d182f6 0x17560bd85d48003 0x17fa2ecc17b0bb1))) (q (q (w 0x5ec2ed45ff82f6 0x17f60bd85fc8bb7 0x224a0e5c17b0395 0xed42a3417b82f6) (w 0x10543e748938426 0x10ac35648c38d76 0x1ae2461c8c30826 0x11a42c949558856)) (q (w 0x13143b5495f8582 0x209c13a49958ed2 0x27c624b89f0935b 0x2daa517c55f1011) (w 0x53c4af866f0c6e 0x257e2b087e88cdf 0x296e28084c31421 0x34003800b0eed))))))) (q (q (q (q (q (q (w 0xebc5aa47d98fb2 0x16ac56688e3086e 0x29be1538a250736 0x15b253ac5590d61) (w 0x1aea557c2a7155e 0x7ac2d58aaf0ab2 0x1c3c35882a7144a 0x7ae53786b70596)) (q (w 0xdc2512c1490d35 0xc7412680170726 0x71c00c81c094df 0x2b3e48484be955f) (w 0x102a49bc0e3126d 0x129a582ca8106ae 0xccc1fc41918322 0xd4425e446b88d6))) (q (q (w 0x22cc2d14b0d835a 0x9a443d880e961f 0xc41aa487b857a 0x95c5898ab49653) (w 0x9d259ac0bd12de 0x156c3a94b3b81c6 0x41404881068ea7 0x12ce52784b29683)) (q (w 0xd7a527c6370921 0x14ac04c4b47866a 0x1284012849e8a57 0x2d2e06583fa804b) (w 0x40a5b0c33107f1 0x4125b7c0d7015a 0x28843074b7381c6 0x12825bbc2f116eb)))) (q (q (q (w 0x75c0ea87e510ea 0x99a0eac4df09b6 0x101a0ebc65d0c1a 0x36c13b44db8cd2) (w 0x19a6120827089bf 0x71235bc92d0d6d 0xff23f2c055030e 0x287a19dc33b019e)) (q (w 0xf42b448758482 0x2dee01e83568ad3 0x95a46fc8df0519 0x18a44094b7d817a) (w 0xa36230828d0cd6 0x2e061de84610911 0x2e0e1f980b708a9 0xbca5c4c0b70201))) (q (q (w 0x139c0bd486b90d6 0x23844a9417b89d2 0x39449444e9866a 0x1242470c3e30492) (w 0x1adc4ef49298772 0x1ff40ea875293bf 0x75639a89df0d6e 0x14b235bc03b06a9)) (q (w 0x124239ac52f03ba 0x72c2fa47538776 0x1ff615b82ec8beb 0x12ba2fac5f50341) (w 0xda425349df8a02 0x27264e485669717 0x17b25c6c0bb0205 0x2e22000c02b0002))))) (q (q (q (q (w 0x11cc26e402b82d6 0x656153819488e7 0x94226ec1930c35 0x26f437845ed852a) (w 0x1d8c4de86ec9713 0x2e460268646971f 0x1d9a457c0b5115d 0x7ac35f4b899712)) (q (w 0x26920f5c6a10d7a 0x6c425e49a583aa 0xb1c16681d89727 0x2d5a5cac1d504e6) (w 0x7544594b5783aa 0x2e5e27584a69167 0x1b9a5ccc5890949 0xff25cdc75d1456))) (q (q (w 0x143c25d43fd8196 0xb442cf4b9d892e 0x2e7e06f86468b3f 0x267448a89ab01aa) (w 0x1fac3b8880d0482 0x2e860ea87590d7a 0x167a5c4cb890d5d 0x1d6c39f87410ae6)) (q (w 0x1e2c4de86e68b3f 0x16ac2cf4ba38d4a 0xc0a2cfc75b0e82 0x259e0ea817112ce) (w 0x1d343a7883b1021 0xb2e0ea82ca9077 0x20f20ecc1d503b1 0x7541c5483d83aa)))) (q (q (q (w 0x18e60ea86388717 0x23aa487c1d5121d 0x75448648eb83aa 0x25d60ea8974921b) (w 0x23f2453c1d5114d 0x7540b348fd83aa 0x26d60ea89b482cf 0x2702477c1d511dd)) (q (w 0x75417449c183aa 0x23660ea88d885d3 0x271a4d5c1d51355 0x75400349c783aa) (w 0x27ee0ea89fa800f 0x32005c1d50015 0x754182400d83aa 0x29260ea8a48860b))) (q (q (w 0x297252cc1d514b1 0x7544dd4a5d83aa 0x2a2e0ea8a8a9377 0x1c6a119c1d50465) (w 0x754523471b83aa 0x22060ea8880948f 0x19e21e2c1d50789 0x7543d0467983aa)) (q (w 0x2c3e0ea8b0e8f43 0x2422567c1d5159d 0x34c32341d583aa 0x2e8e5d1875c9213) (w 0x2e263a58b890fc1 0x9da5d2c0070e89 0x26f436e4ba781d6 0x17fa5d4c6c90d82)))))) (q (q (q (q (q (w 0x267c5874bab8576 0x1c0068726975b 0x2ec60068646975f 0x1c006800b0ec1) (w 0x27160c489c49767 0x2e96006800b1749 0xc0c184822b0595 0x61427784a0976b)) (q (w 0x61427784a6976f 0x20f444082fe89df 0x2ed414e88809773 0x16ac37181611146) (w 0x2ef638d889c9777 0x2efe003800d0c35 0xb2c5e0c881060d 0x16ac5da82ab053a))) (q (q (w 0xa9c2d58bbc976b 0x19e40c281c8977b 0x2c661728b189787 0x22925e2c2e503b1) (w 0x90c4e848d991b2 0x13e454389c0978f 0x21c45e381810736 0x2364591825704ba)) (q (w 0x1fc09d813e8737 0x2c5d8413b81b2 0xb9447148d9800e 0x2a1e2b98bac9383) (w 0x1cda502c2e51409 0x57c33a4bad8b4e 0x5a433b4bb182b2 0x41a5d8cbb10d82)))) (q (q (q (w 0x9fc3514bc980b6 0x2f3614889c89797 0x2bca5e7c239038d 0x22cc5484bd18312) (w 0x22cc48788a09523 0x1dc04348a185c2 0xcc45a689cc97a7 0x180606f860097ab)) (q (w 0x2f5e111822f03b1 0x2d6c29183830231 0x148e0c489048233 0xb6616f82d903b1) (w 0x12125adc1eb0d49 0x2f664718903075e 0x2f6e23c84810f05 0x1c8436288af0e3d))) (q (q (w 0x34005800e97bb 0x55c1544bdf800e 0x1d2c58d87d497c3 0x2bc05f86a897c7) (w 0x90444a40af8d32 0x1a2c3ba8682912b 0x1a2e025805b00aa 0x242a5cfcb9f0ee1)) (q (w 0x8bc29f4be58492 0x2c5df4be78a1e 0x2ebe0058bae977f 0x242a5f4c2c703b1) (w 0x15444344beb8482 0x7e40d04bed9216 0x2ee60888bb883f3 0xbfc1ce823500d9))))) (q (q (q (q (w 0x1b65dc883d025a 0x71a1cec1a9174d 0x22040e44ba797ae 0x3f25dcc1890d86) (w 0x20f25f7c04b01b2 0x2e1e5c383090456 0x6fa5f4c2cd17d1 0x1aa25f8c1a50096)) (q (w 0xb641ce88b101ca 0x2754452891511de 0x2fce34d82410d7a 0x6fa5fac2d909bd) (w 0x7125fbc8ef0402 0x2f8c3b34bf9835a 0x2d344b689f08ecf 0xdb41238ba697c7))) (q (q (w 0x2e9e0d58bed1216 0x208619a882107f1 0x1892455c8ab17d9 0x58c0804bfb8096) (w 0x1b7c25e4bfd81b6 0x2446488852e8dbf 0x1bea4e6c9cd07f1 0xadc2ee4bff8292)) (q (w 0x2e5417445dd87f6 0x24325cac241122a 0x94c5fb4c0196d2 0x2fde1208c0084a7) (w 0x2e9c600cb29038d 0x25b41d581d9045e 0x209c434856f041a 0x9d4123855104ee)))) (q (q (q (w 0x28462808a10974f 0x2f3a601c1851235 0x3643304bcf80be 0x144c25d4c0581a6) (w 0x764270897e980f 0xfde0ab83f692ff 0x71a604c2230391 0x1512605c223034a)) (q (w 0x14642a14ab99572 0x303647785890446 0x2872607c4790f35 0xacc4bc4a1d8092) (w 0x304648d81d892f3 0x3042609c0cd135d 0x7fc4778b2b131a 0x184595c1c50392))) (q (q (w 0x27044774c118312 0x34c39349c184ba 0x6ce28e81b28e4f 0x305602a804b0c8d) (w 0x305e31180d30de5 0x306605a890f04b9 0x274260dc03d036d 0x97415082a71382)) (q (w 0x29fc27c8a629383 0x21f615f887c89f3 0xa324e8c1891655 0xdb42584a638a02) (w 0x6040ec4a7f967a 0x2cae12b825d0486 0x8b450e4c1d921e 0x307e2ae877e943b)))))))) (q (q (q (q (q (q (q (w 0x1d022d8c2d70b61 0xbc2156c6c7055a 0x14842d14215842a 0xb5621882d49843) (w 0xd8402a804b062d 0x308e0c4877513a2 0x1682607c481181d 0x2f5c28b81c7040a)) (q (w 0xe6e1cd82a111de 0x3002612c2dd17ad 0x91c41383ab17ae 0x2fb60d5890b17da) (w 0x2422613c04b0cbd 0xe8c1ac490981b2 0x12fa614c37506f2 0x6ac5d34c2b89fe))) (q (q (w 0x30be28d8354985b 0x1c9a36fc1ab0dbd 0x165c413472781b2 0x30c60d5890b04ee) (w 0x2b7a04fc463013d 0x25ac1894adf82ae 0x30d60ff81b69867 0x24e61de89391025)) (q (w 0xbde44082f70e09 0x20de3b788370df5 0x6ac434836d038d 0x30ae1988c2a86db) (w 0x16c5fa81851525 0x30de1e1852e9527 0x2eaa56cc21b15b1 0xb944814bab8572)))) (q (q (q (w 0x20f45e049038a3a 0x5845c382ab053a 0x2f0606c8650970f 0xf0c10d891117c1) (w 0x30e601b835497c3 0x238a387c70f0595 0x16762b9859d075e 0x12fa61dc09104e9)) (q (w 0x13c41654c3d8a22 0x310602f8706987f 0x162c18084f11079 0x1c4461f88709887) (w 0x31162888544987f 0x311e3f484d11005 0x312619381930945 0x151a625c4ff0a7d))) (q (q (w 0x8cc18f87a1078e 0x151e250849f0aea 0x151a2bac881038d 0x13ac4c28a570a92) (w 0x2b3628e8acc8a8f 0x1c3c471843717b1 0x313628e84ba97b3 0x300c44081d50381)) (q (w 0x1b0e24b86c30312 0xe8c35886e906a9 0x151429f8acf09d6 0x75411b89b50a26) (w 0x2bca374c29d0556 0x1ac2193c3270316 0x313e35586b90a8e 0x314637685470de5))))) (q (q (q (q (w 0x26d415582cb1599 0x1e4e3c98be8959b 0x34003800b0c49 0x1f9c26487e28c4b) (w 0x315652b823298a7 0x2f9a61ec3411879 0x7546264be789e2 0xf1c6224c4d83b2)) (q (w 0x1c8c60886a4988b 0x316616e81d898af 0x14fa4a8c22912a1 0xf1c5d24c5b83fe) (w 0x316e1048c5a98bb 0x128262fc8b50d7d 0x30aa630c02503be 0xb745e24c638336))) (q (q (w 0x31964178878978b 0x15242bb8a3503b1 0x31a616c838a98cf 0x274a23cc4791765) (w 0x105449b4c6b8482 0x1c9e06d8726926f 0x20ea5b7c41516dd 0x243c4bf483b8afe)) (q (w 0x16de2db896692ff 0x4ea4b3c241178d 0x734543413b8012 0x5ee26b817a950f) (w 0x1b20fbc19d03ed 0xacc44b406d82ba 0xace26384ae82bb 0x4ea0adc15b1439)))) (q (q (q (w 0xb7452e413b8706 0xf1c28c8544895f 0x135e0c48360898f 0x14543808c250b41) (w 0x2fb41d586b68a33 0x142235bc9f1169a 0x12bc38845fb8bf6 0x225e2d385731206)) (q (w 0x3082481c1550d31 0x168250ec48105ca 0xf5c6204bc78402 0x2f5c0d181c69843) (w 0x309645282a111de 0x1cba620c8ef1655 0x1ca2636c72909a6 0x318c2ca4afb95f6))) (q (q (w 0x207c230862703ae 0x9ca631c653105e 0xd241894c6f8aa2 0x1c445f388b298e3) (w 0x74462647118b4e 0x13143a741d197ae 0x31ce2ad8be78e9a 0x13fc13c82b70b29)) (q (w 0x32425e84bf0aa2 0x20bc31383fb0662 0x273a63ac461103e 0x12742d38b9d0372) (w 0x22ac35b41b989d6 0x36c637449d8f3e 0x1ac426286b29157 0x18459e8c40939f)))))) (q (q (q (q (q (w 0x134c26287b898df 0x1edc26687e298ef 0x2ca45674c7798ee 0x2b3e0e98513167a) (w 0x2c0068007062d 0x278e4f18c529653 0x9c42a882471899 0x2f8a629c1ab1166)) (q (w 0x13243a74be3841a 0x129a63cc55b0eaa 0x31ee29181890b12 0x1ee63de84c90f71) (w 0x2a8463ec583093d 0x113c5df4c7f8646 0x24442474c818886 0x320e168859c9223))) (q (q (w 0x1d1a642c4490fb9 0x156c4f4883b0646 0x1e409f483b8ab2 0x13d419484a4990f) (w 0x6ac6188ba69913 0x1b7c01d8868974f 0x322e10081d88dbf 0x2ebe221844f175d)) (q (w 0x3236221844f17bd 0x2e92647c55b0e81 0x62c4834c91889e 0xc4c4344c93892e) (w 0x60c3ca4c95862e 0x3ac0728c9505b2 0x2f8e5f189f0992f 0xa4e14982970bfd)))) (q (q (q (w 0x1aa214bc55b0d41 0x3ac072867300a6 0x9c434d8157192e 0xef42a886cf118a) (w 0x1b7c35f86a50192 0x1ae44228ba70d5e 0x16ec46e88b51232 0x1aec48b856f0ad6)) (q (w 0x1a7c35181ab052e 0x114c36c46cf87ea 0x326e31686be9933 0x3276350855b0d75) (w 0x158435888f512b5 0x218c0cd866b0c52 0x1a9431686710c1a 0x1a8464e85bb0d5e))) (q (q (w 0x317c64e89190d9e 0x2d845a6462d993a 0x2c00683108d9f 0x31d2431c32d0652) (w 0x114c3644c5f8356 0x1ffc1de8aca98eb 0x327622986c69597 0x15aa386c6310e19)) (q (w 0x114c3684ba7974e 0x328622986ca993f 0x2062420c8410add 0x1b7245fc463117e) (w 0x110c6484ca388a6 0x66c61586269923 0x207c41788d30b2a 0x234e15f84611046))))) (q (q (q (q (w 0x2f92327c64f07f1 0xecc01f4be581aa 0x1652615c34f0982 0x256411f464f8c9e) (w 0x329619689e8847f 0xb1441ac0cd1069 0x32a62ad8660994f 0x26d22edc5db0c91)) (q (w 0x8161838309040a 0x13ac191875f1661 0x4e00981788c93 0x32020bccacd187d) (w 0x26523afc2d71666 0x16bc24248b7916e 0x16be2d084430b12 0x9c2566c061118d))) (q (q (w 0x145c2d74c3f8aa6 0xa74165823303b2 0x15643b442338556 0x15cc4c289e89957) (w 0x32b61fa84870466 0x26146568bbd0251 0xfd424382330ae6 0x1cf404c86be8467)) (q (w 0x1c8a656c75b090e 0x145c1fa85af0446 0x16bc100853e8b5f 0x121c2ac877f09d6) (w 0x1e143a088ef0a2e 0x145e2ac877e8403 0x1e141008573130a 0x2e945de875e8403)))) (q (q (q (w 0xb5c2278b330886 0x113c2ce87f88b5f 0x16be16b85af0886 0x1292657c18104a9) (w 0x15346574a8d951a 0x8dc44e8c43107a 0xb745994c43854e 0x32be52e878305bb)) (q (w 0x2622658c8230f59 0x150a659c161017a 0x13c61d284f103c2 0x150e0e681cf05cd) (w 0x9c4139819b10a5 0x2d562218b5490a7 0x14545ab84f111cd 0x2d5e2408b1889e3))) (q (q (w 0x1f6265ac55b0e95 0x76265bc443089e 0x15dc6018bd7169e 0x26d265cc4eb0a92) (w 0x19125a7c237169e 0xf343dc45f78bee 0x19162ac87e6879b 0xc523dcc1a31369)) (q (w 0x89c4da4cbb8016 0x16be2d78232844f 0x31665998b5718b1 0x2eca23cc48108f1) (w 0x2c642218a5d05ba 0x113c2b9874f08f2 0x734114801485bb 0x1cf43af823288f3))))))) (q (q (q (q (q (q (w 0x14a42d742338e46 0x2f6c58c8cae8b5f 0x15cc29482010886 0x80612785af089e) (w 0x15cc5998b57095d 0x1c7c3708c81095f 0x17ec19e475f8e7a 0x189c25581fb0742)) (q (w 0xafc067859504ce 0x1b52133c46116ba 0xe860aa833d88a6 0x12ae6588631013d) (w 0x208c40f882f04cd 0x17ee2ad85ae84cf 0x312a5abc2a715c1 0x1c7c1538a8318aa))) (q (q (w 0x2b825d9c4eb0ab6 0x52434f86e11966 0x1b1411984611766 0x8ce094872308a6) (w 0x7b604681ed0029 0x18c25d9c8710e79 0x13c404f87211962 0x156c39e875f1902)) (q (w 0x12bc36044f18476 0x55436e86c7191a 0x2eca3afc453029e 0x163a278c4eb09e2) (w 0x18c4109882f1896 0x163e230848b10d6 0x2041e5822903d9 0x32343608a4511de)))) (q (q (q (w 0x53c0aa81570d8e 0x15fc148858f0286 0x2bd2040c44f08a6 0x127c19883230972) (w 0x13fc32a856711fe 0x8ec2458a830c66 0x11e40ec422988c2 0x2a341e58079031e)) (q (w 0x1b1c64686c1148a 0x50c0a7815502ae 0x295c2a4854d0452 0x156c2788081130a) (w 0x8cc11d8453089e 0x1cb409484eb0afe 0x122c0a486e08103 0x1ae415486728467))) (q (q (w 0x1a640a9867288f3 0x1745b0837089e3 0x554562458f8852 0x21ae5ab87228cab) (w 0x2e620cac1950559 0x1c431800d062e 0xab622784430016 0x1cf4387859d1901)) (q (w 0xde247fc1290e46 0x163a52bc42900ba 0x10a455a458f8646 0x156c38f869f16fa) (w 0x1cdc56587290646 0x23fc094808108c2 0xdc2435c23b10d6 0x22144c448f591ea))))) (q (q (q (q (w 0x1a7c0a1855b0e3e 0x1cda435c72310d6 0xed42c748ff8102 0x163e565848f0e52) (w 0x320447c82b70b39 0x148464049898476 0x118c37082e50b42 0x1c7c477898908ae)) (q (w 0x1cf4148886b0ab6 0x2626527865a8a43 0x262c2c4854f0451 0xc8c214855b0e3e) (w 0x8ec2308acb0e52 0x23fc09485210d3e 0x2f1a114c86b0caa 0x1a7a11ec23d0406))) (q (q (w 0xed411e801502be 0x55424080790922 0x19ec04f86c50dc2 0x13dc27a84531902) (w 0xbac39e88710d3a 0x8ec2b3865b0c6e 0x8a443581290102 0x2c84640422991fe)) (q (w 0x2acc57d8731092e 0x4a404082290e7a 0x8f654d85668453 0x13d632a84610476) (w 0x32041a089831505 0x1cc432a849708c2 0x8a427a8ab315f6 0x1cb4040812910d6)))) (q (q (q (w 0xbb410c8baa8103 0x11c07e422985e6 0x140c19c84ac89eb 0x19ec2c7869e8673) (w 0x196c40f86370552 0x249409485670ca6 0x16fc39b83f50b56 0xaa624380810e46)) (q (w 0x1cc4256c49718f9 0x1ca419182a91566 0xfd42d589251596 0x20439185bf0e6e) (w 0x2932154c129090e 0x140e275849718c2 0x2bec39883230959 0x196c31b8b80895b))) (q (q (w 0x16fc39b873d0ace 0x121c04087230b56 0xf441e48bbe8a43 0x19ec02e88f50b13) (w 0x2b14214832302a6 0x1ca42d5873d0886 0x148424380810e46 0x4a42b38653103e)) (q (w 0x153c25242a98552 0xaa6154869e894b 0x16fc256cab30959 0xaa439184870102) (w 0x2eb449242a98252 0xfd4248848b077a 0x196c31b84870102 0x116424545218ace)))))) (q (q (q (q (q (w 0x148629087288b1f 0x21ae2438bad0101 0x5f405185ed111d 0xbac2e68b970c92) (w 0xde2051c4290646 0x1a7433d805d0b12 0x2a6c23080a310d6 0x148419184290886)) (q (w 0x4a424380810ac6 0x18dc32e85e10552 0x2f72051c5670cb6 0x1cc443c8503049e) (w 0x207c09488130e7a 0x158c17585cd0146 0x194c41784870102 0x18dc24783b50552))) (q (q (w 0x21ac39485670cb6 0x140e1fa886b124a 0x18dc28188fb0e51 0xfca281c5670cb6) (w 0x22400e801f094a 0x4ec03c805d001e 0x323452286c10792 0x1a745d884530b06)) (q (w 0x118c65185a716b2 0x1c4c54d845708c2 0x28c28183230852 0x4a424380810afe) (w 0x159c32d86370552 0x12964c485668147 0xaa432a80a30d3d 0x1e7c4d188ee8147)))) (q (q (q (w 0x2214390824104ae 0x1b842ad8c130e3e 0x1c843938c688a07 0x18c45708b8511a6) (w 0xcb4281848b092e 0xd6c57a8497093e 0x1cf409484eb0146 0x55424380810b4e)) (q (w 0x2212154c2a90d8a 0x1ca421486490ab6 0x12b422981290552 0x28c09484870102) (w 0x169c49242a98d3e 0x4a405182a9095a 0x8ec243808107ea 0x16fc2d78cac8103))) (q (q (w 0x156c3aa40a38ab6 0x12b605d8bc08553 0x27a2281cb870dc5 0x148604084870132) (w 0x16263b48c5f0fc5 0x1b9408280bb0e4d 0x21dc0a480610512 0x16be0a186c90ec6)) (q (w 0x328a2f6c15f0e0d 0x1b0232ac78b02aa 0x8043a0471f88a6 0x8f429086550ebe) (w 0x169c32a475f8ab6 0x195611e85210ebe 0x11ac0d085f70a11 0x165406781fb1026))))) (q (q (q (q (w 0x145c15f8a7303ae 0x159c329882f103e 0x68632a85290a42 0x1e418e84430f05) (w 0x19fc1eb893506f2 0x18422986cb02a6 0x99c373877910ba 0x329c11e81430342)) (q (w 0x159c32980810caa 0x145a0d0c5290a42 0x15642c441d78a42 0x19542b3865315a2) (w 0x1d1a235c1a10102 0x2f46124509971e 0x2d0405d862e8b13 0x1d7403082890f56))) (q (q (w 0x107a2fbc77910ba 0x195634286d1016e 0x36c32a842915f9 0x55c38f865598ea) (w 0x50c2fb814f02aa 0x2040d0846b047a 0x224462041a18a42 0xaec10a446b8eaa)) (q (w 0xdec10ac2290526 0x1c7e2ac87b68bef 0x21fa3afc429165d 0x36c20f479f8ab6) (w 0x14840a7851690d7 0x27bc20f4517847a 0x19fc2ad8741017a 0x207c0aa81530dce)))) (q (q (q (w 0x2d62438c5670ca6 0x145c43888859256 0x18dc04085210342 0x68611e85670cb6) (w 0x1b2433a886b0d81 0x1de44f788cc8a2f 0x21ac05e8c8e90d7 0x54c42e86e70cfe)) (q (w 0x194c40f81550292 0x27bc07f467f8ace 0x20438f842900c2 0x194c40f867f0f3e) (w 0x8f40a185210ace 0x16fc53641a18342 0x16fc2ad85028a43 0x323c04081a11846))) (q (q (w 0x684281c0811846 0x1c7e11e814902aa 0x2f0c0e381a71369 0x1d6c274874f0f3f) (w 0x19f45dd823500b6 0x2642ad87550dc6 0x5240d08081090e 0x21ae38f823d02a6)) (q (w 0x1c7c435892b0f09 0x196c31b823d02aa 0x28c650471f8ace 0x8f4281814f194e) (w 0x1512051c1a10e3e 0xf2c28a82390b4e 0x114c6468a450dba 0x318c4e645038afe)))))))))) (q (q (q (q (q (w 0x55c28182bf0ab6 0x207c0408c230146 0xd6c0d085670ca6 0x3272051c23d0e3e) (w 0x140e43f81951646 0x211e42383350fe1 0x19d4363805b13a1 0x1c7c051888490d7)) (q (w 0x28e2b3865b0c6e 0x156c39f86b70e9d 0x194c40f83f51026 0x204611835b0ace) (w 0x1d0235bc0a30342 0x1b3c423471f962a 0x194c40f80810eda 0x1adc05181a10ace))) (q (q (w 0x159c32d86371256 0x2b40d4800e8147 0x19d428b8a930176 0x234235bc6c90d82) (w 0x14843bc885d0646 0x156c3a346c989d6 0xc8c21488d08d9f 0xbfc15b8a20908f)) (q (w 0x8d438389b510e3 0x1bb434287c300b6 0x12241da8847176a 0x50c0a481530cfe) (w 0x18dc3298081047a 0x28c0d085670cb6 0x1b441da88468cff 0x2f7a244c4530912)))) (q (q (q (w 0x211c1e884430792 0x1222383c6d10cea 0x196c31b80810cfe 0x28e05181a10ace) (w 0x1b8c3aa85bf170d 0x2643bf41a18132 0x19fe4f485590913 0x28c040848704fe)) (q (w 0xcf62ac833c910b 0x1da40648beb0fc5 0x27a42ac83fb1026 0x22142458631103e) (w 0x114c28b48cd8102 0x55c140851790fe 0x22140eb814f02aa 0x22160518081119a))) (q (q (w 0x1d0440f870d0a41 0x2042758c23153a 0x2336051827f04fa 0x23043c280990ea9) (w 0x20424380cd119a 0x28c13f827d110a 0x308c0d087409183 0x195c3ad48cd8a52)) (q (w 0x2640d08bbb077a 0x195e13e8081090e 0x2b5c3c08c4d0f15 0x74c247863115a2) (w 0x31041de8993039a 0x1d043c28189017a 0x9fc46088cd0cae 0x28c040848704fa))))) (q (q (q (q (w 0x156c5d241d3910a 0x14fc1d38443089e 0x13ac2df82370a42 0x22140408c23191e) (w 0x18c45ea88648caf 0xef42ad848f0e7e 0x20424380990552 0x21960e9888506b6)) (q (w 0x21943ae855b0e3d 0x74c44280810cae 0x26a45ea88668caf 0x1c7e140835b1846) (w 0x1db43aa88911635 0xa045ea89a88edb 0x1dac0d384bc90cb 0x2f462085e31326))) (q (q (w 0xfe419888650312 0x123c318881f1026 0xa0438f876d077a 0x28c04081d30cae) (w 0x140a0e9c88506b6 0x6843c243f98292 0x16c11a879e8a07 0x65403686c68caf)) (q (w 0x195c33e815310fe 0x1d3c24b8c931806 0x1d045dd875b09d2 0xfe446685030dc6) (w 0xcb45cc406d890e 0x1b9c4c98bef0c5e 0x62405e87751646 0x9fc1fc806d0132)))) (q (q (q (w 0x50c040848704fa 0x53c2ad83f8832b 0xfe644281d30102 0x62405e85e30eb9) (w 0x121c2ad806d0132 0x22140e981950102 0x114c35b406d8146 0xfe4036815502ae)) (q (w 0x20444281d3032a 0x2643bc406d8146 0xcc444641958e8e 0x1844238375076a) (w 0x6540e9c3230852 0x121c13e827f0cfe 0xfe603680a30102 0xc8c1ba833110cd))) (q (w 0x654214806103ae 0x156c0368081090e 0x2f4064875e8a07 0x15644f483fb0f6e) (w 0x2042458631103e 0x67d80da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509329287318229720836256817223876612),(2,1026939475719528595),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(9,1315106069726666765),(10,515044718053547161499015979150),(14,7674566192526900969608),(17,972885831676248197),(18,8707894651362471149736),(21,972883632921452694),(26,113260906135695),(54,626443905755583172196470284361),(64,1139503072822435927),(65,1144045712428351662),(73,1491011),(76,1008912431551160473),(78,19647332235249631732432918),(79,1585320400987365407),(80,968373436022988947),(81,626443905755583172196470284344),(87,815235105438089244),(104,972887482822893715),(132,14093884491596093202487),(135,17114800353),(137,75564874335441879278280851),(138,9408879927867479834831),(140,326710787595978910934708934924408722735250),(144,999917878962176135),(145,62870636594536925292011662),(146,8191327264457945718919),(148,15302197369),(154,8191327264457945768071),(157,67103020661321796974485639),(160,7969808679346279424133),(173,6383334645262242160775),(174,139100368904339),(179,9445746381770133438623),(188,9445881522748665946305),(189,279807395833728110513388732462),(191,9408812373322373521543),(198,99517413433477),(200,1062975419295572101),(202,67707225357241172101693492),(203,8412530547011919970436),(208,626465366845505243241809084446),(217,1148554809681133743),(218,69520245214845787398537369),(220,9408979020804251230377),(229,1769972931565568044),(232,42540468476325277654113990845044048041),(233,567037292750828402009266905120),(234,1040433780048076967),(235,76472970495040176807141440),(236,12483674284),(241,7969898762884168753285),(243,76169411045732989051043988),(245,869278299422949428),(246,515044718533180521813973803150),(249,13577312602188096593959),(250,210015244132399),(251,13208337187765825708079),(252,1324114369768120326),(256,5192928284428313408957577704431680),(258,9445872482559699771552),(266,8194885795656482901272291365355549),(275,1139543209829441713),(276,8194885795656482901274490455908384),(281,12987264519496851505181),(285,1376313),(286,4464580493531580661792),(287,76775644847480476873769104),(294,118761350340756),(297,626455393059973521956687487112),(307,8376949636931620381092710065831991),(322,972895731106570390),(324,905316444572688532),(326,4685968447312595968073),(329,14905446628856040898589),(331,12080840825),(333,139104932602009),(340,131953475919984),(342,1139536613632090276),(345,13208364209366677250121),(357,140200686117036),(362,136905372737689),(364,105015642783903),(366,633902378470253128619976867892),(372,9371810781190369230996),(379,9482495749231985631398),(381,711654512695975969),(382,77077544414117043620905126),(386,76473450326598463895363729),(389,67405584369311056089612424),(390,1031443076017758341),(391,569519521424225367597751271558),(392,108311694327940),(393,109411205955716),(394,116008275722372),(395,124804368744580),(400,7969930301278451204229),(403,1040457421494231173),(407,138552827387990),(412,13208377720715449393231),(413,1540287703248461831),(414,139103522725916),(422,1148557009912447198),(425,4665484109443757495728421985124487),(426,963883583378350214),(427,1035941177416278150),(428,1035945575865442438),(432,1139543212245663908),(433,12101681162681919782980),(435,31435650338658765123092488),(438,69823804988457783896965289),(445,14942340130748496445506),(447,112709740839044),(448,113809252466820),(450,15302197373),(451,120406322233476),(452,999917878961578119),(453,1040435979809554582),(456,972890232944377992),(461,42540468506036744959133292357422841992),(462,855784545857036423),(464,9335079376994165071905),(480,111225344864159680946511889),(482,1013429776953188487),(486,1080990367828877417),(492,72846082459332233862955144),(498,1148538315999994054),(507,1585320400047841297),(508,5131828475949737346633484569337888),(510,1540278906014588947),(513,122608969900183),(527,6235715653377287422097),(528,1085493419378811016),(534,16711950537),(535,8301940149613870915732),(537,16711753881),(540,124259512500402),(557,122408425186410819356295234),(565,76473413311499930048528436),(566,1540300897387995167),(569,1148557008301383839),(572,106394327247869062666764320),(577,5152286701149998147341654684778638),(580,68917036674623336392458304),(582,12986944728737794727953),(588,15436906723),(590,4888632711997101684569102143922308),(594,4464580493530641137696),(597,3579060199205120696351),(598,76772656299278158347255934),(599,77380661434357069821419679),(600,1085494517078286505),(601,7261652348774667755357265938145318),(602,1121527164602957921),(611,9445818447062430515375),(619,9335137994716478873769),(621,8191327264456335212694),(622,8449424029661579591814),(623,855784545655709849),(624,140204578291884),(626,111225787599526599590420497),(628,4685981958111276752969),(631,1085493417432424617),(632,702645114417979425),(634,5903647236803349586055),(636,77078356174462170833584300),(637,1135039063399170220),(638,1135037413527748780),(641,5131828475949737346633484569411616),(644,77076400387152422738755614),(645,13503584177088541343790),(646,13503584176538181550126),(651,626448742639228046705904812048),(652,633902378027445689816462991519),(656,9335137998563561709737),(657,1031427681043259561),(658,1144046262788145326),(659,118210654806169),(661,905329640121639065),(666,77380587633869978248642737),(673,864796144030818462),(675,77380587593330981982445756),(677,1153061708313116883),(690,17114800369),(692,972895731106242695),(698,869296994006646920),(702,1017933926738911410),(708,76473450245527072257810568),(711,1585320401255981088),(712,1720444884026400823),(718,1153061709319626942),(719,76472749255711228795732020),(727,450661257171830393217426571297),(728,9408965514402811355295),(731,77077322904563873509220500),(733,16980582625),(736,9335065917328211574932),(737,77380661420845722727334094),(739,16711950529),(744,1751936540138848260),(745,9372081033455855206592),(746,1769950938648330244),(747,14499618272979467206722),(748,1823994134176776196),(749,277332120402588641210264829996),(750,860257354125074454),(751,240188780329896536974230421536),(752,3547445),(753,100617461989524),(756,9998612718994336612418),(757,3547409),(758,62870599741582273896652936),(759,3547421),(760,3547423),(761,3252517),(762,32040297616812779986280454),(763,3568273057008844520987282489614879135558271005),(765,633902378470253108276461576279),(766,1783483730447679532),(767,1819512527466643500),(768,855784545856987271),(770,3416373),(771,1031427681043259565),(772,29319661219447290957447199),(773,4685896367175817945126),(774,3547447),(777,36573843258876829008003104),(779,3547457),(780,972888032578699411),(781,92368775725188),(782,15302066301),(783,3449161),(784,3514697),(785,1026900988382969956),(786,981897982156275784),(787,1540300898059345990),(788,3449175),(790,1139537711398584407),(791,864771401797632064),(795,3514721),(796,77380550699847784177467564),(798,3383655),(799,3449191),(800,3481959),(802,131956697145456),(803,1134987379439861884),(804,9335137994715807948948),(806,3481969),(807,7748727289405614060789395989651518),(808,1143994578694602878),(810,5131868101820050614082506135404560),(811,626467483793963237340257394833),(815,1080944183911415920),(816,1116972980930379896),(819,3137889),(820,104465887043750),(823,69825498456095),(828,7121289985950399848601),(830,5132014176627663931417106089435168),(831,8412724196847087722560),(832,1062976521021857961),(833,657604719426961424),(837,6678482547141717557264),(838,8486529173794392449040),(846,1585329197751476241),(851,67),(852,83572682702980),(865,9335092958717990576297),(868,626470506108579827907201400896),(870,999919528296767638),(871,109963243364424),(879,69823804974946435258982551),(884,42540427911503954103282411508482777188),(885,711649014467035166),(895,1144031963700273247),(896,9445881516149314232496),(897,1040449724912705683),(898,104466155495590),(899,626466877117277499192378621968),(900,963850593599782998),(901,96718751334932021088878623),(902,1855597951952076832),(903,1148557008569901247),(904,9408979020804250853545),(905,125907571515539),(906,1085493418707771593),(907,9408969986663605567636),(908,8523422693281852891271),(909,9408979020801700782261),(910,9445602256685983105184),(915,716156463525953590),(922,13577312605488242360365),(929,972895730300788883),(930,810728206269186100),(937,1585329197751574560),(943,905316444102901908),(944,1035908187637710950),(947,67706081564503874487107636),(954,1031423831812808851),(955,1008886589873487968),(961,981897982156210240),(966,8449626707038980866180),(967,1031443075883933832),(968,8449559153044570308740),(969,9334921801040758481065),(970,1040432130579267720),(971,8412530547011919970441),(972,77380661434330680401559725),(973,1117012568181407864),(974,8523368653936427344008),(976,981897982156251301),(977,96717644530288698296041501),(978,9150409303414520447096),(980,977365239832690760),(981,7969898763983680381063),(982,11437373174605389684767),(983,299612925157333124148669841425),(984,1724912745901907990),(988,9334921799941246754983),(997,981902380337037398),(1004,1008926177124515936),(1010,815244452427931781),(1020,1080983771162443888),(1022,11806776430441095692320),(1023,1693419987928686648),(1031,96716463916146683877253149),(1032,129757876101316),(1033,1540287703718486089),(1034,104465887043734),(1035,846776247090651269),(1036,12986944724889504325663),(1037,6383316631413488566420),(1038,9408812373322977894598),(1039,3383639),(1040,31435871762645741338132488),(1041,3383607),(1042,1148557009174143198),(1043,130857387319462),(1044,125908511432852),(1045,623994626029937016361509421204),(1046,140202162249881),(1047,3383679),(1048,689133764974657566),(1049,1148524020133838998),(1050,4685896380920115945503),(1051,9150404802562061434967),(1052,972892981723308165),(1053,9334863215757930315848),(1054,106115691282591),(1055,7969862721992052097160),(1056,1121495271315406900),(1057,119307280253000),(1058,14563606600),(1059,1031438677367398553),(1060,1157494381789249600),(1061,9261116804849248575636),(1062,314470019017617724775464173599),(1063,140204713124056),(1064,1855536379099480096),(1065,470472529852196690280275697737),(1066,1148518521434792086),(1067,1148518522240098454),(1068,1139543212245663940),(1069,824251651548455047),(1070,977386682523910208),(1071,1589822351347335190),(1072,226505905537056),(1073,125908712800453),(1075,436900846740488224),(1076,1040455772025577641),(1077,626466877117277499191036444688),(1078,8523368657784919367830),(1079,139653278580857),(1080,124828712165196411882692702),(1081,109413554888838),(1082,100617461989529),(1083,977381184965771318),(1084,1720444882952658999),(1085,19647258430258387018293270),(1086,1589840493758914615),(1087,84122639171612),(1088,106115355779241),(1089,7969961813278951940243),(1091,900804048113434676),(1092,819739254820618292),(1093,1116976830227611700),(1095,1143998427991883828),(1096,1080948033208582196),(1097,1153054011596349489),(1098,824258248953741447),(1099,9408979020804250837151),(1100,12617949331),(1101,226505905651744),(1102,9445818439365111021737),(1103,968384434159108228),(1104,77076068480927015890034836),(1105,9445881489758954447001),(1106,103366375415956),(1107,105015844151461),(1108,1080989265096024169),(1109,1022421581299966105),(1110,1071983718196240553),(1111,1139511323186667673),(1112,855784546259771542),(1113,140200551833772),(1114,17114833145),(1115,42540427911506070313681473324538732598),(1116,13208332683068834390054),(1117,1013416029299310728),(1118,227055460081686),(1119,3579060207452061687830),(1121,14563606614),(1122,4685909891720205828118),(1123,1085473624411127944),(1124,9445872482559699689625),(1125,38385793119740826197737504),(1126,5132046386042076246026152044822558),(1127,7969898751338826875025),(1129,1022608292601716743620715282487),(1130,16912678965),(1131,125909249630372),(1132,1135026966690889852),(1133,711652310518341665),(1134,2040009),(1135,4685968444013859758102),(1136,100615985537171),(1137,1153061709319749822),(1138,31435650338658765257310216),(1139,1153061709319880926),(1140,1855545175393943625),(1141,9298240002969432588484),(1142,1126024165750956215),(1143,139100905971886),(1144,1157564204603179156),(1145,4685981958111478136912),(1147,1148544911861473446),(1148,29319919406308679548862496),(1149,1585329197751541792),(1150,1153027620096696465),(1152,17181909207),(1153,702645111263600673),(1154,103366375415972),(1155,125909249327237),(1156,9297875169613139968124),(1157,1040432131183288470),(1158,106115557138606),(1159,103915996954781),(1160,279807698175895012607363776544),(1161,34156139369260888378179616),(1162,99517749108884),(1163,16980582641),(1164,16980582593),(1165,1139536614974136484),(1166,9408965508355497320607),(1167,2040023),(1168,29319919505397767626555414),(1169,16912810037),(1170,1144031964371361887),(1171,137454121574547),(1172,1585320400316342304),(1174,2039961),(1175,176478126473248),(1176,279803768798001336046537932822),(1177,62870046267194771252543621),(1178,72845455238512379174199438),(1179,122060220588185),(1180,4169428084752600719433),(1181,53199193175658590463164552),(1182,9150233644883486449693),(1183,96718234826099057001496593),(1184,17181909145),(1185,1720444882482896927),(1186,136905372737737),(1187,52896666541324006669254792),(1188,2040033),(1189,1153060604975915181),(1190,118761685811348),(1191,1126024166086426771),(1192,72845455265533977341075592),(1193,1720444884228038750),(1194,136905305563248),(1195,16712081633),(1196,1144019871287582878),(1197,127008962560166),(1198,963857191877664901),(1199,136354743648309),(1200,8302007728900404797638),(1201,136354743689336),(1202,9150553435095270719608),(1203,633902378470167539337812926622),(1204,138555109965944),(1205,109413689344135),(1206,1144046262788087982),(1207,972865490711117959),(1208,1071983720276615343),(1209,7969808679346279358597),(1210,9445818439364976574623),(1211,972865490711134341),(1212,1139510222534189209),(1213,99516809379987),(1214,1040435979809603759),(1215,9408654724793481027741),(1216,1148524020133937318),(1218,9445872513900143747260),(1219,127008760733831),(1221,972892981387763865),(1222,124807187701924),(1223,1080989268317249641),(1224,99136086640974748669059080),(1225,124806717800596),(1226,8486529194685113376822),(1227,1040432131183132807),(1228,108202919607636519171989542),(1229,9298023808193663434908),(1230,1031423832416747653),(1231,131403921899695),(1232,62569327548887949571621000),(1233,100617462079638),(1234,9335183005420965167254),(1235,963870386419851397),(1236,819754096348635193),(1237,1148518522441531542),(1238,1071983717189468310),(1239,572004985794191382),(1240,138553499181212),(1241,6494006103054195196039),(1242,139101174472878),(1243,130857387729094),(1244,972892978166177925),(1245,1148550411030372524),(1246,1148518522441425049),(1247,9445818439364506919072),(1248,633902378470167533840254664852),(1249,7896021713497137275014),(1250,1031432078955454612),(1251,1148518522240204950),(1252,36573843258877928788131872),(1253,92369245610118),(1255,1035953268822319209),(1256,1139536611954204808),(1257,99517749076101),(1258,824258248953725061),(1259,8855464075059792781364),(1260,8855464076159304409142),(1261,9371972920119112179817),(1262,8412616104406569263134),(1263,108203546837467972772749385),(1264,8412616117600708796470),(1265,1080990369707925609),(1266,138553766936697),(1267,16913301625),(1268,15302295673),(1269,8412616116501197168692),(1270,9298185943824139755625),(1272,1071983720276615337),(1273,8191322758109539254407),(1274,7047444454062500708488),(1275,103366241173637),(1276,99136086640987943144554504),(1277,106115355779217),(1278,1720444883154198590),(1279,111225344864159682825683021),(1280,572010485298741280),(1281,1585336894333083680),(1282,9408965504507206557855),(1283,131957302001836),(1284,77078171589914098054824056),(1285,1085493419445756077),(1286,1026918033095172228),(1287,1026932878649893029),(1288,38387564205356127059689510),(1289,65289669037080275546341511),(1290,9408812373322977894601),(1291,139104865599608),(1292,9150589481488032718968),(1293,76170591758970140002320532),(1294,1148555357825917087),(1295,99517749035161),(1297,7969961827575153287318),(1298,711652310518079517),(1299,127008492937417),(1300,1148557009375576286),(1301,9445881522747390484639),(1302,118761685827734),(1303,138555109081141),(1304,9482446177196128600118),(1305,9445881521098123239623),(1306,1085494518957400239),(1307,1157565308946219072),(1308,9408924972110828986569),(1309,108312969494662),(1310,5172638446277990141194655717916862),(1311,125359358943328),(1312,9445881522748665594029),(1313,136354744500320),(1315,8043748802220925706372),(1316,9408979020803646873781),(1317,1860020734723022870),(1320,8523368657784785150088),(1321,9150670547930928717944),(1322,8412688190593211465860),(1323,936859236566245521),(1324,9408979020803646857375),(1325,38387564200851427920691238),(1326,77380587633869974691815598),(1327,138553498476640),(1328,9445881514501657575622),(1329,4685981958111478079561),(1330,138000857333908),(1331,1144046262788169902),(1332,869294244891959444),(1333,12986944728737324982289),(1335,7969939308477706453125),(1336,118210990350469),(1338,15302066297),(1339,8228220748206916026504),(1340,972891882211819653),(1341,972892981387763859),(1342,138555109081189),(1343,8892371094352428392617),(1344,8523395679932774531204),(1345,572017632325910560),(1346,4685981958111478136864),(1347,9408979010355669123247),(1348,1040432131183337631),(1349,99517749117085),(1351,14462814868921438027822),(1352,9408663734191960457385),(1354,1148550411634622662),(1355,981886983952621719),(1356,3088737),(1357,207264452165664),(1359,756688859769675848),(1360,17181909193),(1361,1035945575395221638),(1362,15302295720),(1363,16912810085),(1364,16912810105),(1365,15100870777),(1366,1008928926440472734),(1367,96768366002309),(1368,100617462005910),(1371,16913301672),(1372,633898146676360541526650388614),(1373,16913465512),(1374,140204444418241),(1375,139104932602005),(1376,12618036868861838041110),(1377,38387453493361538668937248),(1379,436900846740176918),(1380,8191327264458147291289),(1381,36574175444404036694376480),(1382,8892235973167320187033),(1383,596756922297770352370051809449),(1384,1860043277261791305),(1385,139104932995288),(1386,896308694622478468),(1388,111225344855152483302383633),(1389,7785431306752970793092),(1390,17114800321),(1391,4169450606599229415441),(1393,279805582297411222430007156758),(1394,1035950523265114246),(1395,65288193085862103666032785),(1396,1121527164602982497),(1397,7969714103204348756103),(1398,972864940955279495),(1399,14093884491596093440062),(1400,34156213156237183216386080),(1401,127008962543780),(1402,1035937876733272169),(1403,136902151045244),(1404,139104932782273),(1405,1080973873006977129),(1407,16712081601),(1408,1720444884026351671),(1409,136904097587350),(1410,549710667369995835210221011076),(1411,1031424932129906845),(1412,1031423832416821381),(1413,436899197472735254),(1414,1040455773166313607),(1415,9408965508355497320620),(1416,1126026915805282482),(1417,887312492832915590),(1419,1071983719337238694),(1420,9445881516150320652447),(1421,1031424932129874068),(1422,1031448574045749397),(1423,1144046262788145329),(1424,1148544913740783817),(1425,1031427680908943508),(1426,9445881521099398504670),(1427,1135039063399170237),(1428,124809201172684),(1429,846776247426293908),(1430,7969862721992052097172),(1432,1031443076018151572),(1433,9445881516149314142367),(1434,972880885753053337),(1435,999919528296767623),(1436,127008962584740),(1437,968374537145335961),(1438,1085494515534733448),(1439,1396198901773959223),(1440,972865490711109768),(1441,1153054011597381808),(1442,1148550411634393254),(1443,99135754595085519656919108),(1444,1031443075883933894),(1445,1540282755446136851),(1446,1040457421293019305),(1447,633901773564598932896122118313),(1448,100617461989533),(1449,711647912471830561),(1450,139102047010968),(1452,139104327958556),(1453,684616420914888756),(1454,1540300898059345942),(1455,5866753748655930482824),(1457,572010484828733462),(1458,1040435979809603753),(1459,34155991763769906499420168),(1460,869295345343258793),(1461,1585336894332600351),(1462,1121511769090990233),(1463,118207768846472),(1464,968374537145360519),(1465,7969961814378463568008),(1466,176480139853886),(1467,38386863053418398090657824),(1468,9335137995816191828137),(1469,1035941177416278183),(1470,103366241173657),(1471,116010624778388),(1473,623989487689483386902231416985),(1475,9445872482559229943961),(1476,8264708851355110244382),(1477,8707894637619850805385),(1478,972861642218995845),(1480,76169742915970285777748092),(1481,1040455772025577607),(1482,1144014922813980820),(1483,1139543212245418148),(1485,633902378470167539329960165406),(1486,1148550411634647206),(1487,76167972019532010070442038),(1488,76167787439489185514700852),(1489,7084364945110549839902),(1490,981897982156111924),(1491,9187518997881305768086),(1492,54709649410832983379918876),(1493,14905446628856175190060),(1495,139102046830646),(1496,725163654659670032),(1499,1085493419445690537),(1500,1031430429688012936),(1501,631425891714888518797667762206),(1502,9408979020801700700329),(1503,119860593524904),(1506,140200551743647),(1508,7969754636150751002769),(1509,819738703185846329),(1510,57126209557267165752000544),(1511,1085478022457639057),(1512,1040457421158785193),(1513,53199193144132843315757192),(1515,132503634845865),(1516,633902378470199082129605271710),(1520,34156213156237184156049425),(1521,76775645023141754001875113),(1522,1040432130579177619),(1523,8486529193585601749044),(1524,106115691372716),(1525,1040432131384615062),(1526,72846303991423745291264150),(1527,6235720160275651002503),(1528,6494042136800291659911),(1529,55315034729915877442945054),(1530,824253300950163609),(1531,869298644213735593),(1532,1040424433662099591),(1533,60452526669359389095264328),(1534,8302007711304795758740),(1535,9150296695278269636637),(1536,64685132308770367875653798),(1537,1139536614974136489),(1538,9150301217023463555192),(1539,1085494518957334694),(1540,1085463728806461576),(1541,1085463728806232199),(1542,633901773564472832106287243433),(1543,9408956492908697215096),(1544,9335083936124767641753),(1546,9297920205609078169724),(1547,68914417101837637952241694),(1548,815247201072816281),(1549,1035937327917416615),(1550,815247201408360596),(1551,125357211492416),(1552,72845197011121893276901521),(1553,9335137994713458876569),(1554,76473450245527072257769608),(1555,72541784865505680842326128),(1556,69521204585161854402232454),(1557,69823804943402543954854023),(1558,76775977064526833899610262),(1559,77077839584549018143350918),(1560,9482774998797564321942),(1561,896316943107244164),(1562,1035927981732978822),(1563,111225344864159682556985361),(1564,963883583378350223),(1565,824256599484965011),(1566,1085494517682479270),(1567,116011228913830),(1568,1139510223205376148),(1569,77380587593311189430771871),(1570,9445818460256972906672),(1571,9150666049822886010953),(1572,1031448572972146821),(1574,9408879933363091505321),(1575,633901771793495298795885068360),(1576,5192923329039607952707053024772126),(1577,1148544910854815913),(1579,9335083936125505937472),(1580,9445881516149313994911),(1581,1153054011597119655),(1582,72845824353562030937374772),(1586,1860056471401144375),(1587,9335183037310157906092),(1589,100617462030469),(1590,1026930677478531177),(1591,626470506182335285602792186004),(1592,1040442028197036164),(1593,1035953270701367401),(1595,1035953272043544681),(1596,1080990366486700137),(1597,9335083933376122888361),(1599,1139547610292175049),(1600,16980230312),(1601,9445881522746383933623),(1602,139104864895072),(1603,67103020796430335752716433),(1604,1139536614974398628),(1605,105015844151468),(1607,105565196853312),(1608,139102046814260),(1609,127008962322565),(1610,8523220013704153186436),(1611,69822513563232643100893320),(1612,139104864895004),(1613,115461787403787006149926967),(1614,139100300935196),(1615,139101643276316),(1618,108313976021113),(1619,572008835561480223),(1620,1116972980930379829),(1621,125356540370998),(1624,15237402453789557317663),(1626,123157382897760),(1627,139103254986848),(1628,77380587638373577205080233),(1629,8043730788922128744580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c4438b1b0ec5 0x140c140867d03a6 0x1b4051808107f2 0x52406c86e283a7) (w 0x2f405d887f0e8a 0x18414481051682 0x9f413f81950852 0x1baa1fcc143090e)) (q (w 0x16bc3d5800f0292 0x2d0405d80b70e4e 0x10a40308289020a 0x195437645038286) (w 0x50c0a7815502ae 0x19562ad81948b5f 0x74c1fc85030b5e 0x20424380a300da))) (q (q (w 0x2645dd875a80db 0x136415987ee8147 0xfe605e8c4083a7 0x156437945af8dc6) (w 0x2a3a35bc4630cfb 0xacc45c85d703f6 0xfe43a641d383a6 0xee458c82dd03a6)) (q (w 0x15cc2d38b250922 0x1a5a0fdc5290d4e 0x1fdc10b8b3d00b6 0x184c17682b31756) (w 0xdec32182930a16 0x1b740f889290bae 0x223c3f684531882 0x1adc0fd88010eb6)))) (q (q (q (w 0x115c35380810a52 0x1b422c845f08c2 0x194c31e865d0c2e 0x9fc2b3865b0c6e) (w 0x8a20fdc55b03ae 0x24a4159c37b0526 0x16bc22981f10d82 0xb7635386f70df2)) (q (w 0x18dc2ac88fb0fcd 0x75c13f85670cb6 0x224c30941fb83f6 0x169c4c282910922) (w 0x159a1fcc4eb0ae6 0x9fc1fcc3f91532 0x121c61188cd0eb6 0x184e47889c08a17))) (q (q (w 0x1d043c58189017a 0x184e0c486128d2f 0x1a5c35bc27f0949 0x7ec2ad84870146) (w 0x118c22b846104be 0x17b2363c08100da 0x1d5423586910d16 0x1b1c1da83bd077e)) (q (w 0x196c30b863705ba 0x1a5c13f85670cba 0x126c2ad80a30a16 0x204243825f03f6) (w 0x116422f846108ae 0x2e1a0fdc06d08c6 0x292437142dd8b56 0x2224620450b8dca))))) (q (q (q (q (w 0x142c5158b190e7e 0x904543450b8b4e 0x17b637286e30b5e 0x17b44f489bd1955) (w 0x115c23181fb0ab6 0x1184437808100da 0x156c2f646c780da 0x1b423184570102)) (q (w 0xa041fc46e583f6 0xfe62d3850b1736 0x184a285cba30b3d 0x4622cfc73f1112) (w 0x22c40d58927048e 0x247426f88ab04e6 0x156c2cf82e301b6 0x15cc37282dd07f2))) (q (q (w 0x1b423184570102 0x2c6a16ec6c703f6 0x1dcc2ad875b111e 0x2040fd86c705ba) (w 0x1e0a0fdc06d08c2 0x55419e42dd889e 0x175219ec1fb03ae 0x4402285e707fa)) (q (w 0xcd419d835f06ca 0x114c43540118d4e 0x28c34b815502ae 0x204243833d0ab6) (w 0x7ec231846108ae 0x145a19dc25f00da 0x28c285815502ae 0x121c0fd833b0ab6)))) (q (q (q (w 0x118c23084570102 0xf243ce41fb80da 0x1d0462b867e8677 0x121c2ad81950146) (w 0x1b423184610102 0x2f41cd40a383f6 0x169c37686e300c2 0xd7e52c8746867b)) (q (w 0x169c1cd85191749 0xed41bc83f100c2 0x10a403084430922 0xbac227833d06be) (w 0xace3a982b2867b 0x1be422981f10d82 0xd7e35386f70b5e 0x310436881f10565))) (q (q (w 0x1ef43a3888708a6 0x1fe2159c6a70f76 0x11ac221844f143a 0x57c14443658ae6) (w 0xfe63a8868f017a 0xa221fec7530bed 0xfe41fe887f1762 0xd7c15983650d3a)) (q (w 0x115c3538081067a 0x1b4231845908be 0x18dc32e861703f6 0x28c13f85670cb6) (w 0xa2464f42b38ab6 0xacc0a1815510fe 0x7ec04080a30ab6 0x2d0425682888147)))))) (q (q (q (q (q (w 0x1842148161107e 0x201c0c38c088567 0x34c06c83fd0ca2 0x310408186170c6e) (w 0x223c2b3865d0cb6 0x5542ad827f0eb6 0xacc3c584530dba 0x20043e1842900c2)) (q (w 0x2041fa80a30dfe 0x116422f84610d4e 0x1802051c1fb00da 0x2b4444874505c6) (w 0x274a19ec0bd0176 0xc9439f898b0aa6 0xcf4081872701b6 0x17b4284842900c2))) (q (q (w 0x118c22b80810ab6 0xcf605181fb00da 0xa044e482b70c01 0x2b444782950ca2) (w 0x140c08186dd0176 0xacc06d84530f16 0x1f0c3b9842900c2 0x7ec051833d0dfe)) (q (w 0x2041fa806d08c2 0x15fc2ad8b5a80db 0xff2051c58d00da 0x7ee12f80930b1e) (w 0x97c0518bcb0479 0x12bc5aa423d80da 0x1a6219ec5a7089e 0x1ae40fd835f88a6)))) (q (q (q (w 0x1a8411e845f067a 0x197430b86b50d36 0x196c31b86531962 0x97c0518bcb0ace) (w 0xd7a0fdc55b00da 0x1b405181fb02aa 0x7ee2df8c428147 0x59411ec23510e1)) (q (w 0x1a8415381fb08f2 0x196c34d86370ab6 0x2042b38ca70ca6 0x28c35f84610d4a) (w 0xadc41a416580da 0x16fc0fd889d0d36 0x2844359433d854e 0x1ac413182650d86))) (q (q (w 0x1a84230855907f6 0x2ee2132c6b904fa 0x156435586b100be 0x18c42478479077a) (w 0xcf435c8265103e 0x11840b2827d0d42 0x1b404086a50d7e 0x156c3ad41658146)) (q (w 0x30844da830484cb 0xc160a1845309e2 0xa9c229823d09e1 0x159c329855b0d42) (w 0x1a940b281430102 0x1b405186bf08c2 0xed447986b2847b 0x1d40df808f035a))))) (q (q (q (q (w 0x31405986a90092 0xb4c41e8c410302 0x52411a869b05fe 0x114c35c869909e2) (w 0x9f435082a7067a 0x1a9435f8461047a 0x50c051806d0102 0x28c64d416582ca)) (q (w 0x2f2c2b38653105e 0x28e036825f02ca 0x1a84153852314e9 0x28c35180810d4a) (w 0xdca0b2c55b00da 0x1b453a42358646 0xac454888ee847b 0x148c11e427d8482))) (q (q (w 0x1b4351808104fa 0x2cc354423d8146 0x10441086aa84fb 0x2e5c4e883190646) (w 0x1a842ac86b10312 0x1b435c80810ab6 0x9c406485dc85a7 0xb4c3598beb0356)) (q (w 0x28c35182410102 0x156c350823d0d7e 0x274453a42d380da 0x1aac5f0867300be) (w 0x29d219ec4e90a02 0x1acc0d5827117c6 0x1afc1698529067a 0x156c3508241047a)))) (q (q (q (w 0x28c03686a30102 0x1b414b416582ca 0x2fcc1ce827c847b 0x1a6c171823d18d6) (w 0x59423084630d7e 0x1b435180810afe 0x156c3a7406d8146 0x5960038cba8147)) (q (w 0xa9c3c985bf1139 0x9f62ac87e2847b 0x132451b85fb0551 0x82460d42d380da) (w 0xc8c03088c706ea 0x26543b18877116e 0x8dc2df84cd0952 0x18462d88c68413))) (q (q (w 0x314437684eb136a 0x2e1c1048ca70de6 0x1b426684c50102 0xf3c5aa433d8b7e) (w 0x313c2758521169e 0x16fc19e89cf0d56 0x133426284c90952 0xb4c132808100da)) (q (w 0xd9626482a8867b 0x18bc1b9c4430015 0x1c4c05d83c7079e 0x1dfc3bc86490d92) (w 0xd9419e86a510ba 0x1b426684c50102 0x323c1698264867b 0x19fa169c33d08c2))))))) (q (q (q (q (q (q (w 0x121c1fa8b8717b2 0x1aca19ec5ab0102 0xb4c19e839d8c5a 0x1bd465387f6867b) (w 0x156c0d043f98ed6 0x686040848708da 0x110c65c844f0f41 0x13ac4c28361093e)) (q (w 0x134c4f086e9092e 0x2eba1fdc5bf06b6 0x6841fd8763188a 0x122c318881f04ca) (w 0x16fc5c386ff07f2 0x1b41fa8529046e 0xaa40d0c081073a 0xd62154c2d3067a))) (q (q (w 0xdd441f83a301b2 0xc8c2148061108e 0xfd44f183cd07f2 0xa2405d8c1687f3) (w 0x329c3798161107e 0x263c38c842900c2 0xc8c638837487f7 0x324c21480610e26)) (q (w 0x121c1fd865507fb 0x1b426a84cf0102 0x27641fe876287f7 0x135413283f907f6) (w 0xe7403680810552 0xaa6169833d0342 0x201c15984d50f85 0x68415484610dfe)))) (q (q (q (w 0x1b404083f5067a 0x1de20d0c2d3073a 0x133c26a877f07fa 0x6860d08c8e8553) (w 0x1d1c2218c5d108d 0x12a4040855b17ce 0xa5c227806d099a 0x27a2159c06d06ca)) (q (w 0x6e604080a30372 0x1d541fe84d50e8d 0xb4e051855b13ae 0x204159839d0372) (w 0x1c3442341b980da 0x1d6c3a3846104ce 0x2042ad873f17ce 0x132425481a11352))) (q (q (w 0x6e414b806d099a 0x18a41ae862684cf 0x21e4318866b091e 0x1d3c230883b11a6) (w 0x14a42ad873f0eb6 0x6e40d089a900da 0x99c1ce82d304ce 0x8020d0c06d0102)) (q (w 0x122435841b98b4e 0x1a94153898c8403 0x804611818909ae 0x131c09b84848403) (w 0x40c1cd84430446 0x10a40308c41020e 0xfd43588c77017a 0x131410082eb0952))))) (q (q (q (q (w 0x169c243808100da 0x1aac1918b96826f 0x305a133cc230312 0x1fb40c38461194e) (w 0x4dc0818c091816 0x2f421480611882 0x99c358876918ee 0x133426284a90102)) (q (w 0x329c628413780da 0xa9c0fd85bf08c2 0xace3bf87ed04cf 0xc8c3bc82670f85) (w 0x2041598189172e 0x1d8c153854684cf 0x99c3ae89951462 0x12a4294857f0372))) (q (q (w 0x99e03684cd098a 0x303428a83a511cd 0x15cc0c48985055a 0x4dc0d042ad8b4e) (w 0x1acc04c87808567 0x6560ca86aa85a7 0x1a8a19ec0bd18dd 0x122c318881f08da)) (q (w 0x2d6c0fd84610d36 0xb4c0ca833d0d4a 0x121c2bf820109a6 0x684127806d0102) (w 0x329c37a435d8566 0x1e043fb81fb08c2 0x1a6c19e89dc83f7 0x225c22b889b1962)))) (q (q (q (w 0x169c156827d164a 0x9fc03680810ae6 0x1acc611827c855b 0x71c1df868a84fb) (w 0x182c318819b091e 0x156435887b711a6 0x118415f8b770426 0x29d21b2c27f13b6)) (q (w 0x1b40408365067a 0x204156827d16f2 0x9f61ae82b30342 0x1dac611833d13c1) (w 0x1b4040827d0d46 0x235a13ec2b30342 0xab60c482a7131a 0x13244f183cd0f0a))) (q (q (w 0xaa43c242b38952 0x22a21aec0990553 0xb4c1ae86a50d86 0xab41e642d38566) (w 0xab6159878113c6 0x121c04082d300d9 0xb4e36187848567 0xb4c26a86c30ef1)) (q (w 0xb4e15681891672 0xace13e82b30341 0x5dc1a480d30625 0x71c1018221097e) (w 0x310408181a70fca 0x10a4030828908a6 0x263c454835d817a 0x1b4040848713c6)))))) (q (q (q (q (q (w 0x132435c436585d6 0xf34608839b8d66 0xfe6040836500da 0x1ae43ba8c2713a1) (w 0x1dd45fd89d087f7 0x2ce41fd84d50d56 0x6241fc83fb9926 0xacc036808106ca)) (q (w 0x2b320d0c1a104fa 0x9f611b85bf040a 0xace3c084c50efd 0x1b3a1b2cc7300d9) (w 0x1e0a1fcc06d099a 0x9f42278443078e 0xf5c17d427d908e 0x1a94182852108a6))) (q (q (w 0x13ac05183f904fa 0x9f6040814306ca 0x9f40dc826703f5 0x1a8a0dcc1a10102) (w 0x6e43ae876b0412 0x1de20dcc06d0102 0x1a620fdc77f09a6 0xcf43528305144a)) (q (w 0x8042698453032a 0xc220cac487049e 0x323c11b85bf0dd2 0xfd44f483fd0936) (w 0x6840ca862d0286 0x6560dc808100da 0x24d41bb80371545 0x1a34214806107ae)))) (q (q (q (w 0x1c1a01bcc77139e 0x133414b808108a6 0x55c01b81550146 0x20403681a10286) (w 0x1aca051c19507ea 0xdc05181371846 0x50c036808107ea 0xde0d0819502ae)) (q (w 0x6540aa855b1939 0x134c36a40a38342 0x2de419e8453193e 0xdc0518b7914ea) (w 0x1b4040819502aa 0x113c00540378342 0x110c1ba83a306b2 0xc8c2148061108e))) (q (q (w 0x2041568c788147 0x22a209bc03700da 0xdc0cac06d03ae 0x1a4432b86f88373) (w 0x1a1432b86ec83af 0x5240a981d709aa 0x1b4426a86d683af 0xaa40eb820188a6)) (q (w 0x6e4169862d07fa 0x6840368081026e 0x28c1cd4137806e 0x2d620dcc9e3079a) (w 0x75e0aa83a1099e 0x5540eb83fd0401 0xdc0d081370372 0x4de1fa808100da))))) (q (q (q (q (w 0x18b4454818907f5 0xfd401b81b9026e 0x1de201bc06d0102 0x27a209bc781099a) (w 0x1b404082b3047a 0xc5c24f41a1806e 0x3443180070016 0x14fc2218393074e)) (q (w 0x13ac11b85bf0a42 0x1ee42a34137826e 0x323c2df8be904e2 0x13bc63d849f0aa2) (w 0x68427581370646 0x4de01b806d0102 0x3254557823703f5 0x2f940d58bed01be))) (q (q (w 0x2b3422182dc8343 0x6860d581a1187a 0x684316823d0d49 0xdc09b806d07ea) (w 0x127431641a18102 0x125c6498b79093e 0x4dc0d081b989d6 0x4de01b808107ea)) (q (w 0x204030858913d1 0x273c0368c77006e 0x13343a341a180da 0x133435541d78e9e) (w 0x156c0eb41fb8d66 0x28c14b41d780da 0x2040d083f503ae 0x2f5c0d181c083af)))) (q (q (q (w 0x62429182a111de 0xdc04081a103ae 0x75e2ad89ea8343 0xa242298bf502ed) (w 0x32543ca80bb0306 0x75c38c8061179e 0x1b4243862d17ca 0x6840d5813705d6)) (q (w 0x32520ebc081006e 0x14d2100cbe501be 0x30941298c670a6e 0xb44ac84bf038e) (w 0x1c4464a80eb0076 0x6ac120827117d6 0x31ac21a80d10413 0x12c41b483f2847b))) (q (q (w 0x2cc6128c4114fe 0x8f4635820907c6 0x75c6358beb0402 0xbac243856307ea) (w 0x20401b81a1026e 0x2041fa81a10372 0x31ec63c4137806e 0x2044f183cd0646)) (q (w 0x68609b803700da 0x6e62ba82c70e09 0x275a0cac1370329 0x204243835d0ab6) (w 0x4dc036898f0342 0x1b4454819505d6 0x22cc5f1406d826e 0xff40c4862c832b)))))))) (q (q (q (q (q (q (q (w 0x65430041d79672 0xd5401d8beb0c5a 0x125c1d58c0303ae 0x68403689f1169a) (w 0xfd40408037026e 0x1124036c72d006f 0xde4018836e8103 0x112401b8a3e826f)) (q (w 0x68606286a8832b 0x75e1e383cf000d 0x11243da80a30d5d 0x287465b4201899a) (w 0x8244ef87e08413 0x185c31e880f0de2 0x15342b3865d0ca6 0x3104148827f0da6))) (q (q (w 0x1df43b3845304b2 0x2f43da87db04ba 0x28c61181890132 0x156c24d86af0e96) (w 0xdc04081950402 0x1f5a040c44907ea 0x20601b80810892 0x32d2051c1ab0cd1)) (q (w 0x12c3bb4201806e 0x804357877513a2 0x65401b806d1926 0x80c0e140378102) (w 0x7540ec8987104e 0x1b612282430622 0x1e1a01bc449006d 0x1e12040c5b90b7e)))) (q (q (q (w 0xdc39c419589d2 0x1e040ca87788387 0x15ac0e1419588c2 0x80643e848e83ab) (w 0x154c4c5824d141d 0x2f4215825d04ae 0x75434f8aa50b0e 0xb0c2c941c38386)) (q (w 0x88449d81be83ab 0x5a403281871832 0x30c42b5420380b6 0x8f602b8b8c8413) (w 0x1012129c0c51339 0x1652133c3df081e 0x9dc26d82b708ae 0xa5e28889b684fb))) (q (q (w 0x2142150ca790621 0x55c24742a995a2 0x10044b58354855b 0x12ec25e82750a22) (w 0xb0e2ac87c68567 0x1f3a163c33f0809 0x18c0e342d38ab2 0x105c16342dd955e)) (q (w 0x156c3a242c788de 0x1194282859485f7 0xcf62658b46860b 0xd7628d834b0971) (w 0x23f41b2c2ab1079 0x15dc14e811286d3 0xe6e2a9824c853b 0xe860c98993120d))))) (q (q (q (q (w 0xbb21ddc3bb13fd 0x8344d643d796ea 0xe2e0e681af0716 0x15b21fcc3351261) (w 0x8bc16c43fb8b8a 0x15464a43fd955e 0x2f940d581c510b6 0x116627e8540886b)) (q (w 0x10741b785690541 0x1d22150c3450e06 0x15843a24465806e 0x11b62b0862288d7) (w 0x102223cc5590c45 0xf7c071893715ca 0x15743114485882a 0x173c2b985a28913))) (q (q (w 0x180c10e449b8b42 0x169448041cb8396 0x12762ab8646843b 0xc22256c41307e5) (w 0x1aa2257c303114e 0x198417d83110a4e 0x17c1ee42fb923e 0x14a4216836f06ea)) (q (w 0xe1c31283130622 0x1894213837f0702 0x17e1bf8381070e 0x10b633080370939) (w 0xe1c17d87cb00be 0x17e30d837f0702 0xc4418a8b6d0d51 0x23ac311846b093b)))) (q (q (q (w 0xc5c188837f0afe 0x24b4316446b8a52 0x170c22b8938898b 0x298c32885730b4a) (w 0x1d8429485bb0fb2 0xbec3e5849d098a 0x17c1c3837f0702 0x2e0a02fc46b0c8e)) (q (w 0x17c216446b8856 0xe041bf82fb0f96 0x74425c405f870e 0x143c2a485790af6) (w 0x6fa0e8c5b3164a 0x2ec1f942fb8352 0x35c1868316885b 0x153c20a84070242))) (q (q (w 0x127606f8894861b 0x1d2405e8b1b0585 0x1ab413f87650502 0x15438444c78476) (w 0xfb462044c98096 0x134e49686be899f 0xd2c14b44db9016 0x137e1918790852f)) (q (w 0x2cc2274c4ed093d 0x11dc36644df89be 0x117c1db892088ef 0x12b61ef84ac88bf) (w 0x136c39e818904c9 0x12e41d7840484cb 0x13f61a5896089df 0x99626d826510dd)))))) (q (q (q (q (q (w 0x136e04880970259 0x29ea08dc43b0235 0xc94216450387c6 0x291c19f8006885b) (w 0x38406b87448a0b 0x142e45a87588a13 0x1d3a28bc5631081 0x245c3aa8a63098a)) (q (w 0x1d6428b850b0eb6 0x131448f8748898b 0xe2c4b689ac898b 0xc063438b8802) (w 0x1d2c2dd8758818f 0x13163a6855d098a 0x1d62285c7b10b25 0x13b440845178aae))) (q (q (w 0x324428b44ed90c6 0x13be1a584ee8a2f 0xd5e1f28b3706ad 0x101228bc2850a2d) (w 0x207228cc3df082a 0x14861d383a30a96 0x14d620983df0809 0x23aa29fc92d0ead)) (q (w 0x109c59883230a9e 0x14d61d185348a8f 0x12322a5c5570ead 0x1414205448d8786) (w 0x15d651d83748ad3 0x28a22bbc05715b5 0x10222c4c51508f6 0x3a413a458f86a2)))) (q (q (q (w 0xd0c11a45938492 0x2ec4dc4235809e 0x12b419684c48b2b 0x12b628480bb0eae) (w 0x10541ef8ca507e5 0x12b625685090176 0x12b420a83df0a2d 0x2406344ad8a7e)) (q (w 0x31e2bc85c28013 0x22c047816900e1 0x1316106852482d3 0x15d2284c4d10781) (w 0x145e20e8703068a 0x14fe14181e11915 0x11620e9c4a903a5 0x12c4567837d0746))) (q (q (w 0x12d42a88a8b0446 0x2e8222cc8dd123e 0x20bc2ac87ad1286 0x2e4a258c60f1046) (w 0xfa421c45758692 0x25c4106827887d3 0xa0c4524439835e 0x167c04d88148b3f)) (q (w 0x24440a4095812a 0x1554143828b114a 0x2561208497012a 0x63c25081ef1209) (w 0x25424b81af03b2 0x26c1208c3a8137 0x12840f7825a835f 0x267c0ec4287831e))))) (q (q (q (q (w 0x26c25d81af050e 0x2561208497012a 0x2a04dcc950c35 0x15541f0886309d2) (w 0xd5401d82790516 0x282c0ec8241096e 0x6be2888497146a 0xa2e25189070621)) (q (w 0xa2c0c98b4d0c35 0x2540d784bd0362 0x64c14541af892e 0x12ec25c81b10626) (w 0x197a25bc095092e 0xa2c0c9805f80be 0xa1c1f584a28327 0x16644598555031e))) (q (q (w 0xec21c827912da 0x125c0c981b1097a 0x63e25b80950482 0x6bc2ba8c490135) (w 0x25424b84b7031e 0xa2c0c484dc8137 0x2e4a04ac497012a 0x125c04d809506a2)) (q (w 0x26e01b8aa8812b 0x2434303418f8e56 0x37c4cb419397d2 0x24544e382e8835f) (w 0x52c37841b18482 0x218c24f42798d12 0xa2e316872a850f 0xf841f984450011)))) (q (q (q (w 0x2b405d838085d3 0xfae12388a686a3 0x8f20d0c0b30341 0x2ec330423d8852) (w 0xc441ba43f3815a 0xf3c1bc44398626 0x15ec62644b7863a 0x36427a44dd8a92)) (q (w 0x9a40fc826a89eb 0x446088813c83f3 0x682134c5ab1905 0x5845f741a1817a) (w 0xe8606283a084d7 0xa722ccc5a71481 0x109c5a4429d8592 0x148623d85208593))) (q (q (w 0x5e20c9c2cd0325 0xe9429a41798b56 0x136626c85da859b 0x1fd2199c33308bd) (w 0x17a22fc7c1099a 0x1af2193c249064e 0x2fa45b245358aae 0x1f0426a88048b3f)) (q (w 0x16be003805e8b43 0x21322eac1cd1335 0x11c409045db88d2 0x179e2ae87688bbb) (w 0x15441238bb703b1 0x150e2a182b48bdb 0x2c120b7c16f1791 0x6243ac43898712))))))) (q (q (q (q (q (q (w 0x30522fdc55b13ce 0x1094030860181a2 0x10940b181068c07 0x6ac1b682b28c0f) (w 0x15e02b8b908567 0xdb64ea80d5173d 0x1ada305c25f172a 0x2e7a309c155077a)) (q (w 0xbc2311c77113aa 0x188c13f82bd0962 0x50c37e87890436 0x40c08386071176) (w 0x5bc0688695182a 0x2024402824f084a 0x1dc458d89e68c47 0x1f7c04c87890c26))) (q (q (w 0x20243e085a10c46 0xdb43b845a1900a 0x274c2a9883886db 0xa4459189e68c27) (w 0x9fc12784b1101e 0xdb430989090dfa 0x14ac214875f0f12 0x279a258c8090b42)) (q (w 0x1b6c258852b9056 0x22ea258c92d1012 0x12c625880990c06 0x25cc48445a18e76) (w 0x30543ba89e68c27 0x35c32346238e76 0x184c080462581c2 0x109405e81630c0e)))) (q (q (q (w 0x14ac40246078fbe 0x1c2c307882f0212 0x4263c4827f0fea 0x4244068a331039) (w 0x5c424985d51096 0x51427e89491012 0x1dc436d816f0d2a 0x12c43e8846f1592)) (q (w 0x180c08341098522 0x11bc0928b130212 0x12c43e8852707be 0x112c30386fd0e76) (w 0x109421f844711b2 0x41a084c0bd0fbe 0x1cec05e82890c02 0x1d7c30c8056828b))) (q (q (w 0x40a02bc0bd0206 0x1cec05e80d1182a 0xdb439d416f80ae 0x2f32144c16f017a) (w 0xc94589832d13da 0x2f429380e10c4a 0xdb425587d086db 0x5140b7814304fe)) (q (w 0x1cec04c8789057a 0xa2437e8109090e 0x5bc496880882df 0x3742d087d082df) (w 0x5140b78159017a 0x165400c8b7e8513 0x2f42d0436d817a 0x5140b7815908df))))) (q (q (q (q (w 0x15c01183888927 0x26c429382890206 0x121c1ef8a1b086e 0x5bc0ac80bd0212) (w 0x15e24987d1028a 0x202405e862301f9 0x5160ac80570856 0x1f4405e84510b41)) (q (w 0x1f420b7c057082a 0xa2602b841508de 0x15342228a1d11b1 0x24245ae89d3101a) (w 0x32c437e81450192 0x10543e88109103e 0x15c215880904fe 0x2f439d8c1d02de))) (q (q (w 0xe8403641458512 0x117c24b8af304b2 0x194c2b389e70bf6 0x1cec60e81cd028a) (w 0x10a405e827f0512 0x1b602b842b1012 0x1b43c480990e75 0x1cea036c109090e)) (q (w 0x1b43b880bd0c16 0x16342ac8ba08213 0x10ac404824f0212 0x15e05e806d00ae) (w 0x1e62036c15f09e9 0x6ac0dc41098556 0x5be0b688ce828b 0x153c3c8801911ad)))) (q (q (q (w 0x118c42f809e8373 0xa2636f8ba6813f 0x82610484011699 0x152c155c92d0d41) (w 0x1d6425684648713 0x1a8415587570712 0xe260c284348557 0x2e2c031801b0321)) (q (w 0x7043ca822d03ca 0xec62981850712 0x23b20c8c1ab169a 0x123a0f2c1d909c2) (w 0xbc0db4389876e 0x31e1c180c6836f 0x14b429781dd0395 0xf6c1d2813a8397))) (q (q (w 0x11c0478087072e 0xe5c038404780ea 0x73411289f5011e 0x7760a78a9a8277) (w 0xaaa112c90d0555 0x15c35e42a7854e 0x279a1dbc037072f 0x125c50543db806e)) (q (w 0x263458e825c88bf 0x11be2af82aa88cb 0x27ec118883d0221 0x8c623d8a088223) (w 0x9c4485819117c5 0x3842c741918356 0x12ae38b82aa8927 0x3de07d80f712e5)))))) (q (q (q (q (q (w 0x17a256c04d15d5 0x23743de44b181a6 0x31e23a80c689c3 0x1b32270caff09c1) (w 0xd0c1b744f588ea 0x14b6589894c8a57 0xaaa2a5c6451005 0xdc402458f8ab6)) (q (w 0x3c4074805e8b43 0xbc016827681e3 0xede1db858e8bf7 0xc441b7458f8aae) (w 0x180e52e82aa8c03 0x1f1a303c0370f89 0xca427d460b806e 0x13ee24b8af30942))) (q (q (w 0x184e2b7842b0d45 0x7be25081ef09f5 0x15ac29b85ed0565 0x11ba159c497146a) (w 0x24b435e446f812a 0xaac144892289f7 0x104c46e8497012a 0x8241c545378ade)) (q (w 0x6ac2b78b4d0512 0xe2e3958209892e 0x14940e685830049 0x104c48083df09de) (w 0x125c04a8c7f0412 0x14dc316838a804b 0x874012438b812a 0x12d44968c7f0716)))) (q (q (q (w 0x245c3098537092e 0x15ba012c6130a6e 0x1064396421d8566 0x1f7a159c0250ade) (w 0x94237838b9292 0x24b414540258c26 0x184c04a82b3004a 0x6442ba8326804b)) (q (w 0x944f8821d0412 0xa22012c4970c26 0x2562a888690802 0x6ac618859704e2) (w 0x9da0c8c56b0ade 0x15bc0d58271012a 0x172c31686ac812b 0x108c2e584cf0413))) (q (q (w 0x83448f81ab05ee 0x15ac2b780950322 0xbe4046421d91ba 0x2caa144c95903d2) (w 0xa240ec81990506 0x18c64a80e50122 0x2abc0e081c7005a 0x299c2b581ab043a)) (q (w 0x154448584c50766 0x254106896d10d2 0x87601288dd0322 0x325411f801f1265) (w 0x3ec06f8145038e 0x10d45f280db01f2 0x21a42a8890b043a 0x13144b68a670766))))) (q (q (q (q (w 0x15bc0d58191041a 0x8fa0c8c8dd012a 0x5140e3801f0112 0x36c07c80fb1866) (w 0x2260d5843517ca 0xbdc07cc9490411 0x24445281ab0ad6 0x237404a853f01e6)) (q (w 0x5c48a80f881e7 0x39464b82d91866 0x15ac0d582f701e6 0xd541d183ad0112) (w 0x15bc04a803b0802 0x4ac04640f391ba 0x5742e54015802a 0x95c00a849502ea))) (q (q (w 0x244144859f0332 0x70416e831301ca 0x6ac04480f3155e 0xe8c1be80950ad6) (w 0x15bc2008355075a 0x18a00ac03b11ba 0x6ac3ca81c1045a 0x2362688b668113)) (q (w 0x1e143bc877f0efa 0x3e62af838a81e7 0x3ee3e6809f0df1 0x4ae3d9809f0dd9) (w 0x2343e3809f0de5 0x3cc07c80fb0256 0x206c0e381430082 0x2f944d8808903be)))) (q (q (q (w 0xd5419881ab0626 0x60c21a408991ba 0x224155408d92ba 0x2341898091122a) (w 0x43c16d82e3152e 0x5456e8b0f116a 0x152406483550706 0x209c201803b0802)) (q (w 0x64445684bb135a 0x6ac46e856f012a 0x69c47b4015804a 0x24b400a86a28113) (w 0x23601285e6802b 0xe12048c0150e41 0xb844be409f804a 0x3bc33786e081e7))) (q (q (w 0x213c39e8c81050a 0x2be420983df0e46 0x24400a8025156e 0x3e616881088123) (w 0x1cbc46e81c3154d 0x5401280910e56 0x3ee08d812c8123 0x544a480910e59)) (q (w 0x245c2ae838a802b 0x255c00a80250faa 0x144c22c4091802a 0x1dc448b80148213) (w 0xd2c25f408d811a 0x2a244ae411b8a22 0x30c54581b1032e 0x9460f412b8482))))))))) (q (q (q (q (q (q (q (q (w 0x15ac2e285b90f12 0x15743c4412d802a 0x2541fe8c94828b 0x30b437780e501d6) (w 0x6ac00a856b0b5a 0x244337891f011a 0x1f4204fc09f025a 0x15ac2dc809f123e)) (q (w 0x16e427d409f802a 0x157c00a856b02bb 0x2a2c0c081088323 0x244012812b16a2) (w 0x9042b585c50b72 0x2052012c015011a 0x280415b8ac70192 0xaac49680251206))) (q (q (w 0x27c1fa84610322 0x2374096808d0122 0xb644ae8062804b 0x2541178239005a) (w 0x104c0e0879517da 0x24b42b78265084e 0x16b4012873d0356 0x5604680150ad6)) (q (w 0x9612280b304b5 0x18e15580c314d1 0x30c60e89930365 0x28741108c00811b) (w 0x307426e81a70112 0x22604680c30302 0xffa048c4b10201 0x124204ac0cf066e)))) (q (q (q (w 0x2f4430e409f9206 0x4ae574861c8213 0x160435884e30d01 0xfbc59582910aba) (w 0x15bc095851d0212 0x1ac427286728213 0x23434d81890112 0x193431b809f1032)) (q (w 0xaac08486630cca 0xfd435583bd0abe 0x22646e8add0d4a 0x15fc29484870ba5) (w 0x27e0c48464811b 0x2464084c55d072d 0x1ab4044808c8257 0x15bc21186af123e))) (q (q (w 0x134c23082008113 0xe5c22985a51206 0x1ab400a83bd0112 0x15ac46e86ab123e) (w 0x1a942b784230d5e 0x245c08440158256 0x2c9a00ac0150d72 0xca425085330b0a)) (q (w 0x2ba45e88189013e 0x15ac00a86b1092e 0x562b784230d5e 0x54155862d11a9) (w 0x56496891f0d5a 0x1af2044c3bd0401 0x38402f408d8c3a 0x14b4155409f9502))))) (q (q (q (q (w 0x27c06b8a808213 0x4ae06e8a22813f 0xb14096c1491401 0x324142419188d2) (w 0x6ce496869e832f 0x95c1554015802a 0x2bb40a0809083bf 0x2c2d7409182be)) (q (w 0x11ec4734201801a 0x30c15542098a36 0x111422882008187 0x87630b87fc841b) (w 0x8fe221844f0401 0x25ea12bc8dd0f6d 0x39c20342838166 0xa9415540e787ce))) (q (q (w 0xa2e1ef82c68513 0x2af4152c42b0d3d 0x4f408881228567 0x48e152856c8223) (w 0x157c34f8b350555 0x374015413d8286 0xf0c479869f124a 0x2bfc39b80150e62)) (q (w 0x1cf415285c70e5a 0xbd409e402b8566 0x72091c123054a 0xb2405880c115aa) (w 0xed42ae872f0a8e 0x249453188f30e52 0x54398857f0e56 0x76228873d0e6e)))) (q (q (q (w 0x74166847d0221 0xac5df867b00f2 0x1cb457f8451088a 0x48c0a182b30b8e) (w 0x2bb44e58ae6803b 0x1b140a9869f0cf6 0xa942e3872d003a 0x2a7c083401d8286)) (q (w 0x19ec47980b7077a 0x534234869f0d8a 0x1cc400e86e10292 0x1cb457f8737002a) (w 0xacc39e82a50b8e 0x37434f401d8286 0x24942348b030dc2 0x14043968a8308ae))) (q (q (w 0x7439e80150e62 0x2bfc39b85c70566 0x14042ed401d95ee 0x20741d588e68057) (w 0xf7c64080c188f6 0x1ce42d580370e56 0x1ce439e8aa9003a 0x3745964111803a)) (q (w 0x740c787388247 0x7420a869e803b 0x114c554401d8222 0x4f64fb82aa8223) (w 0x4aa0a6c1f30be9 0x320455441f3867e 0xc1c1138302854b 0x4a64148128844f)))))) (q (q (q (q (q (w 0xace57a829718d9 0x186a0eec46903b9 0xf7c1268a6f0e86 0xb26070869e858b) (w 0xb1400b830b177d 0x25343a182c90c36 0x104451683df080a 0xb141f88128858b)) (q (w 0x10441ef8405086e 0xb1641785908253 0x63c152833f0251 0x2d605a82aa8253) (w 0xd5a152c8150555 0xaaa164c38308ea 0x7d42974245848a 0xabc15541f58a0e))) (q (q (w 0x6060c082aa855f 0xaaa12ac2550555 0x634155425984b2 0xa6614c82aa831b) (w 0xaaa151c2a30555 0x96c15540bd817a 0x97612e82aa84b7 0xaaa166c8170555)) (q (w 0x2ac15540bf817e 0x2ce05982aa8157 0xaaa05cc0b90555 0x61c15540c5818a) (w 0x90612082aa830f 0xaaa121c2430555 0x624155429f853e 0x66612781988313)))) (q (q (q (w 0xaaa158c2b10555 0x243c15542dd920a 0xbde2f182aa85eb 0xaaa17cc9bf0555) (w 0x262c155430b937a 0xd5e29382aa864f 0xaaa1c2c94b0555 0x79c15543e7922a)) (q (w 0xfc647782aa83cf 0xaaa1fec9ab0555 0x263415543ff9346 0x101e4c982aa8803) (w 0xaaa20cc9d50555 0x1e5c15544279386 0x116645282aa886b 0xaaa002c0050555))) (q (q (w 0x2a2c155446f9072 0x78e0f182aa892b 0xaaa258c71b0555 0x2c8c15544b5960e) (w 0x133e58982aa898b 0xaaa050c0a10555 0x287c15544d19612 0x1376127879089a7)) (q (w 0xaaa272ca710555 0x1dd415544ef9636 0x26604c82aa89f7 0xaaa283c8830555) (w 0x34415541418282 0x144643982aa81a3 0xaaa292c9a50555 0x16dc1554527915e))))) (q (q (q (q (w 0x14be55882aa8a5b 0xaaa299cb950555 0x2964155453792ce 0x15265fb82aa8a8f) (w 0xaaa057c0af0555 0x2714155456d97d6 0x16064bf82aa8aeb 0xaaa291c5230555)) (q (w 0x228415545838b82 0x165e5d482aa8b23 0xaaa2cfcbbd0555 0x25e415545ad9832) (w 0x16de62482aa8b5f 0xaaa26bc4d70555 0x310415545c196fa 0x28e05182aa8b8f))) (q (q (w 0xaaa1cec24f0739 0xe8415542038406 0x172e127878c8743 0xaaa24ec49d0555) (w 0x226415545038a06 0x64e0c982aa8ba7 0xaaa0d8c1b10555 0x93c17445db9416)) (q (w 0x6860d082aa85d3 0xaaa004c24f0011 0x15c155425384a6 0x178e53282aa80af) (w 0xaaa0dcc24f0371 0xdb415545e796fe 0x17b643a82aa86db 0xaaa1cbc3970555)))) (q (q (q (w 0x94155446588ca 0x3de07b82aa804b 0xaaa127c24f09bd 0x244155445f88be) (w 0xa0e14182aa8123 0xaae3e788371015 0x155226fc4491011 0x96a2fac57b0486)) (q (w 0x45a12dc243053e 0x101c25141178876 0x10142a78b208877 0xe4c3cd4613868a) (w 0x104450a4619886e 0x146c24d461b87be 0xe3c56c80108c47 0x188c3f984cb067a))) (q (q (w 0x1fec2fb8a4b056e 0x200c1de82eb0f4e 0x5541998b0b103e 0x28742e3433d8fba) (w 0x9ec11d80bd0ae6 0x18c450b8481067a 0x18cc30f863b0c2e 0xef424886350c9a)) (q (w 0x2d8c40588030d76 0x1aea19ec7dd02aa 0xa2c006438f94ea 0x802240c447087e) (w 0x111c21f83df058e 0x1c1898600858f 0xb1c1ea828b0016 0x105c21f84470902))))))) (q (q (q (q (q (q (w 0xb1e0a48b6a8517 0x13a207cc5ab01f1 0x16fc113431f863e 0x120614a809c882f) (w 0x22ea274c189094d 0x2f427d80990992 0xde22e3c77b0e56 0xd944ba460183ae)) (q (w 0x1f3a113c5bf044e 0x53c04e4365925a 0x3f421280c90f8a 0xa4426482bd020e) (w 0x13bc26284fb0eca 0xd942e384c7017a 0x1ebc3e2409d8e56 0x188e1b284c7084a))) (q (q (w 0xfc22bac32d0ae9 0x188c3e8821317e2 0x1a1c3e484cd0aae 0x1c2420f810317f2) (w 0x235c3d985751062 0x13ec20382910992 0x1bbc3958189098a 0x188e2e380bd06ca)) (q (w 0x2fe43e484cd1391 0xaf446b87090f66 0x101c14885750992 0x62426284fb0eca) (w 0x171c26380bd09de 0x188c04e814306ca 0x167c197409d8e56 0x1cac3bd855b0f9a)))) (q (q (q (w 0xcbc2b287ce865f 0x15dc3c7432f8f9a 0x1152262c4290e26 0xe8c0b244c78726) (w 0xc8c24f8375072a 0x15dc1f0854f0852 0x8021cac4c50e26 0x10fc22383c51426)) (q (w 0x1c4c02f804d0646 0xf162148395085a 0xe54214855b064d 0x10cc51743e18646) (w 0x173c2b88a2e8867 0x8fc1ee856f02de 0xf1419383a30076 0x10a4216871300be))) (q (q (w 0xe541c983e10646 0x1c4c02f804d06ea 0xc8c1ca8429085a 0x1c4c02f804d06f2) (w 0xe54214842d0646 0xdbc026831282df 0x1842e5404d86f2 0x1c4c189831706ea)) (q (w 0xe542168323064e 0x110c21943798852 0xe4c19383790016 0xe54216804d078e) (w 0x5bc19187130852 0x13ac143404d87c2 0x28ba0b7c4551652 0x110c2ad83798ade))))) (q (q (q (q (w 0xe4c1ea83c702de 0x5ba1c9c32306de 0xe5638a844f0886 0x16400b81b91661) (w 0xe541bc41b98646 0x1aea1bcc55b0516 0xe8e2ad8395809a 0x26c427585b90a79)) (q (w 0xd641b583ab128a 0xde41d180151852 0x11521acc3230726 0x153c027831f0842) (w 0xba45988649049e 0xc8c1ac80030012 0xf1c11a4003809a 0xf8c0b284dd062a))) (q (q (w 0xf1c29540098646 0x2a8465442358016 0xc5c1b7849f0a72 0x2459880b10626) (w 0xc2288445046a 0x6e430040098646 0xc8c00184450012 0x8d42db83808007)) (q (w 0x2cc4222854f02ca 0xc28180c308a2 0xf540b740098646 0xc4c1bf838106de) (w 0x2419180030a06 0x8d41e781368013 0x16dc2a7846e8163 0xc8c058800882cb)))) (q (q (q (w 0x2aea004c00302ca 0x71a058c0090886 0xf405884e90a76 0xe1c09b856f0062) (w 0xc004850302ca 0x13c34f403d8646 0xe1c026803d06ea 0xc28181650012)) (q (w 0x10440c740038646 0x156c27440098006 0x14d201ec32309d6 0x26004803d009a) (w 0x155201ec60714bd 0xdc29a40b1848a 0x241ad8844826f 0x285c51740038006))) (q (q (w 0x5962248a2e8013 0x20a427280b300bd 0x113c607416f8006 0x6e6134823e831f) (w 0x31b415984ed177d 0xefc156423595ea 0x1cac11a8afa849f 0x162464042358136)) (q (w 0x1cec221823484d3 0xa1464042358aae 0x10542ab873b07be 0x159c0ee86e101ba) (w 0x1a7c555872d0476 0x1c820eec09b0e56 0x115c22e85f7126e 0x1cdc3708acb08ce)))))) (q (q (q (q (q (w 0x77439e8269105a 0x196c30b86371252 0x8ec39985670cba 0x1cec04d872b0e4a) (w 0x55434f87290aae 0x4443628aab0e5a 0x115c23e823283bb 0x3fc19883628467)) (q (w 0x1b8406e81610256 0xd444a68319058e 0x746408233024a 0x196c39186210c6e) (w 0x105411a856703ba 0x1ca408886c50d3e 0x1cac555872d0476 0x4a42ab873b0136))) (q (q (w 0x26e2098ad2803b 0x120207fc4430a09 0x1ce2088c2bd019a 0x250200ec01d0366) (w 0x2dd438541298b4a 0x20bc0fa412b8582 0x6ce32c864d0ca6 0xfa0eec2bf0f45)) (q (w 0x87c00e403f80fe 0x1efc56087ce80ff 0x87e0c3825c83eb 0x442119c2d30f8d) (w 0x183a088c27b028e 0x57c023423598ca 0x9a620f801c808f 0x1e41e589350039)))) (q (q (q (w 0x57c2248a17067a 0x1dbc06484530db2 0x1740e142ad81b6 0x2c3400e405d80b6) (w 0xace503858a8387 0x7402980490cc1 0x37415687ce857b 0x1aa4292894e855b)) (q (w 0xb7409e84990302 0x2dc448583f10a46 0x1ab2160c3ff0482 0x16441384137826e) (w 0x157435e42c78482 0xa042778a7485a7 0xba611d86a51796 0xba40d08b71026d))) (q (q (w 0x2f2c11d82810482 0x28c00e423b8d4a 0x1abc234812c8147 0x61400e412d8892) (w 0xadc096835e830b 0xb3c34d82d10d7e 0x5e00b894c825b 0xa06358812d05a5)) (q (w 0x1af4140855f0325 0x21142b7412d825a 0x155c35d41938ac6 0xb3e2b6801c8503) (w 0x72168c5230039 0x74400e41ab8356 0x30bc25e41d188e2 0x54c24842d38976))))) (q (q (q (q (w 0x147417342e98786 0xc6602d801c85cf 0xc7e20d89af0f9d 0x158c19ec3650d59) (w 0x1404162860e86b3 0xd7e0af8c86858b 0xd9204cc0990039 0xd8e04e87c70ab2)) (q (w 0xa2414c81170141 0x48c1ab84cf0622 0x28b2050c0bd082a 0x38408181178062) (w 0x262091c415017a 0x48c05085951176 0xd8c05e841507be 0x61e0c3801c8143))) (q (q (w 0x15a0e4c1c90039 0x60400e42898aae 0xdae025801c86c7 0x720d6c1ad0039) (w 0x15440ef41898312 0x2ac122825886df 0x48e091810886f3 0x1982025c04b00bd)) (q (w 0xa3a1c9c0d701c2 0x6fc00e428f8486 0x69e0d3801c837f 0x2621d1c54d03bd) (w 0xd8c16543c38a5a 0xfd42ab82aa878b 0x109c0ef42ab8142 0x2841fa896f0202)))) (q (q (q (w 0xaaa1eac09902e2 0xf0c1ea843108b2 0x2640b8858300ae 0x220412281128557) (w 0x9ac41e867900be 0x9741d18181043e 0x1b62089c01d0556 0x90c0ef421f8322)) (q (w 0x2640b885c9095e 0x72089c25d0226 0x12a135c171085e 0x22ec21280d106da) (w 0x12e00e826b0b92 0x6f40b380d101e9 0x892068c2a307ea 0x41c08080d10e3a))) (q (q (w 0x12c0b880a112de 0x1094089826b003a 0x152400e404b8132 0x8945b4801c8133) (w 0x2f402582410226 0x2012050c55f0097 0x23743e040d187f6 0xd942e2880514c6)) (q (w 0xe2c00a87f50ac6 0x247c2158abd101a 0x298c06840f59542 0x2af440680f50f82) (w 0x543fa838b0856 0xa6c2b1891f06ca 0x156c02540d18142 0x28450b880881eb)))))))) (q (q (q (q (q (q (q (w 0x38451680d10752 0x44e0e2801c8143 0x12c05081250011 0xdca004c0f501a2) (w 0x1c0c21c40a1889e 0x113c07f40f5883a 0x132c26a87f281ff 0x9c40d182f4824b)) (q (w 0x14404341678482 0x35410386eb00ca 0x59c0da827101be 0xf9c0d882f51166) (w 0x165c33b80b503be 0x1634120825f0616 0x7fc21a808682e3 0x1942c080770346))) (q (q (w 0x2bc354818d09a2 0x215c13880eb01ca 0x19cc48182e30482 0x53c0ab817111b6) (w 0x21e175814302aa 0x11cc1cb810f0501 0x3ea087c0870d5e 0x73c157806709b6)) (q (w 0x1aa404b828e81f7 0x3ec16683a303b2 0xb1c15281670346 0x25e34c80af0b22) (w 0x22cc116818105f5 0x25c0d4804904e2 0x51c0a58673003a 0x50c120810f0d36)))) (q (q (q (w 0x9040c084d2812f 0x1b0410186ea81f7 0x8e401a83d8821f 0x16c02f87770702) (w 0x5c605c841880b7 0xff413880d500b6 0x21c12080fb1166 0x16e04b849d0616)) (q (w 0x21e341814b0dd5 0x21c06a80ab0361 0x127418582eb02e2 0x16e00e809700b6) (w 0x35406f844b001d 0x21fc083808781ee 0x16c17180a2812f 0x90407984948147))) (q (q (w 0x51c34d40ab80b6 0x109404b40f38d32 0x2ac0798143028e 0x10940a040978146) (w 0x165c37581510cee 0x35404b80f30286 0x97c05580f3035e 0x28c02d858d0482)) (q (w 0x28e46d86ae812f 0x3de0aa814f0d81 0x3dc5c481470da5 0x25c2c6825f0616) (w 0x240c35740fb8156 0x25c05580fb0283 0x19da02dc05b059e 0x1b04375815100a2))))) (q (q (q (q (w 0x3c0288674812f 0x35404b81470296 0x50c080896f020e 0x2ff2007c425017a) (w 0x3e00780bd084a 0x36c05a82eb0361 0x10940804051801e 0x21c0a1800f016a)) (q (w 0xa22043c00f023a 0x202a04bc00f0a4e 0x10c404b86fb063e 0x21c07e81070192) (w 0x50c00780b500a2 0x53c375400f80b6 0x2d4c13c40518eee 0x53c20c872c810f))) (q (q (w 0x37c06a80510172 0x1b82028c00f01b6 0x1443788155021e 0x36c06f80d5010e) (w 0x2d40d84051801e 0x5441348688812f 0xbac02880970da6 0x2dc400e4097801e)) (q (w 0x1bc405e80968157 0x55443f4097801e 0x16c02880970a66 0x2d418c80fc812f) (w 0x51c0a780870da6 0x3c0288097025e 0x112c051400f8286 0x1bf2028c00f025e)))) (q (q (q (w 0x904055408788a6 0x1442ab8086812f 0xb7c0b3801c80a3 0x904061849503be) (w 0x55c357405180a2 0x26cc50682dc810f 0xbd425a806702b6 0xffc16c80bf015e)) (q (w 0x904152853304ea 0x28c08e805b0286 0x16e00780870ce6 0xbd400c894704e1) (w 0x77c12c806505b2 0x90405786a907ce 0x16c07580e5023a 0x50c05180870ce6))) (q (q (w 0x252435d4019801e 0x3c028801900b7 0x14620c801c8033 0x1a7a032c1a90039) (w 0x3bc2ab83970582 0x3c00c80f3026e 0x3c00c814100b6 0x6626b8478801f)) (q (w 0x80202dc0370ec9 0x17a033c47508f6 0x11b4188831710b2 0xdc48b879a8147) (w 0x17c1bf8381070e 0x6400e40ab8c8e 0x17c04d8661062e 0x28c05587090c8e)))))) (q (q (q (q (q (w 0x12c0f540198c8e 0x28e125829c8137 0x4d2055c41d03e5 0xe9430c40af88fa) (w 0x21e0438672817f 0x184a072c4c30671 0x10a421640eb88f6 0x3ee00a85c281e7)) (q (w 0x4ea087c0151479 0x5424d412f8416 0x4de115801c826b 0x7209dc22d0039) (w 0x60c00e4147845e 0x56e11b801c8297 0x720b3c2390039 0x88400e41718446))) (q (q (w 0x60e0de801c8303 0x72030c0610039 0x14c00e405580aa 0x126024801c80a7) (w 0x72027c04f0039 0x69400e418d8346 0x62e0c5801c8347 0x7202cc0590039)) (q (w 0x70400e41a58376 0x760e3801c8353 0x128a0d7c5570031 0x157c00c41b58312) (w 0xc4418b81b50377 0x7060ad801c837b 0x6f600c81bd0911 0x6bc33082d508d5)))) (q (q (q (w 0x642bf831100be 0x661c3837f062a 0x12e20d7c2410b81 0xc5c02f850f0626) (w 0x52c5f441c58ca2 0x4d20e3c11304e2 0x102a0efc2e50a3a 0x1e020f5c0dd0f52)) (q (w 0x7ce00a86b301a2 0x7fe0a3817103b1 0xfd43df87a90ad1 0xdda101c38306fa) (w 0x6ac4c0420780c2 0x88602a81068417 0x6f2111c0ad0201 0xdc35e422b86d6))) (q (q (w 0xadc2a8864e845b 0x22f4064827704ea 0x8be417881f0356 0x80211bc14b037d) (w 0x3540de4239887e 0x34c0de424b81be 0x13c1ba426981b2 0xd240d684be84d7)) (q (w 0xa260c385ec84f3 0x40c080831902ed 0xa6e1e9808a851f 0x20ca14ec1670391) (w 0x241a06fc0df00ca 0x25320c5c4970316 0x66c25942a5865a 0x20bc4a9827d08ae))))) (q (q (q (q (w 0x71a13ec5010c7a 0x1fc0cc81d9048e 0x6ac00e8113026e 0x7412381fe8333) (w 0xcb41ab41c79676 0xabe0c482588557 0xb0605c818704b9 0x45a00bc01b002d)) (q (w 0x914157401b805a 0x30d40894005800a 0xfac00e41178392 0x762157c27704ea) (w 0x22cc1238277031a 0x51c0e442c7938e 0x92403281bc859b 0xbda167c85710aa))) (q (q (w 0xfd401e42d58312 0x7201ec92d0fba 0x15411b42df8356 0x9240f281bd026e) (w 0x37c0d585510aa6 0x147441340df8416 0x37e06f820b0356 0x44a105c03d0d5d)) (q (w 0x14c14e4237855e 0xa760ad88c880a7 0x70602780650381 0x72213cc50f04f1) (w 0x68c01781d906c6 0x14542908544855f 0xc041e2825c85f7 0xfb400d81be8617)))) (q (q (q (w 0x90c0de86030346 0x97412a80c50a9a 0x6e0ad82a7004a 0x6f2012c1a7180d) (w 0x1e003800b001a 0x2e104844d0882 0x3623885dd061d 0x826288824d0471)) (q (w 0x128211cc2af0351 0x6ea0c2c4f7030a 0x9240ddc36b00aa 0xc3e01e87c4855f) (w 0x8e40e480550379 0x2d42d6825b02e2 0x1af205ac18906f2 0x10c4c8425b8892))) (q (q (w 0x37427a80068087 0x30da188c41d0156 0xd8c16643138436 0xc5e13f85f6862b) (w 0x9be137853f037d 0x2a18fc30f0d5d 0xe44100400b8b52 0x18420e83e501d6)) (q (w 0xf940eb40eb868a 0x18420e82a101ea 0xd142878b1704f2 0xb7a07aca390a9e) (w 0x35416d81bb03fe 0x6ac41389ad04e2 0x34c0dd40d58a1e 0x135435540d3820e))))))) (q (q (q (q (q (w 0x90c12a41d78d72 0x13c02c81c485b7 0x5c40d3801c80b3 0xc401d823685bf) (w 0x6ac24b895b05a6 0x1dc0c082108063 0xee28e81a705ca 0x166a03bc5f503b1)) (q (w 0x1534121810f05ce 0xb4e121857c8423 0xb963ae804b0d45 0xb9e3bf804b0d61) (w 0x105405e85870245 0x158c2e7855b0247 0xd262ab83968673 0xd5c1cc82010182))) (q (q (w 0x105416483df0ab6 0x3fc28c40c18672 0x279c19cc44f00ce 0x27ca060c0c1009a) (w 0xef425240ed81da 0xf3411d84531206 0x30429a80c10d72 0x7de0fb829286e7)) (q (w 0x1abc06083730d55 0x30606086a50182 0x113c03380ff0809 0xdc2033c41107be) (w 0x131c44f805f009e 0x10442728503041a 0x156c027c201063a 0x186c03385cf018e)))) (q (q (q (w 0x227a060c5630182 0x18411e840916de 0x31e20883df01c6 0x162407fc443000d) (w 0x5c083420d889e 0x115408481bd024e 0xb2409080050732 0xf7c20a8357017a)) (q (w 0x156c1068348802f 0xe420641098182 0x6240df42c996f6 0x14602880f086e3) (w 0xeac412855b0691 0x304207800d04ce 0x155c04d40c187be 0x1634060855b0137))) (q (q (w 0x15e424c80b08183 0x1394027816f113e 0x19c09084050ab6 0x30414584110c36) (w 0x45411f404f87be 0x2c61ef841500cf 0xd22060c18709a5 0x302078c55b047e)) (q (w 0x20b420a809f0422 0x2cfa04fc0b10b9e 0x183409a840d056e 0x3c432e851b0696) (w 0x27c351823b0ace 0x156c02783df0ac6 0x26e2ad858d0136 0x14bc0de80c500a1))))) (q (w 0x1460d580970b26 0x177413384fd0411 0x71204fc3df081e 0x15e458882450386) (w 0x125c1ae84a310c6 0x26c4c7818b0312 0x289c2ad8051013e 0x13e1ef858d009e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509329287318229720836256817223876612),(1,16175112393),(2,972887480608120884),(3,14631420108),(4,972895729965277319),(5,1148557008704381143),(6,631418941572179510276503748808),(7,100609676443681),(8,6937396204550514225566989421043728),(9,1315106069726666765),(10,2040039),(11,5172638440232475558868625860534324),(12,84122438516868),(13,77380587593323284863942708),(14,11812520072),(17,972885831676248197),(18,132506655146159),(21,314470925933356875430741934111),(24,9408879935014238224567),(26,113260906135695),(27,16979533911),(29,1148544910317838481),(30,123155570753623),(31,62569216823395208158838919),(33,99136086640974748669059077),(35,4868332962466785702914012541493383),(36,9731907719),(37,12953264180),(38,15369576601),(39,1148549861274738809),(41,132502158188677),(42,10268778629),(43,138548733771828),(44,1040442024640192638),(45,1139528365683712054),(46,9335079406134445023319),(47,131951194325124),(48,13490135177),(49,106113879220276),(50,12282290311),(51,77078356133924825579839698),(54,716156463324733575),(59,9408857406568056324148),(63,12953460911),(64,1157564208629350464),(65,1144045712428351662),(67,1008889889078911009),(68,314470925711982431899725783072),(70,16913301656),(72,72543518886474056333402164),(73,1491011),(74,12617996332615961337863),(75,118209782014004),(76,106115557154868),(78,1031441972680376372),(80,16980230279),(81,1139516821147476115),(85,968387732828315801),(87,972895730904850567),(89,10000425012),(90,1085493414815014964),(92,84122639835188),(94,10268876852),(95,136354408833144),(97,10537312308),(98,10000310324),(99,118210990366873),(104,16711688345),(105,65287897933450026016735285),(106,9408924972107942797365),(111,1148544911525994649),(114,13208377720165559361615),(115,999917878961758355),(117,9408920468510463303833),(118,8191322758109539328135),(121,115462211051653),(122,9408924972110090674329),(123,711654509541597217),(124,1148557006153900205),(125,77380661420850671200747726),(127,16980230348),(132,9408875428665898827897),(135,631425591586592153365460287678),(136,3210026233041367851037),(137,11141415048),(138,9408879927867479834831),(139,1035927980860309638),(140,326710787595978910934708934924408722735250),(141,1085494518219399334),(144,999917878962176135),(145,1157564206884790324),(146,1117019159009239113),(148,140204713123993),(149,38386863053417298578898975),(150,106115691372696),(151,477902587829124472164515381380),(155,12953460909),(157,11879686289),(158,103366039478324),(160,1008892088639037473),(162,138551350829120),(163,16174686381),(165,11611185285),(166,61146779980866066955639740345176350726),(173,16174817457),(174,141303956250748),(178,136354542321717),(179,16174686353),(180,4219246330294658315468693994274948),(183,1031442525657808948),(184,16174686383),(188,1148557009375518913),(189,279807395833728110513388732462),(191,9408812373322373521543),(192,11879702673),(193,11879620745),(194,139103590695085),(195,11074052148),(196,15369281588),(197,15504023685),(198,12282355879),(199,9408979024652004483192),(200,572010482681241629),(201,2039880),(202,594280739471172763566899650624),(203,972895731106570263),(204,8523422688884007436341),(208,10000318516),(209,11745419399),(210,11208532105),(211,15503581351),(212,11812520100),(213,15503646887),(214,15503515783),(215,103366375186484),(216,864791743836618804),(217,13909417050859064918063),(218,125909249589300),(219,1035927981531652233),(220,1148557009308098743),(221,84122438541365),(222,9798992004),(223,96768164659336),(224,1085478024068391047),(225,127008761372807),(227,8892299018064343801992),(228,11812503688),(229,61146779990770191806619569453269368848),(232,1148550411634614487),(233,487305287043602413890328299680920874065986),(234,1720444882952609847),(235,1080973871933235305),(236,12483674284),(238,792320012116377257676275900445),(239,631421964108125508378056581279),(241,7969898751338826735668),(242,9408857406568660320428),(243,76169411045731338307141684),(245,549710364511139938023779254344),(246,515044718533180521813973803150),(247,76171182113334441763381412),(249,16710942784),(250,846825948168123464490605592598),(251,67133275152251083079786674996017242141),(252,93702598165047054264614918),(253,1035937875659530345),(255,16174760113),(256,131956026753228),(257,614085362801569509209841533000),(258,9445872482559699771552),(259,972891882211819673),(261,15033172055),(262,140204713058519),(266,8194885795656482901272291365355549),(270,15975740591099454357536),(271,74959156772281136095617055),(272,972865490711117957),(273,972865490711134355),(274,106115557081140),(275,1139543209829204127),(276,8194885795656482901274490455908384),(277,84122438541444),(278,83571206201431),(279,15238051037011849756759),(280,9408956492909435781240),(281,136354744418390),(282,1445725305683058743),(283,100616455241864),(284,837766298721116212),(285,105563317805113),(286,110511187476613),(287,16980508878),(288,12282388532),(289,12550823988),(290,12013690932),(293,100615582834820),(294,118761350340756),(295,12986944728737325260817),(297,125906027847732),(298,103366039732276),(299,136904499298376),(300,97867541938228),(301,15100739708),(302,103365100077108),(306,17047003262),(308,87421443301508),(309,972888033719779463),(311,7047507517102942773384),(316,1148550411634417799),(318,8377170021391626157596037717229671),(320,16644243581),(321,11007057972),(322,972895731106570390),(323,1062975421309206734),(324,100615582687284),(325,15101255881),(326,4685968447312595968073),(327,554662426678370931948009996436),(329,14905446628856040898589),(331,1085494519158989007),(332,106115557187636),(333,72845344589564887233036424),(334,9445872508949119606937),(335,103916399468596),(336,69823399128566814393819289),(337,106115557072948),(338,1031443076353261701),(339,139101174472756),(340,31133418946813199999639584),(341,1031442522436575284),(342,5132063696043804879366335737962561),(343,824257148368265269),(344,139100905906228),(345,77380587633869427754631340),(350,1116972981668618360),(352,103364361756724),(353,125358687854678),(354,11843381714603527905335),(355,140200014872726),(356,569519521387309359252769136775),(357,140200686117036),(358,132502762324104),(359,1148518520964956292),(360,125906699345972),(361,1017933926738911284),(362,125906363514932),(364,105015642783903),(365,103366643712052),(366,103366375276596),(367,132506654728328),(370,100059853537332),(371,125351036977204),(372,1585329197751181329),(378,103915527053364),(379,100616321007668),(380,9445818439363969941556),(381,77380661380300130934710448),(382,77077544414117043620905126),(386,14093884491595690663998),(389,77380661164111953040408628),(390,1031449124137525401),(391,123159664861280),(392,9408807863675432198297),(393,111225344864159682557124625),(394,132502762094644),(395,3568283947207985035594738907818255219693977629),(396,10268844169),(399,15034138720),(400,7969930301278451204229),(403,972892981387534388),(407,1148535560240545856),(409,3579060206902842753046),(412,9408979020253421445273),(413,8523368653386268418184),(414,14362280022),(422,1148557009912447198),(424,113809722351750),(425,4665484109443757495728421985124487),(426,963883583378350214),(427,118210654576692),(428,16711860310),(431,67103020796429785594249361),(432,1139543212245663908),(433,11611185204),(434,117658012811350),(435,31435650338658765123092488),(436,9445872482560706338961),(437,10268778631),(438,972861641346555956),(439,124807187431476),(440,1031421082832273460),(444,90170222338100),(445,14942340130748496445506),(448,113809252466820),(450,1153060604707446836),(452,12986944728737727979552),(455,16644866200),(456,972890232944377992),(457,9150553418602596302968),(458,136354811420792),(459,16912449588),(461,118761014583444),(462,1139494275454263349),(464,15369019444),(475,8322490455),(477,111225344864159682825822285),(480,111225344864159680946511889),(491,38386863053418398359158816),(493,15301812311),(498,1148538315999994054),(500,124259512238227),(504,139100905914420),(505,1116976830227726456),(507,1585320400047841297),(508,279805582297442755326731616278),(511,100617059221556),(512,124807187562548),(513,122608969900183),(515,124805576818740),(523,1139543209829449888),(531,7896012694752540540980),(541,1031432077814431796),(557,122408425186410819356295234),(559,1085494519158644788),(562,1031443624297267252),(571,986407080079646870),(577,5152286701149998147341654684778638),(578,8486470657789723353222),(582,12987016787982039621649),(585,8523368657784918974599),(586,97868213100596),(588,15436906723),(589,631424382291869182459486142654),(594,4464580493530641137696),(597,9408969986661927780404),(598,7969898751339229552775),(600,9408979020801700782132),(603,1085486271211053192),(615,887312490618208308),(620,33854018585804027250196524),(623,136354542354552),(624,136902150586440),(626,118210989957172),(632,702645114417979425),(634,1148538315999994006),(636,77078356174462170833584300),(642,981902929958609095),(643,7969961801733610037300),(644,111225344864158031679070225),(645,4685896367175817945110),(646,13503584176538181550126),(648,109411407282228),(651,69823399088010775026008198),(665,1144014920733589556),(667,633902378470167539337678536756),(671,12819341489),(673,623979815286680679502962737308),(675,9408979020803646677044),(677,136355549839472),(690,17114800369),(699,950370032562618505),(708,1148557009375387855),(711,991319),(713,118209782268051),(716,1148557009375166637),(718,1153061709319626942),(720,1080932088410931287),(726,783716505653289012),(727,1139500876215558196),(728,9408965514402811355295),(733,16980582625),(736,103366039642164),(744,1751936540138848260),(745,12617670708),(746,1135012671898640540),(747,14499618272979467206722),(748,1823994134176776196),(749,1085493419445690420),(751,240188780329896536974230421536),(752,3547445),(753,137999716352052),(755,116009483796532),(756,9998612718994336612418),(757,3547409),(759,3547421),(760,3547423),(761,3252517),(763,3568273057008844520987282489614879135558271005),(765,104465886683271),(766,1783483730447679532),(767,1819512527466643500),(770,3416373),(772,29319661219447290957447199),(773,1139536064412590180),(774,3547447),(779,3547457),(782,15302066301),(783,3449161),(795,3514721),(796,77380550699847784177467564),(798,3383655),(799,3449191),(800,3481959),(806,3481969),(816,1116972980930379896),(819,3137889),(823,69825498456095),(830,125354929758238),(851,67),(896,9445881516149314232496),(897,1040449724912705683),(903,1148557008569901247),(922,13577312605488242360365),(973,1117012568181407864),(977,96717644530288698296041501),(978,9150409303414520447096),(1023,1693419987928686648),(1033,1540287703718486089),(1036,12986944724889504325663),(1039,3383639),(1041,3383607),(1043,130857387319462),(1046,140202162249881),(1047,3383679),(1054,106115691282591),(1055,7969862721992052097160),(1057,119307280253000),(1058,14563606600),(1060,1157494381789249600),(1063,140204713124056),(1065,470472529852196690280275697737),(1066,1148518521434792086),(1072,226505905537056),(1073,125908712800453),(1075,436900846740488224),(1078,8523368657784919367830),(1079,139653278580857),(1085,19647258430258387018293270),(1093,1116976830227611700),(1096,1080948033208582196),(1101,226505905651744),(1103,968384434159108228),(1105,9445881489758954447001),(1113,140200551833772),(1114,17114833145),(1116,13208332683068834390054),(1119,3579060207452061687830),(1121,14563606614),(1122,4685909891720205828118),(1125,38385793119740826197737504),(1130,16912678965),(1134,2040009),(1135,4685968444013859758102),(1136,100615985537171),(1137,1153061709319749822),(1138,31435650338658765257310216),(1140,1855545175393943625),(1148,29319919406308679548862496),(1160,279807698175895012607363776544),(1161,34156139369260888378179616),(1163,16980582641),(1164,16980582593),(1165,1139536614974136484),(1166,9408965508355497320607),(1167,2040023),(1168,29319919505397767626555414),(1171,137454121574547),(1172,1585320400316342304),(1174,2039961),(1175,176478126473248),(1182,9150233644883486449693),(1183,96718234826099057001496593),(1188,2040033),(1192,72845455265533977341075592),(1194,136905305563248),(1198,963857191877664901),(1199,136354743648309),(1201,136354743689336),(1202,9150553435095270719608),(1204,138555109965944),(1211,972865490711134341),(1223,1080989268317249641),(1228,108202919607636519171989542),(1232,62569327548887949571621000),(1235,963870386419851397),(1240,138553499181212),(1242,139101174472878),(1245,1148550411030372524),(1266,138553766936697),(1267,16913301625),(1276,99136086640987943144554504),(1278,1720444883154198590),(1281,1585336894333083680),(1282,9408965504507206557855),(1291,139104865599608),(1292,9150589481488032718968),(1293,76170591758970140002320532),(1294,1148555357825917087),(1301,9445881522747390484639),(1303,138555109081141),(1309,108312969494662),(1313,136354744500320),(1320,8523368657784785150088),(1321,9150670547930928717944),(1322,8412688190593211465860),(1323,936859236566245521),(1325,38387564200851427920691238),(1328,9445881514501657575622),(1329,4685981958111478079561),(1333,12986944728737324982289),(1338,15302066297),(1339,8228220748206916026504),(1342,138555109081189),(1346,4685981958111478136864),(1354,1148550411634622662),(1366,1008928926440472734),(1372,633898146676360541526650388614),(1375,139104932602005),(1377,38387453493361538668937248),(1384,1860043277261791305),(1390,17114800321),(1391,4169450606599229415441),(1393,279805582297411222430007156758),(1399,14093884491596093440062),(1400,34156213156237183216386080),(1408,1720444884026351671),(1413,436899197472735254),(1423,1144046262788145329),(1427,1135039063399170237),(1433,9445881516149314142367),(1435,999919528296767623),(1441,1153054011597381808),(1442,1148550411634393254),(1445,1540282755446136851),(1455,5866753748655930482824),(1457,572010484828733462),(1459,34155991763769906499420168),(1465,7969961814378463568008),(1486,1148550411634647206),(1506,140200551743647),(1513,53199193144132843315757192),(1535,9150296695278269636637),(1538,9150301217023463555192),(1543,9408956492908697215096),(1557,69823804943402543954854023),(1564,963883583378350223),(1566,1085494517682479270),(1567,116011228913830),(1571,9150666049822886010953),(1580,9445881516149313994911),(1602,139104864895072),(1604,1139536614974398628),(1612,139104864895004),(1621,125356540370998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721609 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14622284510a09 0x14412283e91435 0x101424c889f0a22 0x104400184e50242) (w 0x6fa001c20d07be 0x166c02485150592 0x5cc062854d037a 0x174c185806304aa)) (q (w 0x26ec151836305f2 0xf7c084815b0b6a 0x13c1068003002e 0xa8c18040038ab6) (w 0x56c2da89bb05ae 0x156c02780030212 0x117c0d380768007 0x156c4f38b9d092e))) (q (q (w 0x13c10683df0006 0x15ec0ff82fa8007 0xf7c00685150b36 0x7442d9840f0516) (w 0x62001c04f0006 0x113c003400d8176 0xe5c001847b08ea 0x932001c5570ab6)) (q (w 0x5e1ef8415017a 0x1b9a027c061096d 0x14607b86cb0292 0x6ac0e385930375) (w 0x1de2df829c80c7 0x257a04dc161044d 0x132c355409f872a 0xb140ee40b18d66)))) (q (q (q (w 0x8d40ee40c184f6 0x9ca078c29504f6 0x42616c81d9048e 0x285a090c18117a5) (w 0x2040ad84eb1686 0x1114003413585d6 0x114c517417388a2 0x7fe2c48a16838b)) (q (w 0x1a104c4531011 0xe4c142420d88ee 0xfd446183df054a 0x2411f835112be) (w 0x1aec3c383f51186 0xf7c142823e8013 0x84606e83f51186 0x230a004c009145d))) (q (q (w 0xa54060422787ea 0x1dbc13e88608183 0x1bec06e82270182 0xef40aa86bb0cde) (w 0x21ea11ac1250fe6 0x20b437d823f032e 0x9ec14a86bb07be 0xa140504197844e)) (q (w 0x1aec07183df090a 0x202c11381970ede 0x200c3ee87bf046a 0x65e00486d9145e) (w 0x157c37d82111011 0x19a108c6bb0cde 0x202c1138a2f07be 0x65c3ee80090422))))) (q (q (q (q (w 0x202c19c8a2e80cf 0x1fcc35d88030182 0x65e23d82028183 0x19c06080c70edd) (w 0x1aec36c87dd0012 0x1bec50c81ea8183 0x3ac1c8880b0cde 0x10741ad83f500c2)) (q (w 0x19c06083450d76 0x260b287dd0012 0x1e1c004813512bd 0x840974067945e) (w 0xc2407e81bf136a 0x5b418c8205082e 0xc341b0402182b6 0x3c4128845702fa))) (q (q (w 0xa540ee86110c0a 0x29c00040c184f6 0x3043f44001814a 0x67c41180010ac2) (w 0xafc0ee88cb0c1e 0xfd40ff880b0cde 0xa5400486bb0f4e 0x202436c815504f6)) (q (w 0x29603380018abe 0x294060c1650fb9 0x28451740a58fe6 0xf7c1fa88c3050a) (w 0x1dbc35d848501c6 0x1a414d40a5814a 0x2dcc1638177028e 0x46c50b406981c6)))) (q (q (q (w 0x9ec40588cb0336 0x29414a800903fe 0x19c36c87dd02aa 0x18c3b740c7945e) (w 0x29400486bb018e 0x51c2a0406382ca 0x634084808309e6 0x2ac06e8061038e)) (q (w 0x1dbc23b8a530f36 0x1bec06e80ab0002 0x1074004880b0cde 0x20e3f986bb00c6) (w 0x39c1e783210cc1 0x107423f817f0622 0x1a43cd40a580c2 0x71c0cb84f5006a))) (q (q (w 0x294000876f01c6 0x10741ad800900c2 0xbac3f986bb00c6 0x63ee80670106) (w 0x72400e81ad0a2d 0x294200ec15b00c2 0x11dc4368a530aee 0xd6381841d01ba)) (q (w 0x18c000801d0f0d 0x202c33786bb0012 0x401a86fb0fba 0x7635d800900c6) (w 0xf942a78a530541 0xd1400e8a95168a 0x18c20e80090002 0x6031828b0d76)))))) (q (q (q (q (q (w 0x41408080a90375 0x60e280008013 0x10741e3833f040d 0xd61098912803b) (w 0xa12000c91f0001 0x722031c38101c2 0xfa033c1a9036e 0x231440540698686)) (q (w 0x1fc4da83028107 0x16ac451816105ae 0x764051805e814b 0x12fc48d81a7035a) (w 0x3f202fc18b092e 0x17c25f8c05034a 0x20a02fc1610316 0x43e78803077a))) (q (q (w 0x42c0a640838f7e 0x4c41368c4703b6 0x167415b870f0596 0x17c43268a170ede) (w 0x18ec31a80df0c1a 0x248424787f3066e 0x1b6437d846315c6 0x20c22985ab014a)) (q (w 0x1f3c40486bb0ff6 0x200c3df83bd0002 0x29437d40838f0e 0x28e23084631016) (w 0x114c0528bff0db1 0x2b40d680188153 0x660c5805f097e 0x28c00c84ff11bd)))) (q (q (q (w 0x298c3f986bb1012 0x17e40180010f9e 0x31e24183ad1871 0x30140c2883d00be) (w 0x50c243818b092e 0x2a44058a630fe6 0x43e786bb1012 0x20c4af87bf1006)) (q (w 0x52464c405f8f0e 0x20c404805f0df6 0x41c05d8c0480bf 0x17a041c161107e) (w 0x1234349405f813e 0x18c40b5816d0db2 0x1b640a48b628153 0x1e1c04d86fb00ee))) (q (q (w 0x37e00086bb0f9e 0x248432083b903a5 0xccc19a8b0b0c56 0x1f3c3d387bf03ea) (w 0x4263808a1681cf 0x202c0bc87f301ce 0x1fa436c814901be 0x4d403b80a30df6)) (q (w 0x1e1c35d815b0136 0x20429480010f9e 0x20a02fc80900be 0x157c02f40839086) (w 0x1dbc07c82c680bf 0x32405286fb019a 0x1fc4da40a59012 0xa1a06fc303060e))))) (q (q (q (q (w 0x147c09f8139087a 0x125c4da8585041e 0xecc1d7813e81f3 0x37c07c82ff163e) (w 0x61441e80c70032 0x3f200cc161092e 0x11e18c804707e6 0x33437d801912bd)) (q (w 0x200c4058a630fe6 0x32440487cf014a 0x1efc00086bb090e 0x31e0dd80fc8033) (w 0x643b7822f11d1 0x1efc4018a630fe6 0x29440588090146 0x6600087cf0d76))) (q (q (w 0x18c41178ad10fe5 0x334349876f14d6 0x26c03b86fb0042 0x29440580190102) (w 0x3243c388090146 0x1f3c3df86bb00be 0x24f447240198002 0x62010c0410632)) (q (w 0x20bc05440198abe 0x200c3f982b715de 0x1940e0819904ee 0x2b406686610ede) (w 0x8f408181050df6 0x210c041880b072a 0x1f3c40480a50146 0x1841ad80c90002)))) (q (q (q (w 0x1e1c00c855f0d76 0x1184078401980be 0x17c10486d880bf 0x202c00c80010f9e) (w 0xabc11b405f8abe 0x3203bc1ab04ea 0x3f403a800d815a 0xed40af8319011e)) (q (w 0x93c24782130d26 0x2b44307863105de 0x1d63df880b08c2 0x57c18c800d01f9) (w 0x2b44318824f0d26 0x1d415b827700ca 0x1bec06d80770fe6 0x640aa82950cde))) (q (q (w 0x1f3c3df880b08c2 0x1aec02f876f0002 0x56447080c6801b 0x1bea03ac0b701b6) (w 0x6403a80778cde 0x1aec02f876f1016 0x285a006c00d0db2 0x1984404806500d2)) (q (w 0x8f408180ad0abe 0x34030835b1086 0x17c3b786bb01b6 0x36405801900ee) (w 0xfdc599821d0c75 0xba202fc5a7142e 0x86c17986150c6e 0x554006805f1006))))))) (q (q (q (q (q (q (w 0x643b7827b052a 0x285a02fca2f0f7e 0x24bc176406986be 0x200c1de8069056e) (w 0xab422b829502aa 0x9ec02f86930d76 0x1a63df80190ede 0xf2c03c81ed0b31)) (q (w 0x169c2278a1718b2 0x474006806902ce 0x1aec02f869302be 0x4c08f405f945e) (w 0x29c2b085f304a2 0xae410c85d90bfa 0xbcc5a580950576 0x17bc40f82290f46))) (q (q (w 0x18ec31886170bc2 0xa540aa83bd091e 0xadc599401384f6 0x28bc2d38a1711f2) (w 0x1e9c02f80131006 0xa540aa800d0ff6 0x1efc00c876f04f6 0x46202fc0010f9e)) (q (w 0x1534163891d059a 0xb8c1398249048e 0x36c42a818d0356 0x2ec195802680d3) (w 0x52c0348c0f00d6 0x36c16782c700aa 0x17e00686bb00be 0x1efc0928031188d)))) (q (q (q (w 0xadc24d40699006 0xbac1e0893f09fe 0x1e940a581e480d7 0x9dc61f81bf0aa2) (w 0x84c0d5851d04e2 0x13fc40989110fe6 0x1efc1de85730b46 0x18c440f8463145e)) (q (w 0x1a403586930632 0x18ec30b86350c9a 0x1dbc40183bd1032 0xa5402f86fb0222) (w 0x43e787bf02aa 0x1aec2438019001a 0xc640a581c880eb 0x118c40940778276))) (q (q (w 0x1e640f87bf0f9e 0x9243308c2b142d 0x1dc3d282750aa2 0x1a4c18c80751166) (w 0x18ec30b829500d6 0x20240d586350c9a 0x1fcc01887e90aba 0x2064318806900f2)) (q (w 0x4443b78155077a 0x3435d805f0df6 0x43e780190f7e 0x2442035c803090e) (w 0x13040df84ff0426 0x100c17e81bb0296 0x154412382490f4a 0x6ac231827104ee))))) (q (q (q (q (w 0x1aec03480790fe6 0xef440c8631001a 0x1dbc0aa88030f7e 0x6402f86fb0222) (w 0x1a603580010f9e 0xc6404581e9037d 0x2fc10986930762 0x22cc2ef893f142e)) (q (w 0x20240358069056e 0x6ac01887e90aba 0x18c430b80790fe6 0x200c1de88190c76) (w 0xa540aa87bf001a 0x1bec088876f08c6 0x43e7801900be 0x55443340318d76))) (q (q (w 0x3543f9833500d3 0x1efc00686bb0062 0x1bec088876f08c6 0x43e7801900be) (w 0x30404f8a2f1932 0x1fa42ae84de801b 0x1ae453186aa8033 0x118454240318d66)) (q (w 0x1afc00a803080bf 0x82c006800106b2 0xc6006800106b2 0xc4035c92d0019) (w 0x1d61b480de8063 0x115c23185b10d35 0xef41ce82a90ae6 0x207c30f801080ef)))) (q (q (q (w 0x1a9431886330436 0xd3427f849115e2 0x1a92008c4cb077a 0x4422b86b50026) (w 0x1a8c03b8093073a 0x400683590d72 0x41ce83588023 0x23c33b4013801a)) (q (w 0x2d9c109821b0082 0xecc0ba83a715e2 0xd3451580fb09fe 0x15cc2d2845708c6) (w 0x132c35282a9077a 0xef40dc8013066a 0x44000800d06b2 0x1a6a008c6b90062))) (q (q (w 0x52427886a500ea 0x1694008814302aa 0x1aac34c8031001a 0xc4094800c8023) (w 0x46000831f0022 0x46008806b11a9 0x4e3c580d10d7d 0xc635e80d10f11)) (q (w 0x252400888dd0019 0x34435c4011801a 0x114c3fa406b8f0a 0x114c0184075802a) (w 0x2012018c00d0022 0x114c008407788a6 0x2061e4800680f3 0x22041c3bd0551)))))) (q (q (q (q (q (w 0x1f02004c15901a6 0x53c23188dd0106 0x2dc21580090dfa 0x1d418f80790d7a) (w 0x400683590022 0x192c29840018062 0x4400080768013 0x44a4800c8003)) (q (w 0x15ac00640018abe 0x40ae800c8023 0x62ad80110abe 0x9c2006c47d01d9) (w 0xcbc3e94011831a 0x1f1400187e08063 0x16e02d877080eb 0x280c22d838906f5))) (q (q (w 0x1e60aa80779252 0x3fa041c4ff1331 0xc3e3408b889e 0xf44040408f8fda) (w 0x2562ac808e8103 0x107406e80ab0419 0x1de0a980768137 0x40c4840706c1)) (q (w 0x2f40028062813f 0xaac1ef8415009a 0x15c04580638002 0x38c29940a38002) (w 0x15c01b809c814b 0x1efa053c0010146 0x209a054c8430ade 0x2b0c3f984ff034e)))) (q (q (q (w 0xef42308a63057e 0x238c2c284a08157 0xac40c48bc5181e 0xbf43f940ad8002) (w 0x24841fc819b0662 0x1bec06684630c12 0xef4055880b015a 0xfc4158824302aa)) (q (w 0x40c485af0db2 0x24b4401876f190a 0x9742038c890152 0x62404f82f704b2) (w 0xd94000804d017a 0x27c4968786813f 0x12c02b80a3014e 0x416940578002))) (q (q (w 0x940da886303b2 0x424b845f052e 0x27e02b86bc804b 0x5bc208834704d5) (w 0xbc2051c0010646 0x50403c81dd03ee 0x16fc00d4079857e 0x18dc03c86a50037)) (q (w 0x196c34c86170c7a 0x159c229865d0ca6 0x9435781fb0d66 0x1ad435381890892) (w 0x28c35580030d7e 0x9600080370d5a 0x1a640a08929062d 0x1abc18289fd08a6))))) (q (q (q (q (w 0xafc35c86b50d4e 0x1ab400186bf0d4a 0x197430b8449006e 0x196c31b8653105e) (w 0x72a03cc6b90ffe 0x2c0439a85ff00ee 0x194c41785010366 0x1964326865b0c6e)) (q (w 0x70c3594077877a 0x10040d0869900ee 0xa9c357825d08a6 0x1ffc03c82eb04b6) (w 0x62401286b903ae 0xc35f86b50d4e 0xdc35680a30d56 0x960008057013e))) (q (q (w 0x1de04b81a105a9 0x15c35680250d46 0x96000809f006e 0x5c40d1804906e1) (w 0x403b40498002 0x22c1f680ae80ef 0x405980c5037a 0x6e000801a80f3)) (q (w 0xac03cc0790d35 0xa9c12e80770d46 0x62400d86b9077a 0x435980a30d56) (w 0x1a640a480788037 0xa9c0c4825d08a6 0x6c35f402b8002 0x6840e1802b0006)))) (q (q (q (w 0xa9c0c4825d0802 0x8ec12d86af0002 0x1ab4012809f00ae 0x6e02b809f006e) (w 0x1aec012c8c30add 0xae1fa801b00ae 0x245c35c8a630325 0x16ec45a831f0d7e)) (q (w 0x1aea03bc0150d66 0xd6200dc01b00ae 0x6c02b802b00ee 0x6543be401b813e) (w 0x6f421b8b368057 0x10541558379000e 0x274356405780c6 0x62402b40638002))) (q (q (w 0x15e00080170002 0x18e00d80630502 0x405a85db0569 0x3f415e869280ef) (w 0xf5c064814302ae 0x118415f85570a16 0x1e42ab878680f3 0x2f412e83790522)) (q (w 0xa0400081890036 0x40a03cc0630036 0x6f41b581bf0072 0x90c15a832d03c2) (w 0x9642258379064e 0x2f4212825d0bce 0x40c4801b0afe 0x1e418f82810073)))))))) (q (q (q (q (q (q (q (w 0x18e03183f50036 0x6c031804b0501 0x15fc0f740638002 0x1e600081890036) (w 0x1efc4018a630fe5 0x1dc03c802b04fe 0x96404e830f0486 0x15c01c840704ba)) (q (w 0x2f4025804d0312 0xa04000801b0afe 0x5ca015c01b00c6 0x155c00d4063943a) (w 0x178c03185ac813f 0x2b8a031c001017a 0x20a051c0cd029e 0x18c40cd859b0c7a))) (q (q (w 0x78424881bf08ae 0xad40aa802100d2 0x28c37d80630db2 0x1fcc09283bd066a) (w 0x1efc3c3880b1006 0x1dc2e780790aae 0x974203830f0486 0xe404e82590bc6)) (q (w 0x12c026818900ae 0xac00d857f017a 0x8600d82810002 0x292015c0010505) (w 0x6f201cc001017a 0x7240d483a1005e 0x44c29f85fa805f 0xba026c0650352)))) (q (q (q (w 0x40c4802b02b6 0x15e234812a805f 0xb44015804d0cc1 0x1dbc12082530312) (w 0x86000809f0042 0x9601085630049 0x1282031c56f0041 0x10ec2038329164e)) (q (w 0x1de000801b0afe 0xa64112807f0471 0xe840de856f08ca 0x62448f802b0ef6) (w 0x1da03cc0010042 0x21c06182f50092 0xac0de892d0282 0x401083a10312))) (q (q (w 0xa7c0b882388093 0x1a9203fc00105ea 0xbe010892d005e 0x1aac56e8a630025) (w 0x7cc49688dd0d4a 0x6f2009c06b0042 0x624168802b009a 0x136000824104a6)) (q (w 0x1ae4034807f0d31 0x1a619a8a6308c2 0x129c03384e30069 0xfbc05883bd0baa) (w 0x159403b86b90186 0x1acc35580690d7e 0x5400d82eb0afe 0x6f4496802511ba))))) (q (q (q (q (w 0x119402483a10056 0x121c01080630312 0xd603c801b8002 0x6c010802f0025) (w 0x108c1054013806a 0x4c0108063004a 0x15408b4013809a 0xb6c0ec401b837a)) (q (w 0x44c1c281a307e2 0x86000836b0392 0xb0408981a707e1 0x840de801b00aa) (w 0x95200dc00106f2 0x412c40218002 0xbe000825c804b 0x2e201ac0010165))) (q (q (w 0x406240498002 0x18e0008240809b 0xa9a034c0010485 0x415840778002) (w 0x1fe000888a80f3 0xb72041c0011121 0x41ab40878002 0x27e00081e6813b)) (q (w 0xffa052c00107e1 0x421340a78002 0x2ae00084aa8153 0x78a056c0010929) (w 0x409e40af8002 0x2ce00084b08163 0x139205ac001099d 0x428340b78002)))) (q (q (q (w 0x2ee00085368173 0x170205fc0010a8d 0x42e940c18002 0x31600081b08187) (w 0x179a063c0010341 0x41b640d18002 0x356000839681a7 0x2f2048c0010121)) (q (w 0x402540bd8002 0x36e000836e8097 0x3a06fc001030d 0x41b1400f8002) (w 0x3b600081ae81c7 0xc52078c0010581 0x411c40f98002 0x16000800481f7))) (q (q (w 0x26204bc001012d 0x414440998002 0x3fe00082e681fb 0x48a085c00105c9) (w 0x400b41118002 0x9a411181bc8003 0x76200bc4ad015e 0x1d43ee40af80d2)) (q (w 0x44e0a8893e80eb 0xf6357803d00e9 0x41a053c0a70149 0x295406980f1024e) (w 0x105405e83df003a 0x1bea00ec01302e6 0x4c33786f30ab2 0x1b9c0c886ca81a7)))))) (q (q (q (q (q (w 0xe3c00e80d30216 0x34e009854b0026 0x4c06982c30679 0x258a069c0131486) (w 0x46600981178aae 0x374011809b14a9 0x2f404e8001082a 0x29d4011c01307be)) (q (w 0x8c35d409b8026 0xc94013409b8136 0x57c134806f01be 0x5c08180f902b2) (w 0x2f42148061009e 0xcf400982c2802f 0x13e06980278136 0x1be3bf85590f0d))) (q (q (w 0x26e06180b10379 0x26c14880570cf9 0x4c0078063012e 0xe62c680390476) (w 0x3bc04b80c70189 0x37c01240398072 0xd4062404d809a 0x25c0268965037a)) (q (w 0x8cc02780630072 0x3a406240398026 0x25c02681bd006a 0xe43e2803580c6) (w 0xd43bd4039809e 0x1b4201cc04f0072 0x2dc3b186ed10f6 0x35c05a81bd0522)))) (q (q (q (w 0x2f414780c901c2 0x13e0118415013a 0x2d40de81270441 0x5cc14280e101ae) (w 0x105404e80bd07be 0x13c13f876280af 0x38406b81bd016e 0x10540118057051e)) (q (w 0x9fc655404f817a 0x263c02783bd094a 0x38406b81bd016e 0x8c02b8051051e) (w 0x4c29480bd082a 0x13c0098a74809f 0x6c06a404f8072 0x38406b855d1476))) (q (q (w 0x173402b8023051e 0x2f43f4858d0a52 0x230c00986bb013a 0x2c62298a7c80a3) (w 0x8cc01c804f00a1 0xe60098a430026 0xd401c801300dd 0x1a4a01cc0130466)) (q (w 0x752027c04116be 0xc02028c48f0cce 0x1be03b815b0b7e 0x31c0de80df005d) (w 0x26404d40b58186 0x3fa04bc063012e 0x26600982eb0ab2 0xe2033c0e300cd))))) (q (q (q (q (w 0x4c4b440998132 0x114c05bc0990137 0x1dbc10f87dc8187 0x22a04bc6fb012e) (w 0x1dc05a83df001a 0xe405b87cf012e 0x247c006c0990186 0x1fa2006c00d06b2)) (q (w 0x2d8a01cc0130b1e 0x1b640aa86fb019a 0x3401b878708a6 0x254405280b4812f) (w 0x1a4c02e815f00da 0x18c4247824f076a 0x25c00b87bf15a2 0xdc36c878702aa))) (q (q (w 0x3423080bd08a6 0x35401b86bb0026 0x3401c855d001a 0x5c2c78802802f) (w 0x1a40604017801a 0xb7c07c80a503b2 0x13641cf8354812f 0x69c2898217097e)) (q (w 0x14456185df03e2 0x1efc1df8291014a 0xdac0308693016a 0x55415f809700ba) (w 0xdc36c87870fe6 0x5c23083f508a6 0xdc35d8013001a 0x200a00bc00d01aa)))) (q (q (q (w 0x3406a8017006e 0x3e405780ac802f 0x157400b405185be 0x29a00bc00d0072) (w 0x1dbc07e80ed0496 0x3406a83b70d76 0x279200bc119002e 0x1843de40998026)) (q (w 0x18c40648ad10206 0x25540aa848b16c6 0x1e1435c80830dae 0x35422989170fe2) (w 0x3400b801508c2 0x15bc215861c8107 0x5e04180170026 0x20e3c380370f11))) (q (q (w 0x2022053c22d0d75 0x16c3b740998132 0x2be02580a680b7 0x5a05bc5a11005) (w 0x2952057c00d015e 0x45c05740c38aa6 0x38c01740af8026 0x18e40e68066818b)) (q (w 0x246414684ff02b6 0xbac0f9801504be 0x214a033c0130b8a 0x19c0858063025a) (w 0x11840f9806b01fe 0x4c270804b05d6 0x5e00b80af001a 0x4c4039810d0bd1))))))) (q (q (q (q (q (q (w 0x1a4c04886fb0266 0x193407283bb0626 0x19ac33685f10c7e 0x2bbc0cf819d0ce2) (w 0x1184261850114b6 0xafc12f80930a52 0x802033c1550ff6 0x20419d8a57063a)) (q (w 0x6c06f8c0502ee 0x40c06480670fe6 0x1efc4228061020e 0x2f401c808304be) (w 0x14a42e68443014e 0x114c36c858d002e 0x22400680d5006e 0xdc22986d902aa))) (q (q (w 0x20c00b846101aa 0x182c3f54039801a 0x17a033c0130fd2 0x8bc44d405f801e) (w 0x26401b805f0fe6 0x20c007801708c2 0x341fa803900b6 0x4c12b400f8232)) (q (w 0x4c00a87e314c6 0x298c49686b28073 0x5c00780150326 0x21142b8400f801a) (w 0x157401c405f8ac6 0x12c053800c8073 0x298c02f404b801e 0xbac06a81f30b7a)))) (q (q (q (w 0x3c00b800d0096 0xe40098117001f 0x3e00b800d001e 0x36007820b0019) (w 0x154134400f8892 0x8aa00bc101020e 0x5a01cc10512ee 0x5e0b18425017a)) (q (w 0x252408c800f01a9 0x124110400d801a 0x3e05c80390726 0x23a01cc55900cd) (w 0x3400987e907b6 0x200c0ff880a8093 0x1242ac800d067a 0x5dc0b381088097))) (q (q (w 0x39c0308429020e 0x169c01e80f708c6 0x1bec22480cd08a6 0x2dc02d807f1016) (w 0x12c1fa80a7006e 0x3406a804905d6 0x17e2ac80488097 0x8c42aa81110175)) (q (w 0x1aec1ef80010ae6 0xbac02f833d1016 0x4c00684a90932 0x22c0c089a080bf) (w 0xe6c07181d900e2 0x304017803300d2 0xce0308453016a 0xdf41e4807b02d1))))) (q (q (q (q (w 0x29403c8181142e 0xa3c0bb89a70066 0x1efc4228061020e 0xfd4175803d0146) (w 0x17c01b86fb00fe 0x16c224800d08a6 0x12c02f83f5014e 0x344079403381aa)) (q (w 0x63c05f404b81be 0x301202fc00d1016 0x18421481030096 0x3c4061404b80fe) (w 0xd4a033c0130182 0x76403e81a3143a 0x3641b5806901c6 0x1ae05a80c1005e))) (q (q (w 0x4840e4801f1809 0x1a4c0af805d008e 0x114c00b82130436 0x4c01b804b00be) (w 0x11e1de892e803f 0x2c2c31e817b0011 0x98c15c88b90666 0x11c17982ef04c2)) (q (w 0xa4405281f1003e 0x12c3df83bd00d6 0x55402f80b70986 0x114c055803d0db2) (w 0x16c03f80171016 0x9c1fa80a7006e 0x24c25482eb0066 0x157400680d50092)))) (q (q (q (w 0x2ac49340098092 0xd401c4017837a 0x4200fc00905d6 0x5a008c06305c2) (w 0x155c00f4017818e 0x38c1378086803f 0x9d4138802d1166 0x134056801700ca)) (q (w 0x202c008c01100c6 0xbac25484990012 0x26009800d003e 0x5e009800d10dd) (w 0x7e009800d0129 0xac0d28c3d02e5 0x9e006805100b2 0x7e00983db003d))) (q (q (w 0x763e7801d0d75 0x3c51d805302ed 0x2f40028a550926 0x8c1ef88c3013a) (w 0x1f3c40580f503a2 0x7400680130d76 0x1600487f305d6 0x285c08780690a85)) (q (w 0x45411880ab009a 0x405e806714aa 0x8c02b83df1186 0x4c35d87cf1016) (w 0x3ac1758487001a 0x202c3e780090fe6 0x3400f80050d76 0x1d40058a7c8003)))))) (q (q (q (q (q (w 0x1fcc40587e90002 0x3400f87cf0012 0x2c43f440018026 0x43a002c013003e) (w 0x26c455680a9013e 0x9e414780ab012e 0x12c01380610852 0x3435d80bd1016)) (q (w 0x60c55c8b448017 0x25c00d836b034a 0x2c53e850f0b4e 0x1fcc40587e905d6) (w 0x424383f50012 0x4c006801f0d76 0xd0453b8a608017 0x11142e780070a36))) (q (q (w 0x29f2003c45308a2 0x1c0bb833b142e 0x12c0308429020e 0x1fcc40587e905d6) (w 0x1aec05e84870012 0x4c006801f0016 0xef406688be800f 0x6e021804e801f)) (q (w 0x8542ec831b13f2 0x18ec31986170c3e 0x32406780cb0922 0x3c37d8155077a) (w 0x7600987fb0fd2 0x29405a802903f1 0x18dc2478457140a 0x183c30a85f91046)))) (q (q (q (w 0x8e0aa85f706f6 0x1a4c052806d0169 0x139c6078adf140a 0x1fcc40587e9071a) (w 0x3435d80bd0012 0x2c2c01140278026 0x243f9801d0666 0x1bec0138155077a)) (q (w 0x24c3fd876f001e 0x2ac3f4855d1012 0x202c35d80bd05d6 0x1efc62380050db2) (w 0x2c4018001000e 0x760068013003e 0x1fa418d801b06cd 0xef424886330c3e))) (q (q (w 0xfc050401b8026 0x44c14880b5035a 0xa4a011c041008a 0x44c284808503fa) (w 0x1745af40298436 0x282019c013017a 0xa4401180b5069e 0xcc34981130052)) (q (w 0x6c2e885d90bca 0x18d430b85eb0c9a 0x32c13184910c76 0x243f980c9019e) (w 0x5541de86bb017a 0x3c37d855d1012 0x1efc62380050db2 0x40058803000e))))) (q (q (q (q (w 0x24c3fd87e90ede 0x6e009801d003e 0x1a4c22b821b1221 0x7c401d81df0a1a) (w 0x243f9880b05d6 0x760068803090e 0x6b41b58c2b0141 0x3c405a80db180a)) (q (w 0x175c321801d014a 0x9c00d83331616 0x1574404800f0df6 0x1436c80ab02aa) (w 0x1c3df8c47077a 0xbac05e800b1006 0x1fcc3f487fb0126 0x43b7880b0012))) (q (q (w 0x34009801f0d76 0x400c87dc8003 0x1fda000c013003e 0x4c00684990022) (w 0x9bc01680c6800b 0x22cc0718021004a 0x6ac13a8271002e 0x18c00482eb000a)) (q (w 0x9bc07840058002 0x9ba003c24b00aa 0xac01081bd005a 0x1c01a895d00c6) (w 0x9c445982e301c6 0x202c3f981ab04ea 0x240008063000a 0x24b4000c00d05d6)))) (q (q (q (w 0x1e00686bf000b 0x4c2b280c509f1 0x15cc50e808a8013 0x2941f680088017) (w 0x230c007869b0016 0x158c2dd884f0d5e 0x237435585650d72 0x14351808d0002)) (q (w 0x1a002c013000e 0x5424c82eb0022 0x600980050002 0x4c006886f1015) (w 0xc1ed8030800b 0x340098001000a 0x26c059806e8007 0x400187871006))) (q (q (w 0x38c07d4003800a 0x2d415981cf026e 0x212440480770ae6 0x4c0008787000a) (w 0x7c3f4855d001a 0xe00980030a52 0x1e2c3bf88b50289 0x4c00680010006)) (q (w 0x1dc55f802e8003 0x9940008003101a 0x343f6855d001a 0x2b7400040058026) (w 0x50006 0x0 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h58 h64 h81 h92 h106 h110 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4160,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1157 85),Z2205,Z3525⟩,⟨Z346,Z1407,Z2428,Z3904⟩,⟨(R Z614 u92 92),(R Z1654 u92 92),Z2811,(R Z3981 u20 20)⟩,⟨Z920,(R u101 Z1894 101),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u65 Z69 65),Z1214,(R u106 Z2260 106),Z3658⟩,⟨Z455,Z1533,(R (R Z2589 u116 116) u122 122),(R Z3923 u12 12)⟩,⟨(R u110 Z701 110),Z1751,Z2852,(R Z4018 u20 20)⟩,⟨(R Z959 u20 20),(R u37 Z1970 37),(R Z3262 u123 123),Z4092⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u110 Z2358 110),Z3789⟩,⟨(R u106 Z503 106),Z1563,(R Z2646 u123 123),Z3940⟩,⟨Z776,Z1797,(R Z2908 u116 116),Z4035⟩,⟨(R (R Z1037 u92 92) u116 116),Z2030,Z3306,Z4112⟩⟩,⟨⟨Z187,Z1346,Z2388,Z3875⟩,⟨Z547,Z1597,(R u101 (R u85 Z2746 85) 101),(R Z3963 u20 20)⟩,⟨Z809,(R Z1840 u44 44),(R u58 (R u57 Z2955 57) 58),Z4052⟩,⟨(R u85 Z1104 85),(R u121 (R u106 Z2096 106) 121),Z3339,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R Z2220 u123 123),Z3572⟩,⟨Z401,(R u85 Z1487 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3909⟩,⟨Z618,(R Z1658 u92 92),Z2829,Z3990⟩,⟨Z924,(R u101 Z1901 101),(R u110 Z3204 110),Z4077⟩⟩,⟨⟨Z88,Z1218,(R u106 Z2264 106),Z3719⟩,⟨Z486,Z1540,Z2594,(R Z3927 u12 12)⟩,⟨(R u110 Z715 110),(R u106 Z1755 106),Z2859,(R Z4022 u20 20)⟩,⟨Z970,(R u101 Z1995 101),Z3293,Z4098⟩⟩,⟨⟨Z173,(R u121 Z1277 121),(R u110 (R u106 Z2367 106) 110),Z3825⟩,⟨Z512,Z1582,Z2652,Z3945⟩,⟨Z781,Z1801,(R u121 Z2939 121),Z4040⟩,⟨(R (R Z1041 u92 92) u116 116),Z2044,Z3310,Z4126⟩⟩,⟨⟨Z289,(R (R Z1364 u25 25) u59 59),Z2392,Z3881⟩,⟨Z554,Z1603,Z2766,Z3967⟩,⟨Z814,Z1848,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4057⟩,⟨(R u85 Z1108 85),(R u121 Z2109 121),Z3384,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1180,(R u106 Z2251 106),Z3615⟩,⟨(R u65 Z434 65),Z1500,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3914⟩,⟨Z647,(R u101 (R u65 Z1692 65) 101),Z2838,Z4001⟩,⟨Z928,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z118 65),Z1222,Z2268,Z3758⟩,⟨(R u106 Z492 106),Z1544,(R (R Z2618 u49 49) u59 59),(R Z3932 u12 12)⟩,⟨Z747,Z1765,(R Z2885 u64 64),(R Z4027 u20 20)⟩,⟨Z982,(R u101 Z1999 101),Z3297,Z4102⟩⟩,⟨⟨Z178,(R Z1309 u25 25),(R u110 (R u106 Z2373 106) 110),Z3854⟩,⟨(R Z534 u12 12),Z1586,Z2659,Z3949⟩,⟨Z791,Z1811,(R u121 Z2943 121),Z4044⟩,⟨(R u85 Z1064 85),Z2050,Z3317,Z4131⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1389 u92 92) u123 123),Z2414,Z3886⟩,⟨Z558,(R Z1631 u64 64),Z2794,Z3972⟩,⟨Z822,Z1866,(R (R (R Z3104 u92 92) u116 116) u122 122),Z4063⟩,⟨Z1129,(R u110 (R u106 Z2161 106) 110),Z3467,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1197,Z2255,Z3620⟩,⟨(R u65 Z446 65),Z1527,(R Z2537 u81 81),(R Z3918 u12 12)⟩,⟨(R Z669 u69 69),Z1712,Z2842,Z4011⟩,⟨(R Z934 u81 81),(R u110 (R u101 Z1936 101) 110),Z3252,Z4087⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R u110 (R u101 Z2310 101) 110),Z3763⟩,⟨Z499,Z1554,(R (R Z2641 u116 116) u123 123),(R Z3936 u12 12)⟩,⟨Z771,Z1782,Z2899,(R Z4031 u20 20)⟩,⟨Z1016,Z2022,Z3301,Z4107⟩⟩,⟨⟨Z183,(R (R Z1338 u92 92) u122 122),Z2383,Z3862⟩,⟨Z543,Z1591,(R u37 (R u21 Z2716 21) 37),Z3958⟩,⟨Z804,Z1817,(R u58 (R u57 Z2948 57) 58),Z4048⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2057,Z3325,Z4136⟩⟩,⟨⟨Z335,(R Z1393 u123 123),Z2424,Z3898⟩,⟨Z598,Z1642,Z2802,Z3977⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u116 116),(R u121 Z3143 121),Z4067⟩,⟨(R u21 Z1140 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3505,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),Z2214,Z3546⟩,⟨(R Z352 u69 69),(R u85 Z1475 85),Z2429,Z3905⟩,⟨(R Z615 u92 92),(R Z1655 u92 92),Z2812,Z3983⟩,⟨Z921,(R u101 Z1895 101),(R u110 Z3198 110),Z4074⟩⟩,⟨⟨(R u65 Z70 65),Z1215,(R u106 Z2261 106),Z3663⟩,⟨Z459,Z1537,(R (R Z2591 u116 116) u122 122),(R Z3924 u12 12)⟩,⟨(R u110 Z706 110),(R u106 Z1752 106),Z2855,(R Z4019 u20 20)⟩,⟨Z967,(R u101 Z1985 101),(R Z3263 u123 123),Z4095⟩⟩,⟨⟨Z154,(R u121 Z1268 121),(R u110 (R u106 Z2361 106) 110),Z3820⟩,⟨(R u106 Z504 106),Z1566,Z2648,Z3941⟩,⟨Z777,Z1798,Z2909,Z4036⟩,⟨(R Z1038 u116 116),Z2031,Z3307,Z4113⟩⟩,⟨⟨Z189,Z1347,Z2389,Z3877⟩,⟨Z548,Z1598,Z2753,Z3964⟩,⟨Z810,(R Z1842 u44 44),Z3052,Z4053⟩,⟨(R u85 Z1105 85),(R u121 (R u106 Z2100 106) 121),Z3341,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4166,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1169 85),(R Z2221 u123 123),Z3575⟩,⟨Z402,(R u85 Z1488 85),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3910⟩,⟨Z621,Z1659,Z2830,Z3993⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),(R Z3206 u122 122),Z4078⟩⟩,⟨⟨(R u1 Z102 1),Z1219,(R u106 Z2265 106),Z3721⟩,⟨Z488,Z1541,Z2613,(R Z3928 u12 12)⟩,⟨(R u110 Z717 110),(R u106 Z1756 106),Z2869,(R Z4024 u20 20)⟩,⟨Z971,(R u101 Z1996 101),Z3294,Z4099⟩⟩,⟨⟨Z175,(R u121 Z1280 121),(R u110 (R u106 Z2368 106) 110),Z3826⟩,⟨Z528,Z1583,Z2653,Z3946⟩,⟨Z785,Z1808,(R u121 Z2940 121),Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2047,Z3314,Z4128⟩⟩,⟨⟨Z292,(R (R Z1365 u25 25) u59 59),Z2399,Z3883⟩,⟨Z555,Z1606,Z2790,Z3968⟩,⟨Z815,Z1851,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4058⟩,⟨(R u85 Z1109 85),(R u106 Z2152 106),Z3399,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1182,(R u106 Z2252 106),Z3616⟩,⟨(R u65 Z437 65),Z1503,(R u110 Z2477 110),Z3915⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),Z2839,Z4003⟩,⟨Z929,(R u110 (R u101 Z1933 101) 110),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z125 65),Z1223,Z2269,Z3760⟩,⟨(R u106 Z495 106),Z1545,(R Z2619 u59 59),(R Z3933 u12 12)⟩,⟨Z749,Z1770,Z2887,(R Z4028 u20 20)⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),Z3298,Z4104⟩⟩,⟨⟨Z179,Z1331,(R u110 (R u106 Z2374 106) 110),Z3858⟩,⟨Z539,Z1587,Z2661,Z3952⟩,⟨Z792,Z1812,(R u121 Z2944 121),Z4045⟩,⟨(R u85 Z1066 85),Z2053,Z3318,Z4132⟩⟩,⟨⟨(R Z323 u5 5),(R (R Z1390 u92 92) u123 123),Z2418,(R Z3895 u12 12)⟩,⟨Z560,(R Z1632 u64 64),Z2795,Z3973⟩,⟨Z825,(R Z1867 u116 116),(R u121 Z3132 121),Z4064⟩,⟨(R u21 Z1130 21),(R (R u106 Z2167 106) u122 122),Z3491,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1202,Z2256,Z3645⟩,⟨(R u65 Z447 65),Z1529,Z2541,(R Z3919 u12 12)⟩,⟨(R Z670 u69 69),Z1728,Z2849,Z4013⟩,⟨Z936,(R u110 (R u101 Z1939 101) 110),(R Z3258 u123 123),Z4088⟩⟩,⟨⟨(R u65 Z129 65),Z1228,(R u110 (R u101 Z2311 101) 110),Z3764⟩,⟨(R u106 Z500 106),Z1558,(R (R Z2642 u116 116) u123 123),(R Z3937 u12 12)⟩,⟨Z772,Z1785,Z2901,(R Z4032 u20 20)⟩,⟨Z1018,Z2025,Z3302,Z4108⟩⟩,⟨⟨Z184,(R Z1339 u122 122),Z2385,Z3863⟩,⟨Z544,Z1592,(R u101 (R u85 Z2736 85) 101),Z3959⟩,⟨Z805,Z1818,(R u58 (R u57 Z2950 57) 58),Z4049⟩,⟨Z1076,Z2058,Z3328,Z4137⟩⟩,⟨⟨Z336,Z1395,Z2425,(R Z3900 u20 20)⟩,⟨Z600,Z1646,Z2803,Z3978⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3144 121),Z4069⟩,⟨(R u21 Z1142 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3519,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4163,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1166 85),(R Z2217 u123 123),Z3564⟩,⟨Z378,(R u85 Z1481 85),Z2430,Z3906⟩,⟨(R Z616 u92 92),Z1656,Z2814,Z3985⟩,⟨Z922,(R u101 Z1896 101),Z3199,Z4075⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R u106 Z2262 106),Z3668⟩,⟨Z465,Z1538,(R Z2592 u122 122),(R Z3925 u12 12)⟩,⟨(R u110 Z707 110),(R u106 Z1753 106),Z2856,(R Z4020 u20 20)⟩,⟨Z968,(R u101 Z1986 101),Z3291,Z4096⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R u121 Z1271 121),(R u110 (R u106 Z2362 106) 110),Z3821⟩,⟨(R u106 Z505 106),Z1572,Z2649,(R Z3943 u20 20)⟩,⟨Z779,Z1799,(R Z2910 u116 116),Z4037⟩,⟨(R (R Z1039 u92 92) u116 116),Z2042,Z3308,Z4124⟩⟩,⟨⟨Z284,Z1349,Z2390,Z3878⟩,⟨Z550,Z1599,Z2764,Z3965⟩,⟨Z811,(R Z1843 u44 44),(R u58 Z3067 58),Z4055⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),Z3351,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1170 85),(R Z2222 u123 123),Z3579⟩,⟨Z403,(R u85 Z1490 85),(R (R Z2459 u46 46) u64 64),Z3911⟩,⟨Z622,(R u37 (R u1 Z1666 1) 37),Z2832,Z3997⟩,⟨Z926,Z1905,Z3211,Z4079⟩⟩,⟨⟨(R u65 Z116 65),Z1220,Z2266,Z3724⟩,⟨(R u106 Z489 106),Z1542,(R (R Z2615 u49 49) u59 59),(R Z3930 u12 12)⟩,⟨Z718,(R u106 Z1758 106),(R Z2880 u64 64),(R Z4025 u20 20)⟩,⟨Z972,(R u101 Z1997 101),Z3295,Z4100⟩⟩,⟨⟨Z176,(R Z1282 u81 81),(R u110 Z2369 110),Z3829⟩,⟨Z531,Z1584,Z2655,Z3947⟩,⟨Z786,Z1809,(R u121 Z2941 121),Z4042⟩,⟨(R u85 Z1060 85),Z2048,Z3315,Z4129⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1367 u25 25) u59 59),Z2401,Z3884⟩,⟨Z556,(R Z1629 u64 64),Z2791,Z3969⟩,⟨Z820,Z1853,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4061⟩,⟨(R u85 Z1110 85),(R u110 (R u106 Z2156 106) 110),Z3427,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1191,(R u106 Z2253 106),Z3618⟩,⟨(R u65 Z441 65),Z1512,Z2480,Z3916⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1703 65) 101),Z2840,Z4006⟩,⟨(R Z930 u81 81),(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z126 65),Z1225,Z2274,Z3761⟩,⟨Z497,Z1550,Z2636,(R Z3934 u12 12)⟩,⟨Z751,Z1773,Z2889,(R Z4029 u20 20)⟩,⟨(R Z985 u81 81),Z2011,Z3299,Z4105⟩⟩,⟨⟨Z181,(R (R Z1336 u92 92) u122 122),(R u110 Z2379 110),Z3860⟩,⟨Z541,Z1588,Z2664,Z3953⟩,⟨Z793,Z1813,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4046⟩,⟨(R u85 Z1068 85),Z2054,Z3319,Z4133⟩⟩,⟨⟨Z331,(R (R Z1391 u92 92) u123 123),Z2420,Z3896⟩,⟨Z564,Z1636,Z2796,Z3974⟩,⟨Z826,(R Z1868 u116 116),(R u121 Z3137 121),Z4065⟩,⟨(R u21 Z1131 21),Z2170,Z3500,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1203 u20 20),Z2258,Z3652⟩,⟨(R u65 Z449 65),Z1530,Z2586,(R Z3920 u12 12)⟩,⟨Z671,(R u106 Z1749 106),Z2850,Z4015⟩,⟨Z954,(R u110 (R u101 Z1940 101) 110),(R Z3259 u123 123),Z4089⟩⟩,⟨⟨(R u65 Z130 65),Z1230,(R u101 Z2317 101),Z3784⟩,⟨(R u106 Z501 106),Z1559,(R (R Z2644 u116 116) u123 123),(R Z3938 u12 12)⟩,⟨Z774,Z1788,(R Z2906 u116 116),(R Z4033 u20 20)⟩,⟨Z1027,Z2028,Z3303,Z4110⟩⟩,⟨⟨Z185,(R (R Z1340 u92 92) u122 122),Z2386,Z3864⟩,⟨Z545,Z1595,(R u101 (R u85 Z2742 85) 101),Z3960⟩,⟨Z806,Z1824,(R u58 (R u57 Z2951 57) 58),Z4050⟩,⟨(R u21 Z1080 21),Z2061,Z3333,Z4138⟩⟩,⟨⟨Z343,Z1398,Z2426,Z3901⟩,⟨(R Z612 u92 92),Z1648,Z2804,Z3979⟩,⟨Z883,(R u101 Z1889 101),(R u121 Z3150 121),Z4070⟩,⟨(R u21 Z1145 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3521,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4164,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1167 85),(R Z2219 u123 123),Z3570⟩,⟨Z400,(R u85 Z1482 85),Z2435,Z3908⟩,⟨(R Z617 u92 92),(R Z1657 u92 92),Z2815,Z3987⟩,⟨Z923,(R u101 Z1898 101),(R u110 Z3200 110),Z4076⟩⟩,⟨⟨Z87,Z1217,(R u106 Z2263 106),Z3716⟩,⟨Z476,Z1539,(R (R Z2593 u116 116) u122 122),(R Z3926 u12 12)⟩,⟨(R u110 Z713 110),Z1754,Z2858,(R Z4021 u20 20)⟩,⟨Z969,(R u101 Z1987 101),Z3292,Z4097⟩⟩,⟨⟨Z172,(R u121 Z1274 121),(R u110 (R u106 Z2366 106) 110),Z3823⟩,⟨Z506,Z1580,Z2650,Z3944⟩,⟨Z780,Z1800,(R Z2911 u116 116),Z4038⟩,⟨(R (R Z1040 u92 92) u116 116),Z2043,Z3309,Z4125⟩⟩,⟨⟨Z287,(R (R Z1363 u25 25) u59 59),Z2391,Z3880⟩,⟨Z551,Z1600,Z2765,Z3966⟩,⟨Z813,(R Z1844 u44 44),(R (R (R Z3077 u44 44) u59 59) u64 64),Z4056⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),Z3352,Z4144⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1171 85),(R u106 Z2250 106),Z3614⟩,⟨Z404,Z1496,(R (R Z2460 u44 44) u64 64),Z3912⟩,⟨Z645,(R u37 (R u1 Z1672 1) 37),Z2837,Z3999⟩,⟨Z927,(R u37 Z1911 37),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4080⟩⟩,⟨⟨(R u65 Z117 65),Z1221,Z2267,Z3756⟩,⟨Z491,Z1543,(R (R Z2616 u49 49) u59 59),(R Z3931 u12 12)⟩,⟨Z724,Z1761,(R Z2884 u64 64),(R Z4026 u20 20)⟩,⟨Z980,(R u101 Z1998 101),Z3296,Z4101⟩⟩,⟨⟨Z177,Z1288,(R u110 (R u106 Z2372 106) 110),Z3830⟩,⟨Z532,Z1585,Z2658,Z3948⟩,⟨Z787,Z1810,(R u121 Z2942 121),Z4043⟩,⟨(R u85 Z1062 85),Z2049,Z3316,Z4130⟩⟩,⟨⟨(R Z297 u69 69),Z1384,Z2413,Z3885⟩,⟨Z557,(R Z1630 u64 64),Z2792,Z3971⟩,⟨Z821,(R Z1865 u116 116),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4062⟩,⟨(R u85 Z1111 85),(R u106 Z2158 106),Z3458,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1196,Z2254,Z3619⟩,⟨(R u65 Z443 65),Z1514,(R u121 Z2516 121),Z3917⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1704 65) 101),Z2841,Z4009⟩,⟨(R Z932 u81 81),(R u101 Z1935 101),Z3246,Z4086⟩⟩,⟨⟨(R u65 Z127 65),Z1226,(R u110 (R u101 Z2304 101) 110),Z3762⟩,⟨(R u106 Z498 106),Z1553,Z2639,(R Z3935 u12 12)⟩,⟨Z757,Z1774,Z2894,(R Z4030 u20 20)⟩,⟨(R Z988 u81 81),Z2016,Z3300,Z4106⟩⟩,⟨⟨Z182,(R (R Z1337 u92 92) u122 122),Z2382,Z3861⟩,⟨Z542,Z1589,(R u37 (R u21 Z2710 21) 37),Z3957⟩,⟨Z797,Z1814,(R u58 (R u57 Z2947 57) 58),Z4047⟩,⟨(R u85 Z1073 85),Z2056,Z3323,Z4134⟩⟩,⟨⟨Z334,(R (R Z1392 u92 92) u123 123),Z2421,Z3897⟩,⟨Z596,Z1641,Z2797,Z3975⟩,⟨Z827,(R Z1869 u116 116),(R u121 Z3138 121),Z4066⟩,⟨(R u21 Z1133 21),Z2188,Z3501,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1213,Z2259,Z3654⟩,⟨(R u65 Z450 65),Z1532,(R (R Z2588 u116 116) u122 122),(R (R Z3922 u12 12) u20 20)⟩,⟨(R Z697 u46 46),Z1750,Z2851,(R Z4017 u20 20)⟩,⟨Z956,Z1958,(R Z3260 u123 123),Z4090⟩⟩,⟨⟨Z139,Z1232,(R u110 (R u106 Z2356 106) 110),Z3787⟩,⟨Z502,Z1560,(R (R Z2645 u116 116) u123 123),(R Z3939 u12 12)⟩,⟨Z775,Z1796,(R Z2907 u116 116),Z4034⟩,⟨(R Z1036 u92 92),Z2029,Z3305,Z4111⟩⟩,⟨⟨Z186,Z1341,Z2387,Z3868⟩,⟨Z546,Z1596,(R u101 (R u85 Z2745 85) 101),Z3961⟩,⟨Z808,(R Z1839 u44 44),(R u58 (R u57 Z2953 57) 58),Z4051⟩,⟨(R u85 Z1103 85),(R u121 (R u106 Z2093 106) 121),Z3337,Z4139⟩⟩,⟨⟨Z344,Z1401,Z2427,Z3903⟩,⟨Z613,(R Z1653 u92 92),Z2806,Z3980⟩,⟨(R Z906 u20 20),(R u101 Z1890 101),Z3158,Z4071⟩,⟨(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3524,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
