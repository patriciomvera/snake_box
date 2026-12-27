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
private def s2721609 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 69823216607263) (lf 1153054011597390000) (lf 138553498501216)) (node (lf 5838725143) (lf 114912455614601) (lf 9482770506747171700960) (lf 5838725143)) (node (lf 56628540203047) (lf 999917878962176198) (lf 86871887822876) (lf 56628540203047)) (node (lf 132504104607917) (lf 1612349146718330918) (lf 125356405981236) (lf 132504104607917))) (node (node (lf 9597689991) (lf 140200551768223) (lf 17181909208) (lf 16912449643)) (node (lf 466953) (lf 1712333) (lf 3359031) (lf 466953)) (node (lf 92919873962120) (lf 1827035) (lf 10603487262) (lf 92919873962120)) (node (lf 103366241058964) (lf 66527500738633) (lf 136351656640566) (lf 103366241058964))) (node (node (lf 110512261177481) (lf 1859779) (lf 2089087) (lf 110512261177481)) (node (lf 999903581552459918) (lf 62127843418185) (lf 3514795) (lf 999903581552459918)) (node (lf 15906250925) (lf 69825498701855) (lf 12885426211) (lf 15906250925)) (node (lf 4362543157) (lf 8855504637150434525356) (lf 15033172035) (lf 4362543157))) (node (node (lf 14161191059) (lf 127008023060679) (lf 141304359002305) (lf 14161191059)) (node (lf 794689) (lf 14698602707) (lf 3359103) (lf 794689)) (node (lf 16040452263) (lf 8265145767599913156766) (lf 13423149128) (lf 16040452263)) (node (lf 139101174472885) (lf 9372026984762365821102) (lf 136352864600136) (lf 139101174472885)))) (node (node (node (lf 1204359) (lf 106115691372719) (lf 1859795) (lf 131956697071716)) (node (lf 118208171532435) (lf 936859236700815496) (lf 3326211) (lf 118208171532435)) (node (lf 100616656707719) (lf 999917328870719638) (lf 100066027552796) (lf 100616656707719)) (node (lf 12282405043) (lf 131407143297191) (lf 136351522422836) (lf 12282405043))) (node (node (lf 13355835527) (lf 141300197744829) (lf 17181909208) (lf 138554572243056)) (node (lf 102815008776339) (lf 1941709) (lf 3375433) (lf 102815008776339)) (node (lf 1433773) (lf 2072795) (lf 105563719991326) (lf 1433773)) (node (lf 1396149973103861782) (lf 1941739) (lf 109964048269376) (lf 1396149973103861782))) (node (node (lf 95118293049477) (lf 125907840344261) (lf 1720444884026638398) (lf 95118293049477)) (node (lf 253969) (lf 132505178595529) (lf 3506535) (lf 253969)) (node (lf 12684992653) (lf 123710025195735) (lf 15033172003) (lf 12684992653)) (node (lf 12685107379) (lf 69826572574823) (lf 1597547) (lf 12685107379))) (node (node (lf 1220629) (lf 118211393151111) (lf 141304358904033) (lf 1220629)) (node (lf 95119098552453) (lf 1777861) (lf 3539327) (lf 95119098552453)) (node (lf 8781505959783715618958) (lf 1153045214564909264) (lf 15436415078) (lf 8781505959783715618958)) (node (lf 103915996946589) (lf 13577312605488242360368) (lf 125358687682646) (lf 103915996946589)))) (node (node (node (lf 9463472261) (lf 140200686117039) (lf 1024121) (lf 15772467302)) (node (lf 118209782210711) (lf 1695949) (lf 3547567) (lf 118209782210711)) (node (lf 127005875298439) (lf 123709622509769) (lf 117658213859356) (lf 127005875298439)) (node (lf 12282388627) (lf 130857387475110) (lf 13087719478) (lf 12282388627))) (node (node (lf 7305658333200028598407) (lf 1153027620231151792) (lf 17114816731) (lf 139654889193596)) (node (lf 12684861595) (lf 16040730831) (lf 3342667) (lf 12684861595)) (node (lf 1925295) (lf 1843357) (lf 125354929586206) (lf 1925295)) (node (lf 104465887019158) (lf 110016824868412175078228012) (lf 126456722931776) (lf 104465887019158))) (node (node (lf 96217938927759) (lf 15369609413) (lf 1153061709118554334) (lf 96217938927759)) (node (lf 6510092319) (lf 132506252353737) (lf 3482023) (lf 6510092319)) (node (lf 3154436111) (lf 140202699612375) (lf 16107044899) (lf 3154436111)) (node (lf 9224227824150620029082) (lf 132507192058063) (lf 17047249022) (lf 9224227824150620029082))) (node (node (lf 99516339626117) (lf 8486466157489704943750) (lf 141304224751841) (lf 99516339626117)) (node (lf 125905424130181) (lf 118761350267028) (lf 11275468816) (lf 125905424130181)) (node (lf 97318524493969) (lf 129757741859012) (lf 16912810108) (lf 97318524493969)) (node (lf 1564735) (lf 141303419347153) (lf 138552827412566) (lf 1564735)))) (node (node (node (lf 11074117765) (lf 140200551866527) (lf 1024053) (lf 139653412798566)) (node (lf 963870385950048390) (lf 1925327) (lf 3162411) (lf 963870385950048390)) (node (lf 97318121824421) (lf 16711950553) (lf 131951865233436) (lf 97318121824421)) (node (lf 103366241173668) (lf 62129454243913) (lf 125356540198966) (lf 103366241173668))) (node (node (lf 92918464454791) (lf 140750441906352) (lf 2072701) (lf 92918464454791)) (node (lf 105014032031895) (lf 16040845519) (lf 3490135) (lf 105014032031895)) (node (lf 7315267629) (lf 1135030266031079580) (lf 139648580960286) (lf 7315267629)) (node (lf 3825655861) (lf 139104396091565) (lf 138551351017536) (lf 3825655861))) (node (node (lf 936828446616682632) (lf 56630687899719) (lf 1148555359906676926) (lf 936828446616682632)) (node (lf 6509797393) (lf 8855446076609772716176) (lf 3506553) (lf 6509797393)) (node (lf 12819243183) (lf 122609976598687) (lf 12080971828) (lf 12819243183)) (node (lf 103916399665309) (lf 140203773452495) (lf 126457259802696) (lf 103916399665309))) (node (node (lf 810733704834072708) (lf 12101532526851584983048) (lf 141303956250849) (lf 810733704834072708)) (node (lf 810742502202318980) (lf 188022327394326) (lf 117657408552976) (lf 810742502202318980)) (node (lf 106114751766697) (lf 129757741613220) (lf 13087703092) (lf 106114751766697)) (node (lf 69823350956063) (lf 1153054011731837104) (lf 15033262176) (lf 69823350956063))))) (node (node (node (node (lf 1106053) (lf 106115691405495) (lf 2056419) (lf 139653010145376)) (node (lf 5838921751) (lf 119310502125705) (lf 9482770506746634698944) (lf 5838921751)) (node (lf 100617059377319) (lf 999917878962176150) (lf 10469269532) (lf 100617059377319)) (node (lf 106114751733905) (lf 1612345848116068390) (lf 126455917625396) (lf 106114751733905))) (node (node (lf 10134560903) (lf 9371810785588751483038) (lf 2097401) (lf 16913358972)) (node (lf 1261038683465875464) (lf 14027432077) (lf 3424567) (lf 1261038683465875464)) (node (lf 96768366002312) (lf 1794203) (lf 11275583518) (lf 96768366002312)) (node (lf 1499191) (lf 66528037642313) (lf 138550679928886) (lf 1499191))) (node (node (lf 900799099506311300) (lf 1613893) (lf 210015244632158) (lf 900799099506311300)) (node (lf 999903581552427150) (lf 62128917192777) (lf 3359079) (lf 999903581552427150)) (node (lf 12684992677) (lf 69825364451415) (lf 1597475) (lf 12684992677)) (node (lf 8120639541) (lf 9298240007368015970476) (lf 15033983072) (lf 8120639541))) (node (node (lf 10403111059) (lf 118210990497927) (lf 141304358969585) (lf 10403111059)) (node (lf 6510092305) (lf 14430134419) (lf 3383707) (lf 6510092305)) (node (lf 12819226767) (lf 9371954918371161129118) (lf 14362673238) (lf 12819226767)) (node (lf 106115557073053) (lf 1974385) (lf 138551887888456) (lf 106115557073053)))) (node (node (node (lf 1597575) (lf 106115691372703) (lf 1859763) (lf 136354743648356)) (node (lf 118209782145171) (lf 972888033719779464) (lf 3350935) (lf 118209782145171)) (node (lf 127005875314855) (lf 15101272279) (lf 105563585773596) (lf 127005875314855)) (node (lf 12550840499) (lf 130857387704518) (lf 138550545711156) (lf 12550840499))) (node (node (lf 11208417415) (lf 141300197744817) (lf 17114833147) (lf 139654083887216)) (node (lf 981886983818403986) (lf 1679501) (lf 3424585) (lf 981886983818403986)) (node (lf 1532077) (lf 1794205) (lf 13087522846) (lf 1532077)) (node (lf 1396146674501730326) (lf 1958123) (lf 117660629778496) (lf 1396146674501730326))) (node (node (lf 918828891648401540) (lf 15369576645) (lf 141304358887615) (lf 918828891648401540)) (node (lf 532511) (lf 132506252353743) (lf 3178861) (lf 532511)) (node (lf 15906349229) (lf 123710025162959) (lf 15301640227) (lf 15906349229)) (node (lf 12685107355) (lf 69826572574767) (lf 16107724912) (lf 12685107355))) (node (node (lf 99516339626131) (lf 127008023044231) (lf 141304358904001) (lf 99516339626131)) (node (lf 125905692598437) (lf 1777813) (lf 85771570872336) (lf 125905692598437)) (node (lf 1450033) (lf 15504023779) (lf 1925288) (lf 1450033)) (node (lf 139100905971885) (lf 141303419363565) (lf 15772336214) (lf 139100905971885)))) (node (node (node (lf 10000343173) (lf 140200686117023) (lf 991333) (lf 131956831289446)) (node (lf 118209782145159) (lf 1679555) (lf 3383707) (lf 118209782145159)) (node (lf 819750800968704134) (lf 136904298930391) (lf 123155772080156) (lf 819750800968704134)) (node (lf 12550824083) (lf 62129454243941) (lf 109963377180726) (lf 12550824083))) (node (node (lf 1122313) (lf 140750441922748) (lf 17114816699) (lf 1122313)) (node (lf 10537312397) (lf 14966972615) (lf 3359063) (lf 10537312397)) (node (lf 1925307) (lf 2072781) (lf 126454441230366) (lf 1925307)) (node (lf 100617260679318) (lf 139104396091621) (lf 15772155968) (lf 100617260679318))) (node (node (lf 113810124972175) (lf 15369543813) (lf 1153061709118554302) (lf 113810124972175)) (node (lf 237585) (lf 132505178546321) (lf 3375481) (lf 237585)) (node (lf 4228243471) (lf 122610245099679) (lf 16643981347) (lf 4228243471)) (node (lf 106115557187765) (lf 132507192058031) (lf 117661166649416) (lf 106115557187765))) (node (node (lf 10537312389) (lf 1646665) (lf 141304224751809) (lf 10537312389)) (node (lf 99517413499013) (lf 1761367) (lf 100065222246416) (lf 99517413499013)) (node (lf 132503030849705) (lf 129757741858980) (lf 17047027838) (lf 132503030849705)) (node (lf 35738356211743) (lf 141303419347121) (lf 139652339056726) (lf 35738356211743)))) (node (node (node (lf 11074183301) (lf 105015642808479) (lf 827445) (lf 16107044971)) (node (lf 963870386419851398) (lf 1794243) (lf 3195179) (lf 963870386419851398)) (node (lf 792726454291169416) (lf 16711885001) (lf 136349911810076) (lf 792726454291169416)) (node (lf 103366241173652) (lf 66527500755017) (lf 126456051843126) (lf 103366241173652))) (node (node (lf 110512261111943) (lf 1614019) (lf 139105067180221) (lf 110512261111943)) (node (lf 105014031999119) (lf 16040714383) (lf 3539287) (lf 105014031999119)) (node (lf 11879686309) (lf 1826911) (lf 1376291) (lf 11879686309)) (node (lf 4362543159) (lf 132507057627309) (lf 139650862661696) (lf 4362543159))) (node (node (lf 936845489248256140) (lf 118211393167559) (lf 141304359002361) (lf 936845489248256140)) (node (lf 6510092317) (lf 1761491) (lf 3539321) (lf 6510092317)) (node (lf 16040468655) (lf 140202699579551) (lf 12215189558) (lf 16040468655)) (node (lf 139100906021045) (lf 140203773452463) (lf 13422649416) (lf 139100906021045))) (node (node (lf 1237015) (lf 12101532530700077023240) (lf 141303956250817) (lf 1237015)) (node (lf 1026915284316102788) (lf 1540282755446259734) (lf 123154966773776) (lf 1026915284316102788)) (node (lf 97318390276241) (lf 1892455) (lf 109963242962996) (lf 97318390276241)) (node (lf 69823216705591) (lf 1085498367919390896) (lf 15772418144) (lf 69823216705591))))) (node (node (node (node (lf 1204357) (lf 106115691405471) (lf 2056403) (lf 126459138850916)) (node (lf 47832447049751) (lf 972891882211819716) (lf 9482770504547611443392) (lf 47832447049751)) (node (lf 96218610196615) (lf 972895731106496662) (lf 11275567132) (lf 96218610196615)) (node (lf 132504104607913) (lf 13208364209916567142438) (lf 15772057652) (lf 132504104607913))) (node (node (lf 11208302727) (lf 1581121) (lf 17181909208) (lf 17047576702)) (node (lf 87421711769747) (lf 1679557) (lf 3506487) (lf 87421711769747)) (node (lf 96768365985928) (lf 14967070875) (lf 98966650126366) (lf 96768365985928)) (node (lf 34638441930791) (lf 893035) (lf 139650191573046) (lf 34638441930791))) (node (node (lf 95117487743109) (lf 55530236715013) (lf 210015244632126) (lf 95117487743109)) (node (lf 253981) (lf 53331750363153) (lf 3424615) (lf 253981)) (node (lf 11611185293) (lf 69825364418639) (lf 13422362659) (lf 11611185293)) (node (lf 8120705081) (lf 9298226494919463764140) (lf 15302418532) (lf 8120705081))) (node (node (lf 14161207443) (lf 127007083520135) (lf 141304358969569) (lf 14161207443)) (node (lf 319523) (lf 1728661) (lf 3441023) (lf 319523)) (node (lf 16040583343) (lf 1843297) (lf 15033761888) (lf 16040583343)) (node (lf 139101174472877) (lf 13577312605488510992464) (lf 139651399532616) (lf 139101174472877)))) (node (node (node (lf 1597587) (lf 140200686117047) (lf 1728691) (lf 138553766936676)) (node (lf 100615985488007) (lf 972891882211803272) (lf 3449251) (lf 100615985488007)) (node (lf 127004935774343) (lf 14564384969) (lf 13087506460) (lf 127004935774343)) (node (lf 12148170899) (lf 130857387704486) (lf 139650057355316) (lf 12148170899))) (node (node (lf 13355901063) (lf 141300197728433) (lf 16980599003) (lf 138555109113976)) (node (lf 981886983952621714) (lf 14027448519) (lf 3457353) (lf 981886983952621714)) (node (lf 1925293) (lf 1843405) (lf 109961766567966) (lf 1925293)) (node (lf 105015642742935) (lf 1925347) (lf 123158187999296) (lf 105015642742935))) (node (node (lf 918828892453707908) (lf 13490495621) (lf 141304358756543) (lf 918828892453707908)) (node (lf 794655) (lf 132505178595473) (lf 3375473) (lf 794655)) (node (lf 4228259887) (lf 140202833862871) (lf 15435874339) (lf 4228259887)) (node (lf 16845873339) (lf 69826438291503) (lf 16644595832) (lf 16845873339))) (node (node (lf 10537312403) (lf 7896134315035445444742) (lf 141304358772929) (lf 10537312403)) (node (lf 99517145063557) (lf 14564237461) (lf 86871082516496) (lf 99517145063557)) (node (lf 11215908654132681342992) (lf 1053968771944571074) (lf 16107503728) (lf 11215908654132681342992)) (node (lf 139100905971869) (lf 132507192107185) (lf 131955757547606) (lf 139100905971869)))) (node (node (node (lf 11074084997) (lf 105015911309471) (lf 991285) (lf 136354877866086)) (node (lf 963857191810515078) (lf 1695939) (lf 3473689) (lf 963857191810515078)) (node (lf 1035923583082487942) (lf 136903762043081) (lf 125354795368476) (lf 1035923583082487942)) (node (lf 1482805) (lf 66527500755045) (lf 117659958689846) (lf 1482805))) (node (node (lf 4899020805) (lf 1153027620231151792) (lf 16846119099) (lf 4899020805)) (node (lf 12684861581) (lf 16040714439) (lf 3424599) (lf 12684861581)) (node (lf 128655344124076) (lf 1679517) (lf 136350046027806) (lf 128655344124076)) (node (lf 104465886920854) (lf 132507057823949) (lf 131954281152576) (lf 104465886920854))) (node (node (lf 783713206245908614) (lf 8412634141899923931268) (lf 1153061709118423230) (lf 783713206245908614)) (node (lf 532509) (lf 8855446076609906966728) (lf 3449251) (lf 532509)) (node (lf 91277957943850287122137102) (lf 140202699612319) (lf 16912449571) (lf 91277957943850287122137102)) (node (lf 106115557187741) (lf 140203907735759) (lf 123158724870216) (lf 106115557187741))) (node (node (lf 12147990677) (lf 12101532530700077023300) (lf 141304224686273) (lf 12147990677)) (node (lf 125906229502117) (lf 188022797295686) (lf 105562780467216) (lf 125906229502117)) (node (lf 106114751783057) (lf 125909249589412) (lf 100067638165556) (lf 106114751783057)) (node (lf 69823350956087) (lf 132507057660081) (lf 125359358771296) (lf 69823350956087)))) (node (node (node (lf 13221798021) (lf 140200551833775) (lf 2039929) (lf 16108052592)) (node (lf 188425) (lf 1053962173398220994) (lf 3457327) (lf 188425)) (node (lf 96768366002340) (lf 136904298930377) (lf 138548935098396) (lf 96768366002340)) (node (lf 99517749035156) (lf 66528037642341) (lf 15772074038) (lf 99517749035156))) (node (node (lf 92918464454789) (lf 1630403) (lf 16980484285) (lf 92918464454789)) (node (lf 855771350710796430) (lf 8781650092566125265038) (lf 3375457) (lf 855771350710796430)) (node (lf 12685025453) (lf 69825498701911) (lf 12080021539) (lf 12685025453)) (node (lf 66524816023607) (lf 139104127590605) (lf 13423370312) (lf 66524816023607))) (node (node (lf 936845489248256136) (lf 127007486189767) (lf 141304359002353) (lf 936845489248256136)) (node (lf 532497) (lf 1794259) (lf 3187075) (lf 532497)) (node (lf 12819226791) (lf 140202699514015) (lf 12886278208) (lf 12819226791)) (node (lf 106115557138605) (lf 140203773255855) (lf 15772221512) (lf 106115557138605))) (node (node (lf 5838659603) (lf 12101532530700077006856) (lf 141303956119745) (lf 5838659603)) (node (lf 1026919682631049348) (lf 119311441649815) (lf 136349106503696) (lf 1026919682631049348)) (node (lf 132503030833321) (lf 61029808136231) (lf 117659824472116) (lf 132503030833321)) (node (lf 69823216672815) (lf 9445818464107209818288) (lf 131956428636256) (lf 69823216672815))))) (node (node (node (node (lf 1597573) (lf 140200686117051) (lf 2056371) (lf 15772450916)) (node (lf 100615985488019) (lf 7969930299079227113608) (lf 9482761497348356702400) (lf 100615985488019)) (node (lf 127005338443943) (lf 999917878962077846) (lf 98966515908636) (lf 127005338443943)) (node (lf 132503030800529) (lf 127008828350631) (lf 131953475846196) (lf 132503030800529))) (node (node (lf 13355786375) (lf 106115691421873) (lf 2040024) (lf 136355548954736)) (node (lf 102815008792731) (lf 15906480325) (lf 3522871) (lf 102815008792731)) (node (lf 10994736881380318609442) (lf 1843419) (lf 100066161770526) (lf 10994736881380318609442)) (node (lf 1396149973103861798) (lf 909419) (lf 13087801408) (lf 1396149973103861798))) (node (node (lf 95118293082253) (lf 13758963909) (lf 210015244501054) (lf 95118293082253)) (node (lf 6509813789) (lf 62127843385361) (lf 3457383) (lf 6509813789)) (node (lf 15906218149) (lf 69825364418591) (lf 14362001443) (lf 15906218149)) (node (lf 12819341499) (lf 1957999) (lf 15436636262) (lf 12819341499))) (node (node (lf 7748434236364146507923) (lf 127008023109831) (lf 141304358969537) (lf 7748434236364146507923)) (node (lf 99517413531813) (lf 14161584277) (lf 3506559) (lf 99517413531813)) (node (lf 16040452239) (lf 193520556818512) (lf 15302197348) (lf 16040452239)) (node (lf 139101174472861) (lf 13577312605488510992432) (lf 123159664394326) (lf 139101174472861)))) (node (node (node (lf 106662426886276) (lf 106115691307167) (lf 137454121795762) (lf 139653278580836)) (node (lf 118208171532423) (lf 12175328519692063703106) (lf 3514795) (lf 118208171532423)) (node (lf 127005875364007) (lf 16711885015) (lf 109961632350236) (lf 127005875364007)) (node (lf 12550856883) (lf 127008761233574) (lf 105565330604086) (lf 12550856883))) (node (node (lf 13356032135) (lf 106115624304816) (lf 16980598971) (lf 139654620758136)) (node (lf 10537361549) (lf 14966989007) (lf 3490121) (lf 10537361549)) (node (lf 1532079) (lf 2072801) (lf 123155906297886) (lf 1532079)) (node (lf 104465887019174) (lf 2056427) (lf 125357211287616) (lf 104465887019174))) (node (node (lf 87420906365063) (lf 125907571875973) (lf 140204578824383) (lf 87420906365063)) (node (lf 6509813777) (lf 132505178579145) (lf 3457393) (lf 6509813777)) (node (lf 7449485359) (lf 123710025162911) (lf 1925155) (lf 7449485359)) (node (lf 16845889723) (lf 140203907735783) (lf 16913031292) (lf 16845889723))) (node (node (lf 12147925139) (lf 8486430125394151096454) (lf 141304224751857) (lf 12147925139)) (node (lf 125906229469349) (lf 1613973) (lf 9663963152) (lf 125906229469349)) (node (lf 106114751783081) (lf 1876069) (lf 16644374648) (lf 106114751783081)) (node (lf 9298023808194401632412) (lf 141303419363505) (lf 136353804124246) (lf 9298023808194401632412)))) (node (node (node (lf 10000375941) (lf 140200551866551) (lf 1024101) (lf 138553901154406)) (node (lf 963870386419851410) (lf 1794255) (lf 3522841) (lf 963870386419851410)) (node (lf 1035927981531652230) (lf 15101272265) (lf 126454307012636) (lf 1035927981531652230)) (node (lf 103915996881045) (lf 66528037642343) (lf 123157516910646) (lf 103915996881045))) (node (node (lf 4899086345) (lf 140750441922736) (lf 9372081034554964132026) (lf 4899086345)) (node (lf 846763051944411276) (lf 13893165199) (lf 3473751) (lf 846763051944411276)) (node (lf 1417261) (lf 2072733) (lf 138549069316126) (lf 1417261)) (node (lf 855784546461073558) (lf 132507057823917) (lf 136352327729216) (lf 855784546461073558))) (node (node (lf 792713258540826760) (lf 1630279) (lf 1153061708313116862) (lf 792713258540826760)) (node (lf 794653) (lf 8855446076609906933904) (lf 3473785) (lf 794653)) (node (lf 11879702695) (lf 140202699579599) (lf 17046683683) (lf 11879702695)) (node (lf 139101174472891) (lf 140203907735727) (lf 125357748158536) (lf 139101174472891))) (node (node (lf 12147925125) (lf 12101424440460528091144) (lf 141304224555201) (lf 12147925125)) (node (lf 125906229436549) (lf 188022797295638) (lf 13087408144) (lf 125906229436549)) (node (lf 132504104607919) (lf 1062975421309026468) (lf 105565196386356) (lf 132504104607919)) (node (lf 69823350956079) (lf 1153054011731837136) (lf 126458870415456) (lf 69823350956079)))) (node (node (node (lf 1105927) (lf 140200551833759) (lf 206716307046456) (lf 16644923512)) (node (lf 466967) (lf 7315497029) (lf 3211569) (lf 466967)) (node (lf 792726454291169416) (lf 1117015867454570696) (lf 139648446742556) (lf 792726454291169416)) (node (lf 846776247694688404) (lf 62129454227529) (lf 131953610063926) (lf 846776247694688404))) (node (node (lf 110512261111941) (lf 1728707) (lf 1153060609606910140) (lf 110512261111941)) (node (lf 999886538786652302) (lf 1712209) (lf 3490145) (lf 999886538786652302)) (node (lf 11879686285) (lf 53332690001951) (lf 12214255651) (lf 11879686285)) (node (lf 8120639543) (lf 139104127590573) (lf 14362894422) (lf 8120639543))) (node (node (lf 10134659219) (lf 113812943986823) (lf 141304359002337) (lf 10134659219)) (node (lf 794641) (lf 1728659) (lf 3219847) (lf 794641)) (node (lf 11745419407) (lf 9371954918371161194702) (lf 1597608) (lf 11745419407)) (node (lf 106115557138589) (lf 8855513644349823500462) (lf 131954818023496) (lf 106115557138589))) (node (node (lf 3691241495) (lf 110514274869385) (lf 141303419248833) (lf 3691241495)) (node (lf 1368103) (lf 122609976533143) (lf 138548129792016) (lf 1368103)) (node (lf 106114751766673) (lf 1612349146718330950) (lf 123157382692916) (lf 106114751766673)) (node (lf 69823216672799) (lf 1153054011731607728) (lf 136354475212896) (lf 69823216672799))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6c2319c25905e9 0x3b40d046358312 0x7fc223463780e2 0x50c0a280b68c73) (w 0x81c10881348c77 0x18f61ab8300840f 0x18e2250c4e30941 0x102c1c646398682)) (q (w 0x19061e484448c7f 0x67c07780e70781 0x190e20682e7054e 0x111a202c40508a1) (w 0x191625a848d09ca 0xbda270c4e309c1 0x93417846478c8a 0x16b2324c077049b))) (q (q (w 0x16e2325c47308e2 0x1936325860108fa 0x193e102820f0269 0x19462c4831b0af5) (w 0x194e2db831b0b51 0x195612580ef06f1 0x195e233845b0b71 0x195c31884730b75)) (q (w 0x196e22d84208cb3 0x16da32ec39707d1 0x1964316862f08c2 0x131c26884b68cbf) (w 0x131e10f81b0896f 0x92c330c3b306e1 0x1996085838e8cc7 0x10fa25fc4c1097d)))) (q (q (q (w 0x181c09a46678856 0x4d2334c0e701de 0x5440d3466b82f2 0xf5c09a415182a6) (w 0x19b608481b282a7 0x1bc337c18d0335 0x19ce037800e8ce3 0x3a33ac1850461)) (q (w 0x39c0d0467784c6 0x82c08481b48cf3 0x19f60c4819a8cf7 0x3a09dc13b0269) (w 0x98c18245cd8b9a 0x1a0608583908cff 0x4d2341c1030369 0x116c2114685842e))) (q (q (w 0x19de11e86768d0f 0x48a261c4e30985 0x39c0924689821a 0x12cc17b468b82f2) (w 0x14ac00744938926 0x19ce03b86728a57 0xd7a346c1f5034d 0x30c05e82b3064a)) (q (w 0xc961258374817b 0x109a1afc435081d 0x12e417a44358636 0xcf40d384a5091e) (w 0x135425a468f83ea 0xbd4349c4e50d23 0x12ae26a84aa85eb 0x128a34ac42b08a1))))) (q (q (q (q (w 0x69c251c4e509aa 0x51c1e14697888e 0x49234cc37106ea 0x5061e18141028e) (w 0x1a6e0ed81eb0269 0x122234ec1890339 0x63403344898916 0x8540a181348917)) (q (w 0x62431a819d0336 0x1a86035800e8d3f 0x1a8e27384bf06cd 0x262352c4c10971) (w 0x1ac33746a780c6 0xab41dd829c8cdf 0xeee11e83ff07f2 0x6aa354c30f0841))) (q (q (w 0x123e25c848f094a 0x10cc09a44b985f6 0x12e604184b88d57 0xc6c2b046ad867a) (w 0x12be26084ae8d5f 0x125a25cc4b90b1d 0x78c32744978922 0xd7a260c239046e)) (q (w 0x42c2ac435f85c2 0x6240cc46b18aea 0x124624884a68d67 0x3a253c1bb0d61) (w 0x66c31b86b1831a 0x1ade08381348d6b 0x164a35cc1bb0d19 0x4d235dc5610216)))) (q (q (q (w 0x76409a46bd83a6 0x1ad635a86bf83d2 0x6840cd80ed0d61 0x133e26884ce8d63) (w 0x66a360c01b0335 0x6ec2ba46c38286 0x6e42bb46c58382 0x108a362c6c50b1e)) (q (w 0x11cc21146c788de 0x125426884ac8d93 0x12b61df8372892b 0x384365c0d70a15) (w 0x123e24782f88d9b 0x1acc0cd801b0d41 0x1aaa350c1890d7e 0xd5422c43af875e))) (q (q (w 0x1a8608786a08d57 0x157235ac6b50225 0x1572367c55b0376 0x10ac22946d18216) (w 0x16ac19e84b88da7 0x1b5618785628973 0x11cc2ae46d7884e 0x42c21180e10db3)) (q (w 0x16cc34785ea8db7 0x1b1425c468f8b3a 0x1b6c213830f01c2 0x108c23980ff04ae) (w 0x12e407086588973 0x1ac225cc4230872 0x15cc358c1070d36 0xbc339845b0c4a)))))) (q (q (q (q (q (w 0xca414e46c5847a 0xc3c16d82f1054a 0x157236dc23d04da 0xc3c34746dd81c2) (w 0x167421385b30376 0x1b1436e810b0d62 0x108c23984b90ce6 0xbc07f8257047a)) (q (w 0xa6435a83388973 0xc6c1368291052e 0x42c0838427061e 0x1a3e11e802f0ce6) (w 0x1a84358c0d70a09 0x15ac017823d0226 0x1a8620b85668227 0x103c16f800f01ee))) (q (q (w 0x119c36e46b5847a 0x19cc0ce86b5086e 0x10de2b58571047a 0x139431c80c30a45) (w 0xcf417d84b5091a 0x63422c80990ae6 0xa5c12b8437080e 0x8f413682b3056e)) (q (w 0x2662b1855b0106 0x26221bc0df09e1 0x44c097815d021e 0xe1c1c48427061e) (w 0x1a3c2118435005e 0xdd204cc4b906ca 0x10642d1411384a6 0x12d61878426891b)))) (q (q (q (w 0x18e62f886ad0b45 0x156c279818300b9 0xb0c13b8033006e 0x97434c85930486) (w 0x95c14882b7055a 0x167625483e30b3a 0x95c25a84190c71 0x16a31cc4b901fe)) (q (w 0x10642dc4673808e 0x1962356c4b901c2 0x18e435682250832 0x2f610580bc8c73) (w 0x12e432cc4190ae1 0x15ca356c6390216 0x156235ac563067a 0x30a356c0990d5a))) (q (q (w 0x7c429280c10d4e 0xcf417d8645019a 0x15d404184670b1a 0x86422c46a78afa) (w 0x1a9c07085768d8b 0x95c356810b0c72 0xadc1598099005e 0x1a642c0463984ce)) (q (w 0x9dc13d8243073e 0x12cc05084e30952 0xcf4148829905f6 0x15d213bc5870586) (w 0x2040418525017a 0x11ec2c6827700f6 0x15ec253857708ce 0xd941c382570afa))))) (q (q (q (q (w 0x99c15b80990972 0x9ea04cc63904ba 0xb0c2cc839f0142 0x12a412b859f0b3a) (w 0x15b416183668143 0x138c25e80a10216 0x120c04f82fb0966 0x2861b2838704ae)) (q (w 0x158a05ec6d10b1d 0x1aec13386b50142 0xcf42d2425784ba 0x95c08585950142) (w 0x119c12e86bb04ce 0x6e40e080bd08f6 0x108c25c86390132 0x8f425a826c8133))) (q (q (w 0x26621a802f0132 0x17402b82a305a9 0x2f616d83028143 0x1af212bc4330d89) (w 0x50c0f7425d83ba 0xa6620c857e84ef 0x18c218ec31d0841 0x180c23883878832)) (q (w 0x108618c8426873f 0xbc2253c0990c06 0x116c34744b385b6 0x108c25384650aca) (w 0x116c30082990132 0x26421184a708ca 0xd1c0fc84468533 0x8cc0ba825c83f3)))) (q (q (q (w 0x5fc10344a7846e 0x109225cc2330472 0xb1c13d44e38626 0x16761e484428aeb) (w 0x108a31cc3190849 0x4ac111468f88f2 0xc04a46a78252 0x11f427146ad800a)) (q (w 0x1aee1a5830089c7 0x1af60c486c10d65 0x78e0ea81e30269 0x4ac0c580fb0331) (w 0xb401781b281f7 0x1b1615a83e08d83 0x2aa368c36b0719 0xd2c1b440ab8646))) (q (q (w 0x71c13b42cb8596 0x8da13bc19d0336 0x77412e864f02ae 0x8e40bf864e8dbf) (w 0x1440b446e18466 0x97436f864f02ea 0x7420b4c6e103ba 0x1a4c17b46df814e)) (q (w 0x1b8e18580bc8d27 0x4ea372c3b3087d 0x9c1c7413b82b2 0x1ba620581988dcf) (w 0x3cc32746eb86e6 0x1bb6205819c81e7 0xe12000c4890001 0x71c111438584b2))))))) (q (q (q (q (q (q (w 0x122610e86848447 0x6ba342c0f70339 0x87422986ef82c2 0x5740d9421d8856) (w 0x88c378c1890c6a 0x1b0c0ce42238c6a 0xf9e1e483e68d87 0x7e61a3869303f1)) (q (w 0x66c378869f0445 0x87434d42238312 0x184207421d8312 0x26c00480968d3f) (w 0x26e01581ae812f 0x4d2262c4d50989 0x1b4a26ac1e503ae 0xe2a379c4d502b6))) (q (q (w 0xf5c1d746f586d6 0x8e237bc45708aa 0x115211cc1dd0302 0x1be61d781350432) (w 0xf7a138c23d04e1 0x8f413743df8756 0xdb6120836c84df 0x952136c23d04d9)) (q (w 0xeac1f042558476 0xf061d483c087c3 0xf121e1c3a90785 0xeac36243c58752) (w 0xc7623c831c8d8b 0x19ea1d8c3a50761 0xc542134479811a 0x4b609683ba862b)))) (q (q (q (w 0x190a0a0c3a90281 0x8b437943bb8752 0x126624c81268c87 0x552093c49b024d) (w 0x12c41474155893a 0x5562688154851f 0x49a24cc4dd0931 0xa54007412789be)) (q (w 0x8fe11f800e852b 0x3a11dc23b001d 0x1724007449b8a86 0x8f611e800e893b) (w 0x3a120c241001d 0xa6c00742938526 0x12c62af800e8537 0x3a268c5c5001d))) (q (q (w 0x169c00744dd8b7a 0x150e2e7800e89bf 0x3a2afc5d1001d 0x16fc00745a78b96) (w 0x16462c8800e8b7b 0x3a2dfc5c7001d 0x15e400745c38b86 0x13de27b800e8af3)) (q (w 0xa72007c50d001d 0x1c14e400d801a 0x2e005829c800f 0xa32113c2270c85) (w 0x173214ec2d10496 0x187c003800b001a 0x171624881a88a1b 0x6340ce45c789d2))))) (q (q (q (q (w 0x6c22e5c0ef0b93 0x3b40ce45cf8912 0x175a321c1890ba3 0x184a33dc39d0746) (w 0x1832379c395073a 0x1bf620886fb8826 0x1bfe20984150b01 0x8da380c10b0719)) (q (w 0x8cc26a82270422 0x89e18682f08423 0x62c00dc01b0331 0xb0c13e40fb81f6) (w 0x1c160a383c08e07 0x10ac22a47078552 0x62c07d819a8e13 0x5fc0ba813481f7))) (q (q (w 0x1b7e0c586de8e17 0x634171808900cd 0x1c22033c06b014a 0xaa41e0406b86b6) (w 0xd6c1098708814b 0x96c31e42e388c2 0x2c00684de8783 0x23c33f470d800e)) (q (w 0x22404785cc8cff 0x5340a784448e1f 0x53e2308666829b 0x1a52130c2610601) (w 0x77437b471188ba 0x1c4e235820d0462 0x1c56294835b0b75 0x1c5e0f081df0a39)))) (q (q (q (w 0x1aca38cc1e10cf9 0x11d42cf471b83c2 0x8ea38ec5a30b1e 0xb1413e401d803a) (w 0xb1603784d084fb 0x1c006800b09a1 0x1c8603b85428e3f 0x1c32391c4af09b1)) (q (w 0x1fc0d5470d8b66 0x7ac1dc86668e4b 0x2be057805a8e4f 0xe32394c00d0479) (w 0x1bda395c3d3021e 0x11ac10687130302 0x1c00585bc8e27 0x1162396c5eb001a))) (q (q (w 0xb6c184472f8806 0x11ac10386f68e63 0x91612282788e67 0x98618682db04c1) (w 0x95213cc3ed087d 0x1403782f1054a 0x956217843e800b 0x10fa39ac3d30721)) (q (w 0x1cde09a869b0772 0x1bda00ec00b0039 0x59412e47398442 0x5a63708169094e) (w 0x5de0c081770269 0x8c20c0c727040d 0x1dc007472782ee 0x77c0d0473b80ea)))))) (q (q (q (q (q (w 0x96c13187288e7b 0x3400585a68e53 0x1bc11e473f8c3a 0x1d0e16d86488e83) (w 0xdb239dc06f0e75 0x1bc178436d875a 0x6e00d819a8e8b 0x1a543a3c16507bd)) (q (w 0x1afc0cd47498e12 0x3ec393474b80ea 0x1c9e15883e081f7 0x6a213ec03704f9) (w 0x6ba3a6c07f03e6 0xd44180474f8206 0xe2c14c838c8ea3 0xbfc13642998882))) (q (q (w 0x2b217fc02d0566 0xcfc291406380c6 0x1d4e18d8428815b 0x16c02e80110099) (w 0x1d5623884248023 0x15c23abc4650849 0x2cc0264759882e 0x17409f80170556)) (q (w 0xacc138401780b2 0x1662098566809b 0xcbc059c4110ae1 0x15ba3adc56f027f) (w 0x6240d9475d8822 0x84610682108ebf 0x1b9a3b0c6a10ae1 0x1d742b846e7804a)))) (q (q (q (w 0x1d9623384248ec7 0x14123b3c4730849 0x13141c04769866e 0xfb40a7438189ca) (w 0x1b4c1eb84d50462 0x2b6056856287db 0x12c2262c46f0849 0x1bb41ba476b804e)) (q (w 0x1dbe0f080b28edb 0x1dc61db80f506e5 0x1dce1c580990719 0x108a3bac36b06e5) (w 0xdac1b8446388c6 0x1bbe0b286ee8eef 0xc12350c6850d41 0x1bc258477985b6))) (q (q (w 0x26c31a477b80ee 0x6041f6409b8312 0x75438584c087db 0x1df6233842283ab) (w 0x1d743bfc0e10aba 0x6fc108855a8f03 0x15c4230877f0ade 0x3842ae856b0f02)) (q (w 0x17c01584b08423 0x6243bfc1b1035e 0x4d407a80588f03 0x6c3c082090406) (w 0x15742b587190e36 0x6fc2ad818901c2 0x15bc05981c30ab2 0x15bc0e185590ede))))) (q (q (q (q (w 0x1dca3c0c0e10aba 0xf242b4878386d6 0x1e1e36485708f0b 0x108a354c4730d51) (w 0xf1c3c2478988f6 0xe0e25b83828f0b 0x3842ae84730ec1 0x1a4c22144b78f02)) (q (w 0x16723c5c4b50ac6 0x27c3c546a38d46 0x11ec2b684b70f0a 0x15cc3c080e10aba) (w 0x754370409f8422 0x35c282809f03ab 0x33429180df09e2 0x27e070855d0ad6))) (q (q (w 0x15740e284230add 0x15c43bd86a08423 0x21c258821108b6 0x87c04d8189098e) (w 0x15640e2856f0d9e 0x15ba108c55d0382 0x158c2ae81c5096a 0x27c1088523067e)) (q (w 0x1b0418783068423 0x244111877b0312 0x15cc35a83410a46 0x7142ac856f0422) (w 0x15ac2ae86cf0382 0x8ba108c09f0676 0x684079833f8e16 0x14405580c081e7)))) (q (q (q (w 0x3cc0ef825d0452 0xcec0c5818d0962 0x148c2b581690ef6 0x84404f85730682) (w 0x5400c80568157 0x14406180890962 0x67412e8229045a 0x15ac0b480ab0336)) (q (w 0x148c35a82110676 0x1dec04f85730682 0x2ae0fd84448033 0x84200cc019086d) (w 0x6600c80f38efa 0x148c047830f0179 0x3cc2b986b50682 0x6604f833b0032))) (q (q (w 0xc2435a846708a9 0x6d4203840d005e 0x148a05ec33b0362 0x83410585730682) (w 0x24c04680ac81e7 0x57c06140ad817a 0x10341848099022a 0x148c04881b1036a)) (q (w 0x1df42b986b50682 0x6e42ad80f3015a 0x27c19d80190ab2 0x1dbc10840198422) (w 0x642b781c30ab2 0x6c3bf867c8133 0x156c07980990312 0x15bc0e181bf0ab2)))))))) (q (q (q (q (q (q (q (w 0x6604f82110032 0x18e204cc25905f1 0x80c09d409f88fa 0x27c3ad40ad8d66) (w 0x3ce00c8565017b 0x6408ac4210ac9 0x3cc2ae81c50ade 0x3ce07281a68033)) (q (w 0x134a09dc08305f1 0xdac207415f8942 0xcf40fa8644834f 0x82e1e387828387) (w 0x115a106c5c50975 0x3bc0d0421187ae 0x10361e784508453 0xbc207cc14701f1))) (q (q (w 0xd7422b41478496 0x79421f443787aa 0xc9225bc3bf0856 0x131e07784bb86d6) (w 0xc1618182b30609 0xbc20dcc1b90351 0x119421142a5854a 0xc04016830288cb)) (q (w 0x23c13483068607 0xb6c18783028ab3 0x1a8604783088b8b 0x1152367c3b306e5) (w 0x89a3a3c4510e8e 0xc22113c24b05b6 0x134c20f426984d2 0x1dbe0c284008eb7)))) (q (q (q (w 0x9523bdc42f02ed 0xb7c0a342558766 0x1e061b583748eff 0x1e1615782b108ad) (w 0xc0a3c5c14b0785 0x99c36d478d85c2 0x1e3e176819c8db7 0xb243c8c24b0509)) (q (w 0xad4228479384b6 0x9bc18042b38566 0x1e163c283fc8f2b 0xdc23cbc40906e1) (w 0x3e6204837501f2 0x6ca3ccc10b0241 0x2a40e8479b8216 0x746077869c8153))) (q (q (w 0x1b7a3cec2ed06e9 0x62c0cc46df8432 0x5bc335479f81de 0x41c0b981228cd7) (w 0x1e8e0f6850a8f43 0x9ea3d2c36b0cc9 0x1bc245409d813a 0xe8c309448b85be)) (q (w 0x122436946138736 0x128404181a88f4f 0x1874003873e8f53 0xb8617087508e7f) (w 0x59e0b382bb07bd 0x14f217bc33d05ed 0x7442a547518832 0xbac3b347ab8a76))))) (q (q (q (q (w 0x126a38cc7190f5b 0x1a6c35e819b00be 0x18d404d81af0206 0x15223d7c1890a9e) (w 0x1484211847101a2 0x82410d85410f63 0x126c04687b08f67 0x1af40c4819b00be)) (q (w 0x1ec62a787b30d36 0x1c663d887190a81 0x126c1b681cf0d3d 0x39c084810b026a) (w 0x14ec34fc1890a9e 0x66c35e87190366 0x153c3d9869b0332 0x3bc29d47198312))) (q (q (w 0x1ecc34d81990e32 0x14ea38cc1890a9e 0x126a38cc7190f5e 0x1484281808d00e2) (w 0x1ebe02f80cb01aa 0x1c642aa84170f55 0x2b409147ab8f5e 0x126c04d80230056)) (q (w 0x153c35e819b00be 0x8243a747af8312 0x14ec3d7825d0e9f 0x6242a787ab0a82) (w 0x1afc03782768f57 0x1bc42a7825d0c6a 0x1ebe0c487ab0e32 0x1ebc24d80130249)))) (q (q (q (w 0x1afc13b81b30212 0x4f438c825d0312 0x18d40e381350286 0x14ec2a787ab0de2) (w 0x14ec077869e84ef 0x9dc35e819b0332 0x1eac31a86f10366 0x1dc2e842778312)) (q (w 0x19b6049866c8ba3 0x154a34fc30d0e85 0x104c2a546bd8822 0x126a3a1c1d10e33) (w 0x42403787ab8ba2 0x4823d7c1890366 0x155a3d8c0ed0026 0x2b4244854103f2))) (q (q (w 0x48c290819701ce 0x8c04685470242 0x6b43d8849b0126 0x2b602f807b0a9e) (w 0x2b40d7802b0f55 0xae0c487af00be 0x1d0a040c08103f1 0xae13b85530056)) (q (w 0x14ea056c10f0da1 0x198c2aa402b8056 0xecc2a541ad8822 0x7e620884130aaa) (w 0x9de07783b30ee9 0xe841cd854b0a9a 0x1d6a331c3a30aa2 0x1d0e34686d18942)))))) (q (q (q (q (q (w 0x131e2a684c70a95 0x1d6e1cb839d0a8a 0x14ea263c4c70a75 0x41c08e46638cc6) (w 0x3bc3cf81350cd6 0x15441cb853b0a9a 0x7842a783b3077e 0x14840f8806a8f57)) (q (w 0x1c96072872501e6 0x6b62a5836b0359 0x151a369c3cf0da5 0x7cc290806b0106) (w 0x12440d581f10aae 0x394015853f09b6 0x1b940c280fa80d7 0x3ee2a781e10462))) (q (q (w 0x14ec2a286550a95 0x107c331839503f2 0x15040de806b03f3 0xac29f81f101f6) (w 0x155c21584230aa6 0x153c0c080fa80d7 0x57c07946558856 0x6f4035815f83f2)) (q (w 0x154c2ab86550a82 0x1ae015853f0846 0x198c20981ad0a89 0x128426981ad883e) (w 0x153436981f101e6 0x19542a081bd00d6 0x14fc21185530aae 0x6fc0d6406b8056)))) (q (q (q (w 0x108c2a9802b0a7e 0x3940de868c8cab 0x14ec0f886748f5f 0x15040f081bf01e6) (w 0x1ac26d84910f5e 0xac29f84230aa6 0x3ec3bd82308f63 0x195207dc1e10a9e)) (q (w 0x6fc29f46558f62 0x108c2a9877b8056 0x128426981f88f63 0x7c43d8815e8f67) (w 0x154c015853f01f6 0x3ee32a854d0846 0x15040de87b30f5d 0x1ac32a854d01f6))) (q (q (w 0x108c2a9802b0a7e 0xe74263854480d7 0x1b4407940fb872e 0x8c421f81f10f56) (w 0x1e7c0cc866b080e 0xac29f854f01de 0x1c640f084230aa6 0x57e29d84230aa6)) (q (w 0x155c04187250a8d 0x131e07286b90356 0x134c20f86630eb5 0x150429d84c70942) (w 0x1544015853f02be 0x1dec211855300d6 0x1baa035c4230aa6 0x19ac117415f81de))))) (q (q (q (q (w 0x3cc0f8853b0f3e 0x152c20f84db0922 0x11cc2a984130ef6 0xac29f854f03c2) (w 0xf241c044c780d6 0x1b6a1c0c0e50c82 0x1424d830100ee 0x1e0c18785c505b6)) (q (w 0x151c2228315078e 0x124419d833d09d2 0x153c07280f30d2e 0xcbc2a4802b0a7e) (w 0x7d41c0854d0376 0xac29f8557090a 0x15041f1806b065e 0x151c1ad80c2862b))) (q (q (w 0x1bc24d8083009e 0x148407781a100ee 0x7cc03d853b09de 0x3cc0d580e303e2) (w 0x107c2a584db0922 0x116c2a98413037a 0xac29f80e5062a 0x1504035832f0a92)) (q (w 0x36c28140e3898e 0x131c2a080e303da 0x1d0a071c32f0a92 0x154c2a08557037a) (w 0x1544237847508ba 0xac29f80e501c6 0x6b42a640e380d6 0xcbc2a9848503f2)))) (q (q (q (w 0x20c17b40f380d6 0xcbc2a484b50a8e 0x39434684a50d4a 0x134c079802b0a7e) (w 0x894072868d0942 0x6ec2ab802b0a7e 0x57a079c02b0a7e 0xe7429d854b0f56)) (q (w 0x11d423985510aa6 0x3ea0afc06b03c2 0x116c2a885530746 0x57c2a080f308ba) (w 0x1112035c06b01c6 0x6ec0d540e38946 0x105c2aa40f38106 0x39407940fb80d6))) (q (q (w 0x1084070854881cb 0x1674105854c81e7 0x155c19e86930886 0x10842a4842308ce) (w 0x14fc25a85470106 0x152c07985410056 0xcf422140f381f6 0x3cc3c4855081f7)) (q (w 0xbdc231855682bf 0x20c07284a50d4a 0x3cc2a8815f0a82 0x12d42a384210a92) (w 0x1cd2015c02b0a7e 0x74c3cf40e5820e 0x155401586bc81e7 0xad4136402b80d6))))))) (q (q (q (q (q (q (w 0xac3a8406b871a 0x6ae0c781ae82bf 0x15540d6c4710c71 0x1b242aa41bd82be) (w 0x3842a0415f82be 0x57e0de854902be 0x20c0dec1c305ed 0x57c20a855283db)) (q (w 0x12da015c02b0a7a 0x1174369415f88c2 0x7e618b829c83e7 0x1d3214ec30d0f25) (w 0x11ac0c042f78376 0xc5623583ec8303 0xb5e16c829105ad 0x13f2002c2df0009))) (q (q (w 0x173216cc56f0082 0x1c6a1c0c56f0076 0x3400e43ed81ce 0x117e22f8694803b) (w 0x1f612c807d05f1 0x28a17cc25906fd 0x1c7a1bfc1bf0106 0x10ac20744858c0e)) (q (w 0x1286209860e8937 0x182a251c0770e81 0x12de31684a5882e 0x19ec30483a10bbd) (w 0x131e1ed83908743 0xce2274c4130c3d 0x17d2277c291052e 0x14862ff85038826)))) (q (q (q (w 0x17c229dc4110c01 0x364280453d8822 0x33c27540d989da 0x12067c0d9018e) (w 0x107a002c06f0b96 0xac00040d98746 0x126601584988003 0x166a015c02b024d)) (q (w 0xd8a093c599072a 0x18fc0d943638642 0x14fe1b5870089db 0x1d522a0c4190c59) (w 0xb0c1f445458626 0x1c00585c28a8f 0x4722a4c5fb001a 0x14022a5c123002a))) (q (q (w 0xe42064c0c901a6 0x9ac1c7454d8d6e 0x122422c454f821a 0x154e013826c8aa3) (w 0x16122aac26b0d41 0x96413a4557882a 0xcf40e182fa84eb 0x181c33483728387)) (q (w 0xeb41d481330262 0x4ce017826e8263 0xbea1d4c1310ad5 0xb0c12c8399013a) (w 0x27421a85dc813b 0x3ec27286910956 0x119c312833d0792 0xeb41d587730c22))))) (q (q (q (q (w 0x11f42fd847b0c3a 0x12d42f5409d8846 0x171c224409d813a 0xeae19e808303ea) (w 0x17ec04e80e10b65 0xea204ec42308e2 0x188c20c8585082e 0xdf434b409d813a)) (q (w 0x6ec1d5833d0386 0x18ca0e1c08303ea 0xcf407d84e50d22 0xd9e19e836681f7) (w 0xbd42ce437d8586 0xa413742f584b2 0xea604e84e88053 0x27430f81310aad))) (q (q (w 0xf9204ec56b0752 0xbe2098c3e90272 0x13c13842f98792 0xea6144805d056e) (w 0x186a1d5c1e10f45 0x3dc25843ad87ca 0x11f6088838e8893 0x6c410182090269)) (q (w 0xefc1bb44ab813a 0xc6027803089cb 0x1222027c09d0f4d 0xecc1bc4489813a) (w 0x1a540e3815289d3 0x1b9427481430dee 0xe320a1c09d0856 0x15fa0a9c36b079e)))) (q (q (q (w 0x18042cb85ad0e36 0x81e04e82068aaf 0x193a09ac09d0269 0x274260456b813a) (w 0x161604e86be8983 0x9722d9c09d0d31 0x2740f1425d813a 0x171604e86e083c7)) (q (w 0x1a6a26ac09d09a9 0x27437c45dd813a 0x88e04e82228bd7 0x129a10ec09d0439) (w 0x2742e744a7813a 0x1e04e80068b9f 0x1c2a25cc09d0971 0x27400545fb813a))) (q (q (w 0x3604e800c8017 0x1cca303c09d0e6d 0x2743a54611813a 0xc5604e83148c3b) (w 0x5da0b4c09d02d1 0x2740c04177813a 0x187e04e87288303 0x75219fc09d067d)) (q (w 0x27433541d5813a 0x7604e801c8c47 0x15322a8c09d0aa1 0x27435b454d813a) (w 0x18960038578813b 0x81a319c08d0369 0x3bc3b641dd83ba 0x3400586248c73)))))) (q (q (q (q (q (w 0x3ac1db83788c4b 0x15ac311822e8c9f 0x198e0c086748cab 0x19a6003800d0961) (w 0x198e0f084610cc5 0x84214fc29f07c9 0x88409a42118442 0x87610e867c8cd7)) (q (w 0x19ee046808709a1 0x1e020a1c45d0285 0x5f409a468d81de 0x3bc359469182e6) (w 0x86c10a81348d27 0xace1598270842b 0x1a5e1aa835d0e19 0x1a661e7817d07f1))) (q (q (w 0x4d2334c00b0cd1 0x6243cd42038406 0x1e6c20586648d37 0x195605386548d43) (w 0x8bc15581830095 0x12e32a856b016e 0x48a319c1090c65 0xcc08d46558d22)) (q (w 0x3cc31181248d6f 0x82410146b981de 0x21c04685c28407 0xf2e1e584448413) (w 0x1af635980e70429 0x1afe2ee81590235 0x195235ec5dd0d79 0x1a843cd8283031e)))) (q (q (q (w 0x1ac1c746558216 0x1a86362838c80d7 0x88a322c1f10c89 0x12ae0c486c30956) (w 0x1afa368c74f04b9 0x6243684197832e 0x12602480b68d7f 0x195405bc5530245)) (q (w 0x1b1415a813502fa 0x18fc332842702ca 0x6cc0c7840b036a 0x110c1058582831f) (w 0x3ac256420b8b3a 0x18dc33c804a8b3b 0xf4c1c6463783be 0x4d41d786de8cab))) (q (q (w 0x4ee1c1813a875f 0x4d21c1c0250b99 0x17743cf86e9095a 0x55e090812502ae) (w 0x55a256c3db0531 0xf2407d415781de 0x1e8414180e481f7 0x62c07381348cf3)) (q (w 0x1614368c19b0342 0x16c423386188da7 0x1b7e20b85ae8db7 0x172e31c85cb0475) (w 0x79e28381e70aed 0x17aa1eec3dd08b1 0x9241bc45eb8e72 0x27432a4639876a))))) (q (q (q (q (w 0x83404c46e1826a 0xa3415682708133 0x93c1bc420d8516 0x42c03546eb81e2) (w 0x6d4225863e8def 0x8f237cc10b0f36 0x8ac0d546c18d82 0x1041d441ab8c46)) (q (w 0x57e0af82068753 0x10ac22982b90e11 0x1c2602f81b28e03 0x10fc11883b90ad5) (w 0x93c07b83748e17 0x741648400849f 0xdc421681770492 0x1b9412a840306e6))) (q (q (w 0xf6c1c6401d8766 0x188c04e811c84ab 0xdac07980ef0b3a 0x56e0ad83de87b7) (w 0xf7e296801d0a61 0x6ba216c6a1071d 0x62408583ed0406 0x80e1f682028d43)) (q (w 0xfb630483970c09 0x95234cc3b90d31 0x144a12ac135013a 0x864335471981aa) (w 0x10bc39581348cd7 0x6242e8471f8806 0xf9e1cb83e68ba3 0xa221d7c585075d)))) (q (q (q (w 0x3bc367472584be 0xd7411083dc8e53 0xdac1ec82988443 0x1a4408181228533) (w 0xf7633e81db0bba 0x6c2399c5dd0da1 0x1a6424441b18816 0x9520f9c45d03e6)) (q (w 0x1862096c691025a 0x160a34cc60f072a 0x1cd620a8581072a 0xf4c3d085530a99) (w 0x1c120454d825e 0xfb22a9c00b001a 0xe5c2c143ed8de6 0xde2379c4150b0e))) (q (q (w 0x1cde34980ef087a 0x1ce62ef83970bb1 0x1d0604680870af1 0x1d0e19483330cd1) (w 0x1723a5c32f0bfd 0x1d3602980c3055e 0xdde1de825106ed 0x63e08586f9031d)) (q (w 0xef637b802d0cc9 0x16da37bc3370d99 0x56409a474f81c2 0x1d5619b85128ea3) (w 0x44a3adc0e10afd 0x19923b6c36b01e2 0x1e623bdc241047a 0x21c3bd821501d2))))))))) (q (q (q (q (q (q (q (q (w 0x6fc3d440e9811a 0xcbc06b857e8f07 0x1054283c3370a0e 0x1e7e0d685b68f27) (w 0x1d52249c0830925 0x17fa3d0c0d501c2 0xcbc3d047a381c2 0x1ea637b85ac8f4f)) (q (w 0x124a3d5c32f0f45 0x1e7c3d447af867a 0x146a3cfc7930f4e 0x17fc3d8c0d7066e) (w 0x1b243dac32f0f67 0x1da23c9c7930f3e 0x3411d476981ae 0x1e7e12982510016))) (q (q (w 0x108a3dbc3370a11 0xcdc287418f831e 0x1eee19b850a8f73 0x147a328c651084d) (w 0x21432347bd866e 0x10542e6408583fe 0x92c3cb81468c8f 0x10dc3a147978766)) (q (w 0x1e141b047bf8426 0xd8622b8329087a 0x81c0bb813507ae 0x16620bbc1e503ae) (w 0x1b9437f443d8826 0xbcc1b281770856 0x1e1433180588f0b 0xd940bb842b0dca)))) (q (q (q (w 0x5cc2ae405985e6 0x5de1eb82f306c2 0xecc0bb815907f1 0xf5c1b284130b5e) (w 0x5662da85770bba 0x10ac37284130b5d 0x1efa0acc5b502b2 0x10dc19486250cc6)) (q (w 0x1cfa0bbc2130666 0x5dc19483330e02 0x39c0cc41778426 0x19d4385856b080e) (w 0x10da1b0c1e1030a 0x866303870d0432 0xde27e80370bc1 0xabc1dc813d07f9))) (q (q (w 0x101c382843e8773 0xccc175819b0342 0x1a521ebc76703c2 0x13e1ea804f0772) (w 0x1ce21dcc4150afd 0x2c11f43f98c26 0x1660bb805887fb 0x14220bbc0d70a2d)) (q (w 0xf8c02c443781ae 0x1a5c108821880b3 0x10ac1f181590652 0x1660ca80590666) (w 0x420acc3370a29 0x15920a4c05b0292 0xeac0f342118ed2 0x8660c5833e83cf))))) (q (q (q (q (w 0x1402312c33d0f79 0x11d43b74697866e 0x56620981588dcb 0xe961d283a70759) (w 0x1a5a1d3c4130a61 0x60c27543ad81ae 0x84c2308337046a 0x37c0f383ad0f76)) (q (w 0x1da420a80d7019a 0x11d41b0423581c2 0xeb620a858c86c3 0x147c2c680750c6d) (w 0x134a29cc5390b76 0x18940df841f0926 0xa2211ac23501ae 0x1c1fe44938496))) (q (q (w 0x80c23a867487fb 0x15ac117420383c2 0x35c11a87b68c4b 0x140423c873a846b) (w 0xeac19b867d0d9a 0x35c06682350f26 0x16211ac76901c2 0x2141ef405988ba)) (q (w 0x7841b08475067a 0xf7e2d7860f0757 0x92c2d483ab0bc9 0x1da41ef80ef09d2) (w 0x164c0f0801c8757 0xeac2c781270e3a 0xdec1f1843900b2 0x7611a839b072a)))) (q (q (q (w 0xd8419e80850a65 0xc92042c5b10c32 0x49e07781e10dd2 0xe5c1f683f90b6a) (w 0x49c1fc43ab86f6 0x49e1d585b107da 0x16a21d5c3db0b69 0x12ec1d583a307b6)) (q (w 0x103a093c12701de 0x9540ed818b0776 0x1cd411a43ab8856 0x5de19b81768777) (w 0x1b9419b82d309d5 0x61c16983a887bf 0x92c1ef852909ea 0x37c0bb839b0f72))) (q (q (w 0xeec1d980d7019a 0xea611a876905e6 0xea402c801d0109 0xcdc21b401d8ed2) (w 0x16ba00ec01d00b3 0x9dc209853106c2 0x1da400e8793019a 0x35c0ac401d81c2)) (q (w 0x143c1d18518810b 0x214093879282b3 0x38400e82350ed2 0xcdc10186ca803b) (w 0x2163b4801d0f26 0x117424d82e50439 0xb1439941278312 0x80e2e881030212)))))) (q (q (q (q (q (w 0x14c4101867b0365 0x20420981890ba2 0xdb437f81270d32 0x21400e82350ed2) (w 0x160c1cd857a824f 0x902101c235082a 0xca4027800d0016 0xecc22e86670666)) (q (w 0x8543a081b0809f 0xeb420a80810a4a 0x1bac3278371009e 0x21400e82030496) (w 0x13e3b481270766 0x177434881030239 0x13c077869303b6 0x13e00e8769024e))) (q (q (w 0x65c38f83ef04f1 0x1a9c1c8812307ba 0x1dec046802d0046 0x6240d7869b03e6) (w 0xc7c002808d8216 0x9fc17840058ba2 0xf74399867901ca 0x174404682df00de)) (q (w 0x10741798793000a 0x13c042822506ca 0x1bca002c769003a 0xfb41fc824b0e6e) (w 0x1400e82350ed2 0x16d41ce85ae809f 0x743b487930d42 0x3840028235009e)))) (q (q (q (w 0x12ec0778792800b 0xb434d8792810b 0x1e9415a808504da 0x7402780050a7e) (w 0x1594002c2f30ed2 0xa12027c32f003b 0x140a046c28d004e 0x1cca093c32f000a)) (q (w 0x8242e1868300de 0x1a0cbc5d10c66 0x1af20d8c2c9059e 0x9120cbc1970436) (w 0x3fc35b4035806a 0x96424b813b06fe 0xc9420f85d509b6 0x8a437481bf00d2))) (q (q (w 0x3cc0f085570c46 0x16b420a857f01de 0x1d520edc0050872 0x140ed81f381aa) (w 0x14bc0cb859683b7 0x13a407783b8832f 0xe6c2fe85d50496 0xcbc00281db072e)) (q (w 0x17da027c04f024e 0x13e002804f065e 0xee20edc1f50f05 0x49c02785ad07b6) (w 0x141dc4203800a 0x2040ed81968437 0x107c26983ab0c06 0x17f41b983a3038a))))) (q (q (q (q (w 0x86c13b80ef0d1a 0x175400e859d0406 0x13c093836b000a 0xcbc1084005865e) (w 0x14093804f010a 0x159200ec56f000b 0x1b6400e404f81c2 0xf5c2ae4085809e)) (q (w 0x74042804f0f26 0x15bc0d6801d0d8e 0xb0c1d2401d800a 0x1dc342404f8c36) (w 0xb6c1858300810b 0x65e1e886f4824f 0x16aa08cc1190461 0x104c2f441db800a))) (q (q (w 0x7140df858e8407 0x86e12d83008423 0x48a10ec4130bdd 0x86a114c54b0086) (w 0x9ba10dc34b0622 0x15e211ac2ad0016 0xe6413a4245882a 0xf64133838a84eb)) (q (w 0x17140f2856a84ef 0x10bc0eb80a883cb 0x3dc37681128153 0x2c40e581ee83af) (w 0x72e02f80948163 0x1b4213cc33b0885 0xf141fd427f84ba 0xb9620d84d0858b)))) (q (q (q (w 0x134218fc41309a1 0xab4137433b882e 0x121c215845886c3 0x10442e6437f88ae) (w 0xac24f816c8723 0xe441898300873b 0xcbc2a1823f047a 0xd3c065852a8627)) (q (w 0x3842a440cb8626 0xa4c14a829b0196 0xc4e20885428197 0x16fa1d2c6930961) (w 0xc2c2a443a98716 0x127c06f816c8757 0x151c1f281390056 0x36426b84cf0586))) (q (q (w 0xd3c09343b98792 0x8f424e83b90a92 0xa4c14d82950196 0x7fc29581fd03f6) (w 0xe2c0b083e083f7 0x8f422083b9871e 0xeee14a83e30482 0x134c18084e104f1)) (q (w 0xc4a13cc41f0622 0x1c3427185cd08ee 0xa4c14d82950196 0x6bc08c86b2878b) (w 0x137208cc1890d7e 0x16440df827903f6 0x17341cb83c50232 0x8fc11e84b109c6))))))) (q (q (q (q (q (q (w 0xa6c14a80cb0e1a 0x16fc1e481f10526 0x37c27b41fb8776 0x16440ff852b02d2) (w 0x7c4065870d0232 0xa4c14a81fb0a92 0x14aa08cc4b10536 0x10bc19f4169819a)) (q (w 0x37c24084f703c2 0x32c38683e3083a 0x7ec2a481f10882 0x46414d8293052a) (w 0xf8c2d9833a84f3 0x150c1ddc23b0482 0xa54065870d08e6 0x9e428682930536))) (q (q (w 0xa5411f8241081e 0x9e608c829b0526 0x37c0f0833f09ed 0x9e40c584b50902) (w 0x32c38683e30232 0x7ec2a481f10882 0x91414d8293052a 0x46425a850c8233)) (q (w 0x466149829b052a 0x7842a184b50721 0xa6c14a80cb0e1a 0xf241d441fb8526) (w 0x8f41208445078e 0xee42df41198232 0x8f412083e3072e 0xe942c84279852a)))) (q (q (q (w 0x7ec2098485037e 0xa5414984b50b9a 0x110413c41fb8536 0x46213cc4b50b9a) (w 0x173420f84d309c2 0x91208cc279096a 0x12d42e6811903f6 0x15241ad81688233)) (q (w 0xa6c08c855f069a 0xc4a0b4c293052a 0x1c34066852b05c6 0xa4c14d82950196) (w 0x4642af84b50b9a 0xa5414983010756 0x8fc11e81690536 0x173400283128197))) (q (q (w 0x150c14983ba8233 0x152406b800e82d3 0xa540b481ad066e 0x1cb408c829b0526) (w 0xa6c14a82930196 0x10cc096838a801f 0x10341e784030862 0xbac39940cb88d2)) (q (w 0x4b620b865e8233 0x38406680d70a71 0x7ee01c868882d3 0x109c18c81690c05) (w 0x99c0cb41698c5e 0x5a60b48572832f 0xdc2122c24b01f1 0x9140a34279876a))))) (q (q (q (q (w 0x108c20c865e848b 0x3841cf42e38c5e 0x18bc0b482e30846 0xb8e208863082d3) (w 0x5a42b980ef0759 0xc9c19682348627 0x99c35d423586d2 0x5a418984a0867f)) (q (w 0xc4e16f874482d3 0x18021b4c3530f3d 0x1a1c8c65b0eae 0x4d212dc61f04b6) (w 0x1074328439f82ca 0xea63c9858a874b 0x1e21d5c4b50af9 0x52c1cf40798006))) (q (q (w 0xe7e0e3840107fe 0xeaa1d6c0910dc5 0x162404f857f067a 0x105c10585808757) (w 0xea41be84bd09c2 0x161c1d584b50afa 0x162404f857f0f12 0x82c3be858c8417)) (q (w 0x82e2c483a50b12 0x56e229815b0461 0x162a1bec5c7088d 0x1e3413743a58822) (w 0x101431e42e185c2 0xe9628383a48753 0xea615882ad0751 0xeae18782db0601)))) (q (q (q (w 0x92c1dcc4090b65 0xeaa1ddc31b028e 0x57c38043ab855a 0x5d40288148878b) (w 0xf541ab87108293 0x64404581b287af 0xec12f84928323 0x26004807887b7)) (q (w 0xf8203cc4310e8d 0x4f43a843dd82ca 0xab4162413d838e 0x5cc072854d0522) (w 0x12d43b9840b0c3a 0x99423e40e5886a 0x2b40b281b684cb 0x71c33e40ad821e))) (q (q (w 0xb140328634858b 0x17c31a406180c2 0x103c0e681cf0cfa 0x1860c4836b00c2) (w 0x3d41b9814b0d65 0x1841b5810f026a 0x1940c4870880cb 0xdcc0a5819e821f)) (q (w 0x1bbc09a41cd81ea 0x1941c6810f039a 0x1860c4836b00c2 0x2a032c77b0961) (w 0x103c16e879f04f2 0x9b401681b7039e 0x1dc409a81890712 0x43e1e8836b0e56)))))) (q (q (q (q (q (w 0x73e1ba81130475 0x73c07b87a50961 0x184087838f0222 0x3dc0e7410f86d6) (w 0xe341c58111047a 0x169a162c06106d6 0x73c07b8389801e 0x734173837487a3)) (q (w 0x113c244840f01ea 0xb405681b70d8a 0xdac1e88111071e 0x2b616280610312) (w 0x43c132824f00c9 0x1841b582c5015a 0x73c077844880cb 0x11f2030c36b00c2))) (q (q (w 0xdac032806104d6 0x19620885b880c3 0x2b62b180050165 0x62436185cf0445) (w 0x44607a84e4821f 0x17c20dbc79f06e1 0xcac00441cd8832 0x9520e7c2dd05e2)) (q (w 0x3a111c4030866 0x68407b819b031a 0x29e05380c0801f 0x75a07bc34f0759) (w 0x81405441d780ee 0x81618d87908153 0xbe212ac3570751 0x4f41cf42658732)))) (q (q (q (w 0xabe15783aa858b 0xb762f1839b0c2d 0xb9e30b83950c19 0xbc631483970c2d) (w 0x18a217cc4110b45 0xe221c7c5e30746 0xd341814395800e 0x168c20b8598872f)) (q (w 0x28e24a80a28737 0x2660fa81bb0131 0x3bc07986230239 0x7d606f84fe81e7) (w 0x105437e80ef0b15 0x48c345809c873f 0xea60668536813b 0x11521d5c0f10249))) (q (q (w 0x178a1aac43106aa 0x16a1d6c61701f6 0xe7c19242ab8556 0x3e400a8324873f) (w 0x10843ad40158812 0x82e20e820b0aee 0x16220c7c3bd031d 0x124a105c20b074a)) (q (w 0xeaa020c2d30082 0x9408b43a5807e 0x1e614b80788757 0xf941f481390739) (w 0xa615b80288273 0x82a1cec25d0415 0x19c439043bd83c2 0x1bf21efc25d04fe))))) (q (q (q (q (w 0xf7a079c00501e6 0x96430b810d020e 0x20c07980ff091e 0x1bf21f2c005037e) (w 0x1bc12043e9800a 0x178c1cf83a50b96 0x5bc08283e907ca 0x1ae21cfc0f3000a)) (q (w 0xe7c1ef83e9004a 0xf7a1cfc0f3000a 0xe7c2d181030212 0x1c82079c00501e6) (w 0xdac3b8439f80de 0x1ba43ce81a0874b 0xf140af815a87bf 0x1064105415b8856))) (q (q (w 0x5fc2b580a682bf 0x105c30440a78bf6 0x77c10c819a82ff 0x10d42ef421980ea) (w 0x1e61a88078878b 0x45a126c0730499 0x1e241e2411782ba 0x4040a68154878b)) (q (w 0x4060fe8151079a 0xdf20a6c25f0509 0x1fc0df81ff0682 0x53c38381a082a3) (w 0x1054105414f83c2 0x24c045838882ab 0x9401181b48127 0x15c4079815483c3)))) (q (q (q (w 0x97e11d828482ab 0x82a1a0c7130415 0x3cc2b843cd8c0e 0x142f340f38be2) (w 0xfb600285e887cb 0x168c0afc0ef02bd 0x109c176878087df 0x1016246820a8803)) (q (w 0x3bc3c983ef0801 0x9441e143ef8802 0x10061b5878106e6 0x1c9c1f082bb0ce5) (w 0x1b242c743e18252 0xc642cb440d81c2 0x10be213840d0837 0x78a20dc41b084d))) (q (q (w 0xf84025806b02c2 0x149c284818303f6 0x37c06680d709e6 0x108c233847b07de) (w 0x1db41b5841b0ee6 0x12e213830f0636 0x120c1f5815f06e5 0x1dcc1b2842f0b46)) (q (w 0x12e025836b0836 0x1002035c42f0809 0x3bc36883730296 0x12c23184ad00d6) (w 0x108c217836b07de 0x63c32c404b8ab6 0x10d41b580610416 0xb52035c427061e)))))))) (q (q (q (q (q (q (q (w 0x1e4c035415f8562 0x120a025c04b00c2 0x108430040618f26 0x199417e818e80d7) (w 0x112c0d781618816 0x108c213810b0df2 0x6bc0b081b4831f 0x1820b0c4270216)) (q (w 0x6ac18c84830232 0x5840c781650216 0x46621a8423084e 0x1b420a2c14500b5) (w 0x51409a80fd038e 0x8c021877b00be 0x4642a5811d0246 0xf7415d87270216))) (q (q (w 0x1b14332840b0f36 0x10d40c7816102ca 0x108403041198096 0x1e4c18c848280c3) (w 0x109c04a805f0cfa 0x4f408584230356 0x18204ac43502c2 0x85436080130d86)) (q (w 0x6ac04a808701d2 0xb417e84230216 0x18621a842702c2 0x66c00880b500b5) (w 0x8f402f814501fa 0x1842a5811d0452 0xadc15682910216 0x10d421382fd04da)))) (q (q (q (w 0x5ec0214011805a 0x10e0858799023a 0x10a02dc41900d5 0x10d413684ef0c76) (w 0x18c356823d00be 0x1a1c2328217043e 0x9b414b80110aa2 0xbfc01682fd0806)) (q (w 0x1a041c684ed0c7e 0x10d421381610232 0x131a008c04b0216 0x12c1cd402d820e) (w 0x4420640438022 0xc6400885970086 0xa8c0af4011884e 0x17e008855a8087))) (q (q (w 0xc1404880d10a45 0xc3c16d855d0e86 0x4402587610d52 0x743ac405f80be) (w 0x12c02f85630ace 0x4421085650022 0x7620b806a8023 0x4402585f50d8e)) (q (w 0x39202fc0110d1e 0x12c36f406187a6 0x108c23d846f0b72 0x105c2dc40118022) (w 0x17c07080108097 0x634037819e8023 0x41c0b7811c80bf 0x256174842680c7))))) (q (q (q (q (w 0x2d610580750e79 0x109c18c80e10c05 0x1e043078423025a 0x25620e8169012a) (w 0x1d436986ed0959 0x9443c583de81cb 0x3a61b583730f02 0xb41108171016d)) (q (w 0x39c3698223020e 0x1c32016c0e500ea 0x2541958299066a 0xb43c985b90dbe) (w 0x1b3406f852909ea 0xb61798095019a 0x107401682730ca5 0x3bc074402d884e))) (q (q (w 0x1df4070802c816f 0x3bc1ef402d812a 0x12e40ee84a681d3 0x4660cd820a81fb) (w 0x17d2096c00b0729 0x34096401d803a 0xf641ab8694825b 0x1b840e4878e828b)) (q (w 0xe94074868d01de 0x10e400e415f86d6 0x109c0af84270632 0xc642fe81150416) (w 0x1b1c035401d884e 0x109c18c85fd003a 0xc640f985ac803b 0x105c2fa4115884e)))) (q (q (q (w 0x16b20b2c0ef02c3 0x5c6213831901aa 0x108c241816501c9 0x454035801d07c6) (w 0x7610584270632 0xc6400e81710a25 0x109c18c8565084e 0x1e2405b8426803b)) (q (w 0x4341c440b78416 0x9fc216807700de 0x18e031825d0dd2 0x19342b280b702c1) (w 0x7411284230d92 0x27200ec4270632 0x4bc0b7840b0dce 0x19bc13f819b0712))) (q (q (w 0x18c07681df00ea 0x17a2031c7890efa 0x2dc2f8809d882e 0x109c36b86c9061e) (w 0x45606b851c81cb 0x45420b80d70a29 0x82c36480b700c6 0x8642784063803a)) (q (w 0x7c406f80d70a0a 0x1df404a833d06fa 0x7407280830416 0x6600880630032) (w 0x4a4241815f00c1 0x108c01686d30882 0xd9419b80750032 0x1861058427003a)))))) (q (q (q (q (q (w 0x64213830f0b55 0x1d603a820a80c7 0x74070806100c5 0xcac19a812c80c3) (w 0x6403086dc80c7 0x7400c86cd003a 0x7618d85e28033 0x64030c1950f25)) (q (w 0xca4199812c816f 0x4a621a85d681cb 0x17c4097c4190031 0xd9a0afc4b5016e) (w 0x15c401687af097a 0x1ac161815f0022 0x2dc21a812f0bc6 0x11040168570825f))) (q (q (w 0xb605b806b02be 0x2540de87890b71 0x2dc0358629005a 0x4bc008815f0106) (w 0x1722008c0190832 0x23c26f401980de 0x77c105402d8112 0x2de07e820a812b)) (q (w 0x1b5207ec2db0435 0x442b486af01f6 0x1e242b6809f0aca 0x13c40ea8522825f) (w 0x15cc23380df019a 0x159406b8505025e 0x57e3b2812f813e 0x29e06080a7015d)))) (q (q (q (w 0x19a2057c12f0849 0xcd4195867300a6 0x27c06f85648183 0xabc1b38562825f) (w 0x4bc27880c1057e 0x141419a832b0cd2 0x190427384bf01ae 0x15a40f8856b0456)) (q (w 0x15b404f85650022 0x2bc0af85730f12 0x1cc3b58016815f 0x159c1dd820500da) (w 0x1a8c2b082bf082e 0x10e42b186b501f6 0x15cc2b680110ad2 0xd640534017866a))) (q (q (w 0x13c40298017055e 0xcd4195812f0cd2 0x57c04f85650f12 0x27c2b286b1015e) (w 0x5c0668522802f 0x5e3c3809f0aca 0xd5c31e82b50d29 0x29e00b875c80e7)) (q (w 0x35c28283370165 0x6e00d820a815f 0x141405e80d70ac9 0x29e0538571066e) (w 0x19cc02b802706c1 0x17aa023c029008e 0x5c36e40bd86b6 0x30631a820a802f))))) (q (q (q (q (w 0x4be14b835105c1 0x82a0afc18d0415 0x39c105416583d2 0x5c60cc820a81cf) (w 0x82a0c6c19d0415 0x67c105418f83a6 0x66e0d0820a8333 0x82a038c0710415)) (q (w 0x1dc105406f80de 0x3b6076820a80ef 0x82a0c4c1890415 0x764105418b8316) (w 0x3be077820a833b 0x82a07ac0f50415 0x1acc105419f83d6 0x6ae2c2820a8343))) (q (q (w 0x82a0dac69d0415 0x177410541bd8472 0x726378820a838f 0x82a0e9c6e90415) (w 0x19c10541d58dda 0x766321820a80cf 0x82a0eec71b0415 0x1c5c10541df8c92)) (q (w 0x7ae30e820a83d3 0x82a0f9c73b0415 0x26c10541fb862a 0x6060c0820a8137) (w 0x3e2102c48b0415 0x1a7c10540f9832a 0x7460e8820a842f 0x82a10cc4a30415)))) (q (q (q (w 0x12ac105421f8ebe 0x88e35f820a8443 0x82a114c6b90415 0xebc105422b8d1a) (w 0x976349820a8473 0x82a136c6630415 0x1ca4105424f849e 0x55e0ab820a84ff)) (q (w 0x82a0ebc1d70415 0x19c410542918626 0x43e087820a852f 0x73a14cc3d10415) (w 0x65400441cf832a 0x3e007820a8013 0x82a042c0850415 0x65400a41118222))) (q (q (w 0x3ce079820a802b 0x82a151c3df0415 0xe7c105405f80be 0x3a6074820a855b) (w 0x82a0cac1950489 0x53c1054245874a 0x6600c820a829f 0x103a105c32f0c59)) (q (w 0xe72157c4330316 0x7541ba41498292 0xb6c18683c0856f 0xb5620a85408577) (w 0xcb419380fd0019 0xb6c10d812c85c3 0x97a10dc32d064e 0x3f40058007047a))))))) (q (q (q (q (q (q (w 0xcb4170821b05a2 0x168a07ec311064e 0x180429b85f101ee 0x24420a80c081ef) (w 0xcbc2f3852f0b2e 0x1054079409181ee 0x140aa85b881ef 0x7dc10081fd0122)) (q (w 0x92413c409183e2 0x7de077837882ab 0x14f20d8c1b10519 0x16ac20a85ed04da) (w 0x118c2f741fd8ac6 0xce20fec5ed03fa 0xecc0db42018542 0x15020dbc3390aa6))) (q (q (w 0xca420a821b884e 0xa8416882c9036e 0x6da124c24b050a 0xa74199825f8652) (w 0x4c00a814684db 0x86a00ac24b007e 0x86e20a80fd04da 0xfda030c06105a9)) (q (w 0xc7427783b308de 0x8341388281056a 0x92410d80610022 0x7e419c40618496) (w 0x654204803b02aa 0x240e781470f2e 0xe12580610006 0x3e411f82c907b5)))) (q (q (q (w 0x2612582df07fa 0x18600582c90299 0xdc41f887530c8d 0x1b411e8241050a) (w 0xcac0308009028e 0x261258003066a 0xcac00480150361 0xa52001c24b0006)) (q (w 0x10241fe8061049e 0x1d419a81470656 0x2612580030522 0xa5414282d1036d) (w 0xc148823d0526 0x23200ac0090496 0x77a030c061059e 0x5207cc24f0812))) (q (q (w 0xc07c824b00c2 0x541948762802b 0x7dc1fa812280c3 0x109c013802f00c2) (w 0xa4407c829b011a 0xbe1258003002a 0x2fc06480cf09f5 0xbc14580230042)) (q (w 0xc8c19083270012 0x5414d808d05a6 0x92c001829101f2 0xc18680ac8007) (w 0x561d980b28013 0x13e2010c33704bd 0xbe0fa800501be 0xba030c41503ed))))) (q (q (q (q (w 0xc18682d30822 0xc341f2853a805f 0xc18b802f011b 0xc18b808c805f) (w 0x2ce01d8724811b 0x2fe1aa83eb0d55 0xde2064c15f081d 0x14f2067c3b701ea)) (q (w 0x3d61d98003061a 0x185c0e180f30b71 0x3d420884150456 0xc3412583b3002a) (w 0x18400ac08d0006 0x70c2ae40618496 0x1842b180a70ad2 0xc3412580150eee))) (q (q (w 0x8200ac08d0006 0x50c22e83f70572 0xc5c12583b30666 0xc342f9853d0006) (w 0x8600a802f0006 0x812030c4110a6d 0xa5420a805f0162 0x11ac04b8289007e)) (q (w 0x1cbc229835d009a 0x193c0d18003061a 0xdac2018021000a 0x92c01780090166) (w 0x1054074403f87aa 0xbc001844d058a 0x58c02a404d8012 0x92c0598041057a)))) (q (q (q (w 0xbc0018283009a 0x24327866b07aa 0xfcc15940418496 0x45c0208289023e) (w 0xc18680b3007e 0x100c00481a3005e 0xbe125837906d6 0x1433580cd00c1)) (q (w 0x34430885b8807f 0x193c00284110642 0xbc2a9824b0012 0x18404680210c72) (w 0xde40178553017e 0xfc20180050c72 0x234004864f0042 0x1054077402f8496))) (q (q (w 0xb8c004802f007f 0x860108005002a 0x84004803f0649 0x165400282f88013) (w 0x260018009061a 0xc3400481d10159 0x2620a800305d6 0xc6c2b7803b0451)) (q (w 0x194a010c0090006 0x17fc139802101c2 0xc18d8009062e 0x102c037818c8043) (w 0xbc0eb85cc805f 0xc18d80090042 0x3bc2b74021864a 0x24001831b0042)))))) (q (q (q (q (q (w 0xbe06b851a8043 0xc6c00483170f65 0xc6c00485410006 0x1dfa001c0210006) (w 0x37c16c400980da 0xe02010c3170bfe 0x10240108009049a 0xcd419b85b28013)) (q (w 0x2600480030496 0x5240ba80510555 0x240174021873a 0x4e00983808013) (w 0xcb419783b9028d 0xc18b824b0026 0x1502009c0090bfe 0x92c0098291065e))) (q (q (w 0x2600485ff062e 0x89c10b806f0711 0xaa40a040138006 0x92c2b781f702ae) (w 0x9f2004c0090006 0x159201fc41f0e46 0x1312020c13f015e 0xca412d404d861e)) (q (w 0x104210856e80ab 0x18400b856480c3 0x5bc00bc0410ade 0x18604180988083) (w 0x10fa036c54f002d 0xe42e6408d814a 0x5a04bc017007a 0x97400b409981d6)))) (q (q (q (w 0x29e0858016814b 0x2b61a680cb002d 0x3041c480870395 0x38c0d440878136) (w 0x179a057c3c90137 0x16ac23880b181c2 0x1de2059c42308e6 0x3b400b40bf804e)) (q (w 0x3460fd814e8197 0x5a071c125002d 0x43400b40e781ce 0x3ae077801681d3) (w 0x5a076c15f0319 0x41c00b40ef8236 0x3e6203811881eb 0x1752083c0c70a35))) (q (q (w 0x563018597002a 0x178a085c223002d 0x5a086c0fb086a 0xd4c2a441178242) (w 0xccc02a411986b2 0x24604883ca80ab 0x46e1cc83a30c29 0x30208fc0e10e31)) (q (w 0x19b400b40c1842a 0x38427d41218312 0x4fe0ec8016824b 0x146a084c109002d) (w 0x39c0d0414181aa 0x51e13f831e8287 0x4b20a4c0050b29 0xe220a6c35106ae))))) (q (q (q (q (w 0xb9411d82410cc2 0x14363850c829f 0xe2414982950536 0x51c00b41558a86) (w 0xe2402685cd0482 0x53c0aa85bd0a86 0x4436d404d8a86 0x2a60c980a8828f)) (q (w 0x4620a7c3590ab1 0x3740924119869e 0x8604a802081bb 0x5a092c01106fd) (w 0x5ec00b415582f2 0x58e0be801682af 0x5a0b7c183002d 0x61c00b4175830a))) (q (q (w 0x5ce0b9801682f3 0x5a01ec03d002d 0xec00b40398072 0x40e08180168077) (w 0x5a082c105002d 0x47400b40f181e2 0x5e0918016823b 0x132091c0eb06e9)) (q (w 0x8ec12081230832 0xe2a026c04d0676 0x9041c483cf047a 0x594024417b8abe) (w 0x126038866b0172 0x1c60b181730269 0x2e61da825106f1 0x178427e80370ae9)))) (q (q (q (w 0x58e193812c806f 0x44a0b2c03b0515 0x12ca078c36b01e2 0x1fc04d411384a6) (w 0x30a04dc1bf03fe 0x2fa014c3070052 0x3ac0da40238046 0x118c0408602817f)) (q (w 0x302040c1c50bfe 0x30606580e70412 0x4240bec06f0099 0x6d40c482090366) (w 0x165c040852f0182 0x6d403b81c10376 0x165c040852f0182 0xde2040c1c10376))) (q (q (w 0x21c244814b05da 0x109c211848303ae 0x17d405f80eb014a 0xbcc21c8081082e) (w 0x165c0e285ff044a 0x71a040c1c10376 0x30410481a10392 0x52c03b81b48297)) (q (w 0xbd41a3852f0182 0x10d42ea86c70bfa 0x20430086870c06 0x165c2ff80110bee) (w 0x2060e081bb038a 0x3060d7813d0239 0x9409a80e701c5 0x9541ff414b820a)))))))))) (q (q (q (q (w 0xc16e418387aa 0x8c077418585ce 0x1341e6810505d6 0x5c403b84070316) (w 0x5d41de805f0336 0x61e07a86548047 0x1320a2c14501c9 0x1e003800b001a)) (q (w 0x1e52005c0eb06f1 0x49a006c34d072e 0x64e1a6830b046a 0x58e10c82a502c5) (w 0x1a0a5c14b0239 0xb2c1938195865a 0x10c02b41a18616 0x59c32e816b00ba))) (q (q (w 0x2641b94043878e 0x32c0c6405d877e 0x13e02785da8133 0xb20a1c19f0285) (w 0xfac22c416b807a 0x33c20180bd0cd6 0x2f61ad81230016 0x8bc0aa80410471)) (q (w 0x40c0e340cf8426 0x122404981af0036 0x50e0c481430b9e 0x56e1de846102b5) (w 0xc2067c095019d 0x9ac0748039011e 0x63615781348063 0xd7a0cfc0cd0e29)))) (q (q (q (w 0x23c13441a98316 0x10743d084868363 0x6ce20e84870f52 0xac433581570ce5) (w 0x1d1c22a845100a6 0x14c215853a80a7 0x14bc1ad811f01ba 0x1244070859705ee)) (q (w 0xfe40e2841f09b6 0x5ac06140538366 0x16c422b81670086 0x16b42d485b50586) (w 0xb40dc80488087 0x55c023873100f6 0x14a402181f10cd6 0x1b34066819f09ea))) (w 0x135c24884cf01be 0x163c108841f09b6 0xfe40d980530b5a 0x2d8882))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(1,16175112393),(2,16979533911),(3,14631420108),(4,1117018615159128116),(5,129757741613108),(6,631418941572179510276503748808),(7,8449455543861774262324),(8,2040039),(9,1031442525657808948),(10,628946386187222653195715870792),(11,11812520072),(12,11007057972),(13,103366039478324),(14,1135044009858662472),(16,7674714833305776300084),(17,77380587593323284863942708),(20,569519521424225362099119054998),(21,1769972931565568044),(22,5172608729671532678208584016117881),(23,136349911810145),(24,1040449722094067847),(26,12101532542244949114885),(27,812163626551371781151101091910),(28,9731907719),(29,13490004103),(30,9731907717),(31,36573843402999164714811409),(32,12953460911),(37,138551350829120),(38,9798992004),(39,13577884612119143186529),(42,139102650966215),(44,139100435521590),(45,138555175993397),(46,139103590695085),(47,103365100068916),(48,4685936913317500559415),(49,16107815069),(50,138551350992960),(51,968361341596360756),(53,138555176222816),(54,127008761372807),(55,10000425012),(56,16174760113),(57,77380661434343326463181007),(58,10537312308),(59,10000310324),(60,9445881515601102069975),(62,1540287703248609299),(64,1008859098928128057),(66,125906027847732),(67,72543445239125842685100084),(70,77380587633869427754631340),(72,115457101804704690242060335),(73,1080982120351064196),(74,106115556941876),(75,1116972981668618360),(76,97866468073524),(77,572023680511959071),(78,125358687887446),(79,16711950529),(80,594278926303840326245927731336),(81,1481715065207029768),(82,125906699345972),(83,15503646887),(84,1139516821147476115),(85,1720444884026351671),(86,1148550411634614487),(87,38387564200829984893755414),(88,123159664312385),(89,139104932773974),(90,106113879220276),(91,1153061705292587060),(92,132506520756388),(94,77077913362518663213867060),(95,125906363514932),(96,851280946833703076),(100,1126024165750628404),(101,11074052148),(103,1148524018523152436),(104,9408979013654874849332),(108,1693419987928686648),(110,15033565249),(113,11812503688),(114,16980508878),(115,11611185204),(116,15503515783),(117,15369281588),(118,90169886793780),(119,96768164659336),(120,15504023685),(121,9298122889581065871412),(122,15503581351),(123,1135024766794563705),(124,138001326964788),(125,4685981958111478079561),(126,15101255881),(128,1052364497245899770231645462575),(129,12282355879),(130,11745419399),(131,1116978477548707871),(132,12282290311),(133,106115557154868),(134,623997040118134172420624097367),(135,864791743836618804),(136,9335083949869669654580),(137,1031443076353261701),(138,138548935098465),(139,11141415048),(140,1004420928095117408),(141,1117019159009239113),(142,11812520100),(143,15033663553),(144,118209782014004),(145,125909249589300),(146,631421964366411451708906930366),(147,123709958054086),(148,136904499298376),(150,131956026753228),(151,9408875425917187055816),(152,13577312605488242360365),(153,1035941177416278183),(154,12483674284),(156,61146779990770191806619569453269368848),(157,3837386685926659776550),(158,12819341489),(159,100615247142964),(160,136349911810113),(161,9408979020253421297716),(162,9445881522748598837463),(163,1157562001888428096),(164,1139528365683712054),(165,837766298721116212),(166,1148549861341847756),(167,972895730904850567),(168,572023679639543839),(169,1148550411634647206),(170,12953460909),(171,11879686289),(172,8855337961076086874140),(173,77078356133924276696260660),(175,12013690932),(176,125359358976096),(177,594279228904275163869984374836),(178,972888033719779463),(180,17047003262),(183,12953460881),(184,103366039732276),(185,16174686383),(186,16174817457),(187,139103656788065),(188,16174686353),(189,1040411787265081470),(190,81922609938484),(191,131956697178224),(192,9408979020801700782132),(193,77380661380300130934710448),(194,9298244507111969988713),(195,132506655146159),(196,12282388532),(197,12550823988),(198,9408857406568056324148),(199,106115557187636),(200,118209782268051),(201,9445881510103208353992),(202,15101280462),(203,1085494519158989007),(204,846774597487591476),(205,103365100077108),(206,103916399468596),(208,140753663434967),(211,1126026915805282482),(212,1017933926738911284),(213,103915527053364),(214,16980582625),(216,8191322758109539328135),(222,1153054008711422004),(225,4685936918815998222391),(227,139100905914420),(230,138552827101237),(233,124807187562548),(234,124805576818740),(235,15369019444),(237,1139528366354800704),(238,1139516820879081524),(240,104465886683271),(241,106115557081245),(242,9445872482560706338961),(243,1139514613868953628),(244,869298640253255708),(245,97868213100596),(246,572010484829003831),(249,81922609283100),(254,1148535560240545856),(256,1135030266031120540),(257,125358687854678),(259,140200686117036),(261,136354542354552),(264,105565331071033),(267,118210989957172),(268,109411407282228),(270,136353803968598),(271,100616455241780),(272,1144014920733589556),(290,1085494519158644788),(299,1148548761762881695),(304,127008492937417),(306,13208440776058034905161),(311,1035941177416278150),(314,99136086636478846428848196),(315,1148544913740849359),(318,12101532540045925842961),(327,15053020595190753755202),(328,118760410341428),(331,12617670708),(332,8855468603949865549876),(335,111225344864159681416372293),(337,1031443624297267252),(342,1134989028707237940),(347,1031432077814431796),(349,140202162643145),(363,1080987069898621072),(376,9298240003512342618217),(378,4685981958111276752969),(379,170428664832031),(385,999917878962176135),(386,972895731106570390),(415,8523409190731657134287),(416,9408924967160811806772),(433,1144037465621381278),(436,8449613206687204286623),(438,15436906723),(443,1139536614974398628),(449,9150337241971252297848),(450,108202919607636519171989542),(451,139654889193525),(452,131951194325124),(455,9298239987019668201577),(456,1148554808673665120),(459,9408852906269715611783),(462,106115557081140),(464,1080989268317249641),(467,125354929758238),(468,138549069316193),(469,1035927981531652233),(470,623991300413729154540505931863),(472,13429788191944442740780),(478,139101174472756),(481,1135039063399170220),(482,136902150586440),(491,1148557009375387855),(499,111225861422538290866479152),(500,15301812311),(502,1139536064412590180),(528,2040033),(538,2040009),(542,125356540370998),(559,1148557009174143198),(562,17114800353),(584,3547447),(588,1751958533056086060),(592,139653278580857),(594,136354743689336),(599,3514697),(602,2040023),(603,138555109965944),(608,1153027619291390109),(609,3383655),(615,3481969),(618,139101174472878),(624,3383679),(625,136904298913985),(631,138553499181212),(641,125359358943328),(656,136354744500320),(669,138553498476640),(672,138555109081141),(674,139104932864215),(682,8523395679382683246727),(693,106115691282591),(742,1116972980930379896),(776,1148550411030372524),(777,1080990362527146057),(786,869298093988085919),(800,1720444884228038718),(802,188579062997086),(805,1157564209166024768),(806,1157562001754161216),(811,1157565308677881920),(815,1157494381789249600),(821,140200551743647),(827,968384434159108228),(831,7969961829224622055559),(835,17114833145),(850,3514711),(867,16980582641),(868,16980582593),(869,105563586043968),(870,12886179937),(871,1139543212245663908),(879,125357211492416),(881,123709958054038),(883,127008760733831),(891,16980115553),(893,138553766936697),(894,16913301625),(897,99136086640987943144554504),(903,9150553421901131186296),(932,77380661434356521609445582),(933,139104864895072),(934,62568921720526025079791752),(935,136352327729249),(954,129757876101284),(958,17114800321),(964,16712081601),(965,1135039063399170237),(975,125908712800453),(976,16980377665),(977,136354475212865),(979,2072641),(981,139104864895041),(982,139104932602005),(984,139104864895073),(985,139104865747064),(986,16980574328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2721609,get4 s2721609 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2721609 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xccc0a680550601 0xa1a021c30d05b6 0x80433b83890076 0xc3410b829100c6) (w 0x105401dc12d048e 0xaec021848700f2 0x50a016c41d005a 0x1260168047882a)) (q (w 0x38401680470a75 0xb40248064805b 0x11e1948006805b 0x4ba024c33307ae) (w 0x19c0f7405385d2 0xfec02683b700be 0xf540d882cd04ae 0x13fc0bc8053000e))) (q (q (w 0x94c05c824304fa 0x14dc37e80eb017a 0x136424884af05ee 0x168c2f1841f09b6) (w 0x105410882db030a 0x3ba029c02d0092 0x1044029405581d6 0x14c024853a80a7)) (q (w 0x4fc0494053805a 0x1e6230874880cf 0x9bc0998027002d 0x9e2368192802f) (w 0x16e4049c0d50a39 0xad422f83310822 0xb4185800d024e 0xbac039402d85b6)))) (q (q (q (w 0x56c230807901a2 0xea4300407385b6 0x1054039802700f3 0x81c22c40b9805a) (w 0x2e620880b8817b 0x1cc01381150c01 0xb420a80b9019e 0xdb4064402d8822)) (q (w 0xec00986770862 0xc0c1808415042e 0x3f418682bb0086 0x512016c2db005a) (w 0xbdc297403b88c2 0x136c07084910b2e 0x14ea021c211083e 0x196072806501c2))) (q (q (w 0xf4022815700ad 0x22415e817b05ae 0x11040d880bb0cd6 0xf6133830907b2) (w 0x1941ec81250086 0x10e16d802d04c2 0x10c29480cd0b59 0x1941ec8125007a)) (q (w 0xf6016826105b6 0x39c07c83d90179 0x2d404a807500c6 0x452021c415005a) (w 0xb4021803b0822 0xb401e803b0a76 0x13403b80668077 0x29c0908191043e))))) (q (q (q (q (w 0x49c19f8162807b 0x10e16d830b072e 0x69c0af806d02f5 0x9dc1ba879f0862) (w 0xe8407880eb06d6 0x105401e80430076 0xb6c220802d04c2 0x14c00186fc805b)) (q (w 0x104401680490b72 0x11ac0de86108007 0xe20a802d0006 0xdac12280f50319) (w 0xc20a86fd02a6 0xe016804905b6 0xb6c08782190611 0x13403b80988077))) (q (q (w 0x624090803b0116 0xb400184150682 0x10cc03881828007 0xb6c00683d508a2) (w 0x2b4234830b01fa 0x1a001c02d0006 0xc1ab83510666 0xc1ad834d00f2)) (q (w 0xd641b440038822 0x1554078804c800f 0x1514035400d85b6 0x144050402d86ca) (w 0x15ac054874d026a 0xdac078805d009a 0xbc2ff403b82de 0xcbc3d98540807b)))) (q (q (q (w 0xc1407240438a82 0x15ac119404585b6 0x4e2024c4c102aa 0x12d402140518156) (w 0x15e1a5819480a7 0x17608e83ab01c5 0x12bc266829f04e9 0x18e16084c90986)) (q (w 0x78a032c7b50c59 0x19e26080490082 0x8cc11b804109a9 0x185c07d863080e3) (w 0x442f88629003a 0xdcc0aa83c2803b 0x3ec287407381c6 0x1e628c85170a3e))) (q (q (w 0x4420c83ad0c51 0xe1c02981cd0086 0x1e606b80788117 0x10c00880530166) (w 0x1c60f280708133 0x34c2d6864b09f6 0xbd41a3852f01aa 0x175430185f70a26)) (q (w 0x14c05980990bfa 0x22c04cc0430022 0x16e021809900b6 0x37c280807109d5) (w 0x116c06b86cd019a 0x143a045c05b0086 0x1c4297409981ae 0x16b406980c509f6)))))) (q (q (q (q (q (w 0x22c289845b01aa 0x16e2038c05b0086 0x10c3be841901aa 0x147202dc07100b6) (w 0x16e038805b0832 0x108402d84350085 0x694320405b8086 0xf2426184e1070a)) (q (w 0x22e05985f080e3 0x28600883370c2d 0x22c07d833700d5 0x29c19b85e2814f) (w 0x29c19b8630814f 0xea403540a18142 0x19e32b833700ce 0x28403383370b71))) (q (q (w 0x10d4029804300b6 0xcdc31440538086 0x16a029c05b00a6 0x384035405b866e) (w 0x14c021805b00cf 0x16e051827a80a7 0x10a029c41900a5 0x11ec2dc40a18846)) (q (w 0x10c02980a108de 0x28423780670832 0x10e20c804300a6 0x13ac01980890075) (w 0xfc381800d0aaa 0x14041ba8243000e 0x145c0ac815106d6 0x9cc28c850b0a3e)))) (q (q (q (w 0x1054021400785b6 0xee1ac81b0801b 0xfe26984e10121 0x17ca021c32f0be1) (w 0xc2f8405383fa 0x1430040898c62 0x2860a485a28123 0x1832023c333008d)) (q (w 0x10c2f340a3865e 0xc1978602814f 0x17a2054c089014e 0x1752056c60f0006) (w 0x1405340b3865e 0x2e60c282f0814f 0x2ee2e980030bc9 0x2f628f80030a21))) (q (q (w 0x15a061c4130159 0x340d440578692 0x61c091879f026a 0x341b58245032e) (w 0x24a05cc38f0172 0x24e07086010662 0x9415680ed0099 0x5d40eb811d01c6)) (q (w 0xd8a062c00d01d6 0xc3427783030cfe 0x3416d80fd0026 0x84156800e8193) (w 0xb1c01484ff011e 0x4dc098856b057e 0x341a7830b0bc6 0xf9c16083b0801f))))) (q (q (q (q (w 0x132c069816d0272 0x3c0158499093e 0x14dc06b8601007e 0xdec1e4809b0156) (w 0x1474044862106de 0x133c26984e10172 0x3242f180d909ae 0x17c400180eb016a)) (q (w 0x24c2dc80c50c52 0x1b9c026400f801a 0xa9c3c58073052e 0xdac3ba80f10246) (w 0x292010c00d01d6 0x3c015c5a30216 0x16e406280210c2e 0x3ca007c00d0126))) (q (q (w 0x24c2dc800f05e6 0x6fc015400f801a 0x3404985b9001e 0xc341318164801f) (w 0x4e006824b0026 0x662011c4750045 0x16a2015c00d05de 0xcbc00a80e10046)) (q (w 0x3c0d1800301d6 0x69a00ac00d0026 0x8e0af805f0876 0xcbc00980e10ba9) (w 0x23c1518044807f 0x66c2968077009a 0x2cc1de815100be 0x2ec00a803f0b52)))) (q (q (q (w 0x4c075800f000a 0x35c2d64015801a 0xcdc197811f03ce 0x1b3c205802b077a) (w 0x3407583b30016 0x8e00680228017 0x1dd4011806d0531 0xb6c075861306d6)) (q (w 0x1e9c0074023801a 0x40416180508057 0x35c00385190792 0xd94027833701be) (w 0x1244009800301d6 0x12bc26984e109b6 0x107c26b84cf09b2 0x4d2003c00d0046))) (q (q (w 0xbb400b81110082 0x23c18181b10612 0xf2404d852f0232 0x17f400982db0bee) (w 0x5c40c581d306ee 0x17c0cd8077009a 0x4e00680eb077a 0x4c07486e7022d)) (q (w 0x74c0cd8077009a 0x3ac2d683bd00be 0x2c003832f001a 0x1e0158015001e) (w 0x2a419b80d70179 0x1e0078005000e 0x5cc082803900a9 0x2140be400b801a))))))) (q (q (q (q (q (q (w 0x340c48121017e 0xcbc02c85968027 0x1e00780070026 0x29c19b80d70a21) (w 0x1e003800f000a 0x13402382eb029d 0x56006806f00ee 0x142400a80c70a4d)) (q (w 0x3ac1de819b066e 0xcbc2cb800d0026 0x1c0df80130422 0x7740504013801e) (w 0x7140df81db01d6 0x3400780070026 0x1c25a862c800f 0x4e03b8112801f))) (q (q (w 0x12d400780070f61 0x3c00384b50e96 0x563d5862c801f 0x45a003c00700c9) (w 0x109a00bc0ff0066 0x16e4062877d003a 0x1c035800f00ce 0x71c0ae80c08047)) (q (w 0x62405280bf010e 0x16a2015c00d01d6 0x17542c981c30d92 0x1e2019c0110bb2) (w 0xa8c21440398882 0x1842d6864d077a 0xcc01c85f70b2e 0xcdc0eb84350056)))) (q (q (q (w 0x22c00880eb0d8e 0x8c00381ad001e 0x35c28f400f801a 0x8c00783370d0e) (w 0x1a1c301402b800e 0x8c00781ad0056 0x11fc0d04007800e 0x8e02b8302801f)) (q (w 0x2d2015c411000d 0x340094033801a 0xfe01587a28027 0xfc2db8033005d) (w 0x3401580eb0bfe 0x3c0a085b6805f 0x17bc313802f0662 0xcc40a0400f8056))) (q (q (w 0x1b8a01fc02b005e 0x1ec03f8535069e 0xd3c3878028808b 0x2bc0f881ff0a6a) (w 0x1854013862f008a 0xf8c01f85b70042 0xbc1858013001e 0x2400384390bde)) (q (w 0x62007c00d0056 0xe0c08e4019801a 0x640ba81d701c6 0x1ca010c00d01d6) (w 0x48c14c82a70dce 0x1c21c836b0eea 0x9e00680eb0032 0x3fc0b7809701dd))))) (q (q (q (q (w 0x964069813b09fa 0x189c013811b0c2a 0xcc01080190a36 0x1784007803f0b6e) (w 0x34075802b0012 0x4c01185cc801f 0xcc16d803d0616 0x6ec2db80eb0032)) (q (w 0x4e006800f037e 0xdc0b7809701c5 0x17bc03882590952 0x46c07580190026) (w 0x185400485e10c4e 0x6ec2db8021004e 0x26006800f037e 0x17fc006846d016d))) (q (q (w 0x18bc06980d709fa 0x3ac019851b0012 0x3c0df81bb0b6e 0x940264009801a) (w 0x3e071811d03ae 0x47408b813d03c1 0x5d400740138212 0x3e00680eb0032)) (q (w 0x29400c80130b99 0x16840c4808501d6 0x26006802b0012 0x109c0044021896a) (w 0x9443c583728047 0x1c21c82b703aa 0xc640584007801a 0x8601080090046)))) (q (q (q (w 0x96116818f0295 0x63c1ce80410295 0x13421382a3004f 0x12d400c85ab03ae) (w 0x84006800901d6 0x6ac00580068043 0x13408f80dd00ea 0x340eb80eb0032)) (q (w 0x6740b9814a8017 0x2a014c00d0356 0x8c07582a30632 0x1b2a005c00d0012) (w 0x8c02682a30052 0x3ac007801903ae 0x262014c00d0016 0x3ac00585a9016a))) (q (q (w 0xae0068009086a 0xbe2da877d0c55 0xb0c09d801700b5 0x96401c802f0732) (w 0x20c00580110056 0x1d403484350042 0x8c01482a3000e 0x5e006800901d6)) (q (w 0x108c00b8039028d 0x8c151800700ea 0x2400880eb086a 0x3401480210016) (w 0xae21a8008802f 0xc6402680270b59 0x8c00c82a303ae 0x9e006800901d6)))))) (q (q (q (q (q (w 0x163a00bc00b002e 0x3e0058017001e 0x164c07d877d0b49 0x84007859f0056) (w 0x5c2c780110b36 0x165a007c0090016 0x5c2c7800f013e 0x132005c0090016)) (q (w 0x3ac05280190026 0x3e0068189010a 0x6ec2ca400b8016 0x4e0058009096a) (w 0x108c366800d0049 0x134014800700ea 0x8c00c82a303ae 0x1e006800901d6))) (q (q (w 0x8c00983190101 0x9c003800b0012 0x66a003c00f000e 0x3403a4009801a) (w 0x3e00680768017 0xef2009c00d0311 0x340f44017801a 0x8600681ea8033)) (q (w 0x60200dc00d0035 0x341104023801a 0x9e0068296804b 0x252014c00d03e5) (w 0x34065402b801a 0xde00680e6805f 0x48201ec00d0295 0x34085403f801a)))) (q (q (q (w 0x106035862c801b 0x10f2022c4110949 0x13e1d3800702a2 0x16da028c0070949) (w 0x1c07085af0826 0x13202ac0070a42 0x189200dc0270036 0x11d4118402b8056)) (q (w 0x2202bc01702ea 0x166026802f805e 0x4c01f800d0035 0x6e003804f001b) (w 0xdc24081750055 0x6428e80330092 0x15ac01b805c8057 0x5bc018822f041e))) (q (q (w 0x162018c0df09d6 0xac19b80310052 0x360068019004e 0x3e026800f005d) (w 0x6c22080d70019 0x3a006c41100aa 0x34281400f804e 0x360038203000e)) (q (w 0x3400cc007096d 0x17fa013c3370037 0x11a014c535020e 0x5c00782db0076) (w 0x15400d85ef0052 0x12d4006c00d004e 0x17a420b808a8037 0x36006801b000e))))) (q (q (q (q (w 0x1d3c00280070df5 0x1294208801b801a 0x16e200dc0070036 0x16d2013c6c701c2) (w 0x9e00d802701c2 0x9c00681ed0dbd 0x19140d74029800e 0x8403d810305f6)) (q (w 0x175c009802504b2 0x2c22086050b32 0x4419e8417000e 0x36c28a400b886a) (w 0x1b7c0058417000e 0x9c00d8007001a 0x3dc316400b8052 0x4c00287b08027))) (q (q (w 0x34005800585e6 0xe2009c007008a 0x443c48629066e 0x4c00683c504e6) (w 0x1c0bf40218016 0x2c00980210f12 0x182c1f6860c8017 0x1c0944013800e)) (q (w 0x1c008860501f6 0x120c00e84248043 0xf8c22082f30dee 0x76006800b0036) (w 0x74010c4170041 0x6e00d800b001a 0x1600d80050019 0x43419b843500f1)))) (q (q (q (w 0x6e00883e30882 0x4400d81770c2d 0x16005800d000a 0x140108007008a) (w 0x1802002c00b001a 0x16b2005c0050f42 0x17fc2fe800b0f12 0x6e002800d0122)) (q (w 0xa3c01a807d0001 0x18c00f84af0d4a 0x3c1a283430992 0x175417a826504b2) (w 0x193400b84250636 0xf241c9800b0b5a 0x17fc00885f70036 0x342fa80910c02))) (q (q (w 0x1c00285f90b82 0x1c00285f5082e 0x102002c32f0003 0x2e0008365065e) (w 0x104c00387a70c19 0x144208800b8016 0xb4000400b8016 0xcc406a8514801b)) (q (w 0x3420b80070002 0x22c10e400b8016 0x105c003800b0bd2 0x2e003800b0bd2) (w 0x82a006c0070145 0xb4000800d0826 0x1044006c0010086 0x182c27185ae8023)))))))) (q (q (q (q (w 0x40058417000e 0x3404e800d0022 0x104c009400b800e 0x104420e800b05e6) (w 0x182c21080008017 0x10420b80070016 0x2c0008365000a 0x182c1f480ac8003)) (q (w 0x104c002c001000e 0x160028417002a 0xfa400380010185 0x6b43d0400b800e) (w 0x105c00080050c62 0x3600380010c1e 0xe4403583190f41 0x46002800d01c2))) (q (q (w 0x34070846502c1 0x160038011000a 0x1c00084a10c5d 0xc1f48052801b) (w 0x40038005001a 0x6401180568007 0x1400185b70c4e 0xdc01e4003801a)) (q (w 0x3c046812b02aa 0x197c31680170856 0x1c00285b7001a 0x2c30584170002) (w 0xe003800307c6 0x16ec2d786870095 0x1c00080050006 0x5c3d68008800b)))) (q (w 0x5a400280030c62 0x430784170002 0x1df40024001800e 0x10006) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h44 h58 h64 h81 h92 h106 h110 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2721609 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1573,(R Z2911 u116 116),Z4139⟩,⟨(R u12 Z519 12),Z1851,Z3311,(R u12 Z519 12)⟩,⟨Z954,(R Z2217 u123 123),Z3940,Z954⟩,⟨Z1223,(R (R Z2616 u49 49) u59 59),Z4042,Z1223⟩⟩,⟨⟨(R u65 Z115 65),Z1599,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4158⟩,⟨(R u16 (R u12 Z582 12) 16),(R u110 (R u101 Z1933 101) 110),Z3572,(R u16 (R u12 Z582 12) 16)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u110 (R u101 Z2304 101) 110),Z3961,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2661,Z4062,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1704 65) 101),Z3211,Z186⟩,⟨(R Z774 u80 80),Z2023,Z3763,(R Z774 u80 80)⟩,⟨(R u85 Z1106 85),Z2392,Z3987,(R u85 Z1106 85)⟩,⟨(R u12 Z1406 12),Z2802,Z4085,(R u12 Z1406 12)⟩⟩,⟨⟨(R u65 Z441 65),Z1799,Z3294,(R u65 Z441 65)⟩,⟨(R u16 (R u12 Z796 12) 16),(R u121 Z2102 121),Z3880,(R u16 (R u12 Z796 12) 16)⟩,⟨(R u85 Z1168 85),Z2430,(R Z4022 u20 20),(R u85 Z1168 85)⟩,⟨Z1539,Z2856,Z4111,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1584,(R u121 Z2942 121),Z4144⟩,⟨Z551,(R Z1867 u116 116),Z3327,Z551⟩,⟨Z970,(R Z2222 u123 123),Z3945,Z970⟩,⟨(R u121 Z1265 121),Z2639,Z4047,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1636,(R (R (R Z3104 u92 92) u116 116) u122 122),Z4163⟩,⟨Z656,(R u110 (R u101 Z1939 101) 110),Z3652,Z656⟩,⟨(R u85 Z1060 85),(R u110 (R u106 Z2361 106) 110),Z3966,(R u85 Z1060 85)⟩,⟨(R (R Z1364 u25 25) u59 59),(R u101 (R u85 Z2736 85) 101),Z4067,(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨Z290,Z1750,(R (R Z3236 u59 59) u64 64),Z290⟩,⟨(R u16 (R u12 Z782 12) 16),Z2043,Z3791,(R u16 (R u12 Z782 12) 16)⟩,⟨(R u85 Z1110 85),Z2409,Z3999,(R u85 Z1110 85)⟩,⟨(R u85 Z1478 85),Z2811,Z4093,(R u85 Z1478 85)⟩⟩,⟨⟨Z459,Z1809,Z3298,Z459⟩,⟨Z921,(R u110 (R u106 Z2154 106) 110),Z3886,Z921⟩,⟨Z1180,(R Z2486 u80 80),(R Z4027 u20 20),Z1180⟩,⟨Z1543,(R Z2884 u64 64),Z4125,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1588,(R u58 (R u57 Z2947 57) 58),Z4149⟩,⟨Z557,(R u101 Z1889 101),Z3339,Z557⟩,⟨Z982,Z2254,Z3951,Z982⟩,⟨(R u121 Z1277 121),(R (R Z2645 u116 116) u123 123),Z4052,(R u121 Z1277 121)⟩⟩,⟨⟨Z139,(R Z1654 u92 92),(R u121 Z3143 121),Z4167⟩,⟨(R u110 Z707 110),(R u101 Z1987 101),Z3670,(R u110 Z707 110)⟩,⟨(R u85 Z1068 85),(R u110 (R u106 Z2368 106) 110),Z3973,(R u85 Z1068 85)⟩,⟨(R (R Z1390 u92 92) u123 123),Z2778,Z4072,(R (R Z1390 u92 92) u123 123)⟩⟩,⟨⟨Z334,(R u106 Z1755 106),(R Z3258 u123 123),Z334⟩,⟨(R u16 Z787 16),Z2054,Z3830,(R u16 Z787 16)⟩,⟨(R u21 Z1141 21),Z2420,Z4009,(R u21 Z1141 21)⟩,⟨Z1496,Z2838,Z4102,Z1496⟩⟩,⟨⟨Z502,Z1817,Z3302,Z502⟩,⟨Z925,(R (R u106 Z2167 106) u122 122),(R Z3900 u20 20),Z925⟩,⟨Z1214,(R (R Z2588 u116 116) u122 122),(R Z4032 u20 20),Z1214⟩,⟨Z1553,Z2899,Z4131,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1595,(R u58 (R u57 Z2953 57) 58),Z4153⟩,⟨(R Z562 u76 76),(R u101 Z1896 101),Z3517,(R Z562 u76 76)⟩,⟨Z1016,(R u106 Z2261 106),Z3957,Z1016⟩,⟨(R (R Z1336 u92 92) u122 122),Z2653,Z4057,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z173,(R (R Z1658 u80 80) u92 92),Z3158,Z173⟩,⟨Z762,(R u101 Z1998 101),Z3722,Z762⟩,⟨(R u21 Z1080 21),(R u110 Z2379 110),Z3980,(R u21 Z1080 21)⟩,⟨(R u12 Z1397 12),Z2794,Z4077,(R u12 Z1397 12)⟩⟩,⟨⟨(R Z401 u80 80),Z1773,(R Z3263 u123 123),(R Z401 u80 80)⟩,⟨(R u16 Z792 16),Z2063,Z3863,(R u16 Z792 16)⟩,⟨(R u85 Z1157 85),Z2426,(R Z4017 u20 20),(R u85 Z1157 85)⟩,⟨Z1532,Z2849,Z4107,Z1532⟩⟩,⟨⟨(R Z506 u76 76),(R Z1842 u44 44),Z3307,(R Z506 u76 76)⟩,⟨(R Z930 u81 81),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3908,(R Z930 u81 81)⟩,⟨Z1219,(R (R Z2593 u116 116) u122 122),Z4037,Z1219⟩,⟨Z1563,(R Z2907 u116 116),Z4135,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1580,(R u121 Z2939 121),Z4140⟩,⟨(R u12 Z522 12),Z1853,Z3314,(R u12 Z522 12)⟩,⟨Z967,(R Z2219 u123 123),Z3941,Z967⟩,⟨Z1225,(R (R Z2618 u49 49) u59 59),Z4043,Z1225⟩⟩,⟨⟨(R u65 Z116 65),Z1603,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z4159⟩,⟨(R (R u12 Z589 12) u44 44),(R u101 Z1935 101),Z3575,(R (R u12 Z589 12) u44 44)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u110 (R u101 Z2311 101) 110),(R Z3963 u20 20),(R (R Z1040 u92 92) u116 116)⟩,⟨Z1341,Z2664,Z4063,Z1341⟩⟩,⟨⟨(R Z189 u76 76),Z1712,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z189 u76 76)⟩,⟨(R Z775 u80 80),Z2028,Z3784,(R Z775 u80 80)⟩,⟨(R u85 Z1107 85),Z2394,Z3990,(R u85 Z1107 85)⟩,⟨(R u12 Z1410 12),Z2803,Z4086,(R u12 Z1410 12)⟩⟩,⟨⟨(R u65 Z443 65),Z1800,Z3295,(R u65 Z443 65)⟩,⟨(R u16 Z797 16),(R u121 Z2106 121),Z3881,(R u16 Z797 16)⟩,⟨(R u85 Z1169 85),Z2432,(R Z4024 u20 20),(R u85 Z1169 85)⟩,⟨Z1540,Z2859,Z4112,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1585,(R u121 Z2943 121),Z4145⟩,⟨Z554,(R Z1868 u116 116),Z3328,Z554⟩,⟨Z971,(R u106 Z2250 106),Z3946,Z971⟩,⟨(R u121 Z1268 121),(R (R Z2641 u116 116) u123 123),Z4048,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1641,(R u121 Z3132 121),Z4164⟩,⟨(R Z669 u69 69),(R u110 (R u101 Z1940 101) 110),Z3654,(R Z669 u69 69)⟩,⟨(R u85 Z1062 85),(R u110 (R u106 Z2362 106) 110),Z3968,(R u85 Z1062 85)⟩,⟨(R (R Z1365 u25 25) u59 59),(R u101 (R u85 Z2742 85) 101),Z4069,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R Z296 u69 69),(R u106 Z1752 106),Z3246,(R Z296 u69 69)⟩,⟨(R u16 (R u12 Z783 12) 16),Z2045,Z3810,(R u16 (R u12 Z783 12) 16)⟩,⟨(R u85 Z1111 85),Z2413,Z4001,(R u85 Z1111 85)⟩,⟨(R u85 Z1481 85),Z2815,Z4096,(R u85 Z1481 85)⟩⟩,⟨⟨Z491,Z1811,Z3299,Z491⟩,⟨Z922,(R u110 (R u106 Z2156 106) 110),Z3896,Z922⟩,⟨Z1182,(R u121 Z2516 121),(R Z4029 u20 20),Z1182⟩,⟨Z1544,Z2887,Z4128,Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1589,(R u58 (R u57 Z2948 57) 58),Z4150⟩,⟨Z558,(R u101 Z1890 101),Z3341,Z558⟩,⟨(R Z983 u81 81),Z2255,Z3952,(R Z983 u81 81)⟩,⟨(R u121 Z1280 121),Z2648,Z4053,(R u121 Z1280 121)⟩⟩,⟨⟨Z141,(R (R Z1655 u80 80) u92 92),(R u121 Z3144 121),Z141⟩,⟨(R u110 Z715 110),(R u101 Z1995 101),Z3716,(R u110 Z715 110)⟩,⟨(R u85 Z1073 85),(R u110 (R u106 Z2372 106) 110),Z3974,(R u85 Z1073 85)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2790,Z4074,(R (R Z1391 u92 92) u123 123)⟩⟩,⟨⟨Z335,(R u106 Z1758 106),(R Z3259 u123 123),Z335⟩,⟨(R u16 (R u12 Z788 12) 16),Z2056,Z3858,(R u16 (R u12 Z788 12) 16)⟩,⟨(R u21 Z1143 21),Z2421,Z4011,(R u21 Z1143 21)⟩,⟨Z1527,Z2839,Z4104,Z1527⟩⟩,⟨⟨(R u106 Z503 106),Z1818,Z3303,(R u106 Z503 106)⟩,⟨Z926,Z2170,Z3902,Z926⟩,⟨Z1215,(R (R Z2589 u116 116) u122 122),(R Z4033 u20 20),Z1215⟩,⟨Z1559,Z2900,Z4132,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1596,(R u58 (R u57 Z2955 57) 58),Z4154⟩,⟨(R Z563 u76 76),(R u101 Z1898 101),Z3519,(R Z563 u76 76)⟩,⟨(R Z1036 u92 92),(R u106 Z2263 106),Z3958,(R Z1036 u92 92)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2655,Z4058,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z177,(R u101 (R u65 Z1692 65) 101),Z3193,Z177⟩,⟨Z767,(R u101 Z2000 101),Z3724,Z767⟩,⟨(R u85 Z1103 85),Z2382,(R Z3981 u20 20),(R u85 Z1103 85)⟩,⟨(R u12 Z1400 12),Z2795,Z4078,(R u12 Z1400 12)⟩⟩,⟨⟨(R Z403 u80 80),Z1796,Z3291,(R Z403 u80 80)⟩,⟨(R u16 Z793 16),(R u121 (R u106 Z2093 106) 121),Z3864,(R u16 Z793 16)⟩,⟨(R u85 Z1159 85),Z2427,(R Z4018 u20 20),(R u85 Z1159 85)⟩,⟨Z1533,Z2850,Z4108,Z1533⟩⟩,⟨⟨Z512,(R Z1843 u44 44),Z3308,Z512⟩,⟨(R Z932 u81 81),(R (R Z2195 u44 44) u59 59),Z3909,(R Z932 u81 81)⟩,⟨Z1220,Z2594,Z4038,Z1220⟩,⟨Z1566,(R Z2908 u116 116),Z4136,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1582,(R u121 Z2940 121),Z4141⟩,⟨Z531,(R Z1865 u116 116),Z3315,Z531⟩,⟨Z968,(R Z2220 u123 123),(R Z3943 u20 20),Z968⟩,⟨Z1226,(R Z2619 u59 59),Z4045,Z1226⟩⟩,⟨⟨(R u65 Z117 65),Z1606,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4161⟩,⟨Z645,(R u110 (R u101 Z1936 101) 110),Z3578,Z645⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z2317 101),Z3964,(R (R Z1041 u92 92) u116 116)⟩,⟨Z1346,(R u37 (R u21 Z2710 21) 37),Z4064,Z1346⟩⟩,⟨⟨Z285,Z1728,(R (R (R Z3233 u59 59) u61 61) u64 64),Z285⟩,⟨(R u16 (R u12 Z778 12) 16),Z2029,Z3787,(R u16 (R u12 Z778 12) 16)⟩,⟨(R u85 Z1108 85),Z2399,Z3993,(R u85 Z1108 85)⟩,⟨(R u12 Z1413 12),Z2804,Z4088,(R u12 Z1413 12)⟩⟩,⟨⟨(R u65 Z447 65),Z1801,Z3296,(R u65 Z447 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u110 (R u106 Z2150 106) 110),Z3883,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1170 85),Z2435,(R Z4025 u20 20),(R u85 Z1170 85)⟩,⟨Z1541,(R Z2880 u64 64),Z4113,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1586,(R u121 Z2944 121),Z4146⟩,⟨Z555,(R Z1870 u116 116),Z3333,Z555⟩,⟨Z972,(R u106 Z2251 106),Z3948,Z972⟩,⟨(R u121 Z1271 121),(R (R Z2642 u116 116) u123 123),Z4049,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z129 65),Z1647,(R u121 Z3137 121),Z4165⟩,⟨(R Z670 u69 69),(R u101 Z1985 101),Z3656,(R Z670 u69 69)⟩,⟨(R u85 Z1064 85),(R u110 (R u106 Z2366 106) 110),Z3969,(R u85 Z1064 85)⟩,⟨Z1384,(R u101 (R u85 Z2745 85) 101),Z4070,Z1384⟩⟩,⟨⟨(R Z298 u69 69),(R u106 Z1753 106),Z3247,(R Z298 u69 69)⟩,⟨(R u16 (R u12 Z784 12) 16),Z2047,Z3826,(R u16 (R u12 Z784 12) 16)⟩,⟨(R u21 Z1131 21),Z2414,Z4003,(R u21 Z1131 21)⟩,⟨(R u85 Z1482 85),Z2824,Z4098,(R u85 Z1482 85)⟩⟩,⟨⟨(R u106 Z492 106),Z1813,Z3300,(R u106 Z492 106)⟩,⟨Z923,(R u106 Z2158 106),Z3897,Z923⟩,⟨(R Z1203 u20 20),(R Z2537 u81 81),(R Z4030 u20 20),(R Z1203 u20 20)⟩,⟨Z1545,Z2889,Z4129,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1591,(R u58 (R u57 Z2950 57) 58),Z4151⟩,⟨(R Z560 u76 76),(R u101 Z1894 101),Z3436,(R Z560 u76 76)⟩,⟨(R Z985 u81 81),Z2257,Z3953,(R Z985 u81 81)⟩,⟨Z1288,Z2649,Z4055,Z1288⟩⟩,⟨⟨(R u12 Z156 12),(R Z1656 u80 80),(R u121 Z3150 121),(R u12 Z156 12)⟩,⟨(R u110 Z717 110),(R u101 Z1996 101),Z3719,(R u110 Z717 110)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u110 (R u106 Z2373 106) 110),Z3978,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2791,Z4075,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R Z347 u69 69),Z1761,(R Z3260 u123 123),(R Z347 u69 69)⟩,⟨(R u16 (R u12 Z789 12) 16),Z2058,Z3861,(R u16 (R u12 Z789 12) 16)⟩,⟨Z1154,Z2424,Z4013,Z1154⟩,⟨Z1529,Z2840,Z4105,Z1529⟩⟩,⟨⟨(R u106 Z504 106),(R Z1839 u44 44),Z3305,(R u106 Z504 106)⟩,⟨Z927,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3903,Z927⟩,⟨Z1216,(R (R Z2591 u116 116) u122 122),Z4034,Z1216⟩,⟨Z1560,Z2901,Z4133,Z1560⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1597,Z3052,Z4155⟩,⟨(R u16 (R u12 Z570 12) 16),(R u101 (R Z1904 u69 69) 101),Z3540,(R u16 (R u12 Z570 12) 16)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2266,Z3959,(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2658,Z4060,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z179,(R u101 (R u65 Z1698 65) 101),(R u110 Z3204 110),Z179⟩,⟨(R Z771 u80 80),Z2009,Z3758,(R Z771 u80 80)⟩,⟨(R u85 Z1104 85),Z2388,Z3983,(R u85 Z1104 85)⟩,⟨Z1401,Z2796,Z4080,Z1401⟩⟩,⟨⟨(R Z404 u80 80),Z1797,Z3292,(R Z404 u80 80)⟩,⟨(R u16 (R u12 Z794 12) 16),(R u121 (R u106 Z2096 106) 121),Z3866,(R u16 (R u12 Z794 12) 16)⟩,⟨(R u85 Z1166 85),Z2428,(R Z4019 u20 20),(R u85 Z1166 85)⟩,⟨Z1537,Z2852,Z4109,Z1537⟩⟩,⟨⟨(R u12 Z516 12),(R Z1844 u44 44),Z3309,(R u12 Z516 12)⟩,⟨(R Z934 u81 81),Z2205,Z3915,(R Z934 u81 81)⟩,⟨Z1221,Z2613,Z4040,Z1221⟩,⟨Z1571,Z2909,Z4137,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1583,(R u121 Z2941 121),Z4143⟩,⟨Z550,Z1866,Z3316,Z550⟩,⟨Z969,(R Z2221 u123 123),Z3944,Z969⟩,⟨Z1227,Z2636,Z4046,Z1227⟩⟩,⟨⟨(R u65 Z118 65),Z1634,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z4162⟩,⟨Z647,(R u101 Z1937 101),Z3579,Z647⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u106 Z2356 106) 110),Z3965,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1363 u25 25) u59 59),(R u37 (R u21 Z2716 21) 37),Z4066,(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨Z287,(R u106 Z1749 106),(R (R (R Z3234 u59 59) u61 61) u64 64),Z287⟩,⟨(R u16 Z781 16),Z2030,Z3789,(R u16 Z781 16)⟩,⟨(R u85 Z1109 85),Z2401,Z3997,(R u85 Z1109 85)⟩,⟨(R u85 Z1475 85),Z2806,Z4090,(R u85 Z1475 85)⟩⟩,⟨⟨Z455,Z1808,Z3297,Z455⟩,⟨Z920,(R u106 Z2152 106),Z3885,Z920⟩,⟨(R u85 Z1171 85),(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z4026 u20 20),(R u85 Z1171 85)⟩,⟨Z1542,(R Z2881 u64 64),Z4124,Z1542⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1587,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4147⟩,⟨Z556,(R u37 (R Z1888 u5 5) 37),Z3337,Z556⟩,⟨Z980,(R u106 Z2252 106),Z3949,Z980⟩,⟨(R u121 Z1274 121),(R (R Z2644 u116 116) u123 123),Z4050,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1653 u80 80) u92 92),(R u121 Z3138 121),Z4166⟩,⟨(R u110 Z706 110),(R u101 Z1986 101),Z3658,(R u110 Z706 110)⟩,⟨(R u85 Z1066 85),(R u110 (R u106 Z2367 106) 110),Z3972,(R u85 Z1066 85)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u101 (R u85 Z2746 85) 101),Z4071,(R (R Z1389 u92 92) u123 123)⟩⟩,⟨⟨Z331,Z1754,Z3252,Z331⟩,⟨(R u16 Z786 16),Z2049,Z3829,(R u16 Z786 16)⟩,⟨(R u21 Z1133 21),Z2415,Z4006,(R u21 Z1133 21)⟩,⟨(R u85 Z1488 85),Z2837,Z4100,(R u85 Z1488 85)⟩⟩,⟨⟨(R u106 Z495 106),Z1814,Z3301,(R u106 Z495 106)⟩,⟨Z924,(R u110 (R u106 Z2161 106) 110),Z3898,Z924⟩,⟨Z1213,Z2541,(R Z4031 u20 20),Z1213⟩,⟨Z1550,Z2894,Z4130,Z1550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1592,(R u58 (R u57 Z2951 57) 58),Z4152⟩,⟨(R Z561 u76 76),(R u101 Z1895 101),Z3439,(R Z561 u76 76)⟩,⟨(R Z988 u81 81),(R u106 Z2260 106),Z3954,(R Z988 u81 81)⟩,⟨Z1331,Z2652,Z4056,Z1331⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z1657 u80 80) u92 92),Z3155,(R u12 Z159 12)⟩,⟨(R Z718 u80 80),(R u101 Z1997 101),Z3721,(R Z718 u80 80)⟩,⟨Z1076,(R u110 (R u106 Z2374 106) 110),Z3979,Z1076⟩,⟨(R Z1393 u123 123),Z2792,Z4076,(R Z1393 u123 123)⟩⟩,⟨⟨(R Z400 u80 80),Z1765,(R Z3262 u123 123),(R Z400 u80 80)⟩,⟨(R u16 (R u12 Z790 12) 16),Z2062,Z3862,(R u16 (R u12 Z790 12) 16)⟩,⟨(R u85 Z1156 85),Z2425,Z4015,(R u85 Z1156 85)⟩,⟨Z1530,Z2841,Z4106,Z1530⟩⟩,⟨⟨(R u106 Z505 106),(R Z1840 u44 44),Z3306,(R u106 Z505 106)⟩,⟨Z929,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3905,Z929⟩,⟨Z1217,(R Z2592 u122 122),Z4035,Z1217⟩,⟨Z1562,(R Z2906 u116 116),Z4134,Z1562⟩⟩⟩,⟨⟨⟨Z88,Z1598,(R (R (R Z3077 u44 44) u59 59) u64 64),Z4157⟩,⟨(R u16 (R u12 Z571 12) 16),(R u37 Z1911 37),Z3546,(R u16 (R u12 Z571 12) 16)⟩,⟨(R Z1038 u116 116),(R Z2274 u76 76),Z3960,(R Z1038 u116 116)⟩,⟨(R Z1339 u122 122),Z2659,Z4061,(R Z1339 u122 122)⟩⟩,⟨⟨Z183,(R u101 (R u65 Z1703 65) 101),(R Z3206 u122 122),Z183⟩,⟨(R Z772 u80 80),Z2011,Z3762,(R Z772 u80 80)⟩,⟨(R u85 Z1105 85),Z2389,Z3985,(R u85 Z1105 85)⟩,⟨(R u12 Z1404 12),Z2797,Z4084,(R u12 Z1404 12)⟩⟩,⟨⟨(R u65 Z434 65),Z1798,Z3293,(R u65 Z434 65)⟩,⟨(R u16 (R u12 Z795 12) 16),(R u121 (R u106 Z2100 106) 121),Z3868,(R u16 (R u12 Z795 12) 16)⟩,⟨(R u85 Z1167 85),Z2429,(R Z4021 u20 20),(R u85 Z1167 85)⟩,⟨Z1538,Z2855,Z4110,Z1538⟩⟩,⟨⟨(R u12 Z518 12),Z1848,Z3310,(R u12 Z518 12)⟩,⟨Z936,Z2214,Z3916,Z936⟩,⟨Z1222,(R (R Z2615 u49 49) u59 59),Z4041,Z1222⟩,⟨Z1572,(R Z2910 u116 116),Z4138,Z1572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
