import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s1725069 : Store4 := (node (node (node (node (node (lf 155655) (lf 139101174472891) (lf 16175194287) (lf 155655)) (node (lf 1220629) (lf 1646665) (lf 141304224751857) (lf 1220629)) (node (lf 86441664234464075638292494) (lf 14295916691) (lf 3375457) (lf 86441664234464075638292494)) (node (lf 7449600047) (lf 52232909938719) (lf 136353669906516) (lf 7449600047))) (node (node (lf 1006706695) (lf 35738356211759) (lf 2056371) (lf 1006706695)) (node (lf 117108525670533) (lf 1794255) (lf 3178761) (lf 117108525670533)) (node (lf 35736342732817) (lf 188022797295638) (lf 3408249) (lf 35736342732817)) (node (lf 132503030833297) (lf 1062977070778040484) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 84122371432583) (lf 1441187619047604256) (lf 17249018089) (lf 84122371432583)) (node (lf 87421443301523) (lf 6375989319) (lf 3227943) (lf 87421443301523)) (node (lf 125906229436549) (lf 136903762043081) (lf 85772107743256) (lf 125906229436549)) (node (lf 1499191) (lf 62129454227529) (lf 1499191) (lf 1499191))) (node (node (lf 1187857) (lf 1630279) (lf 139105000063164) (lf 1187857)) (node (lf 10805780629) (lf 62128917192721) (lf 3424585) (lf 10805780629)) (node (lf 1532079) (lf 137453652033690) (lf 1572928) (lf 1532079)) (node (lf 136352328237208) (lf 139104396091621) (lf 136352328237208) (lf 136352328237208)))) (node (node (node (lf 1204359) (lf 139101174472885) (lf 1080995317645164718) (lf 1204359)) (node (lf 15944596496389) (lf 12101424440460528091144) (lf 141303956250849) (lf 15944596496389)) (node (lf 105014166282395) (lf 981902380739747986) (lf 3490145) (lf 105014166282395)) (node (lf 16040452263) (lf 1585320401457348640) (lf 125359358771296) (lf 16040452263))) (node (node (lf 10134560903) (lf 12953575599) (lf 1024121) (lf 10134560903)) (node (lf 1237015) (lf 5436448781) (lf 3277077) (lf 1237015)) (node (lf 53330676293657) (lf 118211661586583) (lf 3506553) (lf 53330676293657)) (node (lf 12148170899) (lf 1612345848116068390) (lf 12148170899) (lf 12148170899))) (node (node (lf 110511187435657) (lf 55530236715013) (lf 2072827) (lf 110511187435657)) (node (lf 100615985488019) (lf 16040714439) (lf 3326251) (lf 100615985488019)) (node (lf 56628540203047) (lf 123709622493337) (lf 138548666662936) (lf 56628540203047)) (node (lf 1396149973036613654) (lf 136904835916005) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 7674638256168252850316) (lf 56630687883271) (lf 17181917422) (lf 7674638256168252850316)) (node (lf 120407194837147) (lf 123709085573265) (lf 3195211) (lf 120407194837147)) (node (lf 12685025453) (lf 53332555767885) (lf 1835104) (lf 12685025453)) (node (lf 12685107355) (lf 139104396091565) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 139100905971885) (lf 13577312605488510992432) (lf 4630585349)) (node (lf 83418980840616371454885892) (lf 119310502125765) (lf 3227907) (lf 83418980840616371454885892)) (node (lf 855771900802187406) (lf 118761551708356) (lf 3457383) (lf 855771900802187406)) (node (lf 8781505959783715618958) (lf 123709555343520) (lf 138555109113976) (lf 8781505959783715618958))) (node (node (lf 13355901063) (lf 105015642808479) (lf 1024101) (lf 13355901063)) (node (lf 17044108140551) (lf 15906513101) (lf 3473689) (lf 17044108140551)) (node (lf 123705863954589) (lf 118761685827734) (lf 3391869) (lf 123705863954589)) (node (lf 1482805) (lf 1071984270166999206) (lf 1482805) (lf 1482805))) (node (node (lf 95118293082253) (lf 125908377215173) (lf 2056379) (lf 95118293082253)) (node (lf 118209782145159) (lf 53331750412361) (lf 3522871) (lf 118209782145159)) (node (lf 127005875364007) (lf 136904298930377) (lf 123155772080156) (lf 127005875364007)) (node (lf 16711606453) (lf 136904835915977) (lf 16711606453) (lf 16711606453))) (node (node (lf 10134659219) (lf 118210990497927) (lf 16779165886) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 132506252353741) (lf 3342667) (lf 85837127663781805736280076)) (node (lf 12684992653) (lf 53332555702301) (lf 2031736) (lf 12684992653)) (node (lf 1548349) (lf 1135039063399170220) (lf 1548349) (lf 1548349)))) (node (node (node (lf 13221601413) (lf 9298023808194401697964) (lf 132507057856721) (lf 13221601413)) (node (lf 117110136283283) (lf 8560262142083443753096) (lf 3326211) (lf 117110136283283)) (node (lf 53328528793625) (lf 118761551593620) (lf 3457393) (lf 53328528793625)) (node (lf 35737416605713) (lf 1876069) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 40133852209159) (lf 7084410014100092207262) (lf 827445) (lf 40133852209159)) (node (lf 47832447000599) (lf 1695823) (lf 3522845) (lf 47832447000599)) (node (lf 88521223381137) (lf 136903762043093) (lf 86871082516496) (lf 88521223381137)) (node (lf 12685058213) (lf 57731273498697) (lf 12685058213) (lf 12685058213))) (node (node (lf 9961593105863934074886) (lf 125907840311429) (lf 139105067180221) (lf 9961593105863934074886)) (node (lf 1261025489527685140) (lf 53331750395921) (lf 3506497) (lf 1261025489527685140)) (node (lf 126456052375686) (lf 1794139) (lf 123155906297886) (lf 126456052375686)) (node (lf 16711688345) (lf 1941613) (lf 16711688345) (lf 16711688345))) (node (node (lf 14161207443) (lf 127008023044231) (lf 17249050817) (lf 14161207443)) (node (lf 720662262378037388) (lf 8855446076609906966728) (lf 3539287) (lf 720662262378037388)) (node (lf 4228259887) (lf 53332690034719) (lf 138551351017536) (lf 4228259887)) (node (lf 68723839311925) (lf 16175194343) (lf 68723839311925) (lf 68723839311925))))) (node (node (node (node (lf 141838207991812) (lf 103916399665309) (lf 16040911055) (lf 141838207991812)) (node (lf 15944596496403) (lf 44535120437257) (lf 141304224751841) (lf 15944596496403)) (node (lf 86441664369572614550798358) (lf 14698602707) (lf 3408225) (lf 86441664369572614550798358)) (node (lf 91277957943850287122137102) (lf 12913148743045081579550) (lf 138552693194836) (lf 91277957943850287122137102))) (node (node (lf 2617319431) (lf 35738356211743) (lf 1859795) (lf 2617319431)) (node (lf 117110136348821) (lf 14631420108) (lf 3178765) (lf 117110136348821)) (node (lf 53330676293661) (lf 188022327394326) (lf 3424633) (lf 53330676293661)) (node (lf 1080969475564880044) (lf 1044961022799544484) (lf 1080969475564880044) (lf 1080969475564880044))) (node (node (lf 110510650499207) (lf 1441187618913386528) (lf 17249018073) (lf 110510650499207)) (node (lf 87421443301511) (lf 7449862223) (lf 3309863) (lf 87421443301511)) (node (lf 98967590576260) (lf 136903762043033) (lf 1245208) (lf 98967590576260)) (node (lf 1396149973036613654) (lf 66527500738633) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 44533509398537) (lf 47834058006599) (lf 140754468831420) (lf 44533509398537)) (node (lf 7969714099905612644488) (lf 123709085573321) (lf 3457353) (lf 7969714099905612644488)) (node (lf 12483674284) (lf 53332555817045) (lf 1638472) (lf 12483674284)) (node (lf 4228358203) (lf 132507057823949) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 9798992004) (lf 139101174472877) (lf 1974385) (lf 9798992004)) (node (lf 29139004497941) (lf 12101532526851584983048) (lf 3162371) (lf 29139004497941)) (node (lf 88521357582479) (lf 1744981) (lf 3514795) (lf 88521357582479)) (node (lf 12819226767) (lf 1585320401457250336) (lf 136354475212896) (lf 12819226767))) (node (node (lf 11208302727) (lf 105015911309471) (lf 991333) (lf 11208302727)) (node (lf 17044108140563) (lf 6241755205) (lf 3375385) (lf 17044108140563)) (node (lf 53330676293649) (lf 118761685926086) (lf 3539321) (lf 53330676293649)) (node (lf 12550856883) (lf 131407277777095) (lf 12550856883) (lf 12550856883))) (node (node (lf 900803497552822404) (lf 11953940565911115702276) (lf 16980599003) (lf 900803497552822404)) (node (lf 118209782145171) (lf 16040714383) (lf 3522863) (lf 118209782145171)) (node (lf 1324087980348203014) (lf 136903762026697) (lf 86871887822876) (lf 1324087980348203014)) (node (lf 12819292327) (lf 128108608659657) (lf 12819292327) (lf 12819292327))) (node (node (lf 7674638256168252850312) (lf 118211393167559) (lf 140754267521214) (lf 7674638256168252850312)) (node (lf 837756402579759250) (lf 132505178595473) (lf 3244363) (lf 837756402579759250)) (node (lf 15906250925) (lf 68725987057749) (lf 1867876) (lf 15906250925)) (node (lf 16845873339) (lf 139104127590605) (lf 16845873339) (lf 16845873339)))) (node (node (node (lf 4630683653) (lf 139100905971869) (lf 13577312605488510795824) (lf 4630683653)) (node (lf 86321931657363) (lf 8560262142083443769540) (lf 3252619) (lf 86321931657363)) (node (lf 855771900802154638) (lf 118761551708308) (lf 3309933) (lf 855771900802154638)) (node (lf 1450033) (lf 140752589619360) (lf 1450033) (lf 1450033))) (node (node (lf 13356032135) (lf 12819292335) (lf 1024085) (lf 13356032135)) (node (lf 30238650343447) (lf 15906480325) (lf 3490073) (lf 30238650343447)) (node (lf 88521357598865) (lf 118211594469526) (lf 3416479) (lf 88521357598865)) (node (lf 12148170917) (lf 1044962122311188646) (lf 12148170917) (lf 12148170917))) (node (node (lf 112710479126669) (lf 117111478853765) (lf 16846119099) (lf 112710479126669)) (node (lf 6715326495144419672198) (lf 62128917192783) (lf 3350935) (lf 6715326495144419672198)) (node (lf 127005338427527) (lf 136903761928345) (lf 131951865233436) (lf 127005338427527)) (node (lf 16711606425) (lf 136905372803301) (lf 16711606425) (lf 16711606425))) (node (node (lf 10403094675) (lf 127007083520135) (lf 17249050873) (lf 10403094675)) (node (lf 85837127663781805736230924) (lf 123709085556881) (lf 3391829) (lf 85837127663781805736230924)) (node (lf 15906349229) (lf 68725987057693) (lf 2064508) (lf 15906349229)) (node (lf 35738222026781) (lf 1957999) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 13221666949) (lf 1564735) (lf 9445818464106941382832) (lf 13221666949)) (node (lf 117108525703317) (lf 181425459019852) (lf 3350935) (lf 117108525703317)) (node (lf 53330676293663) (lf 1761367) (lf 3482023) (lf 53330676293663)) (node (lf 62126769446957) (lf 130307766132933) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 40133852209157) (lf 1581121) (lf 696373) (lf 40133852209157)) (node (lf 47832446984211) (lf 5436465223) (lf 3490079) (lf 47832446984211)) (node (lf 123705863938201) (lf 119311441764505) (lf 1179664) (lf 123705863938201)) (node (lf 12685058197) (lf 66528037642343) (lf 12685058197) (lf 12685058197))) (node (node (lf 87420906365063) (lf 125908377182341) (lf 140754468946156) (lf 87420906365063)) (node (lf 1261021641035644936) (lf 62128917192777) (lf 3522881) (lf 1261021641035644936)) (node (lf 163831125229612) (lf 6376104027) (lf 131951999451166) (lf 163831125229612)) (node (lf 105565331554456) (lf 68727060930637) (lf 105565331554456) (lf 105565331554456))) (node (node (lf 12013756563) (lf 963883583378350214) (lf 17249018097) (lf 12013756563)) (node (lf 846764701413228692) (lf 8855378520966094717072) (lf 3277149) (lf 846764701413228692)) (node (lf 3288719375) (lf 53332690001999) (lf 117661971955796) (lf 3288719375)) (node (lf 35738221912093) (lf 132507192058063) (lf 35738221912093) (lf 35738221912093))))) (node (node (node (node (lf 1106053) (lf 139100906021045) (lf 16040911023) (lf 1106053)) (node (lf 29138736029715) (lf 57729259970569) (lf 141304224751809) (lf 29138736029715)) (node (lf 86441664369572614550765582) (lf 14430134419) (lf 3440993) (lf 86441664369572614550765582)) (node (lf 16040468655) (lf 1843297) (lf 125358687682646) (lf 16040468655))) (node (node (lf 4764803079) (lf 35738356146207) (lf 1728691) (lf 4764803079)) (node (lf 117110136283269) (lf 1679437) (lf 3211535) (lf 117110136283269)) (node (lf 35736342700049) (lf 1540282755446259734) (lf 3449251) (lf 35736342700049)) (node (lf 12282405043) (lf 1892455) (lf 12282405043) (lf 12282405043))) (node (node (lf 110511187370119) (lf 1613893) (lf 16712016089) (lf 110511187370119)) (node (lf 100615985504407) (lf 16040730831) (lf 3244331) (lf 100615985504407)) (node (lf 125355869642884) (lf 123709622493385) (lf 105563317338136) (lf 125355869642884)) (node (lf 170428463505430) (lf 66528037642313) (lf 170428463505430) (lf 170428463505430))) (node (node (lf 6493974569610265067656) (lf 56630687899719) (lf 17249034479) (lf 6493974569610265067656)) (node (lf 87421711769747) (lf 114912858284177) (lf 3490121) (lf 87421711769747)) (node (lf 1417261) (lf 68725987057755) (lf 1736788) (lf 1417261)) (node (lf 4228341787) (lf 132507057823917) (lf 4228341787) (lf 4228341787)))) (node (node (node (lf 872488965) (lf 139101174472861) (lf 62129722499121) (lf 872488965)) (node (lf 46731190542357) (lf 12101532530700077023240) (lf 3187075) (lf 46731190542357)) (node (lf 720663361889681550) (lf 1531274456545656852) (lf 3539297) (lf 720663361889681550)) (node (lf 16040583343) (lf 1585320401323032608) (lf 138553766936676) (lf 16040583343))) (node (node (lf 13355786375) (lf 12819325111) (lf 991317) (lf 13355786375)) (node (lf 30238247673875) (lf 7315628109) (lf 3408153) (lf 30238247673875)) (node (lf 88521357631641) (lf 118761685926038) (lf 3187075) (lf 88521357631641)) (node (lf 12282388627) (lf 131407143297191) (lf 12282388627) (lf 12282388627))) (node (node (lf 9887797121270329483268) (lf 117111747322053) (lf 16980598971) (lf 9887797121270329483268)) (node (lf 100615985488007) (lf 1071971074416623758) (lf 3359031) (lf 100615985488007)) (node (lf 1324114368627269638) (lf 119311307448473) (lf 1277980) (lf 1324114368627269638)) (node (lf 12819292311) (lf 136905372803303) (lf 12819292311) (lf 12819292311))) (node (node (lf 7674638256168252833928) (lf 127007486189767) (lf 17181917374) (lf 7674638256168252833928)) (node (lf 1286173) (lf 123709085556937) (lf 3260747) (lf 1286173)) (node (lf 12684992677) (lf 53332555767837) (lf 1884262) (lf 12684992677)) (node (lf 12550824091) (lf 139104127590573) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 9463472261) (lf 139100905906333) (lf 13577312605488242360368) (lf 9463472261)) (node (lf 117108257235091) (lf 7969930299079227113608) (lf 3260675) (lf 117108257235091)) (node (lf 1318945) (lf 972894631594852500) (lf 3285391) (lf 1318945)) (node (lf 35737416622097) (lf 1153045214162190496) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 7305658333200028598407) (lf 12819292319) (lf 1024053) (lf 7305658333200028598407)) (node (lf 47830836387863) (lf 15906480269) (lf 3522841) (lf 47830836387863)) (node (lf 123705863954585) (lf 123709622509781) (lf 3383707) (lf 123705863954585)) (node (lf 12148170901) (lf 1071983720075411622) (lf 12148170901) (lf 12148170901))) (node (node (lf 112711552966797) (lf 125907571875973) (lf 2072701) (lf 112711552966797)) (node (lf 1253401) (lf 53331750395977) (lf 3375425) (lf 1253401)) (node (lf 127005875298439) (lf 8265118743802991411352) (lf 1294366) (lf 127005875298439)) (node (lf 16711688373) (lf 136904835899593) (lf 16711688373) (lf 16711688373))) (node (node (lf 14161191059) (lf 127008023109831) (lf 17249050865) (lf 14161191059)) (node (lf 88521223397525) (lf 132506252353737) (lf 3359063) (lf 88521223397525)) (node (lf 15906218125) (lf 105181121517887267174711324) (lf 123158187999296) (lf 15906218125)) (node (lf 68723839311931) (lf 62129856897103) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 13221798021) (lf 35738356244535) (lf 2056419) (lf 13221798021)) (node (lf 117108257235077) (lf 1695949) (lf 3547567) (lf 117108257235077)) (node (lf 35736342732825) (lf 52232641372183) (lf 3252619) (lf 35736342732825)) (node (lf 62126769446929) (lf 130307497435301) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 40133852274697) (lf 1441187619047702576) (lf 2039929) (lf 40133852274697)) (node (lf 47832447049751) (lf 6376005711) (lf 3522847) (lf 47832447049751)) (node (lf 123705863938193) (lf 123709622509769) (lf 105562780467216) (lf 123705863938193)) (node (lf 12148056213) (lf 62129454243913) (lf 12148056213) (lf 12148056213))) (node (node (lf 96217938927759) (lf 954875284611965060) (lf 1153060609606910140) (lf 96217938927759)) (node (lf 1261025489527685128) (lf 53331750363153) (lf 3547567) (lf 1261025489527685128)) (node (lf 1433773) (lf 14698569883) (lf 1474612) (lf 1433773)) (node (lf 136352328237236) (lf 68727060930605) (lf 136352328237236) (lf 136352328237236))) (node (node (lf 14161240211) (lf 1035941177416278150) (lf 17249018081) (lf 14161240211)) (node (lf 846763051944411276) (lf 14430150867) (lf 3211615) (lf 846763051944411276)) (node (lf 4228243495) (lf 53332690001951) (lf 123159530176596) (lf 4228243495)) (node (lf 68723839311917) (lf 132507192058031) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 1204357) (lf 139100906021021) (lf 131407143362735) (lf 1204357)) (node (lf 46730922074131) (lf 12101532530700077023300) (lf 141304224555201) (lf 46730922074131)) (node (lf 88521357615255) (lf 14698569875) (lf 3473761) (lf 88521357615255)) (node (lf 12819226791) (lf 53332690051153) (lf 136353804124246) (lf 12819226791))) (node (node (lf 2617434119) (lf 12953575611) (lf 137454121795762) (lf 2617434119)) (node (lf 6641530511650192507012) (lf 6241787981) (lf 3326223) (lf 6641530511650192507012)) (node (lf 53328528744465) (lf 119311441649815) (lf 3473785) (lf 53328528744465)) (node (lf 12550840499) (lf 1612349146718330950) (lf 12550840499) (lf 12550840499))) (node (node (lf 110510650499205) (lf 55531042054213) (lf 140754200363224) (lf 110510650499205)) (node (lf 118207768879239) (lf 14027448463) (lf 3309867) (lf 118207768879239)) (node (lf 30239724199943) (lf 136904298930389) (lf 125354526933016) (lf 30239724199943)) (node (lf 170427993604118) (lf 132506789404901) (lf 170427993604118) (lf 170427993604118))) (node (node (lf 7674638247921714299016) (lf 56630687948871) (lf 16846282943) (lf 7674638247921714299016)) (node (lf 102815008792731) (lf 132506252353743) (lf 3162443) (lf 102815008792731)) (node (lf 7315267629) (lf 53332555816989) (lf 1753174) (lf 7315267629)) (node (lf 12819341499) (lf 139104396091597) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 1409359877) (lf 103915996946589) (lf 13577312605488510992464) (lf 1409359877)) (node (lf 46730922074117) (lf 12101532530700077006856) (lf 3195139) (lf 46730922074117)) (node (lf 855771900802187414) (lf 117112149942421) (lf 3359079) (lf 855771900802187414)) (node (lf 16040452239) (lf 140752589619408) (lf 138554572243056) (lf 16040452239))) (node (node (lf 11208417415) (lf 12819325087) (lf 991285) (lf 11208417415)) (node (lf 47830433718291) (lf 14027432133) (lf 3424537) (lf 47830433718291)) (node (lf 88521357631633) (lf 972895731106496662) (lf 3219847) (lf 88521357631633)) (node (lf 837769598330101906) (lf 1071984270166999238) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 86321394720901) (lf 125907840344261) (lf 2056411) (lf 86321394720901)) (node (lf 118208171532423) (lf 1712209) (lf 3506487) (lf 118208171532423)) (node (lf 100617059360903) (lf 136903762026649) (lf 105563585773596) (lf 100617059360903)) (node (lf 855784546461073558) (lf 132506789404873) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 1812111379) (lf 127008023060679) (lf 17181819070) (lf 1812111379)) (node (lf 85835946946058649289785356) (lf 114912724066449) (lf 3293515) (lf 85835946946058649289785356)) (node (lf 15906218149) (lf 68725987057741) (lf 1966192) (lf 15906218149)) (node (lf 9224227824150620029082) (lf 1080994217999302828) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 13221568645) (lf 7084401006900703232156) (lf 13577312604388730732592) (lf 13221568645)) (node (lf 117108525670547) (lf 8560262142083443769480) (lf 3293443) (lf 117108525670547)) (node (lf 35736342749209) (lf 117112082825364) (lf 3375473) (lf 35736342749209)) (node (lf 62126769446959) (lf 15504023779) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 1122313) (lf 12819226783) (lf 827477) (lf 1122313)) (node (lf 47830433718279) (lf 1062963875027648652) (lf 3391773) (lf 47830433718279)) (node (lf 123705863954577) (lf 119311441764553) (lf 85771570872336) (lf 123705863954577)) (node (lf 99517816152213) (lf 1908841) (lf 99517816152213) (lf 99517816152213))) (node (node (lf 9961593097067841052678) (lf 125908377247941) (lf 1711436585126035516) (lf 9961593097067841052678)) (node (lf 13745439023113) (lf 62128917192781) (lf 3440961) (lf 13745439023113)) (node (lf 100067236438150) (lf 9150593986187843141784) (lf 105563719991326) (lf 100067236438150)) (node (lf 16711590041) (lf 136905372803273) (lf 16711590041) (lf 16711590041))) (node (node (lf 10403111059) (lf 127007486173319) (lf 17249050849) (lf 10403111059)) (node (lf 103914654638235) (lf 132506252353681) (lf 3473751) (lf 103914654638235)) (node (lf 1433647) (lf 53332690034775) (lf 136352327729216) (lf 1433647)) (node (lf 35738221977629) (lf 62129856897071) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 1105927) (lf 35738356244511) (lf 2056403) (lf 1105927)) (node (lf 117110136316053) (lf 1794253) (lf 3383707) (lf 117110136316053)) (node (lf 53328528777241) (lf 188022797295686) (lf 3375481) (lf 53328528777241)) (node (lf 132503030849681) (lf 1062977070778040516) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 9740205138888510980100) (lf 1441187619047702560) (lf 25233924200) (lf 9740205138888510980100)) (node (lf 47832446984199) (lf 7449747535) (lf 3211559) (lf 47832446984199)) (node (lf 125906229502117) (lf 136904298930391) (lf 131951059927056) (lf 125906229502117)) (node (lf 846776247694688404) (lf 66527500755017) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 113810124972175) (lf 1026932878649892996) (lf 140754468946108) (lf 113810124972175)) (node (lf 1261025489527668744) (lf 62127843385361) (lf 3178821) (lf 1261025489527668744)) (node (lf 1532077) (lf 16846119067) (lf 1490998) (lf 1532077)) (node (lf 1116998272919437464) (lf 13429788191944442740780) (lf 1116998272919437464) (lf 1116998272919437464))) (node (node (lf 7748434236364146507923) (lf 1035945575865442438) (lf 17249018049) (lf 7748434236364146507923)) (node (lf 846764701413179532) (lf 14698586323) (lf 3318163) (lf 846764701413179532)) (node (lf 7449468967) (lf 53332689936415) (lf 125358553464916) (lf 7449468967)) (node (lf 68723839311901) (lf 16175194319) (lf 68723839311901) (lf 68723839311901))))))
set_option maxRecDepth 65536 in
private def p1725069 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58a2c9c1f108c1 0xc92113c2270452 0x374255849f09ea 0x16561be83248453) (w 0x13322cbc53509e9 0x14cc29844cd8a6a 0x166605c80d88a63 0x97a2cdc41f08d1)) (q (w 0xc4418983e10036 0x167617f844b08b6 0x3d607a807301d5 0xc842cfc5970955) (w 0x168e20f83128b43 0x2f40e245a588b6 0x16a6224845a8b4f 0x16ae06080c30015))) (q (q (w 0xc522d6c26b0661 0x16522d7c0a504a6 0x11cc2d44595816a 0x12de29984b68b63) (w 0x16ce224847908bd 0x15822dac09f0625 0x11cc2bc41d983b2 0xf842d4447f88fe)) (q (w 0x16de29784e88af3 0x16ca2dcc44908bd 0x14d428045bb8412 0x16fe0eb85708b7b) (w 0x11dc224821108bd 0x170e11b81628b83 0xcb22e2c473088d 0x11e42bb45c785fa)))) (q (q (q (w 0x13ca23fc47f0b22 0x16f427a44f38a66 0x142628585088a67 0xc422bbc26f065d) (w 0x16fc2ae45bd849a 0x1726224845c8b7f 0x16e22e5c2710661 0x133426a45cd88ee)) (q (w 0x93612683188b9f 0x1182086c12d0219 0x27c2ae45d187b2 0x13fc27745d38aca) (w 0x17560ad829b098e 0x13222ebc0990015 0xc4a264c15b0936 0x84c22f45d985fa))) (q (q (w 0x177609680e28bb7 0x148a116c22d02c5 0x143a291c4d70a4a 0x112c1b0450f8a6a) (w 0x131e263815a8a6b 0x140424f84f50641 0x13d605285d6893f 0xe8a0e1c5cf0385)) (q (w 0x114c21345cf84a2 0x138629284e088a7 0x11bc0e5818702ad 0x177e22484688baf) (w 0xe7c1d1816f07e1 0x81410881628bc3 0x3a607483608bc7 0xe822f2c3eb073d))))) (q (q (q (q (w 0x8540b145e787d6 0x126c24c4215840e 0x126e0d4807e8933 0x109a2f4c1ab084d) (w 0xb6c1c645eb8896 0xeb401985d68bdb 0x114622881628baf 0x13922f7c34b0ac5)) (q (w 0x127425a44e58a16 0x124c2488002896b 0x124e073810e8923 0x362229c30308a5) (w 0x127426845f18152 0x134616d856e893b 0xa6a0adc4c502b5 0x80c0b144c589d6))) (q (q (w 0x146c28c4203841e 0x1466239858c89d7 0x15ca2f9c44f01d1 0xeb42b985df08e6) (w 0x17de21b856a8beb 0x1b22fcc43b0ab9 0x7442fc45fb825e 0x17d621985f48bfb)) (q (w 0x12c4271c51b09c5 0x1ee03d81ae8bff 0xe820d7c03d0a75 0x47c2a7460187da) (w 0x122c001454f8252 0x167c191448b891a 0xe22246c0b90b32 0x10cc2b9459f823e)))) (q (q (q (w 0x12be29284ae8c07 0x181606c852589ae 0x11aa303c2230391 0xeb42ef46098892) (w 0x183601d80de8c17 0xc4a305c4730c15 0x4bc07f460f8102 0x1762309c0510c23)) (q (w 0x10c42b546158672 0x61c2d184708c2f 0x175c22181d102ae 0xeb601984f5075a) (w 0x15fa2d1c25b0745 0xeb42b245d78862 0x8d423843ad8bea 0x186607280fa8beb))) (q (q (w 0x186e19285330715 0x36230ec5ff01b9 0x10d42b94085810a 0xc62305c60b0c3f) (w 0x39403f462184b6 0x1fe18081ad012e 0x6b61d6860b0ab9 0x186a1d6c43d0b7d)) (q (w 0x11cc2ef460b85b6 0xa6c2db84fc8c47 0x7a410c43838706 0x13f61a784468433) (w 0x111a0e1c1c30481 0xacc1d045b786a2 0x189e1ec84108c4b 0xcba302c6050485)))))) (q (q (q (q (q (w 0xec2314c0cb060a 0x146c288462b872e 0x146e07381ee8a23 0x3ea2e3c3350b8d) (w 0x10b42c1462d81ce 0xb601683b28b07 0xa3a317c41d08d5 0xac41ca463185be)) (q (w 0x126624c8002872b 0x1aa319c05d0225 0x8cc116463580b6 0x7ae0f58426845b) (w 0xb32119c4dd09b5 0x8040b142cd80be 0xe5c1d742018416 0x12f626e84bc89b7))) (q (q (w 0x11bc236840108a1 0x58c117846c8c6f 0xcf42d6463988a2 0x1ee0f6807a8b5b) (w 0xa0f6c0bd0c0d 0x123c0014497892e 0xe24a8002891f 0xa6a0c1c4cb0305)) (q (w 0x13a414d449589ce 0x139e276829a8997 0xa6a274c4ef0535 0x142c259429b89e2) (w 0x12ee28584ba8967 0x60a25cc4dd0971 0x14b424a418389ba 0x123e297848e892b)))) (q (q (q (w 0x1302265c52f0995 0x145400144c18a3a 0x137628a84e68007 0x13a224bc4ff092d) (w 0x134c25344e789fe 0x134e14f859c894f 0x13a618082530015 0x712276c2230b4d)) (q (w 0x5cc22f44ef893a 0x107c27fc3ef09e3 0x169418983190566 0x1456291823e8a17) (w 0x177c236818d0471 0x13fc22d42398892 0x147609485ec89ff 0xa6a296c44908d9))) (q (q (w 0x105a297c2d305ae 0xde41c4459d8ba2 0x146e0d3851a8b4f 0xf7e273851307bd) (w 0x169a056c0ad0389 0x2ac06c436386c6 0x113422f4513810e 0xe00184a8889b)) (q (w 0xc4a254c0a30625 0x20c24b45a7814a 0x13c023806c8ba3 0x181e0218634808f) (w 0x172a31ac3d9081d 0x10341c640cf819e 0x11c303800a881b 0x172e04080de808f))))) (q (q (q (q (w 0x177a303c26f0655 0x8d4296463b88ea 0xe00180908c7b 0x24616082c3074d) (w 0xdd2161c4b50a55 0x124427d80870106 0x117a31fc4c509ba 0x412320c1bf0842)) (q (w 0xc5a0bdc17902f6 0x74005464385fa 0x7d410f823e8c8b 0xbf40518316843f) (w 0x90c291843e8c8f 0x8441f485c88a47 0x11a1f4c4750423 0x3441974047825e))) (q (q (w 0xbf4199464984e2 0x172e2e586428c97 0xa2a326c4cd0389 0xbf430342498492) (w 0x42c0334607866e 0x264189406780da 0x177c0c6863880db 0xec2085c2110a5a)) (q (w 0x11ec1fc8469083a 0x10741d74211879a 0x8441fc81ad08d2 0x18da108c47b079a) (w 0x83e1078203046e 0xe32327c4730b91 0x98419942d985b2 0x9ac15146518152)))) (q (q (q (w 0x193632684d484d7 0xa5a2d7c2fd0b5d 0x6240ab46538086 0x10220c4c3b3075e) (w 0xc140054655831a 0x58c117846a8caf 0x19660d0819f08a2 0x11aa1f3c3e70b51)) (q (w 0x106a32dc401046e 0x11ec223441b8cb2 0x2cc11181c48cb3 0x97e159825e8cbb) (w 0x412048c0910715 0xe9a082c0b30446 0x24604882bf0576 0x1a215dc28301bd))) (q (q (w 0x90a00ac06b002a 0xdfc1c540698332 0xebc0d683b08333 0xeac164827c835b) (w 0xafe284852884fb 0xeae09382dd0715 0x157232fc4390ad5 0x198e2b586618872)) (q (w 0x15ca215c42b0ad5 0x10b42b246658852 0x19a621485708ccf 0xe9a335c42d0ae1) (w 0x15ca27bc4f70a22 0x9f423445118c2e 0x19b621a85d284fb 0x15ca015c02b0059))))))) (q (q (q (q (q (q (w 0x127c1c4402d86e6 0x19be15f838a893f 0x2a338c4790c11 0x17dc2b24045808a) (w 0x19d621b85648ce7 0xefe2b183bf0ad9 0x15721ddc3bb0add 0x4fc1d04677885e)) (q (w 0xf142b7467987ca 0x46c1be838a8cf7 0xf241cb839e8cfb 0x324066800a8cff) (w 0x3361a085628193 0x6b2106c20d0b65 0xc92340c3c9072e 0xbf418844f789ee))) (q (q (w 0xd1412883108d07 0x1a1e19a85d88d0b 0xc8a318c03d0c61 0x99419146898b2e) (w 0x5a60b480648d17 0x127a123c2470619 0xc8a346c36506ee 0xe5c213468f8172)) (q (w 0xc4400d83128d23 0x1a5609480d88d27 0xc3234bc47d0725 0x13e234cc08d06da) (w 0x100423744ef89de 0x16d61a485b48803 0x1a6e05082530631 0xeba34ec47508b5)))) (q (q (q (w 0x1a7e201826d84da 0x50a350c3ff08dd 0xe7418b46a382de 0xc5612883148d4b) (w 0x1a3e28f85970d1d 0xfb4224820b08b9 0x1a9e24185da88bb 0x1962354c3390659)) (q (w 0x11cc22f465987ae 0x11cc29646ab8892 0x1abe1e884468d5b 0x8fa358c21b0d59) (w 0x46c1c446b38c9a 0x1ade1e684468d6b 0xcb235cc3c9088d 0xce435dc32b0062))) (q (q (w 0x12ec26746bd85fa 0x197411181030977 0xd0419840b38166 0x4c41c94103805e) (w 0xc641cd84468263 0x3721cdc50b0b4a 0x195423644cf807a 0xf8434e45a588d2)) (q (w 0x195604d831287c3 0x14b234ec2fd0676 0x45c05946bf8436 0x1b0608e823e8167) (w 0x27c361c2510631 0x1b1e18083128d8b 0xc520bac17507e1 0x113c1b046c98602))))) (q (q (q (q (w 0x11be162846e8d97 0x116a366c6bb0015 0xabc1588311083e 0x1b4618186ba8d9f) (w 0xeca270c4e109ad 0xf4413781890206 0x42a369c3970207 0x944149410b88ea)) (q (w 0x1b56091823e8527 0x1762362c34d0d89 0x1a0a19dc09f0676 0xc0c19645d984a2) (w 0xe8c351839e8d07 0x25436446a38846 0xf8622483e08d93 0x146a36bc4770b51))) (q (q (w 0x58c2288203045e 0x67e0d0819f0a37 0xcc419682790cad 0xcb600e81428343) (w 0x10fa166c2e50599 0x26424d43c5878a 0xc0c29a40998602 0x107c23b846c8937)) (q (w 0xb8c17682a28caf 0xbb6116860885c7 0x133436cc0b90389 0x1b760f381628db7) (w 0x1b7e22f845b02e6 0x1022061c0c30bb9 0x16ba0c7c18f0596 0x54431542cb866e)))) (q (q (q (w 0x16be09f86008813 0x105c29183d90b25 0xf660ce82e10256 0x9ea2c9c2b304b9) (w 0x94418b45dd8592 0x1b861fc81ac8c57 0x1b82371c2a706e9 0xad40ba46e1879a)) (q (w 0xad617e86a882eb 0x1172067c33d019d 0xcdc2ec445d88f2 0x17661a686c8866f) (w 0x1b2082c1170209 0x2242e8406d8602 0x190420f86a48ba3 0x84c352c45f08c6))) (q (q (w 0x740a246a98146 0x118c20f816f062e 0x28c10985db0c82 0x51623b85de803b) (w 0x5be13280af0645 0x109a2d0c5a101b1 0xd141c746418892 0x2bc19046c985ea)) (q (w 0xc5c14883128dcb 0x2ec0e3429189ea 0x119623284268dcf 0x14fe16d82dd0a7d) (w 0xc42374c40508e1 0x59c1ef46eb866a 0x1a220ac40f082a 0x5c436e4069824a)))))) (q (q (q (q (q (w 0x43407c80fb0316 0xe04190410d821e 0x11dc31e410f816a 0xe2c153838882e3) (w 0xe0624084468317 0x1b8c26ec4dd09f5 0xfc24584a089f7 0x122e24c829a807f)) (q (w 0x128608b80b50b41 0x16861bd83770989 0xc6231ec36b0d69 0x1ad6129809d069a) (w 0xcb61d0832d073d 0x2a36ec0bb0641 0x1baa039c01b00e6 0x8842ea46e385fa))) (q (q (w 0x1bb60fe85d48dd7 0x1bbe13480bf0645 0x1752378c1290481 0x165c34543f787ee) (w 0x1bd619a83908de7 0xb5414782ab0719 0xe2c1b2852e8def 0x2dc24c46f98712)) (q (w 0x66c11e40af815e 0xdcc2cf40b783fa 0xda61b4838c847b 0x167e05c8023038d) (w 0xaf615e82c1050d 0x5c18c42c1848a 0x188605086208df7 0xb62020c0410185)))) (q (q (q (w 0x2fc24840c386de 0xb6628a843e817f 0xeca28ac1410015 0x16c01a46fd82aa) (w 0x11e423b8574806b 0x51620281448dff 0x712380c3c7073d 0xfb40a147038176)) (q (w 0x1c061cb87008287 0x18e2382c221098d 0x8dc200465b8cb6 0x1c1e0ff854c8803) (w 0x1ba20c7c18f0225 0x11d42b746e9846e 0x4b409985368e13 0x152c09c85388a6f))) (q (q (w 0x39c0b141398a6e 0x3fc07d805101cf 0x5c42aa40fb842a 0x58a0b8c5730abe) (w 0x118a115c2310456 0x394086423182da 0x4362f1845e81cb 0x14de10a862d02c5)) (q (w 0x1c0c0a6c17d0299 0x7bc0b1417d8dce 0x30606080e48a73 0x21e043808f0931) (w 0x23e115849302c5 0xec2072c2a7050d 0x14cc34542a787fa 0x6c2c943fd8a3a))))) (q (q (q (q (w 0x127a249c3a30742 0x18d2299c37d0232 0x164e340867f07e6 0x111a316c1970481) (w 0x9742f0463588fa 0x188c0c686de8cff 0x12aa373c4490d5a 0x69c0b146f38de6)) (q (w 0x86c277868a834f 0x45c06c44ef8d5a 0x12861be84a08d5b 0x122a385c4c10b41) (w 0x1aa133c26904ce 0xb14151426980be 0x1c1610e87048917 0x1c3620282370c11))) (q (q (w 0xa322e4c3ed0b91 0x2d435642dd85ba 0x1c3e10a845e8d5b 0x1c461e88353088d) (w 0x62222ec45d044d 0x7542fc45dd8bba 0x1c561e885b68e27 0x18e22dbc3d50b6d)) (q (w 0x14b411b85e30b92 0x18e638985608b93 0x50e1cf81430745 0x95612a81410745) (w 0x19c2389c02f0765 0x18e42b84671880a 0x82c11386708c73 0x10b431c42018402)))) (q (q (q (w 0x179612785e48c73 0x170a136c3fb04d9 0x1014176422f845e 0x116c1ca84fe85db) (w 0x170e1f5845a872b 0x852338c0050bb9 0x13fa38bc45f0e1a 0x79c10b44ff8562)) (q (w 0x13fe27f845a8e33 0x180238dc25d0285 0x12aa118c3ed0462 0x1014204471d8db6) (w 0xfd61fa83f68e3f 0x8d4062818f0be9 0xbbc02982b6818b 0xc220c7c3eb049e))) (q (q (w 0x7bc03ec07d06ba 0x9b20d5c1ab0bd2 0x11d41f341ef879e 0x6000817c849f) (w 0x30200ec6a90039 0x2d429940938126 0x5f624187148183 0x51629681450dbd)) (q (w 0x1334136c21b0389 0x2e42cc84ab0a5a 0x11cc2b485430252 0x158c2af817d03ae) (w 0x178c2e642b78c72 0x6b40eb840506aa 0x15ac1e483970d72 0xadc1408473086e)))))))) (q (q (q (q (q (q (q (w 0x17e418d830b0bfa 0x15542e485f6856f 0x17da1aec6390942 0x150c1ae85690b6e) (w 0x75c2fc84730ac6 0x1a9c2a643cf8bf2 0xd742468569023a 0xd7623984490c72)) (q (w 0xd741f3c1d70a85 0xf3c2b6855f04ca 0xade2fc82b70bfa 0x37a1aec1d10abd) (w 0x15c21e7c125007a 0x18cc04742b7856e 0xbb42f1408f8456 0x362115c5cd0b82))) (q (q (w 0x2342a643f7823a 0x48c0948540891b 0x2342ed854c8943 0x17e422482b70a86) (w 0x15c42fc81d708e6 0xf2420181ac856f 0x12342a14533872e 0x150636d84d4891b)) (q (w 0x1334257859f01b9 0x1ada2e0c4d509ae 0xf0c2b545c98902 0x19ec2b143c38ac6) (w 0xade21682b68bb7 0x3622fcc2730015 0x11340b142c38586 0xd2c223444d8bc6)))) (q (q (q (w 0x112423987168bfb 0x17a617f85e88c67 0xa8a31cc2e90721 0x8c41f581630bd2) (w 0x1c7c299847308b6 0x15942af83c90892 0x198c1cb82b70ae2 0x17a604b86c68463)) (q (w 0x16a2100c2010b65 0x8c2278c44909e2 0x28407f42318cee 0x17c08940a1809e) (w 0xe5c1e585ce8b53 0x112436f852c8b9f 0x7ec263467b8e1a 0x11dc0a244c783e6))) (q (q (w 0x25c30c41458892 0x162c31985588c33 0x1ab41fb86950aa2 0x7040ef45518172) (w 0x1ac436c41df8462 0x154425584cd03be 0x77e1188677028a 0x153c08c87170aad)) (q (w 0x86c23645518892 0x36425584cd0db2 0x11fc2ba84490aa2 0x2e422a814503be) (w 0x4420a2c2310cee 0x39e162819101ce 0x2088c2010289 0x5160ad84970982))))) (q (q (q (q (w 0x76a0c8c2370dbd 0x4442a141df8382 0x8061a286c28223 0xa8a118c08b0a99) (w 0x4a416c447f84ae 0xf1416d866e892f 0x112c17f80e88aa3 0xd1c35c850a81d3)) (q (w 0x9cc27445578906 0xd2c14b82990626 0xac00544e987a2 0xc6400b84230602) (w 0xf441a584e90626 0x49609284ce8057 0x133e1a385c90aad 0x1c3a274c1810c4d))) (q (q (w 0xbb622484f105da 0x8c22abc42f0ae1 0x19ea118c47305da 0x81c11c42ed88e6) (w 0xbb42a6820d08be 0x22c22484730462 0x1574088c5570222 0xf1415f851c840f)) (q (w 0x85e0f482168463 0x150a07dc12f01f5 0xabc2454207840e 0xbb617f8312857f) (w 0x13b2245c2ff0621 0xbfc21344ed899a 0x2ce03780b28aaf 0x6422acc7190d55)))) (q (q (q (w 0xf5c2fe41918892 0x15d630e828c87af 0x10f42c5c5bf0a85 0x127413686088b7f) (w 0xc9427b84f907e6 0x15ac1dc82650172 0xdf432d855484db 0xee41f0826c8773)) (q (w 0x158c1f383e90892 0x8442b6426d87ae 0xc42136c35d04da 0x16ec33b43b9883e) (w 0x16d432a821687af 0xd242e682ff0d96 0x166c2da8718842f 0xe3c09d82c508de))) (q (q (w 0xed21f4c3490726 0xed6203815304ee 0x142c07084490729 0x97c1dc40e1868e) (w 0x6ec052846308be 0x88c38e86ac84bf 0x158c1de856c872b 0xdc41c643b98ade)) (q (w 0x112237c2d5077b 0x1ad418980e30602 0x38e35a85ab069a 0x82433b44f78136) (w 0x15e62bc842a8b37 0x19da2ccc11f0b31 0x16ae091854d003a 0x15820c0c1810821)))))) (q (q (q (q (q (w 0x16cc2b044118b36 0xd3418844118822 0x61c1d8459b84a2 0x15b41cb840508d6) (w 0xb620c3c3b70776 0x19dc2f181870d7e 0x10ac2bc844903e2 0x1b142ae41878822)) (q (w 0x16ac0c342d9885e 0xa8a0c3c5b90822 0x113422584f5076a 0x11ae1cb845f0d4a) (w 0x1c120c3c1870ad1 0x15e6121823f0336 0x7c426381970b39 0xdec1bb84e70af2))) (q (q (w 0x158c16d855108de 0x13b42aa813301c6 0x38e1ec853b0246 0x11822d5c5510ac5) (w 0x1bc40f884c709d2 0x3ba274c1230a46 0x12d404480df001a 0xb5c2ce400d8972)) (q (w 0x148c27481f109ce 0x3402640ef8246 0xef2026c1e501e2 0x53c01a40f185ae) (w 0x5ac00581a30086 0x148c0f884610142 0x157c03f80470326 0x98405480b9025e)))) (q (q (q (w 0x43c18f83210aaa 0x158c16782d309f6 0x15440c583890716 0x15bc2a682b708aa) (w 0xd6094823b0892 0x3ba021c4dd06e9 0x13ac295823306ce 0x50a023c43f0a4e)) (q (w 0x1fe12886c50d6a 0xe140c384790ac1 0x1ac0c282cc81df 0x20401b826101f6) (w 0x12d406c80dd0646 0x17c28f85970a56 0xe5c03f410f85ca 0x1fe1db85db0ada))) (q (q (w 0x50e17782e50545 0x15440a7c3e10add 0x53c215418586fa 0x174c071414f8aa2) (w 0xfcc2fa855f085e 0x15bc2aa82db082a 0x3bc1cc82b708aa 0x142429582330a3e)) (q (w 0x10fc29384eb0a52 0x11bc21583e10892 0xdec21f85290a12 0x10ac0c2814f06ee) (w 0xddc1b3838881c7 0x6061ef8180829f 0xa52071c0e30ac5 0x1ad418f8261008a))))) (q (q (q (q (w 0x147c2cb838b059e 0xd3412885290a12 0x1c240c340458bb2 0x5240c14185870a) (w 0x131c38283f5032e 0x15e402b81fb03e6 0x3142b6855f0dde 0x50c25282990796)) (q (w 0x139c26580490266 0x12611985550a76 0x15e0fd8181098d 0x61407883d90091) (w 0xdec1be844908ea 0x9441a6848b008a 0xe140c3814f01c6 0x165c29580ef0856))) (q (q (w 0x13ac29485090a3e 0x612024c43f0a4e 0x1ba42b640e38b56 0x1554132809b01f6) (w 0xaac143854d0a76 0xb6c1c680430892 0xdf42b182b708aa 0xf64071837b06ee)) (q (w 0x139407781850892 0x149c27585290a12 0x13da071c049087e 0x4ce2ad8553025a) (w 0xf2c2a580c503b9 0x1b1418c86a30136 0xd3412886b50b36 0x4cc1ec80c58272)))) (q (q (q (w 0x1141be844908ea 0x61c21e804901c6 0x3bc11d842b070a 0x11621f852709d6) (w 0x37419280250c7d 0x79400680af07ee 0x66c26385d5092e 0x14bc27384e9032e)) (q (w 0x12d411984550a86 0x53c29384eb0a56 0xe2428f859701e2 0x14a4284838b05a6) (w 0x15e42af400d887e 0xfcc0cb85f5098e 0x11541c68415008e 0x149c275852b0466))) (q (q (w 0x142407884e70892 0x125a012c43f0a52 0x66c26385d5009a 0x139c29584b9032e) (w 0x142407884950946 0x1bc2023c43f0a52 0xe1c023852300ae 0x150c2aa84e7004a)) (q (w 0x3c4295823308aa 0x14a4284844907b2 0xdf421f852709d6 0x614224800d06f6) (w 0x3bc2158399029e 0x11421f85290a12 0x150c01a853a801b 0x11428f859701de))))))) (q (q (q (q (q (q (w 0x614170840b001a 0x10fc29485090716 0x44c11a855e804b 0x17c08780a90172) (w 0x3a421f818f0546 0x1ba429b4035825e 0x3642b680510102 0x64c18e826500ca)) (q (w 0xaac01b8417050e 0x10c02d86f7055a 0x188411882db0016 0xd41ab85630bd2) (w 0x15bc1ec853b025e 0x15342aa844908ea 0xadc18d84550a86 0x10ac1c28187087a))) (q (q (w 0x139429584b501de 0x149c27585290a12 0xdec0068045087e 0x36012837d06ee) (w 0x44c2b680a90d15 0x3ec02e82370dd2 0x26c22485550a76 0x4ac28f85970a9a)) (q (w 0x3408a811b0246 0x158a012c0ef087e 0x11d42248025018a 0x10ac1c28187087a) (w 0x4ac091811b0476 0x4a42a1800d01de 0x61a006c0ef001a 0x1fa012c38508ea)))) (q (q (q (w 0x3421580250776 0x109c0db862a806b 0x11e17f82a2808b 0x81c2f2869f008a) (w 0x15b422483970b9e 0xd401283bb0bb6 0x3600683b70856 0xe2c1c483670a5d)) (q (w 0x131c110862c804b 0x2fa01ac4e70af2 0x8c24840458176 0xa1c008824a8093) (w 0x3c401a4011851a 0xac4157839e806b 0x342b4404d85f2 0x16e1f0842a80af))) (q (q (w 0x1fe1f482170545 0x1b5c2e684f107d6 0x5c405a8688815f 0x99428f84550d1e) (w 0x8ec05785428177 0x10ac2b1843f0176 0x104402b805b0bb6 0x2ee2b6805708ee)) (q (w 0x2fe05d82d90855 0x155423b81910cad 0x1a1410080810d5a 0x14ac25a84110856) (w 0x15a405f8543087e 0x16c1dd80bb001a 0x2ee17f85f280b7 0x2be1eb80af0a89))))) (q (q (q (q (w 0x92202dc05b0ad9 0x99c34440bf8076 0x173423b807e818b 0x1fe36b83ed07d6) (w 0x130c24785d10c19 0x11dc11540e3897e 0xe740df40e98abe 0x1bfc05740ef88c2)) (q (w 0x16c006820701aa 0xfb4235400d8856 0x121c104846307d6 0x10ac02b800d0ac2) (w 0x1fc103400d80b6 0x178a03fc42b00b6 0x11fc077800b076a 0x109418082ff04b6))) (q (q (w 0x27c2da8319083e 0x78204fc3970692 0x1fc04f843d0382 0x10ac02b800d0476) (w 0x3a402d409f80b6 0x3411d807f013e 0x15e2b8800d80ae 0x198c00683e70ae1)) (q (w 0x1fe136856880b7 0x16c2af80b909dd 0x15b4331805703a2 0x1fc103405b8ac6) (w 0x15c24083cd09fa 0x1c34226407f80b6 0x13c422f82050472 0x81c11d81d10892)))) (q (q (q (w 0x14b204fc05b00ae 0x13c4285809b0ab2 0xd3c0eb807f0476 0x15c239809f00ae) (w 0x81c0ea856080ff 0x76402d805700fe 0x81a02bc07f00ae 0x133c35b825f01c2)) (q (w 0x15c02d8483068e 0x136a02bc00d0ae2 0x10d41d6405b87f6 0xebc019815680ff) (w 0x3dc075409b8762 0x117c083807703d2 0xa8426982fa80ef 0x1a1427f409f853e))) (q (q (w 0x27e225809f05ea 0x112c24d80770d05 0xbfc04f40778726 0x161a057c581013f) (w 0xe3c05782b700ee 0xe02057c393026e 0x13fa070c2fb0832 0xa8407082f50b6e)) (q (w 0x386225845b053e 0xe4c09b838f015e 0x3a60068564815f 0x41c34140eb856e) (w 0x2bc075857b0936 0x10b405740eb8726 0xe3c09b809f01d6 0xbdc070409f8726)))))) (q (q (q (q (q (w 0xfbc35c85a4815f 0x117c22d8173015e 0xa7c15080770b0e 0x10b415b838f0896) (w 0xd840f480f480ef 0x159422582ff0626 0x27c1c9844b08be 0x1944146407780ee)) (q (w 0x14a425a84e501ba 0xadc2b3409f8a56 0x3860d78562815f 0x362057c0af0ac9) (w 0x1264007c0dd001e 0x135c26684af015a 0x12ec0f640eb89aa 0xc0108023020a))) (q (q (w 0x2cc00780dd0c7a 0x13b41ca84ab0a02 0xe2a010c0b906fa 0x12ac28080dd00c6) (w 0x372011c0b90db6 0x2b40e4800f0092 0x30c286849d096a 0x1324011837b0536)) (q (w 0x7f40fa819502b6 0x2e4346823f0482 0xf241d740238a82 0xf241d14049872e) (w 0x2ce132860a80c7 0x22e04586f307ed 0x10fa061c2ab01c9 0x7f438240e58586)))) (q (q (q (w 0xf542f040ef8af2 0x109c1af82a281eb 0x155a07bc39704ea 0x11f40984105889e) (w 0x438586dc820f 0x44e1b7838c821f 0x186a02dc27500b5 0x372098c37b05a2)) (q (w 0x622013c039004e 0x4b404941338e26 0x3e410c80fe8127 0x7fc090824281f3) (w 0xb9c244838e8243 0x18e1cb8062825b 0x1b9a09cc3d50525 0xa142c9414388e6))) (q (q (w 0x53e31781ac8293 0x55e23f83e30e01 0x5c601d80390921 0xcaa011c1290045) (w 0x3d20c0c33905fa 0xd2c18a82510846 0x60e22e852c81eb 0x1bea02dc3c700b5)) (q (w 0x1c4005409d813a 0x61e35e82b5030b 0x1ce188807306c1 0x14b20c5c0a90b8d) (w 0x16cc23c820b044e 0x64622785a4831f 0x1bb20cac25b0c85 0x87c3788243044a))))) (q (q (q (q (w 0x6342ef41a38252 0x6de224846d0dbe 0x61634981850625 0xce434981870c29) (w 0xb440cc41c985fa 0x77623a81b68333 0x36a0f2c1710989 0x2c424840db81c2)) (q (w 0x9cc37e40ab8156 0x7a611681aa81c3 0x544204818d039d 0x73c0f381e883db) (w 0x107c0af81a5072e 0x79e03c83050602 0x9741f881ef0545 0x6e41d183a10566))) (q (q (w 0x1c1cb81ab040a 0xc14180841f02be 0x72c0f34007860e 0x11442134007800e) (w 0x5841cb81a5000e 0x19a42b9400782be 0x5440b185af03a2 0x109a0afc007072e)) (q (w 0x1c403a81cf08ce 0xe5c0af83b1034a 0xe840b981be80eb 0x112c1514161827e) (w 0x16020d5c5e502e7 0x16420e5c4290866 0x6ac14881cb0b06 0x32c03c827b084e)))) (q (q (q (w 0x5840b181ed03a2 0xecc1d882c900ea 0xe5c004800702be 0xc240f54007834a) (w 0xf9415081bf02c6 0x9541d0827b0926 0x58a03ac0050282 0x5840df83f1040a)) (q (w 0xe8c1d0849304b2 0x2c0a0825500ea 0xec41d7840902aa 0x1d600381a5072e) (w 0x8b403e85e30a71 0x16bc3208449080a 0x1e603a81a5072e 0x50432280e104b9))) (q (q (w 0xa7c1f885e10742 0xe5c22884270612 0xfe403c8007034a 0x384005407980ea) (w 0x5841d1801b0926 0x1c0d28397027e 0x9ea03cc07900fb 0xecc018800b04aa)) (q (w 0x1e40a8840703da 0x1d400381a5072e 0x14542d1800a80eb 0xe5c1d8815500f3) (w 0xe8a070c075000e 0x109c09f8161061e 0xc40e78467045a 0xe5c03c81550766))))))))) (q (q (q (q (q (q (q (q (w 0x38403a8007034a 0xe5c00380788063 0x1e613c86fc80eb 0xa8c10283fb07e1) (w 0x191412c81bf0742 0x6e1cb800b0036 0x114c00d85150745 0xebc0a8807d02c6)) (q (w 0x1d400381a50766 0x6e1cb803100f2 0x544153845907e1 0x114c1818163084e) (w 0x124c12c81bf0546 0x2c0a083a30742 0x1d400381a500fa 0x9d4137839700f2))) (q (q (w 0x17aa003c0310036 0xf24335401b8606 0x1992018c565000e 0xf242b8800d801a) (w 0x1d62b38031000e 0x26407b8257062d 0x13d40ca800b0196 0xc403a827905fa)) (q (w 0x32c1994031834a 0xcca03ac2fd0062 0x2940ca407981a2 0x1f403a800a80fb) (w 0xc601882fd00f2 0x15c4018800d0acd 0xa8a006c0070792 0x199a018c403020a)))) (q (q (q (w 0x1c1e48571001a 0x7140a681c6800f 0x1d623b81b6801b 0x16f203cc47b0d6d) (w 0xd2c09c407d868a 0x23e097808e8133 0x39a068c2630261 0x48c01a40e1858e)) (q (w 0x1a60fe8068806b 0x712073c2d506d1 0xd1c08340f783c6 0x3a60748572820b) (w 0x3a2083c40508a1 0xf240c441238852 0x107433c41318846 0x11ec1fc814e8273))) (q (q (w 0x546227846c829b 0x124424c85a10049 0x14bc08940038006 0x1be41bd83770536) (w 0x44e0ce8120804b 0x1aca090c2730ca5 0x3ac012415583ea 0x13640a380eb8a12)) (q (w 0x2e40cb86f10386 0x3ac26c41478252 0x2e42e040eb8172 0x58616f857482bf) (w 0x139a0b1c44104f9 0x1414077851d06de 0xe420cac12909ae 0x2c4043419785ee))))) (q (q (q (q (w 0x13140b880df01ba 0x39c0cc85130536 0xe1c143408786c6 0x16403781008163) (w 0xc94007826680b3 0x1264345810e80df 0x4640434045808a 0x39e1508190810f)) (q (w 0x5c406b80f702b5 0x10d42ae40ad815a 0x934023831281af 0xadc30140f78146) (w 0x43e0ea855c8203 0x9aa08cc3f90d01 0xcf406586290d06 0x9440de83188197))) (q (q (w 0x504196415b8b9e 0x17841f8825d0742 0x5740a9827b053a 0xe5c04d83b1075e) (w 0x15cc00380d68137 0x8b4221846c800f 0x54e1e4871f08a2 0x18041f6816d0c9d)) (q (w 0xf241cb85c502a6 0xa8a003c55f000e 0x18d42b4415384b2 0x28430c800a82db) (w 0x1574003865e8143 0x1592003c55f03a2 0x67605781918c06 0x175a0d2c4230aed)))) (q (q (q (w 0xfe431741ab8866 0x7442ae41b78dc2 0xc6405281da837f 0x17c0b441c38d6a) (w 0x2e41fb40f981f2 0xe4071800c82d3 0x3f2006c0dd0106 0x38e02a80ff0212)) (q (w 0x942648221028d 0x59c12140fd8252 0x12cc29884d908ae 0x49207fc1fd095a) (w 0x3f2034c0690a4a 0x57c0758509043a 0x552075c12909b2 0x2b401f4109843a))) (q (q (w 0x51c011823f0e06 0x3742cf800f01d6 0x3f4286849d096a 0xfe05c81290212) (w 0xfc11081450e09 0x12d406e800f0b3e 0x42407e850d093a 0x19f2007c0b90252)) (q (w 0x15aa056c4ed0a02 0x1fc2b940eb8d72 0x5160ec8542824b 0x150a0aac34b02b5) (w 0x69c232415b80fe 0x1894031415f880a 0x7042ee81ac82cf 0xb6c05641a7800e)))))) (q (q (q (q (q (w 0xd040d28102815b 0x15ca081c0070382 0x15ac1e481a58b8a 0x6920e3c15b0686) (w 0x1c6a0d2c3c902b6 0x112423981d70b86 0xd3c0d38573000a 0xe5c1e481a506a6)) (q (w 0x15c2bf41a582b6 0x161428c82b70e22 0x56c0e381a50b1a 0x101408681da834b) (w 0x1524340844908e6 0x1c0e081a50a8e 0x4360ad81450476 0x198202bc0570acd))) (q (q (w 0x436086854303ae 0x1c0e086d30ce5 0x14420a2c191015e 0x15740a2817d02aa) (w 0x56e383857282ab 0x159a0bec5790add 0x94c0e141a58c0e 0x14f4172802a834f)) (q (w 0x153c09380a301ee 0x3de0ea810d0252 0x108c17f82bf075d 0xb2093c3130632) (w 0x12d4286838d08e6 0xb608680070b32 0x204051854d034a 0x3dc35782cf024e)))) (q (q (q (w 0x1e42b7412787a2 0x15342b3802d05c2 0x20405181030a76 0x48414b802b0052) (w 0x3dc1e886af024e 0x69c036800b0ad2 0x17e400381c103aa 0x5140aa806d034e)) (q (w 0x157400381c103aa 0xb240b181ac8053 0x107c21182fd04f6 0xae036800b0b4e) (w 0xf34220839b0a21 0x29421181310312 0xac00381c10b4e 0x1442015c06d0016))) (q (q (w 0xf2418981bb0d56 0x15bc0078572805b 0x15c288406d8ace 0xf2401682fd00af) (w 0x1a343758022805b 0x15cc29d810901a2 0x8e05c85610ac6 0x119203cc18100ad)) (q (w 0xe5c2238313036a 0xc640de806281ef 0x40c12b80308207 0xe5c02480f7084a) (w 0x40a016c02d00f2 0x9dc17f805708fe 0xc6016802b04f2 0xac016827900ad))))) (q (q (q (q (w 0xf2407b83b08093 0xcc0188049072e 0x1574014802b005a 0xb60ad85608057) (w 0xf242b5802b0ce9 0x26c338867e8063 0xac0ce4033872e 0x15e09983308093)) (q (w 0x6840a0815300c5 0xa2203cc5330d06 0x37425884e30a7e 0x15840d785690252) (w 0x5ac122801700ce 0x18c00580d302ea 0x119409f81a90742 0x9e4054832902be))) (q (q (w 0x13402b807904c2 0x35423e8533035a 0x111c00381c1021a 0x15aa00bc3970ac6) (w 0x19ca026c56f0782 0xac0188049002e 0xc42e2855d0052 0x64200bc55d03aa)) (q (w 0x5e00b85c90056 0xa61e4839702cd 0x4fc0d981070d21 0xcc14f83090052) (w 0xf241cb85dd0012 0x118a004c0070382 0xa62f383eb0372 0x113422f840702e5)))) (q (q (q (w 0xa412e80630372 0x177400280090b5e 0xf241cb80070382 0x14057809a800b) (w 0x157400381c10886 0x1608c80170792 0x1400b83510ad1 0x1419f8568800b)) (q (w 0x10dc2be4005802e 0x1400b833f0b12 0xadc0d585728013 0x2400284370b0a) (w 0x2610d81b6800b 0x1aca002c0050ac9 0xa605c811d03fe 0x5c00283470ad1))) (q (q (w 0xae20f846c800b 0x941b780450b41 0x165c266838d0716 0x66c1ee8412804b) (w 0x15bc268806d07e6 0x15842b9814d029e 0xe94255851701b2 0x2e418d810f000a)) (q (w 0x362018c007021a 0x146c25a8165001e 0x8401285550a1a 0xec01c85610ae6) (w 0xb6c05c80ed0aba 0x11fc026828e801f 0x138c18b8151048a 0xb6c00780dd0962))))))) (q (q (q (q (q (q (w 0x7405180b9074a 0x1014201856f0aba 0xac003810f029e 0xd5400e84450062) (w 0x5c08680d50636 0x15741408005070a 0x3e00b8445029a 0x12bc07e8195016d)) (q (w 0x12d428684b309b2 0x5c221800e804b 0x76221801c801f 0x1400781290ac1) (w 0x1aaa007c10f021a 0x159421985730426 0x5c2ae85670672 0xaa007c00f0057))) (q (q (w 0x5c06a83550636 0x4341408005070a 0xac00e85108057 0xc600b855d0d02) (w 0x8bc05d80e30545 0x2b4010858e8067 0x4a420180330aaa 0x28c00e85670ac2)) (q (w 0x1400b802b0672 0x1c087810d01da 0x1574007818d0406 0x1a007c2110062) (w 0x15ba00ec10d0db6 0x12cc26c8561006a 0x22015c4b50a1a 0x374015801d08f6)))) (q (q (q (w 0xe94266800102e2 0x43405c80050a9e 0x3c2a6810f000e 0x20c0b840018982) (w 0x4255816901ba 0x2e4002854f098a 0x43c2b08007021a 0x127a000c00f0a9a)) (q (w 0x5a2004c37706ce 0x143424e84b5001a 0x344004800108de 0xe9405c85610a9a) (w 0x43c007854f000e 0x62b38005021a 0xce42b281190bed 0x522006c0170002))) (q (q (w 0x91c186856b048a 0x12d427984eb01be 0x17b428685030a0e 0x153c006856f05b6) (w 0x234002836d021e 0x1594086800f0a9a 0x600b80010672 0x5c00085ef0ac9)) (q (w 0x5c0668566800b 0x180c00282b70002 0x1621c8001800a 0x40d881110acd) (w 0x14d2006c10d01aa 0x40d8807b084a 0x116a007c0070382 0x3c15183eb0886))))) (q (q (q (q (w 0xfac2d8400f8842 0xe5c007801b0546 0x15fa007c533001a 0x3419c800f000a) (w 0x1a006c0010876 0x6c408680d503be 0x121407540078002 0x187c0028007001a)) (q (w 0x74406b40018002 0x1e2418076800b 0x362aa81170ac1 0x3e22580730625) (w 0x5e29d81af05b9 0x56200dc1d501ad 0x754330401d805e 0x12140c1402b8ad6))) (q (q (w 0x6e015801b0ae6 0x6c2b8818f0cc9 0x174c2cc85428057 0x48c2b3402f8102) (w 0x126405580848063 0xce1bf829b098a 0x10a401ac42d01d1 0x10aa024c567008b)) (q (w 0xcec33b404d866e 0xefc02d83c280af 0x1ac00a804a80b7 0x3640bd8058802b) (w 0xec01c81710156 0xa8c12785728097 0x157202cc35906ca 0x91401c86470066)))) (q (q (q (w 0x44143828d017e 0x30c29584b5070e 0x46185852909ca 0x37c06e80130155) (w 0x137c008804b0516 0x125426281a3094e 0x8cc09480430536 0x30c29584bd096a)) (q (w 0x3b4185852909ca 0x1642a8856e8023 0x4a40cc801106b6 0x139400b80610a12) (w 0xac2b0843f0a52 0x854332401384c2 0xe2c167801500ba 0x64c2aa812f0502))) (q (q (w 0x9143238676802b 0x148c00a8387050e 0x155409780a103e2 0x142409480d50026) (w 0x14a42728261002e 0x15c40158561087e 0x4e13c82750002 0x134200ac4f50ced)) (q (w 0x190c122828703ba 0x14a42728261002a 0x9e40008571087e 0x4c2a683730ae6) (w 0x4e00085710cce 0xc6412280b1063d 0x1534217855d0146 0x10b4074856506e6)))))) (q (q (q (q (q (w 0xe14009856706ae 0x147c2cb828101aa 0x15c421f852909ca 0x1992009c2610002) (w 0x8c42b783f90c76 0x158400085710026 0x7742b740138056 0x5c03080110462)) (q (w 0x1594094819909ca 0x12d42948509010e 0x9842ca85670a56 0x158421f851f0b2e) (w 0x77433240118056 0x158409485510ade 0x11bc26540158056 0x440a5854d097e))) (q (q (w 0xe9c2b9802702fe 0xde4214865d0752 0x4a41308199002a 0x12d424e80130ada) (w 0x142428f850f0a56 0xac2b0843f0a52 0x5623783828023 0x3ec0f0815d011d)) (q (w 0x9e25480a3064e 0x159c17e80150a9a 0x2442ae856501d2 0x143c21e842f085a) (w 0x10fc29485090a3e 0x9a00ac5730aaa 0x10f406a867705fa 0x10fc29484e5002e)))) (q (q (q (w 0x442aa82610056 0x199c01a85670ae6 0x1a6415d838c804f 0x153406a836d091a) (w 0xe341ad80148067 0x4c2b680d50506 0x4413084e5002e 0x4a421f85290a12)) (q (w 0x9142e5802b0ac2 0xcc2b280350ace 0x13cc2948509004e 0x10fc29584b50a42) (w 0x4e01585610252 0x4c143810b09a1 0x14a4272842f0aba 0x442aa8261087e))) (q (q (w 0x7742b940118ae6 0x4a400885510ade 0x46214802b0ac2 0x4e05c803f0d29) (w 0x26407a829d04fd 0x15742b5800109ea 0x10d421885710aca 0x7c22a84290866)) (q (w 0x158c167840b0636 0x134018401585b6 0x28c2ae40178616 0x158422a802d03f2) (w 0x16002855e803f 0x10d42ae80a5030d 0xce417e8313004f 0xd72018c5730322))))) (q (q (q (q (w 0x159c26b84af0b32 0x14341bd823c8067 0x2425a80ff0baa 0x157c05c821d005e) (w 0x8fc121817903a2 0x153425083730066 0x7c2e980a30a86 0x159c00d85610102)) (q (w 0x932004c55d0616 0x67c2fd402f8696 0x842aa8229006e 0x1584094855d0172) (w 0x14c1ae854d0036 0xb6c1d5856f0a76 0xb3c017856304ca 0x15b411e838b0a9a))) (q (q (w 0xa94004855d0002 0x159c00d85610252 0xd605c835c8067 0x12d42cb86e500dd) (w 0x1a34019850d0a02 0x15b42ae82a5006a 0x6c2b081290002 0x184401140338ace)) (q (w 0x83c28d816500aa 0x159c152847b0802 0x6c2b081290062 0x3bc0fe8012807f) (w 0xfc2b7817d004a 0xdec273802f0ac6 0xcc1be85550d1a 0x4a40e8855f0212)))) (q (q (q (w 0x2401a801b0ac2 0x159c2ae8573054a 0x59431b40138062 0x5f410d870508f6) (w 0x4c2a6802d0d82 0xdec27381d10abe 0x4a401a868d0066 0x15742b3801b0ac2)) (q (w 0x162c2b982a50062 0x5bc0f24013887a 0x374017856301a2 0x16fc09480350d1a) (w 0x135426b8597095e 0x15cc2ae80090026 0x159c152801b0ac2 0x10d4000856d0062))) (q (q (w 0x159a009c1910ae6 0x180c33640258202 0x19642b7402f8ae6 0x180c01385648063) (w 0xaa400440278ae6 0xdcc21a80f3071a 0x159400f85610252 0x12dc00d8081004a)) (q (w 0x153425a850d095a 0x159421a855d0146 0x2e40024009804a 0x2042b3800901b2) (w 0x9c00d85610252 0x162b9802f0a86 0x2600286150321 0x158421e81290b15)))))))) (q (q (q (q (q (q (w 0x841ae401f8036 0xeb42a180c106e6 0x6c2b0811b0aba 0x9a2010c555086a) (w 0x6bc167812f033e 0x8a430d856f006e 0x72013c2650166 0x13c02880e10192)) (q (w 0x64c2d4806500d6 0x8cc11f82430436 0xdc0b8816f09f2 0x6c2b080010ada) (w 0xbac20d401d80be 0xedc1dc847b07fe 0x158c132801d0aea 0xd7200ec0010ada))) (q (q (w 0x15cc29d80690046 0x159c2b1801b0ac2 0x4bc00e40238012 0xa8c01383870046) (w 0xd406884c50176 0x10d42ae83ad0a86 0x4c000856d0ac6 0xd9400485670042)) (q (w 0x15941b9854d06de 0x185a00ec57306d6 0x741a5831904a2 0x15cc1b58565000a) (w 0x1c140a38030803b 0xae42af84e70baa 0xd2c17682a303a2 0x7d40fe836f06ca)))) (q (q (q (w 0x7e41d685430aba 0xdac2b2801b0ac2 0x146c3098022804f 0x158c06885d502ee) (w 0xeb42a18035004e 0x7e40fe81f50aba 0x6c2b0801d03e2 0x242b380210026)) (q (w 0x15341b78365000a 0x3e200ec57306e6 0x284151809d0032 0x10418c82ed0016) (w 0x150c0d8834f0126 0x4ac094801f0a76 0x15942a6801d022a 0x6c2b0836b06e6))) (q (q (w 0x242b380210026 0x150a00cc573000a 0x6c2b08129024a 0xa8c05d819c803b) (w 0x9200fc5670042 0x11ec35040238012 0x3d41fe8562804b 0x15b420584310ad6)) (q (w 0xd400d85610002 0x1fc2a1861f0aba 0x142b980190026 0x242b380230aca) (w 0x11a409c822e800b 0xf4c1ff847b004a 0x15bc011c4310ad6 0x7c30f855d000a))))) (q (q (q (q (w 0x242b380210026 0x193436a40058ae6 0x744236855f0436 0x6c2b0844f08f6) (w 0x8401a80230546 0x15bc2ae83e70ace 0x115a00fc54d086a 0x12d4298850d081a)) (q (w 0x8630280d9095a 0xe3407880150005 0x312001c0830112 0x1404298845707b6) (w 0x22404180030a06 0xd4219868d0042 0x187c2ae83ad0a86 0x142a6802d003e))) (q (q (w 0x242b38019003a 0x42b685730026 0x29a001c01b0ac2 0x13d42ae40058362) (w 0x4e19d855c8013 0x1f200ac2cb0ab9 0x76065801985fa 0x2c17e833d0d25)) (q (w 0x7419e82fd0c92 0x1a0c135832e803b 0x7e19e86bb01a6 0x86138833d0661) (w 0x6400e82fd003d 0x16b434182a2803b 0x6600c833d00e2 0x5606780150015)))) (q (q (q (w 0x7400a86930009 0x1617e833d0032 0x25400580c70041 0x25c366400b8d6a) (w 0xcf400580050d36 0xbf419e831305fa 0x2e0fb86b2800b 0xf0c02d81570545)) (q (w 0x1b440c24015877e 0x142ed80150d06 0x65a00ac33505fa 0x1406c80db022a) (w 0x12d4054860f066a 0x150c00a843f0a56 0x6619a82fd00ae 0x171a00ec1370721))) (q (q (w 0x3c30f40198032 0xbcc15186bb0012 0x36406d81150dea 0x204002833505fa) (w 0x14ec167801c8013 0xc441228631050e 0x24054833104c2 0x142b1833505fa)) (q (w 0x342f840098ade 0x204004802b0b8e 0x14a4272852b096a 0x15c2a18015087e) (w 0xcd417e83130032 0x4540c580d88013 0x914318853b0c72 0x2434380810dc6)))))) (q (q (q (q (q (w 0x12d427280190ade 0x5421f852b0a52 0xcd42b180570a86 0x157a002c049000a) (w 0x11c410d81c5039a 0x10c156840f07e6 0x20418b8245057a 0x139427580a901ca)) (q (w 0x149c1ad8333093a 0x8c4008852b0a52 0x4a42a882db078a 0x11242b0856f0bb6) (w 0xbf4185820d03ba 0x3b400285690ac6 0x10a42b9869d0a86 0xc5a004c0450ace))) (q (q (w 0xfdc040863f0582 0x27c054803b0072 0xd9c25a84e50c96 0x44295852906e2) (w 0xb6c1e282310aa2 0xbf40ee856f0bb6 0x10a42b980450ace 0x242a6811f0ac6)) (q (w 0xac2b080050ad2 0x140098542800b 0x5c21780450ace 0x140e48570800b) (w 0xa242ff83ce8013 0xc4418982450102 0x14ec0d7804704ca 0xb3c17885630a86)))) (q (q (q (w 0xe3c3648135026e 0x42b6812d0726 0x242b3801b0ac2 0x142b88489068e) (w 0xf4270828c801b 0x14ec2b1811304ca 0x4dc16782e30a86 0xe3c2b780e7026a)) (q (w 0x42b6800d0726 0x242b3801b0ac2 0xe140b683b708fa 0x15c4082854d068e) (w 0xb14311400d800a 0x1c1c786cf0546 0xd1c00685730906 0x15d2006c0050ae2))) (q (q (w 0xee41748265035e 0x1b3c17182a30ac6 0x120c003838f059e 0x15c41a380010ada) (w 0x242b380b5000a 0x582003c00d0aaa 0xa2007c53b035e 0x22c0df855f0446)) (q (w 0x994007813d0a9a 0x42b685630772 0x142b8801b0ac2 0x242b380b5022a) (w 0xe3a007c5730ade 0x3c23e80e705c6 0x15c41a38001000e 0x4540068555000a))))) (q (q (q (w 0x15d41db816c800f 0xb3c17b8265035e 0x1224364838f0ac6 0x42b680b5000e) (w 0xd1c1c280090ace 0x342aa80050ae2 0x2f40054001822a 0x74c2af40078446)) (q (w 0xeb409d854d000e 0x158408a80010a86 0x15c400485670036 0x1a5c0068555000a) (w 0x60028571068e 0x15a4001c1430005 0x600285710002 0xc2b840058cce))) (w 0x1d43014003800a 0xc2b480010aca 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1725069 : (runProg 5 (evenMask 217) (s1725069,get4 s1725069 0) p1725069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h64 h81 h84 h92 h110 h111 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3981 u20 20) u84 84)
  have u33 := (R (R Z4020 u20 20) u84 84)
  have u97 := (R (R Z4021 u20 20) u84 84)
  have u53 := (R (R Z4028 u20 20) u84 84)
  have u117 := (R (R Z4029 u20 20) u84 84)
  have good : Claims4 f s1725069 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1530,(R u127 Z2841 127),(R u1 Z9 1)⟩,⟨Z459,Z1818,Z3301,Z459⟩,⟨Z746,(R u121 Z2100 121),Z3758,Z746⟩,⟨(R u21 Z1144 21),Z2395,Z4121,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z89 1),Z1558,(R u121 Z2941 121),(R u1 Z89 1)⟩,⟨Z503,(R u101 Z1895 101),Z3351,Z503⟩,⟨Z791,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3859,Z791⟩,⟨Z1224,(R Z2589 u122 122),Z1224,Z1224⟩⟩,⟨⟨Z172,(R (R Z1631 u28 28) u64 64),(R u92 Z3096 92),Z172⟩,⟨Z539,(R u37 Z1969 37),Z3501,Z539⟩,⟨Z929,Z2257,Z3918,Z929⟩,⟨Z1341,Z2659,Z1341,Z1341⟩⟩,⟨⟨Z353,Z1765,(R (R Z3209 u110 110) u122 122),Z353⟩,⟨(R u92 Z603 92),Z2031,Z3654,(R u92 Z603 92)⟩,⟨(R u85 Z1066 85),(R (R Z2325 u110 110) u111 111),(R (R Z4019 u20 20) u84 84),(R u85 Z1066 85)⟩,⟨(R u92 (R Z1445 u84 84) 92),Z2790,(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1539,(R Z2855 u117 117),(R u65 Z25 65)⟩,⟨Z470,(R Z1840 u44 44),Z3307,Z470⟩,⟨Z753,(R Z2112 u97 97),Z3762,Z753⟩,⟨(R u85 Z1168 85),(R (R Z2458 u44 44) u64 64),Z4133,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u127 Z1588 127),(R u58 (R u57 Z2947 57) 58),(R u65 Z116 65)⟩,⟨Z512,(R u37 Z1909 37),Z3417,Z512⟩,⟨Z796,Z2211,Z3863,Z796⟩,⟨(R u121 Z1271 121),(R (R Z2618 u49 49) u59 59),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z185,Z1728,(R u127 (R u121 Z3132 121) 127),Z185⟩,⟨Z550,(R u101 Z1996 101),Z3525,Z550⟩,⟨Z954,Z2262,Z3938,Z954⟩,⟨(R (R Z1366 u28 28) u59 59),Z2675,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z403,Z1785,(R u127 (R (R Z3258 u111 111) u123 123) 127),Z403⟩,⟨Z648,Z2046,Z3663,Z648⟩,⟨(R u85 Z1104 85),Z2340,(R (R Z4025 u20 20) u84 84),(R u85 Z1104 85)⟩,⟨(R u85 Z1481 85),Z2794,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1544,(R Z2881 u64 64),(R u1 Z39 1)⟩,⟨Z484,Z1846,Z3321,Z484⟩,⟨(R Z774 u111 111),(R (R Z2164 u110 110) u122 122),Z3789,(R Z774 u111 111)⟩,⟨Z1180,(R (R Z2483 u110 110) u111 111),Z4165,Z1180⟩⟩,⟨⟨(R u65 Z129 65),Z1596,(R u58 (R u57 Z2951 57) 58),(R u65 Z129 65)⟩,⟨Z517,(R u101 Z1934 101),Z3436,Z517⟩,⟨Z807,(R (R Z2221 u111 111) u123 123),Z3874,Z807⟩,⟨Z1288,(R Z2642 u123 123),Z1288,Z1288⟩⟩,⟨⟨Z287,Z1752,(R u127 (R u121 Z3144 121) 127),Z287⟩,⟨Z558,Z2016,Z3579,Z558⟩,⟨Z980,Z2266,Z3952,Z980⟩,⟨(R u92 Z1424 92),Z2681,(R u92 Z1424 92),(R u92 Z1424 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1800,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u65 Z434 65)⟩,⟨Z695,Z2051,Z3670,Z695⟩,⟨(R u85 Z1110 85),Z2344,(R (R Z4031 u20 20) u84 84),(R u85 Z1110 85)⟩,⟨Z1500,(R Z2803 u117 117),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1548,Z2897,(R u65 Z68 65)⟩,⟨Z495,Z1870,Z3327,Z495⟩,⟨Z784,(R (R Z2169 u110 110) u122 122),Z3829,Z784⟩,⟨Z1196,Z2541,Z1196,Z1196⟩⟩,⟨⟨Z150,Z1600,(R u58 (R u57 Z2955 57) 58),Z150⟩,⟨Z522,Z1958,Z3458,Z522⟩,⟨Z814,Z2252,Z3897,Z814⟩,⟨(R u92 Z1325 92),Z2650,(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨(R Z323 u5 5),Z1757,Z3193,(R Z323 u5 5)⟩,⟨(R (R Z588 u28 28) u44 44),Z2026,Z3618,(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z986 u81 81) u84 84),Z2276,Z3972,(R (R Z986 u81 81) u84 84)⟩,⟨(R u92 Z1439 92),Z2753,(R u92 Z1439 92),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z447 65),Z1811,(R u127 Z3294 127),(R u65 Z447 65)⟩,⟨(R Z719 u110 110),Z2058,Z3724,(R Z719 u110 110)⟩,⟨(R u21 Z1131 21),Z2386,Z4077,(R u21 Z1131 21)⟩,⟨Z1513,(R u127 Z2837 127),Z1513,Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1532,(R u127 Z2849 127),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z460,Z1831,Z3302,Z460⟩,⟨Z747,(R u121 Z2102 121),Z3759,Z747⟩,⟨Z1154,(R Z2408 u63 63),Z4122,Z1154⟩⟩,⟨⟨(R u1 Z91 1),Z1559,(R u121 Z2942 121),(R u1 Z91 1)⟩,⟨Z504,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3372,Z504⟩,⟨Z793,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3860,Z793⟩,⟨(R Z1230 u84 84),(R Z2591 u122 122),(R Z1230 u84 84),(R Z1230 u84 84)⟩⟩,⟨⟨Z174,(R (R Z1632 u28 28) u64 64),(R u92 Z3097 92),Z174⟩,⟨Z543,(R u37 Z1972 37),Z3505,Z543⟩,⟨(R (R Z930 u81 81) u84 84),Z2259,(R (R Z3922 u20 20) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1362 u25 25) u28 28),Z2661,(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨Z372,Z1770,(R (R Z3210 u110 110) u122 122),Z372⟩,⟨Z613,Z2042,Z3656,Z613⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2330,(R (R Z4022 u20 20) u84 84),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z2791,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1541,Z2859,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z471,(R Z1842 u44 44),Z3317,Z471⟩,⟨Z755,Z2117,Z3763,Z755⟩,⟨(R u85 Z1169 85),(R (R Z2460 u44 44) u64 64),Z4138,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1591,(R u58 (R u57 Z2948 57) 58),(R u65 Z117 65)⟩,⟨Z513,(R u37 Z1910 37),Z3432,Z513⟩,⟨Z797,(R (R Z2217 u111 111) u123 123),Z3864,Z797⟩,⟨(R u121 Z1274 121),Z2626,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R Z191 u84 84),(R Z1737 u33 33),(R u121 Z3137 121),(R Z191 u84 84)⟩,⟨Z554,(R u101 Z2000 101),Z3543,Z554⟩,⟨(R (R Z957 u17 17) u20 20),Z2263,Z3940,(R (R Z957 u17 17) u20 20)⟩,⟨(R u92 Z1372 92),Z2676,(R u92 Z1372 92),(R u92 Z1372 92)⟩⟩,⟨⟨Z404,Z1796,(R u127 (R Z3259 u123 123) 127),Z404⟩,⟨(R Z665 u69 69),Z2047,Z3665,(R Z665 u69 69)⟩,⟨(R u85 Z1106 85),Z2341,(R (R Z4026 u20 20) u84 84),(R u85 Z1106 85)⟩,⟨(R u85 Z1482 85),Z2796,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1545,(R Z2883 u64 64),(R u1 Z44 1)⟩,⟨Z486,Z1865,Z3322,Z486⟩,⟨(R Z775 u111 111),(R (R Z2166 u110 110) u122 122),Z3816,(R Z775 u111 111)⟩,⟨Z1182,(R (R Z2484 u110 110) u111 111),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z130 65),(R u127 Z1597 127),(R u58 (R u57 Z2952 57) 58),(R u65 Z130 65)⟩,⟨Z518,(R u101 Z1937 101),Z3437,Z518⟩,⟨Z808,(R (R Z2222 u111 111) u123 123),Z3875,Z808⟩,⟨(R u92 Z1316 92),(R Z2644 u123 123),(R u92 Z1316 92),(R u92 Z1316 92)⟩⟩,⟨⟨Z288,Z1753,(R u121 Z3150 121),Z288⟩,⟨Z559,Z2019,Z3613,Z559⟩,⟨Z981,Z2269,Z3957,Z981⟩,⟨(R u92 Z1430 92),Z2684,(R u92 Z1430 92),(R u92 Z1430 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1801,(R u127 Z3291 127),(R u65 Z437 65)⟩,⟨Z697,Z2052,Z3708,Z697⟩,⟨(R u85 Z1111 85),Z2345,(R (R Z4032 u20 20) u84 84),(R u85 Z1111 85)⟩,⟨Z1503,Z2806,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1553,Z2910,(R u65 Z70 65)⟩,⟨Z498,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3328,Z498⟩,⟨Z787,Z2170,Z3830,Z787⟩,⟨Z1197,Z2579,Z1197,Z1197⟩⟩,⟨⟨Z156,Z1606,(R u58 (R u57 Z2956 57) 58),Z156⟩,⟨Z528,(R u37 Z1959 37),Z3465,Z528⟩,⟨Z816,Z2253,(R (R Z3900 u20 20) u84 84),Z816⟩,⟨(R u92 Z1326 92),Z2652,(R u92 Z1326 92),(R u92 Z1326 92)⟩⟩,⟨⟨Z331,Z1758,(R (R Z3205 u110 110) u122 122),Z331⟩,⟨(R (R Z589 u28 28) u44 44),Z2028,Z3619,(R (R Z589 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2278 37),Z3977,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u92 (R Z1441 u84 84) 92),Z2767,(R u92 (R Z1441 u84 84) 92),(R u92 (R Z1441 u84 84) 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1813 u97 97),(R u127 Z3295 127),(R u65 Z449 65)⟩,⟨(R Z720 u110 110),Z2060,Z3746,(R Z720 u110 110)⟩,⟨(R u21 Z1132 21),Z2387,Z4114,(R u21 Z1132 21)⟩,⟨Z1514,Z2838,Z1514,Z1514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1533,(R u127 Z2850 127),(R u65 Z19 65)⟩,⟨Z462,Z1834,Z3303,Z462⟩,⟨Z749,(R u121 Z2106 121),Z3760,Z749⟩,⟨(R u85 Z1159 85),Z2435,Z4125,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1561,(R u121 Z2944 121),(R u1 Z92 1)⟩,⟨Z505,Z1905,Z3384,Z505⟩,⟨Z794,(R (R Z2195 u44 44) u59 59),Z3861,Z794⟩,⟨(R u121 Z1265 121),Z2594,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z176,Z1712,(R u92 Z3098 92),Z176⟩,⟨Z544,(R u101 Z1987 101),Z3521,Z544⟩,⟨(R (R Z932 u81 81) u84 84),Z2260,Z3925,(R (R Z932 u81 81) u84 84)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2664,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z400,Z1773,(R u127 Z3239 127),Z400⟩,⟨Z645,Z2044,Z3658,Z645⟩,⟨Z1076,Z2332,(R (R Z4023 u20 20) u84 84),Z1076⟩,⟨(R u21 Z1461 21),Z2792,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1542,Z2875,(R u1 Z36 1)⟩,⟨Z472,(R Z1843 u44 44),Z3318,Z472⟩,⟨(R Z772 u111 111),(R (R Z2139 u41 41) u44 44),Z3764,(R Z772 u111 111)⟩,⟨(R u85 Z1170 85),(R (R Z2461 u44 44) u64 64),Z4146,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u127 Z1592 127),(R u58 (R u57 Z2949 57) 58),(R u65 Z118 65)⟩,⟨Z515,(R u37 Z1913 37),Z3433,Z515⟩,⟨Z804,(R (R Z2219 u111 111) u123 123),Z3866,Z804⟩,⟨(R u121 Z1277 121),Z2639,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R Z270 u5 5),Z1749,(R u121 Z3138 121),(R Z270 u5 5)⟩,⟨Z555,(R Z2009 u111 111),Z3572,Z555⟩,⟨(R (R Z959 u17 17) u20 20),Z2264,(R (R Z3943 u20 20) u84 84),(R (R Z959 u17 17) u20 20)⟩,⟨(R u92 Z1373 92),Z2678,(R u92 Z1373 92),(R u92 Z1373 92)⟩⟩,⟨⟨Z405,Z1797,(R u127 (R (R Z3260 u111 111) u123 123) 127),Z405⟩,⟨Z671,Z2048,Z3666,Z671⟩,⟨(R u85 Z1107 85),Z2342,(R (R Z4027 u20 20) u84 84),(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),Z2797,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1546,(R Z2884 u64 64),(R u65 Z62 65)⟩,⟨Z489,Z1866,Z3323,Z489⟩,⟨Z777,(R Z2167 u122 122),Z3823,Z777⟩,⟨Z1190,(R Z2487 u110 110),Z1190,Z1190⟩⟩,⟨⟨Z139,(R u127 Z1598 127),(R u58 (R u57 Z2953 57) 58),Z139⟩,⟨Z519,(R u101 Z1941 101),Z3439,Z519⟩,⟨Z810,Z2250,Z3881,Z810⟩,⟨(R u92 Z1317 92),(R Z2646 u123 123),(R u92 Z1317 92),(R u92 Z1317 92)⟩⟩,⟨⟨Z293,Z1754,Z3158,Z293⟩,⟨Z565,Z2022,Z3614,Z565⟩,⟨Z982,Z2271,(R (R Z3963 u20 20) u84 84),Z982⟩,⟨(R u92 Z1433 92),Z2687,(R u92 Z1433 92),(R u92 Z1433 92)⟩⟩,⟨⟨(R u65 Z441 65),Z1808,(R u127 Z3292 127),(R u65 Z441 65)⟩,⟨Z698,Z2054,Z3716,Z698⟩,⟨(R u85 Z1112 85),Z2354,Z4070,(R u85 Z1112 85)⟩,⟨Z1504,Z2812,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1554,(R u121 Z2939 121),(R u65 Z71 65)⟩,⟨Z500,(R u101 Z1889 101),Z3339,Z500⟩,⟨Z789,Z2188,Z3854,Z789⟩,⟨Z1202,Z2586,Z1202,Z1202⟩⟩,⟨⟨Z159,(R (R Z1628 u28 28) u64 64),Z3052,Z159⟩,⟨Z531,(R u37 Z1960 37),Z3467,Z531⟩,⟨Z818,Z2254,Z3903,Z818⟩,⟨(R u92 Z1328 92),Z2653,(R u92 Z1328 92),(R u92 Z1328 92)⟩⟩,⟨⟨Z334,(R Z1760 u97 97),(R Z3206 u122 122),Z334⟩,⟨(R (R Z590 u28 28) u44 44),Z2029,Z3620,(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R u101 Z2320 101),(R (R Z4017 u20 20) u84 84),(R u85 Z1060 85)⟩,⟨(R u92 (R Z1442 u84 84) 92),Z2768,(R u92 (R Z1442 u84 84) 92),(R u92 (R Z1442 u84 84) 92)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1814 u97 97),(R u127 Z3296 127),(R u65 Z450 65)⟩,⟨(R Z722 u110 110),(R u121 Z2093 121),Z3752,(R Z722 u110 110)⟩,⟨(R u21 Z1140 21),Z2389,Z4115,(R u21 Z1140 21)⟩,⟨Z1515,Z2839,Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1536,Z2851,(R u65 Z21 65)⟩,⟨Z463,(R Z1839 u44 44),Z3306,Z463⟩,⟨Z751,(R u121 Z2109 121),Z3761,Z751⟩,⟨(R u85 Z1166 85),Z2437,Z4130,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u127 Z1583 127),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u1 Z102 1)⟩,⟨Z506,(R u37 Z1907 37),Z3390,Z506⟩,⟨Z795,Z2205,Z3862,Z795⟩,⟨(R u121 Z1268 121),(R (R Z2615 u49 49) u59 59),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z180,Z1726,(R (R Z3099 u122 122) u123 123),Z180⟩,⟨Z547,(R u101 Z1988 101),Z3524,Z547⟩,⟨Z953,Z2261,Z3932,Z953⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2674,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z402,Z1782,(R u127 Z3252 127),Z402⟩,⟨Z647,Z2045,Z3661,Z647⟩,⟨(R u21 Z1080 21),Z2333,(R (R Z4024 u20 20) u84 84),(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),Z2793,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1543,(R Z2880 u64 64),(R u1 Z37 1)⟩,⟨Z474,(R Z1844 u44 44),Z3319,Z474⟩,⟨(R Z773 u111 111),Z2152,Z3784,(R Z773 u111 111)⟩,⟨(R u85 Z1171 85),(R (R Z2482 u110 110) u111 111),Z4163,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u127 Z1595 127),(R u58 (R u57 Z2950 57) 58),(R u65 Z128 65)⟩,⟨Z516,(R u101 Z1932 101),Z3434,Z516⟩,⟨Z805,(R Z2220 u123 123),Z3868,Z805⟩,⟨(R Z1282 u81 81),(R Z2641 u123 123),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z284,Z1750,(R u127 (R u121 Z3143 121) 127),Z284⟩,⟨Z556,Z2011,Z3578,Z556⟩,⟨Z979,Z2265,Z3946,Z979⟩,⟨(R Z1393 u123 123),Z2679,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u1 Z411 1),Z1799,(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u1 Z411 1)⟩,⟨Z692,Z2050,Z3668,Z692⟩,⟨(R u85 Z1109 85),Z2343,(R (R Z4030 u20 20) u84 84),(R u85 Z1109 85)⟩,⟨Z1496,(R Z2802 u117 117),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1547,(R Z2885 u64 64),(R u65 Z65 65)⟩,⟨Z492,Z1869,Z3325,Z492⟩,⟨Z783,(R (R Z2168 u110 110) u122 122),Z3826,Z783⟩,⟨Z1191,(R u121 Z2516 121),Z1191,Z1191⟩⟩,⟨⟨Z141,(R u127 Z1599 127),(R u58 (R u57 Z2954 57) 58),Z141⟩,⟨Z521,(R Z1957 u110 110),Z3452,Z521⟩,⟨Z812,Z2251,Z3896,Z812⟩,⟨Z1322,Z2647,Z1322,Z1322⟩⟩,⟨⟨(R Z322 u5 5),Z1755,(R (R Z3182 u61 61) u64 64),(R Z322 u5 5)⟩,⟨Z567,Z2025,Z3616,Z567⟩,⟨(R (R Z983 u81 81) u84 84),Z2274,Z3966,(R (R Z983 u81 81) u84 84)⟩,⟨(R u92 Z1436 92),Z2690,(R u92 Z1436 92),(R u92 Z1436 92)⟩⟩,⟨⟨(R u65 Z443 65),Z1810,(R u127 Z3293 127),(R u65 Z443 65)⟩,⟨Z700,Z2057,Z3721,Z700⟩,⟨Z1129,Z2383,Z4076,Z1129⟩,⟨Z1512,Z2813,Z1512,Z1512⟩⟩⟩,⟨⟨⟨Z88,Z1556,(R u121 Z2940 121),Z88⟩,⟨Z501,(R u101 Z1891 101),Z3341,Z501⟩,⟨Z790,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3858,Z790⟩,⟨Z1218,(R Z2588 u122 122),Z1218,Z1218⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z1629 u28 28) u64 64),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z164 u20 20)⟩,⟨Z532,(R u37 Z1961 37),Z3500,Z532⟩,⟨Z927,Z2255,Z3914,Z927⟩,⟨(R Z1339 u122 122),Z2655,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨Z335,(R Z1761 u97 97),(R (R Z3207 u110 110) u122 122),Z335⟩,⟨(R (R Z591 u28 28) u44 44),Z2030,Z3632,(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R u101 Z2322 101),(R (R Z4018 u20 20) u84 84),(R u85 Z1062 85)⟩,⟨(R u92 Z1443 92),(R Z2778 u53 53),(R u92 Z1443 92),(R u92 Z1443 92)⟩⟩,⟨⟨Z455,(R Z1817 u97 97),(R u127 Z3297 127),Z455⟩,⟨(R Z723 u110 110),(R u121 Z2096 121),Z3756,(R Z723 u110 110)⟩,⟨(R u21 Z1142 21),Z2391,Z4116,(R u21 Z1142 21)⟩,⟨Z1516,(R u127 Z2840 127),Z1516,Z1516⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1725069 ok1725069)
