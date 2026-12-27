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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 18144022470681) (lf 138553901154406) (lf 18144022470681) (lf 18144022470681)) (lf 1597507) (lf 128108608413863)) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (lf 1035927981531652230) (lf 7969930299079227113608) (lf 8855504637150434525356)) (node (node (lf 29139004497941) (lf 13087522846) (lf 29139004497941) (lf 29139004497941)) (lf 16174686383) (lf 132506252353741) (lf 2056411)) (node (node (lf 1261025489527668744) (lf 136352327729216) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824091) (lf 9150593986187843240088) (lf 3391763))) (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (lf 53330676293649) (lf 117111747289221) (lf 66528037642341)) (node (node (lf 112711552966797) (lf 123154966773776) (lf 112711552966797) (lf 112711552966797)) (lf 1925293) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 117108257235077) (lf 14227767331) (lf 117108257235077) (lf 117108257235077)) (lf 12550856883) (lf 14698569875) (lf 17181917422)) (node (node (lf 981871590655615122) (lf 16107044931) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 68725987057749) (lf 3490079))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (lf 123708011454609) (lf 127007486189767) (lf 16175145189)) (node (node (lf 26939175854089) (lf 116558433779736) (lf 26939175854089) (lf 26939175854089)) (lf 11611185293) (lf 6376005711) (lf 141303419347121)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (lf 170427993604118) (lf 52232641372183) (lf 141304224751841)) (node (node (lf 103914654638235) (lf 123159530176596) (lf 103914654638235) (lf 103914654638235)) (lf 9298023808194401632412) (lf 53332689952801) (lf 3391789))) (node (node (node (lf 1122313) (lf 3441009) (lf 1122313) (lf 1122313)) (lf 125906229436549) (lf 57729259986953) (lf 68727060930661)) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 53331750395977) (lf 991333)) (node (node (lf 118208171532435) (lf 126456051843126) (lf 118208171532435) (lf 118208171532435)) (lf 2039989) (lf 123709622509769) (lf 3326211)) (node (node (lf 86441664369572614550798350) (lf 125359358771296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12819325087) (lf 130307766132933) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 35736342749209) (lf 16644923512) (lf 35736342749209) (lf 35736342749209)) (lf 1630403) (lf 1071984270166999238)) (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (lf 1450151) (lf 8560262142083443753096) (lf 62129856897103)) (node (node (lf 46732801155093) (lf 123155906297886) (lf 46732801155093) (lf 46732801155093)) (lf 11879686289) (lf 123709085524113) (lf 68726792364093)) (node (node (lf 1269787) (lf 14227767363) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 1794139) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 123705863954589) (lf 8412634141899923931268) (lf 132506789404901)) (node (node (lf 9961593105863934074886) (lf 131951059927056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 128655344124076) (lf 6241755205) (lf 62129722695729)) (node (node (lf 117110136348821) (lf 15435874339) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 5704818709) (lf 16779165886)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 68725987057693) (lf 3309861))) (node (node (node (lf 2617434119) (lf 3457383) (lf 2617434119) (lf 2617434119)) (lf 319523) (lf 127007083520135) (lf 136905372803273)) (node (node (lf 82209907429036952849055752) (lf 126454038577176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906218125) (lf 7449862223) (lf 8892402629997261095088)) (node (node (lf 47832446984211) (lf 15772057652) (lf 47832446984211) (lf 47832446984211)) (lf 855784546461073558) (lf 1540282755446259734) (lf 141304224555201)) (node (node (lf 720662262378037388) (lf 15772319828) (lf 720662262378037388) (lf 720662262378037388)) (lf 35738356211759) (lf 123709622460577) (lf 3309873))) (node (node (node (lf 40133852209157) (lf 3539313) (lf 40133852209157) (lf 40133852209157)) (lf 56628540137479) (lf 12101424440460528091144) (lf 110016382146554406048989228)) (node (node (lf 10403111059) (lf 123155772080156) (lf 10403111059) (lf 10403111059)) (lf 12819226767) (lf 53331750363153) (lf 1024085)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 2039961) (lf 136903762043033) (lf 3383707)) (node (node (lf 105014166282395) (lf 131956428636256) (lf 105014166282395) (lf 105014166282395)) (lf 12819226783) (lf 1044961022799544484) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 138554572243056) (lf 18143888220177) (lf 18143888220177)) (lf 46734143692805) (lf 1071983720075411622)) (node (node (lf 9887797121270329483268) (lf 98965710602256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1351817) (lf 12175328519692063703106) (lf 132507192058063)) (node (node (lf 86321931657363) (lf 131951999451166) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833297) (lf 8855378520966094717072) (lf 140754468946156)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 14698569883) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3277151) (lf 11074183301) (lf 11074183301)) (lf 123705863954577) (lf 56630687899719) (lf 136905372803303)) (node (node (lf 96217938927759) (lf 86871619387416) (lf 96217938927759) (lf 96217938927759)) (lf 3288702989) (lf 15906513101) (lf 13577312605488510992432)) (node (node (lf 7822230220957885309074) (lf 16912449571) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685058197) (lf 117112149942421) (lf 17249050817)) (node (node (lf 51131384569877) (lf 123158724870216) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472877) (lf 53332690034719) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3309933) (lf 10134560903) (lf 10134560903)) (lf 10773348923200854310916) (lf 7896134315035445444742) (lf 9150666052579048063176)) (node (node (lf 7674638256168252850316) (lf 136349643374616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 16040714439) (lf 2056419)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 1581239) (lf 118761685926038) (lf 9482761497348356702400)) (node (node (lf 846764701413179532) (lf 123159664394326) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115691405471) (lf 140752589553824) (lf 3522869))) (node (node (node (lf 84122371432583) (lf 3449251) (lf 84122371432583) (lf 84122371432583)) (lf 11745419399) (lf 114912455614661) (lf 132507057823917)) (node (node (lf 14161240211) (lf 15771861020) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 132505178595529) (lf 696373)) (node (node (lf 7896026205551489900690) (lf 116561118134336) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228341787) (lf 136903762026697) (lf 3326217)) (node (node (lf 105014032031887) (lf 15301697636) (lf 105014032031887) (lf 105014032031887)) (lf 1441187619047702576) (lf 57731273252903) (lf 3293509)))) (node (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (lf 53330676293661) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 95118293082253) (lf 13087408144) (lf 95118293082253) (lf 95118293082253)) (lf 1044931881714614408) (lf 1695939) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 12214255651) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607889) (lf 14698586323) (lf 140754468831420)) (node (node (lf 102815008776339) (lf 15435874371) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311901) (lf 68725987057755) (lf 3391773))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 56630687883271) (lf 16712016103)) (node (node (lf 113811198828687) (lf 105563317338136) (lf 113811198828687) (lf 113811198828687)) (lf 90673421238059478307602444) (lf 15906480269) (lf 141303419363565)) (node (node (lf 30238247673875) (lf 13087703092) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 972894631594852500) (lf 17248952545)) (node (node (lf 85837127663781805736280076) (lf 131954818023496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139100905971869) (lf 52232909938719) (lf 3244331))) (node (node (node (lf 11208417415) (lf 3309935) (lf 11208417415) (lf 11208417415)) (lf 15369347237) (lf 1646665) (lf 1958123)) (node (node (lf 1543675923) (lf 98966515908636) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 1712209) (lf 1859763)) (node (node (lf 118208171548823) (lf 116560447045686) (lf 118208171548823) (lf 118208171548823)) (lf 16711606425) (lf 123709622509781) (lf 3227907)) (node (node (lf 52231030431767) (lf 15772336214) (lf 52231030431767) (lf 52231030431767)) (lf 12953575599) (lf 1053968771944571074) (lf 3506487))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (lf 15503515783) (lf 119310502109321) (lf 139104127590605)) (node (node (lf 29138736029715) (lf 98966650126366) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446929) (lf 132505178595473) (lf 140754200363224)) (node (node (lf 10330320810210796666888) (lf 126456722931776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845873339) (lf 123709622395033) (lf 3293455)) (node (node (lf 855771900802187406) (lf 138553766936676) (lf 855771900802187406) (lf 855771900802187406)) (lf 12953575613) (lf 1612345848116068390) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3490121) (lf 155655) (lf 155655)) (node (lf 35736342749213) (lf 16107044971) (lf 35736342749213) (lf 35736342749213)) (lf 565315) (lf 131407143526599)) (node (node (lf 13490004101) (lf 3441021) (lf 13490004101) (lf 13490004101)) (lf 11879637157) (lf 8560226109437932765320) (lf 9298240007368015970476)) (node (node (lf 46731190542357) (lf 109961766567966) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783057) (lf 123709085556881) (lf 2056379)) (node (node (lf 119307280507017) (lf 138551351017536) (lf 119307280507017) (lf 119307280507017)) (lf 16845856923) (lf 9150562459341049888920) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3178845) (lf 4630683653) (lf 4630683653)) (lf 88521357631641) (lf 125907840311429) (lf 62129454227529)) (node (node (lf 918828891648401540) (lf 125353990062096) (lf 918828891648401540) (lf 918828891648401540)) (lf 1532079) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 117110136316053) (lf 14362001443) (lf 117110136316053) (lf 117110136316053)) (lf 12282388627) (lf 8043744303020015894674) (lf 140754267521214)) (node (node (lf 981886983952629915) (lf 16107724912) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472891) (lf 53332555767837) (lf 3522847))) (node (node (node (lf 1543626759) (lf 3539297) (lf 1543626759) (lf 1543626759)) (lf 7084274890716363292816) (lf 113812943986823) (lf 136904835899593)) (node (node (lf 44533509398543) (lf 117657945423896) (lf 44533509398543) (lf 44533509398543)) (lf 15906218149) (lf 7449747535) (lf 132507057660081)) (node (node (lf 30238247673863) (lf 125356405981236) (lf 30238247673863) (lf 30238247673863)) (lf 1396149973036613654) (lf 188022797295686) (lf 141304224751809)) (node (node (lf 103914386186389) (lf 125358553464916) (lf 103914386186389) (lf 103914386186389)) (lf 1564735) (lf 1585320401457348640) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 13745036271623) (lf 13745036271623)) (lf 1368103) (lf 57729259970569) (lf 68727060930637)) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 62128917192781) (lf 991317)) (node (node (lf 118209782145171) (lf 12214689846) (lf 118209782145171) (lf 118209782145171)) (lf 1581209) (lf 136904298930391) (lf 3350935)) (node (node (lf 86441664369572614550765582) (lf 126458870415456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 105015642808479) (lf 130307497435301) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 53328528793625) (lf 16912449643) (lf 53328528793625) (lf 53328528793625)) (lf 1728707) (lf 1071984270166999206)) (node (node (lf 13490135177) (lf 83572547584016) (lf 13490135177) (lf 13490135177)) (lf 1368201) (lf 647245) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 125354929586206) (lf 29139004465157) (lf 29139004465157)) (lf 16174686381) (lf 132505178546321) (lf 1711436585126035516)) (node (node (lf 10404369013426501156891) (lf 14228676692) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35738222026781) (lf 6376104027) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 88521357598865) (lf 1630279) (lf 136904835916005)) (node (node (lf 87420906365063) (lf 136349106503696) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 7315628109) (lf 62129722499121)) (node (node (lf 117110136283269) (lf 1925155) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 1531274456545656852) (lf 17249050873)) (node (node (lf 51131384569883) (lf 16913031292) (lf 51131384569883) (lf 51131384569883)) (lf 106115557138605) (lf 105180088500219139439820828) (lf 3162407))) (node (node (node (lf 4764917767) (lf 3506535) (lf 4764917767) (lf 4764917767)) (lf 1351717) (lf 127008023109831) (lf 16712081641)) (node (node (lf 6493974569610265067656) (lf 10201423896) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 14027448519) (lf 9445818464107209818288)) (node (node (lf 47832447049751) (lf 131953475846196) (lf 47832447049751) (lf 47832447049751)) (lf 1499317) (lf 1540282755446259734) (lf 141303956250849)) (node (node (lf 846764701413228692) (lf 131955623329876) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738356211743) (lf 140752589619408) (lf 3375413))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (lf 10846928735012479320070) (lf 12101532526851584983048) (lf 110016824868412175078228012)) (node (node (lf 12013723795) (lf 125354795368476) (lf 12013723795) (lf 12013723795)) (lf 16040583343) (lf 62127843385361) (lf 1024053)) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (lf 1116998272919437464) (lf 123709622493385) (lf 3178761)) (node (node (lf 88521357582479) (lf 136354475212896) (lf 88521357582479) (lf 88521357582479)) (lf 7084410014100092207262) (lf 1062975421309026468) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3457357) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 138555109113976) (lf 35736342732825) (lf 35736342732825)) (lf 97926681115943859833552900) (lf 1908841)) (node (node (lf 86321394720901) (lf 100065222246416) (lf 86321394720901) (lf 86321394720901)) (lf 1908901) (lf 1695949) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 136350046027806) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 8855446076609906933904) (lf 1153060609606910140)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 16846119067) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3293535) (lf 13221666949) (lf 13221666949)) (lf 123708011454623) (lf 47833655336967) (lf 132506789404873)) (node (node (lf 113810124972175) (lf 10200834072) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 14027432077) (lf 13577312605488510795824)) (node (node (lf 7822230220957885309060) (lf 100067638165556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148056213) (lf 119311307415701) (lf 17249018097)) (node (node (lf 85835946946058649289785356) (lf 125357748158536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472861) (lf 53332690001999) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 10773348927598900822020) (lf 8486430125394151096454) (lf 893035)) (node (node (lf 7674638256168252850312) (lf 138548666662936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719375) (lf 13893165199) (lf 2056403)) (node (node (lf 118207768879251) (lf 12214362166) (lf 118207768879251) (lf 118207768879251)) (lf 16711688375) (lf 972895731106496662) (lf 3162371)) (node (node (lf 1302559) (lf 125358687682646) (lf 1302559) (lf 1302559)) (lf 12953575611) (lf 1153045214162190496) (lf 3359031))) (node (node (node (lf 9731907719) (lf 3473785) (lf 9731907719) (lf 9731907719)) (lf 15503581351) (lf 119310502125765) (lf 139104396091597)) (node (node (lf 7748434236364146507923) (lf 131951865233436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622097) (lf 114912858284177) (lf 2039929)) (node (node (lf 7896026202252887867526) (lf 117660629778496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819341499) (lf 119311307448473) (lf 3178765)) (node (node (lf 105014031999119) (lf 15772450916) (lf 105014031999119) (lf 105014031999119)) (lf 1441187619047702560) (lf 61029808136231) (lf 3342661)))) (node (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (lf 35736342700049) (lf 117111478853765) (lf 66528037642343)) (node (node (lf 112710479126669) (lf 109960827043856) (lf 112710479126669) (lf 112710479126669)) (lf 10994736881380318609442) (lf 1794255) (lf 16040911055)) (node (node (lf 86321931657349) (lf 12885426211) (lf 86321931657349) (lf 86321931657349)) (lf 12282405043) (lf 14295916691) (lf 17249034479)) (node (node (lf 120407194820755) (lf 15436636262) (lf 120407194820755) (lf 120407194820755)) (lf 68723570745373) (lf 53332555816989) (lf 3490077))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (lf 123705863938193) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 783713206245908614) (lf 10201096216) (lf 783713206245908614) (lf 783713206245908614)) (lf 12685025453) (lf 1062963875027648652) (lf 132507192107217)) (node (node (lf 47830433718291) (lf 109963242962996) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 117112082825364) (lf 17248952513)) (node (node (lf 85837127663781805736230924) (lf 136352864600136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905906333) (lf 12913148743045081579550) (lf 3260715))) (node (node (node (lf 13355901063) (lf 3342703) (lf 13355901063) (lf 13355901063)) (lf 15369412773) (lf 44535120453701) (lf 1925347)) (node (node (lf 1812111379) (lf 100066027552796) (lf 1812111379) (lf 1812111379)) (lf 4228243471) (lf 53331750412361) (lf 1728691)) (node (node (lf 118207768879239) (lf 117659958689846) (lf 118207768879239) (lf 118207768879239)) (lf 1581237) (lf 119311441764553) (lf 3252619)) (node (node (lf 86440483642843358226989070) (lf 131955757547606) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12953575583) (lf 1876069) (lf 3522871))) (node (node (node (lf 84122371432581) (lf 3219847) (lf 84122371432581) (lf 84122371432581)) (lf 100617059360903) (lf 119311039013001) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 100066161770526) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681342992) (lf 123709085556937) (lf 2072827)) (node (node (lf 1261025489527685140) (lf 12885778496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12819325107) (lf 136904298930329) (lf 3326223)) (node (node (lf 855771900802154638) (lf 15435915366) (lf 855771900802154638) (lf 855771900802154638)) (lf 106115691421857) (lf 13208364209916567142438) (lf 3375433))))) (node (node (node (node (node (lf 548871) (lf 3539273) (lf 548871) (lf 548871)) (node (lf 53328528793629) (lf 16108052592) (lf 53328528793629) (lf 53328528793629)) (lf 581699) (lf 127008828350631)) (node (node (lf 10268844169) (lf 3473789) (lf 10268844169) (lf 10268844169)) (lf 1368229) (lf 8560262138234951729288) (lf 9298226494919463764140)) (node (node (lf 29138736029701) (lf 116558836432926) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 132505178579089) (lf 16846119099)) (node (node (lf 14563877015) (lf 13422362691) (lf 14563877015) (lf 14563877015)) (lf 9224227824150620029082) (lf 9150593986187843141784) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3244381) (lf 4630814725) (lf 4630814725)) (lf 88521357631633) (lf 125908377182341) (lf 66527500738633)) (node (node (lf 918828892453707908) (lf 126453501706256) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925295) (lf 5436448837) (lf 1974385)) (node (node (lf 99516339626117) (lf 15033172003) (lf 99516339626117) (lf 99516339626117)) (lf 12550824083) (lf 1744981) (lf 17181917374)) (node (node (lf 981886983818403986) (lf 16643981379) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 68725987057741) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3391845) (lf 2617368583) (lf 2617368583)) (lf 8265006124671490523280) (lf 127008023060679) (lf 16712016101)) (node (node (lf 44533509398537) (lf 123155503644696) (lf 44533509398537) (lf 44533509398537)) (lf 12684992653) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 47830433718279) (lf 126455917625396) (lf 47830433718279) (lf 47830433718279)) (lf 12282388631) (lf 188022797295638) (lf 141304224686305)) (node (node (lf 103914654638229) (lf 126458065109076) (lf 103914654638229) (lf 103914654638229)) (lf 35738356244535) (lf 1585320401457250336) (lf 3211569))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 40133315338247) (lf 40133315338247)) (lf 30239724199943) (lf 57729796874249) (lf 68727060930605)) (node (node (lf 12013707411) (lf 116558702215196) (lf 12013707411) (lf 12013707411)) (lf 12819226791) (lf 53331750395921) (lf 991285)) (node (node (lf 100615985488007) (lf 131953610063926) (lf 100615985488007) (lf 100615985488007)) (lf 2040001) (lf 123709622509721) (lf 3514795)) (node (node (lf 88521357615255) (lf 15033262176) (lf 88521357615255) (lf 88521357615255)) (lf 12819292335) (lf 1062977070778040516) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 53328528793617) (lf 16913358972) (lf 53328528793617) (lf 53328528793617)) (lf 1859779) (lf 1044962122311188646)) (node (node (lf 1155085) (lf 85771570872336) (lf 1155085) (lf 1155085)) (lf 1450149) (lf 647235) (lf 13503516619794991923246)) (node (node (lf 46732801187861) (lf 126454441230366) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 132506252353681) (lf 139105067180221)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311931) (lf 6241869851) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (lf 123705863954585) (lf 47834058006599) (lf 128108608659657)) (node (node (lf 96216999387271) (lf 138548129792016) (lf 96216999387271) (lf 96216999387271)) (lf 3288703013) (lf 100344827939109294114897932) (lf 62129454063665)) (node (node (lf 6641530511650192507012) (lf 16107044899) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170917) (lf 119311307530437) (lf 17249050865)) (node (node (lf 51129505521685) (lf 116561655005256) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472885) (lf 105181121517887267174711324) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (lf 29140078338053) (lf 118211393151111) (lf 16175145161)) (node (node (lf 7674566190327676371080) (lf 15771828248) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433647) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 47832446984199) (lf 136351522422836) (lf 47832446984199) (lf 47832446984199)) (lf 12282405017) (lf 119311441649815) (lf 141303956119745)) (node (node (lf 846764701413228684) (lf 136353669906516) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356146207) (lf 123709555343520) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10847144907794593103878) (lf 12101532530700077023240) (lf 139104396091621)) (node (node (lf 14161207443) (lf 126454307012636) (lf 14161207443) (lf 14161207443)) (lf 16040452239) (lf 62128917192721) (lf 827477)) (node (node (lf 6715326495144419672198) (lf 13087801408) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228358203) (lf 136904298930389) (lf 3211529)) (node (node (lf 105014166282391) (lf 138553498501216) (lf 105014166282391) (lf 105014166282391)) (lf 1581121) (lf 1062977070777794724) (lf 3547567)))) (node (node (node (node (lf 106662426886276) (lf 3391829) (lf 106662426886276) (lf 106662426886276)) (lf 53328528777241) (lf 117111747322053) (lf 62129454243941)) (node (node (lf 95117487743109) (lf 105562780467216) (lf 95117487743109) (lf 95117487743109)) (lf 1908913) (lf 1679555) (lf 16175194319)) (node (node (lf 99516339626131) (lf 138549069316126) (lf 99516339626131) (lf 99516339626131)) (lf 16174817457) (lf 8855446076609772716176) (lf 140754468946108)) (node (node (lf 120407060603027) (lf 15301640259) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 137453652033690) (lf 3293467))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 88521223381137) (lf 56629748359175) (lf 16175145191)) (node (node (lf 96217938911367) (lf 98966247473176) (lf 96217938911367) (lf 96217938911367)) (lf 7315234853) (lf 15906480325) (lf 13577312605488242360368)) (node (node (lf 1237015) (lf 105565196386356) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 118761551708356) (lf 17249018081)) (node (node (lf 85837127537679366701088780) (lf 126457259802696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 103915996946589) (lf 53332690001951) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3260783) (lf 13355786375) (lf 13355786375)) (lf 12148121765) (lf 8486466154191170060422) (lf 909419)) (node (node (lf 7674638256168252833928) (lf 86871887822876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449485359) (lf 16040714383) (lf 2056371)) (node (node (lf 87421443301511) (lf 13087719478) (lf 87421443301511) (lf 87421443301511)) (lf 1499289) (lf 118761685827734) (lf 3187075)) (node (node (lf 52231030448159) (lf 126458199326806) (lf 52231030448159) (lf 52231030448159)) (lf 12953575607) (lf 1153045214162190496) (lf 3424567))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (lf 12282290311) (lf 119310502125705) (lf 139104396091565)) (node (node (lf 1220629) (lf 136349911810076) (lf 1220629) (lf 1220629)) (lf 62126769446959) (lf 132506252353743) (lf 25233924200)) (node (node (lf 7896026205551489900678) (lf 123158187999296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12685107379) (lf 136903762026649) (lf 3293453)) (node (node (lf 720663361889681550) (lf 131956697071716) (lf 720663361889681550) (lf 720663361889681550)) (lf 1441187619047604256) (lf 1612349146718330950) (lf 3227975)))) (node (node (node (node (lf 2483101701) (lf 3473751) (lf 2483101701) (lf 2483101701)) (lf 53328528744465) (lf 125907571875973) (lf 62129454243913)) (node (node (lf 112711552868493) (lf 116557896908816) (lf 112711552868493) (lf 112711552868493)) (lf 1433773) (lf 1925327) (lf 16040911023)) (node (node (lf 99516339658901) (lf 548899) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 14698602707) (lf 17248936127)) (node (node (lf 120409073901723) (lf 876611) (lf 120409073901723) (lf 120409073901723)) (lf 95509714816837451367415836) (lf 68725718605853) (lf 3522845))) (node (node (node (lf 1543577607) (lf 3473761) (lf 1543577607) (lf 1543577607)) (lf 123705863905425) (lf 98531217785703672605851654) (lf 136905372803301)) (node (node (lf 927837191354310790) (lf 13087473688) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906250925) (lf 1695823) (lf 132507057856721)) (node (node (lf 17044108140551) (lf 116560312827956) (lf 17044108140551) (lf 17044108140551)) (lf 170428463505446) (lf 118761551593620) (lf 17248821441)) (node (node (lf 88521223397525) (lf 138551887888456) (lf 88521223397525) (lf 88521223397525)) (lf 7084401006900703232156) (lf 1843297) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3375473) (lf 13356032135) (lf 13356032135)) (lf 15369281669) (lf 40136939708425) (lf 2056427)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 62127843434569) (lf 137454121795762)) (node (node (lf 118209782161559) (lf 123157516910646) (lf 118209782161559) (lf 118209782161559)) (lf 12953493657) (lf 136903762043093) (lf 3260675)) (node (node (lf 86441664234464075638292494) (lf 136353804124246) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 105015911309471) (lf 13134568226422339960868) (lf 3277117))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (lf 127005875364007) (lf 128107668906121) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 105563719991326) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126800) (lf 132505178579145) (lf 16980599003)) (node (node (lf 1261021641035644936) (lf 15772155968) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12819325083) (lf 136903761928345) (lf 3457297)) (node (node (lf 855771350710796430) (lf 131956831289446) (lf 855771350710796430) (lf 855771350710796430)) (lf 12953559201) (lf 1612349146650951718) (lf 3408201))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 18144022437905) (lf 16643981419) (lf 18144022437905) (lf 18144022437905)) (lf 1614019) (lf 131407143297191)) (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (lf 11208532105) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 46730922074117) (lf 117658348077086) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849681) (lf 132506252353737) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 13423370312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1548349) (lf 9150593986187708924056) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9463472261) (lf 9463472261)) (lf 106113677910173) (lf 7822338331541218279556) (lf 66528037642313)) (node (node (lf 1171471) (lf 9664552976) (lf 1171471) (lf 1171471)) (lf 1925307) (lf 6241787981) (lf 62129856716849)) (node (node (lf 117108525670533) (lf 15301640227) (lf 117108525670533) (lf 117108525670533)) (lf 837769598330101906) (lf 6241820693) (lf 17181819070)) (node (node (lf 981886983952621714) (lf 16644595832) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021045) (lf 53332555702301) (lf 3227941))) (node (node (node (lf 4764852231) (lf 3359079) (lf 4764852231) (lf 4764852231)) (lf 303139) (lf 118210990497927) (lf 15638241481)) (node (node (lf 82209907429036952849072136) (lf 125354526933016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 15906349229) (lf 7449731143) (lf 9445818464107210014896)) (node (node (lf 47832447000599) (lf 12080472116) (lf 47832447000599) (lf 47832447000599)) (lf 12819292327) (lf 188022327394326) (lf 141304224686273)) (node (node (lf 6936696433977169445004) (lf 14227955796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738356244511) (lf 1585320401323032608) (lf 3244337))) (node (node (node (lf 40133852209159) (lf 3506545) (lf 40133852209159) (lf 40133852209159)) (lf 56628540203047) (lf 12101532530700077023300) (lf 62129722466349)) (node (node (lf 14161191059) (lf 117658213859356) (lf 14161191059) (lf 14161191059)) (lf 16040452263) (lf 62128917192777) (lf 1024101)) (node (node (lf 118208171532423) (lf 136351656640566) (lf 118208171532423) (lf 118208171532423)) (lf 16711688345) (lf 136903762043081) (lf 3547567)) (node (node (lf 88521357615247) (lf 15772418144) (lf 88521357615247) (lf 88521357615247)) (lf 12819292319) (lf 1062977070778040484) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 136355548954736) (lf 53330676293663) (lf 53330676293663)) (lf 1613893) (lf 1071984270166769830)) (node (node (lf 9887652997286160605188) (lf 86871082516496) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 15637815461) (lf 745551) (lf 16175194343)) (node (node (lf 83418980840616371454885892) (lf 10604077086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607917) (lf 8855446076609906966728) (lf 141304224653501)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 6376087579) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3244383) (lf 13221601413) (lf 13221601413)) (lf 106113677910161) (lf 56630151028807) (lf 15638257893)) (node (node (lf 113809185431687) (lf 85772107743256) (lf 113809185431687) (lf 113809185431687)) (lf 4094042157) (lf 14027432133) (lf 13577312605488510992464)) (node (node (lf 7822122132367603810436) (lf 16643981347) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685058213) (lf 119311307530389) (lf 17249050849)) (node (node (lf 51129237020685) (lf 117661166649416) (lf 51129237020685) (lf 51129237020685)) (lf 106115557073053) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (lf 10773132750418740527108) (lf 127008023044231) (lf 16712016073)) (node (node (lf 7674638247921714299016) (lf 131951596797976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719399) (lf 14027448463) (lf 9445818463007429755056)) (node (node (lf 84023517546408279781031942) (lf 138550545711156) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16711606453) (lf 118761685926086) (lf 141303419248833)) (node (node (lf 846763051944411276) (lf 138552693194836) (lf 846763051944411276) (lf 846763051944411276)) (lf 34638307647519) (lf 140752589619360) (lf 3506485))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282355879) (lf 12101532530700077006856) (lf 132507057823949)) (node (node (lf 12013756563) (lf 10469859356) (lf 12013756563) (lf 12013756563)) (lf 8781505959783715618958) (lf 123709085573321) (lf 827445)) (node (node (lf 7895918115861830975622) (lf 109964048269376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094124059) (lf 123709622493337) (lf 3227913)) (node (node (lf 87421577519247) (lf 126459138850916) (lf 87421577519247) (lf 87421577519247)) (lf 35738356260913) (lf 1892455) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (lf 53328528777233) (lf 125907840344261) (lf 66527500755045)) (node (node (lf 112709673787525) (lf 9664225296) (lf 112709673787525) (lf 112709673787525)) (lf 1908873) (lf 1794253) (lf 16175194287)) (node (node (lf 117108525670547) (lf 12080021539) (lf 117108525670547) (lf 117108525670547)) (lf 16174686353) (lf 14430150867) (lf 139105000063164)) (node (node (lf 120409073885339) (lf 15302418532) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311917) (lf 53332555817045) (lf 3326235))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938201) (lf 56630687948871) (lf 136904835915977)) (node (node (lf 113810124955783) (lf 100065759117336) (lf 113810124955783) (lf 113810124955783)) (lf 7315365933) (lf 13758931085) (lf 13577312604388730732592)) (node (node (lf 17044108140563) (lf 12080144436) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 118761551708308) (lf 17249018049)) (node (node (lf 85837127663781805736280084) (lf 13422649416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100905971885) (lf 53332689936415) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (lf 11611185285) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 1204243) (lf 10469269532) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 1071971074416623758) (lf 1859795)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (lf 2039991) (lf 118211594469526) (lf 3195139)) (node (node (lf 52228882915351) (lf 14362173526) (lf 52228882915351) (lf 52228882915351)) (lf 106115691307167) (lf 15504023779) (lf 3473719))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (lf 15503646887) (lf 119311039013061) (lf 132507057627309)) (node (node (lf 15944596496403) (lf 138548935098396) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446957) (lf 123709085573265) (lf 17249018073)) (node (node (lf 1253401) (lf 125357211287616) (lf 1253401) (lf 1253401)) (lf 12685107355) (lf 136904298930377) (lf 3211535)) (node (node (lf 855771900802187414) (lf 136354743648356) (lf 855771900802187414) (lf 855771900802187414)) (lf 1441187618913386528) (lf 1612349146718330918) (lf 3293511)))) (node (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (lf 53330676293657) (lf 125908377247941) (lf 66527500755017)) (node (node (lf 112710479093893) (lf 117657408552976) (lf 112710479093893) (lf 112710479093893)) (lf 1532077) (lf 1794243) (lf 131407143362735)) (node (node (lf 117108525703317) (lf 13422362659) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 14430134419) (lf 16846282943)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187765) (lf 53332555767885) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (lf 123708011454617) (lf 118211393167559) (lf 132506789388489)) (node (node (lf 1187857) (lf 109961363914776) (lf 1187857) (lf 1187857)) (lf 12684992677) (lf 5436465223) (lf 141303419347153)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (lf 170428463505430) (lf 1761367) (lf 141304224751857)) (node (node (lf 88521223397517) (lf 117661971955796) (lf 88521223397517) (lf 88521223397517)) (lf 9298023808194401697964) (lf 53332690051153) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3408241) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 125906229502117) (lf 44535120453641) (lf 1941613)) (node (node (lf 1234000593027235859) (lf 10469531676) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 11879702695) (lf 62128917192783) (lf 1024121)) (node (node (lf 100615985488019) (lf 125356540198966) (lf 100615985488019) (lf 100615985488019)) (lf 1482905) (lf 119311441764505) (lf 3293443)) (node (node (lf 86441664369572614550798358) (lf 138552827412566) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819325111) (lf 130307497681093) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (lf 127005875298439) (lf 8560262142083443769540) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 10603749406) (lf 15944596496389) (lf 15944596496389)) (lf 11879702673) (lf 114912724066449) (lf 16980598971)) (node (node (lf 1261025489527685128) (lf 131954281152576) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16845889723) (lf 8265118743802991411352) (lf 3522833)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 9445602264933595480224) (lf 131407277777095) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x285610183cb07e5 0x150a50bc4310a85 0x259250cc4370b66 0x1c5a50dc9610c36) (w 0x21c441d4a1d870e 0xb040e34a1f8f1a 0xf6415442c1857e 0x220442243d387a6)) (q (w 0x1da440c8548908b 0x16d4510c17f0f12 0x28962da85489447 0x1f4a513c8891031) (w 0x28ae3c48a299112 0x28be0bd8a2d867e 0x5ea43fc88110fd 0x9543404a31828e))) (q (q (w 0x14c425a833504b6 0x1b4c3904a338db6 0x19b40198428946b 0x1bf438885350a6e) (w 0x38c0cf4a378a32 0x289c3c44a39837a 0x5251ec5451477 0x14d429b8033022e)) (q (w 0x1c443698536947f 0x290e0a5833e9483 0x52522c6fb0e21 0x151a523c15102aa) (w 0x10fc2aa4a498296 0x4ac20d85389497 0x28960a08a24949b 0x2912527c3691301)))) (q (q (q (w 0x1d044ba4a518e56 0x1d344c14a538e86 0xaa23a6ca5313da 0x24f21e8c3d107ae) (w 0xf5e4a6893b0ae2 0x26044b7857112e1 0x15d42be89ac94a7 0x26ec2b989cc94ab)) (q (w 0x15c44604a5594aa 0x295652a88d1117e 0x15ee2be857b1361 0x15ec4f585791375) (w 0x22fc2bb88c48af7 0x1e622bdc57b11a2 0x295e41c87999102 0x296637d87310e29))) (q (q (w 0x260a52dc1230a6d 0x291252ec7370e56 0x25fc4bb8a5f8cda 0x21ec4044a619306) (w 0x293e1b18a4e94c7 0x2962532c6fb0e29 0x222441b4a67875a 0x1bec1db871494d3)) (q (w 0xfa41544a6b8e5e 0x26c42b989c094db 0x15e42b789ac94df 0x1cac37c4a6f94de) (w 0x29ce41b85c494e3 0x24f453ac5170aa1 0x186c35a4a77927e 0x1d9441f85c494f3))))) (q (q (q (q (w 0x1cc44c04a7b8fd2 0x207253eca5d1426 0x205253fc84910ca 0x19b42f248159102) (w 0x25bc2b989709503 0x2a1632385e49507 0x2a1e1b1835512a1 0x150a544ca691031)) (q (w 0x150a545c7691032 0x11143064a8d9512 0x20fe420883e951f 0xd6c45c4a918fd2) (w 0x105429a4a9386be 0xd7c1b4894c952b 0x2a6637d8712952f 0x95412d89f30551))) (q (q (w 0x2a7622385549537 0x1f8254fc72f14c9 0x48c4724aa19452 0x105429e4aa391b2) (w 0x2a9e11181f4954b 0x2732554c65f0e2d 0x1c62555c94d0246 0x2a342e24aad8cda)) (q (w 0x1e6e3b2879a955f 0x2ac61af83631269 0x2ace4a581231395 0x12443de8835101d) (w 0x1a5c1544ab58536 0x111c00a4ab78cb2 0x2aee1d687149573 0x1efa55ec3870e29)))) (q (q (q (w 0x14da3dfc29b0ec6 0xee438a4abf8a2e 0x2b0e11181869583 0x2a8c08e811f1279) (w 0xd7c1aa8932823b 0x121425784869547 0x1f3644087cc958b 0x14f24d3c9a70029)) (q (w 0x231a563c415022e 0x2b02564c8cf0c42 0xf7c1544acb8df6 0xcd436d853a959b) (w 0x2ae2567c25b0832 0x8fc4b94ab98812 0x21c44374ad193a2 0x211a569c7e510df))) (q (q (w 0x1bf42ca48479112 0x1f3c3cd81b295ab 0x1ef414d4ad78656 0x14840ca85948f7b) (w 0x1da440c8544832b 0x5256dc83715b3 0x56c0a989019202 0x291c4834add82b2)) (q (w 0xfca523cadd131e 0x1bbc4d94add9542 0x4ac018893b0bd2 0x14dc07080150066) (w 0x11444d685170aa2 0x1814300805d0812 0x2b86018853c95bf 0x5420a81270a79)))))) (q (q (q (q (q (w 0x28fc28c851b0942 0x2b96043818695c7 0x234a19dcaa10675 0x10642f44ae78dd6) (w 0x2bae38286dc95d3 0x2b9a576c6eb1169 0x22d430086f90e56 0x2bc610788b095df)) (q (w 0x2bce2488a6310a5 0x10242288517147d 0x207c2a14a3f80ba 0x206a57ac7d90eca) (w 0xd84577481b90e2 0x2bde43887fe95df 0x2bee2368af99076 0x1bec469836115d9))) (q (q (w 0x1bec3904aed8e42 0x1f5643887d495fb 0x2bb257fc14b1161 0xb0c3414aed8dee) (w 0xaa2580c5e50bd2 0x1f4a581c3a7076e 0x2bb45774a6994d2 0x64c2ca4aed8c0e)) (q (w 0x2c1633c85e495df 0x1b72583c6790bcd 0xaa2584c3250dfe 0x1d82585c3a90776) (w 0x1c0436e47618ec6 0x2c341829f064e 0x1284580851d084e 0xc8436e476386c2)))) (q (q (q (w 0x1c1628e8705161b 0x1f64587c841103d 0x2c4e37e86dc9623 0xfca58ac6f11181) (w 0x2a342e14b179522 0x8740698894951b 0x2c6e27385c69633 0x1b1c26586770941)) (q (w 0x1b1233bc4090d9a 0x1be258ec6cd057a 0x1bac49e4b1f8aba 0x2c8e1b08b1f1643) (w 0x2c8c1b086eb127d 0x236404c80ce9647 0xfcc03583991122 0x1da43c487e102fe))) (q (q (w 0x24ec0a383430fa6 0x24d2592c6eb1266 0x2c62592cb250dd6 0xa2c59281ff043e) (w 0xf6c15483610512 0x1c0c1e182e5068e 0x134c26587210e4e 0x98c2048451093a)) (q (w 0xa26591853f00ba 0x1f643b2881f0a8d 0x51c131828b8686 0x1d943ec83409633) (w 0xf0c3934765903e 0x15c413b89591632 0x2c8c21586f90512 0x1c82144c6010c0e))))) (q (q (q (q (w 0xd1c1b283eb06fe 0x181c144872705ca 0x1b1458e86848513 0x2bb437482888d0b) (w 0x207e38182a88513 0x288a557c4e7155d 0x89446f4a238282 0x21044014b19912e)) (q (w 0x2c8e3b387929007 0x1712592c13502fd 0x40c46c4b2789da 0x2cae26c85c69653) (w 0x1d663ad8759000d 0x2baa3adc19103ed 0x1d9c3ed4aeb8a3a 0x2cb613982a88fb7))) (q (q (w 0x1f42597c1910399 0x2be42e347d18ece 0x1c0c19286dc9663 0x2cd627384669667) (w 0x12423dcc7b90535 0xe7c154480b9016 0xed41d282a8873f 0x218e4328862966f)) (q (w 0x171c35b8b39907a 0x2cf637689f89677 0x284259fc72b13f1 0x2cf25a0c72b0e66) (w 0x1c045774b3d95fa 0x2cf63038b3c9687 0x2cf659e86ed167d 0xaa45a2c67d0bcd)))) (q (q (q (w 0x1c0438182850942 0x102439382e50e42 0x17a425a8762968f 0x1ccc13b82850bce) (w 0x18042048a0d168e 0x112c22286050c0e 0x149459e872b0c0b 0x181c59e860515fa)) (q (w 0x21a2302c6e90a4a 0x1d8e3f586b70ece 0x1bb43b3c6f11285 0x2d1e378893a967b) (w 0x1e3c400c8651001 0x2ca60848b289693 0x24ca5a5c0ef064d 0x13b444d4b4d8de2))) (q (q (w 0x24c0e84b4f89ce 0x2d4e3f283f496a3 0x2d560c08a1f0b8d 0x23725abc67b0bcd) (w 0x1e2a5acc21f042a 0x1d4c0034815902a 0xd844a747538eaa 0x1d942a347558de2)) (q (w 0x2d764b48b5b828e 0x2bb413b82630856 0x151a302c60513be 0x2d865188b5f9476) (w 0xd944c14b63828e 0x207e32e881e96cb 0x18125b3c7010e51 0x51c1a046058dd2))))))) (q (q (q (q (q (q (w 0x288a5b5c26316d3 0x21c43c64a238416 0x5ec5b6c7e50f1b 0xd0a5b8c3f516df) (w 0x1cac3024b738796 0x2dde37d872296eb 0x2bf25bcc3c30685 0x18145ba8b7b8c0e)) (q (w 0x2dd60a088fa8c0b 0x6025bec57108a1 0x1cac5bd4b7f80d2 0x2e0607a853696f7) (w 0x2e163c48b8382f6 0x17a25c3c55d157d 0x20642a34b89884a 0xfdc5b6817e9033))) (q (q (w 0x2e361f387289717 0x18144e783611641 0x1bac4e74b8f96f6 0x1da43e983409723) (w 0x2e5637589689727 0x2b8a5cbc18f0395 0x17420484510ae2 0x2e6604c80d095c7)) (q (w 0x2b8c222855d147d 0x2b8e5bd8b94947f 0x2e145cdc1350aa1 0x4d41a04b858a2e) (w 0x2e143b487d30aa2 0x2e3c131855d0a2e 0x277a3b4caed043e 0x1bac3b487d396b6)))) (q (q (q (w 0x2dec57682630856 0x1bac4c1476995c6 0x1da65bd876915c7 0x1da41f686eb14b9) (w 0x152454485c48ed3 0x2d265a4817e970b 0x14f25cec2770ed1 0x3d429d4b9f884a)) (q (w 0x146c19186dc9743 0x45c0c780f29747 0x2e9e1f08728974b 0x33404c881f0552) (w 0x16a447c88d9044a 0x139c5c285c70b6a 0x1ac39988911296 0x24d410f817f00c2))) (q (q (w 0x22243c488370e6e 0x24ec49981471032 0x9cc3b4893f129e 0x2bb4303842b04ee) (w 0x132c24e836116f6 0x1cde220844b09a6 0xd5c4ef826316b9 0x10ac22587370512)) (q (w 0x2df2144cb7b15da 0x1cde20486f9163e 0x1e4c53b81351705 0x139c2e388430fda) (w 0x145c29f87331296 0x253c2d482150aba 0x2e744a48a3f11b2 0x1024228855d15be))))) (q (q (q (q (w 0x18141b08b7b15da 0x18045c782890e6e 0x1b9c4a1460580ba 0x122453bc4190f27) (w 0x5fc2e3806109b2 0x8542d48789106e 0x28fc40c88d91112 0x24fc4a78949028e)) (q (w 0x2bb421587691266 0xa2439b836116f6 0x18142b8844500ba 0xa261ab8b8f0c02) (w 0x32c069809b0a1d 0x2a442e34605846a 0x2a5a40cc3f50ed3 0x139c5c24a3f8de6))) (q (q (w 0x2bb637889ce95bf 0x143a5aec07b0199 0x2dee06980cb0966 0x1b325bec08501a5) (w 0x1bc44b84b838e7e 0x2e763958afc971f 0xa225d4c1930395 0x298c416428986d2)) (q (w 0xefa416c5bb0922 0x1c0c5d34a6386ee 0x2eae374893c974f 0x2df21cfc3ab073d) (w 0x15d437c43ab862e 0x2eb6375894096fb 0x2eb42b686e91641 0x1f4c4b44b218df2)))) (q (q (q (w 0x98c37d8b2111a6 0xcec1fa47d38856 0x2c862bb86f88677 0xa241b087d30e41) (w 0x27023e9c6010c0e 0x158c4a08baf8de2 0xd843e98b1f0df2 0x1c9a300c2890c02)) (q (w 0xda43038601068e 0x1f4e25a85e68c03 0x1ac25d8c4cb0b99 0x84c5b14bb38cbe) (w 0x197c2f34bb58206 0x2dbe5b783f6976f 0xfda5dcc5170a71 0x2eb25ddc3990426))) (q (q (w 0x1cd439589ed06c2 0x11b2300c2890c02 0x2c40694bad89d6 0x18ac2eb860c977b) (w 0x2c004816e977f 0x2f0e04c81d09783 0x153a5e2c69d0551 0x147c2a94bc78a3a)) (q (w 0x28341cf4bc982c6 0xebc154439f875a 0x175c30543a18742 0x21c643888609797) (w 0x17525e6c6870bf5 0x21944244bcf89f6 0x1ffe43887fe9093 0x21c6131842b0c19)))))) (q (q (q (q (q (w 0xe125e8ca2710d9 0x156453a4bd38322 0x2f5e343860897ab 0x273a5ecc1910395) (w 0x2f7636f8bdb8dc6 0x18325efc66d0e25 0x48c29c4be180aa 0x2f96368872297c7)) (q (w 0x2f8a5f3c4eb08dd 0x141c3664be38a2e 0x12e40524be98c7e 0x1d863b0800697d7) (w 0x34a5f6c0b103f5 0xf945664bef8156 0x2b3615183c087cb 0x1b725f8c6870e51))) (q (q (w 0x1fb43f54bf386f2 0x2fd605984d68fd7 0x121a5fbc81f0e45 0x5c25fcc5070c66) (w 0x4ba0b8c175001e 0x222a097c00f0012 0xe8c154417589d6 0x175c3044bfb8762)) (q (w 0x1e8e3f687a297fb 0x207a5fcc44917f1 0x2ffe39387250d2e 0x29b63478ba714da) (w 0x1c92600c6d10bd5 0x300e40f82a907c2 0x1a8a22bc40908ad 0x102422946a38cb2)))) (q (q (q (w 0x176620685d888a7 0x148a228c40908a1 0x101c21345238816 0x10a62038428884f) (w 0x1152525c5611495 0x195c34044558812 0x1a0e32b86828d03 0x2f8a1c0c3811695)) (q (w 0x194c3354b4b8abe 0x19a632986688cd7 0x9b2135c24904d5 0x100c209426d8492) (w 0x10ee202843a8827 0x93a21ec4050879 0x1954346424f848e 0x94612382508d1b))) (q (q (w 0x2dca123c24704a5 0xa8433b42538296 0x19de24f8a368543 0x1a519c6571465) (w 0x1d5c003475f8ebe 0x1e3ae80068eaf 0xa6a06fc78101bd 0x1edc14d475d8f6a)) (q (w 0xa6e3dd829a8f03 0x124215cc7c10571 0x202424847b5900e 0x1eee40684908f6f) (w 0x12423e0c80f0921 0x204c25644919022 0x1e7e444879e895b 0xae206fc88101bd))))) (q (q (q (q (w 0x21943be42b99102 0x12b643284ac8efb 0x1e823c8c8410f21 0x1fb43ce47a19082) (w 0x1dfe3f6877e8f3b 0x1d723d5c8790f55 0x21e43da475d90f2 0x1d5e43d87568f6b)) (q (w 0x1eda3c0c87b0f01 0x21ac3b747b790f6 0x1e0e43587828edf 0x1eba3d3c86b0f4d) (w 0x21ac3f747af90d6 0x1fbe43587f48fdb 0x1a3fac85710a9 0x215c14d400790ae))) (q (q (w 0x1eee42b87ba8537 0x1de23bac8350ee9 0x20d43ca4779906a 0x1fc641a87f08f2b) (w 0x20a23fbc8350fed 0x20d44194807906a 0x1d7e41a875e9013 0x1dea3e0c8350f81)) (q (w 0x1f7c3cb477b8fbe 0x1ece3ef87b28f2f 0x523b8c7df0ee1 0x102c00a44998932) (w 0x101e20380148817 0x52200c4010029 0x103400a44098812 0x125624a8014881b)))) (q (q (q (w 0x5224fc49f0029 0x261c00a47df932e 0x203e4c58014901b 0x52408c96d0029) (w 0x268c00a48139356 0x20ce4c780149053 0x5241ac9550029 0x22f400a48419336)) (q (w 0x215e4c9801490ab 0x52432c9390029 0x238400a486b9132 0x4e00984a0802b) (w 0x1282006c00d0941 0x125c33b40118022 0x146c20d840a8943 0x269a33bc5370a7a))) (q (q (w 0x282400680110026 0x21ee1e58a4290f3 0xcfa440c2770c19 0x140436248898fb6) (w 0xb1c38a46c58cde 0x1b4c45ec6811133 0x290429b853d096a 0x24e656983f291c3)) (q (w 0x1b8c4aac6e11385 0x24ec218894492db 0x18d434786c6930f 0x1c9417583ea9317) (w 0x250a4c7c6fb15fa 0x25924c9c94b0c42 0x240a4cbc95f0c42 0x26ca4cdc90b0c4a)))))))) (q (q (q (q (q (q (q (w 0x26b24d1c6210c4e 0x272a4d5c9c30c4a 0x27f251bc9c30c42 0x2362520c6170c42) (w 0x1c425f1c3930732 0x1b844fc48bd917a 0x13d42e54c058dbe 0x1b843728942980f)) (q (w 0x14d425a88bc9813 0x303652286fb1817 0x303e49d86251285 0x14e2608c21f1635) (w 0xba40654c138ab6 0x205429542e185c2 0x168c0818181102b 0x2cc6598846e982b))) (q (q (w 0xaa260bc6fb0e49 0x1d62186c30d0606 0x138c2484c198272 0x4544074c1b89be) (w 0x307e3698552983b 0x170a610caa90d6d 0xc745e945b18b62 0x194c32a86b09847)) (q (w 0x1bf428e8aee984b 0x147c0b080f2984f 0x4540c7831f01e7 0x53c00387869853) (w 0x1f04428866a829f 0x30ae09c833e8f0f 0x30b61ea83db11f5 0x5ea617c5970b61)))) (q (q (q (w 0x1c52618c0fb026e 0xa6c3ee4c338dfe 0x2ac0fd429b873a 0x1cc41ed8c16873b) (w 0x1e00387848fbb 0x2372052c4b70149 0x10023c2c895044a 0x14da61ac1190256)) (q (w 0x10fc2a74c378252 0x38c0958ab89873 0x21e42ca85370a9e 0x145c2ad8c39152a) (w 0x3dc3af4c3b8df6 0x440098810987b 0x1fc06a4c3f801a 0x1cc460b4c418126))) (q (q (w 0x2fbe03a8bee9887 0x32a622c65f0d5d 0x138c2e34c478132 0x194c32a86ae9893) (w 0x313626486ae9897 0x2e6a60cc1431831 0x92448f83410ab6 0x4fc19f4c4f8a2e)) (q (w 0x314e0b38a9c98a3 0x171a62ac7a303bd 0x156c29b4c578b42 0x2fbc4d34c598252) (w 0x59c4d34bef9882 0x3d40c04c4182c2 0x1f0e3ae87c298b7 0x154262ec4450a9d))))) (q (q (q (q (w 0x2bf262fc5170ab6 0xf9c60b4c618e5a 0x1e003810e98c7 0x17d2632c04b0bf1) (w 0x3192633c4c50992 0x2c8c43b4c658092 0x31ae3ac87c698d3 0x16b2636c68f0d99)) (q (w 0x1d6441380fb01ee 0x25aa637c80b0f76 0x31c64d489a10e8e 0x1c52639c67507a1) (w 0x25fa63ac3350daa 0x260a63bc72d0e62 0x31e663b8a110e76 0x31ee16882d303c5))) (q (q (w 0x14ea63ecc690de9 0x145c62c4c7f8a2e 0x36606c800698b3 0xfca640c035080d) (w 0x11ba641c38d078e 0x443ef4c8589d2 0x31fa643c00d0026 0x200c43a4c89881e)) (q (w 0x145c094853a9917 0xfdc56986f4991b 0x30fe4be8c3e95a7 0x317e4c48c5f1309) (w 0x2a62647c69515f9 0x342648c3b70cea 0x2992649c0b309f2 0x4c2044c958e5a)))) (q (q (q (w 0x1f044288668992f 0xffc63986ce9933 0x1a4c13e860a98e7 0x32763968c909937) (w 0x4c00680111065 0x2be423749d993b2 0x8945f74af98b8a 0x327e368872897df)) (q (w 0x154a650c39911e9 0x155a651c44702d6 0x2bec2e34ca58a2e 0x2c8c62d8c7e95f7) (w 0x171457c8843081e 0x1e343f283f295f3 0x329e5b6818098b7 0x78a654c6ff0e2d))) (q (q (w 0x28a419f4cab8f42 0x1e3c400846e995b 0xc141e98bf688df 0x1c9a5fbc73b061e) (w 0x8bc6394caf87b6 0xc663a383190a16 0x31762ad851718b9 0x7ae06a81eb019d)) (q (w 0x183430482e70551 0x1c5433a86d10dfe 0x1bfc3894c738e32 0x2bf41758c029963) (w 0x183a659cc91182e 0x19d43894cb58d26 0x5b265bc2a91606 0x320265cc54f00b6)))))) (q (q (q (q (q (w 0x342144cbb8022 0x32fe368860a997b 0x18c4399868f0e42 0x1c8436886089983) (w 0x330434782891987 0x2ffa660c7330c62 0x28ac1a14cc587d2 0x16ea663c17f1457)) (q (w 0x1ccc58f45bb8b16 0x332e3958a989993 0x171a666c4cb0a1d 0xc141544ccf89ca) (w 0x10ac2ab430f861e 0x1712669c13519a3 0x5266ac181143e 0x325a66bc1290256))) (q (q (w 0x1f8264bc43f088e 0x4642044cd9995a 0x337628b8a4c99b7 0x171a66fc31d0669) (w 0x46466b4ce19086 0x2d4e3c68b5299af 0x14e22ecc65b0bb1 0xbac3514ce38232)) (q (w 0x339e60b8afd19cb 0x102a65cccb90aa1 0x1a543424ce98a3e 0x33ae04d81d08d0b) (w 0x6da676c6731489 0x2c40684cef8f3a 0x1a5c1f4872299e3 0x33d605580ca99e7)))) (q (q (q (w 0x241a67bc7330df1 0x1ac6424cf9827e 0x119c26285c4990b 0x19c0bf4cfb89b6) (w 0x33fe1cb83f699fb 0x4fc680c3cb067d 0x341625a84289a07 0x10ea633cc670b89)) (q (w 0xf2c0f1443b809a 0x1f0c17e41e3827e 0xf24133833c8f87 0x342613483409a0f) (w 0x1ef43dc875f1832 0x130c25f85f49a17 0x119c4c244c398ce 0x342633c4050806))) (q (q (w 0x1712013c0d3004e 0x4fc5b94d0d8b6e 0x1806300860a96e7 0x13442294d0f8c12) (w 0x21d22ffc5ff1a23 0x52c2a24d13907e 0x174e27785d29a2b 0x1c4268bc4d308ad)) (q (w 0x19b43884d198e8a 0x2fde3478bf69a37 0x170a5f0c05317c1 0x344c2e24d1d95b6) (w 0x34863988b769a3f 0x1ada691ca27142d 0x1dc2054d2589da 0xbe42768b3a80ef))))) (q (q (q (q (w 0x16d42188b849a4f 0x10bc2fa4d2989ce 0x1364241442f8d12 0x34b633d87169a57) (w 0x179a697c687174d 0x2b62698c67104be 0xa243054d338296 0x16d42e242898c12)) (q (w 0x175c2f34d35841e 0x18ac2eb85e49a6f 0x34ee09a85449a73 0x1ac269ec3b314b1) (w 0x175c1444d3f85e2 0x29fc2fc4d418c56 0x350e28b853494ff 0x35162b584190a69))) (q (q (w 0x151a55fc559157d 0x10c42a34d47944e 0x351c3fd846c9a93 0x16642d78d1c9a97) (w 0x353e124833c9a9b 0x225a6a8c1470a8d 0x1364286846900d6 0x1b726a9c403080a)) (q (w 0x106c29a4d558bae 0x355e2c886f11312 0x35546acc6ef1329 0x164c24d8d5708a6) (w 0x153c20083290702 0x1bc44c44d578b22 0x355a6aec55d1ab7 0x16446ae855101d2)))) (q (q (q (w 0x14d401985369aaf 0x357e1b089369abb 0x85460a4d579aae 0x205640a817a982b) (w 0x171a6b0c6e91311 0x1bc449b4d63842a 0x237c0c988fe9acb 0x5ec6af810110f6)) (q (w 0x1f6c0a38d67843e 0x10146a888211646 0x35ae080817a9ad3 0xecc49b88df042a) (w 0x25ac3a18715075a 0x2c8c0a385931ad2 0x1d0e2028d511042 0x26526b4c21f02f5))) (q (q (w 0x1bac6af4d6d8dce 0x1d0c6b8c9a91adf 0x30d429b4743931a 0x26242b685369ae7) (w 0x173a6bac0f50212 0x15b46ad4d778e6a 0x5ec0ff8d771af3 0x26441b089371aea)) (q (w 0x35444108b230e86 0x26340a38591080a 0x35d61e583f48e87 0x14ae08185a30a55) (w 0x119c273864b1341 0x200420184050c26 0x35f61b488ba9af7 0x1d0e4a98d570e86))))))) (q (q (q (q (q (q (w 0x20826abc4051aa1 0x1a5c3934d7f9112 0x1c9c17681fa9b03 0x361637289a49b07) (w 0x15bc6c3c6e31311 0x362e2b78a5a9b13 0x14f26c6c6df1351 0x24da6c7c1270836)) (q (w 0x189c59a4d918dca 0x22ea6c9c403080a 0x156c2b9898d1aa2 0x289c4018d93130a) (w 0x3656202886d10ea 0x189c4ca84191309 0x14ec6ca86f50dc2 0x30d46c84d978a6e))) (q (q (w 0x16446c38d97186b 0x366e39687109b33 0x19b46cec6e11329 0x36864d08d9b1b3f) (w 0x36664d485931b32 0x164c3a28d9f0e21 0x26246b989369b47 0x1bd26b9c6e30dca)) (q (w 0x189c5e8cd5117a2 0x15644c288bb131a 0x262449b8d451b16 0x1b8c3728d73132a) (w 0x10146d189a10dc2 0x36644c889a90b22 0x26246a289849ae7 0x1b843718627132a)))) (q (q (q (w 0x14342e84d998dea 0x26126d3c7451b4b 0x35cc4a94da98a0e 0x29226b9c743134a) (w 0x1b7c6b94dab880a 0x26823a1c743134a 0x9844ca4d739b2e 0x1b9449b86e1066a)) (q (w 0x36866cb8da09b5b 0x267c3968d81196d 0x11043044daf8df6 0x36826d9c69b1b63) (w 0x1a3c3904da181e2 0xddc1dc81a49b6b 0x1b941af89369b6f 0x52c62a88209b73))) (q (q (w 0x1f226ddcdab0b6a 0x1ab405482fd0ef2 0x1bd415782cf0186 0xfd419e81e10b8a) (w 0x1e8c41b886d07e6 0x208451387eb0fb6 0x83c1e58005091a 0xc1e18380ca8187)) (q (w 0x123611b822d0341 0x1c9a3e4c4050a8d 0xecc38c4dbd8d2a 0x37060c788de9b7f) (w 0x1bd26e1c3b30e29 0x178c29d4c8b9916 0x371e20c85389b8b 0x37264368a271aa1))))) (q (q (q (q (w 0xec43894dcb931a 0x373e33d8dcd8df6 0x9426e8c3770e29 0xd6c6c84dd38f4e) (w 0x354e6a98da89bab 0x36a619a825b1b39 0x375e07780e30772 0x267c65b83e91b5d)) (q (w 0x21b46cc4daf8df6 0x36662028d51144e 0x1c842b086031a21 0x26342a886dd0aae) (w 0x1bec6d789a11b32 0x15646c34d118e5e 0x3c40cc8d109bb3 0x36a2688c0ef01d2))) (q (q (w 0x254c68881a306ee 0x375c45d80ef01c6 0x68e3a18d8d1b72 0x96c688c5d715d1) (w 0x38c37d8da09b53 0x36e620c85ec9b43 0x26443718da11311 0x68e6c689530346)) (q (w 0x36426d0cdc111fd 0x10946ce41a38346 0x24da6e0cc350a76 0x30d43728dad1b6e) (w 0x361c2008dc10db6 0x68e0d18d8d0e86 0x69c200c3e90e49 0x267c38a83771616)))) (q (q (q (w 0x6920d3c6fb0e56 0x69c37d872b1ba2 0x30d65168d68834f 0x145c6ae4dad81ea) (w 0x357a6e0c55d1b6f 0x1bec6794d5f8de2 0x375e6af89889ba3 0x1d0c0d181a71349)) (q (w 0x1d0437d8400834f 0x1d0e1dc8d648803 0x154251dca3b02f5 0x28ec2a34d658aba) (w 0x37760848b629bb7 0x26526efcb871ab5 0x8ac5724de18dda 0x378e3248cf695cb))) (q (q (w 0x368610782191b41 0x1c526f2c72b0e29 0x28ec2a54de78e82 0x35e429b8d5a8a97) (w 0x377c4c64a3b9322 0x377e37d8de49af3 0x305a6f0c6451bc1 0x3c42a84de98e56)) (q (w 0x33bc40b4deb81d2 0x237c081852b0b46 0x26444c48da10e86 0x100c6f585630aba) (w 0x237a295c3870312 0x1bc449b83b9176a 0xf0c6f44743880a 0xe1c3f583f3102f)))))) (q (q (q (q (q (w 0x237c6a888210426 0x36ec4c84bb5880a 0x14dc1e582090ada 0x26245da818f11fe) (w 0x624295898d0e86 0x2d82295c0f101c6 0x1d0e0a38405042a 0x24dc6bc81011476)) (q (w 0x25ac1d983ad11be 0x377c1b488bb0a56 0x254c0d380e301e2 0x26946b881a3134a) (w 0x33641f941a38346 0x14ae10785c2834f 0xe0e1c1837d0e49 0x290a51dc7e11429))) (q (q (w 0x1be257ac3cb15ea 0x18ac37c4b618c62 0x33be6b689a8976b 0x15426b6c6eb1351) (w 0x1a026bcc54f00b6 0x15746bc4da1896a 0x37ae0d18dbb8a2e 0x37b61e5820f07e9)) (q (w 0x37866f58de11311 0x1f626f5c61d1341 0xf2c0ef8def8f42 0x2c7a6f8c13f1a06) (w 0x1bc44c48df38e56 0x35bc4d48361126e 0x2c7c6eb4d6f9bc2 0x37d60b385569bc3)))) (q (q (q (w 0x1d2e2b1874b0df1 0x179a6fbc7411ae1 0x18e437c4df98cda 0x37f63958d709bf7) (w 0x8a42e74dff9bf6 0x356e2ba8d5a9c03 0x23fc3c082ab1805 0x1eb44b5887b078a)) (q (w 0x267c34e826d06ca 0x17bc002899d123a 0x20843ed833f05ae 0x160a384051aa2) (w 0x1c8c701c6d11a1d 0x26144c88d7b000a 0xf0c4c485710ada 0x20743ed833f0de2))) (q (q (w 0x51c6a88b5b1042 0xd8449b8d5b1176 0x35bc37b898d080a 0x375a6adcdff12a6) (w 0x38164c88dff8ada 0x381e33686730851 0x225c704c06b02fd 0x119a705c1ff0462)) (q (w 0x382c2e74deb9bd6 0x51c6a888211646 0x8b42e74e0d880a 0x383670688bb1c1f) (w 0xa7c1be8bff0a21 0x126c24b819f0b96 0x8f62468237047a 0x172c26c8d531bd5))))) (q (q (q (q (w 0x22ec6a8881d1002 0x1cd470685cf047a 0x3c201840508b2 0x26344cc8e051322) (w 0x1c846728724847b 0x339632786f8891b 0x381411e89851bee 0x254c6b781a31322)) (q (w 0x15c46eb423d9ab6 0x355c6be4ce599ca 0x381618b86cc9bd7 0x139c34388971342) (w 0x119c2fa84d909d2 0x5fa706c403080a 0x25ac45d821f028e 0x2c8c232836506d2))) (q (q (w 0x21246bd8e0d1042 0x38466f5881d1002 0x384e367866d1ae1 0xc5c44b806b1af9) (w 0x25aa6bec61d1342 0x13e400883651ace 0x51c03588970a0a 0x35f470983691176)) (q (w 0x26544d08e1108d2 0x35ec70686190c3a 0x1f6c59188011092 0x26146f58821103a) (w 0x100c4cf840519ca 0x254c6b7898d0346 0x37f411e8d5b1332 0x364c3138c8a847b)))) (q (q (q (w 0x26843968d8c9917 0x356e4c28ce59916 0x35a26b3cdd512d5 0x2c8c36b8ba19742) (w 0x96c323882115d2 0x101445d81471aa2 0x1064372893712a6 0x1b8c4c486e1132a)) (q (w 0x48c29e4d6f934a 0x24dc20c8d6f0ae6 0x1b8c37289951312 0x26946ad8d670dc2) (w 0x29c0fd4d67847a 0x145c60940a78786 0x26544c48c138832 0x26346b7c6e10dc6))) (q (q (w 0x2c8c6b480f51ace 0x356c45d823d134a 0x26626adc23d134a 0x96c30f829904f2) (w 0x3d41788d6f130a 0x5fc6b483f500c2 0x1f6451487910fc2 0x2654309821f067e)) (q (w 0x364c4d04d6f8dc2 0x23fc0b3872d18be 0x24dc4d48d6f0796 0x1b9437a86df0dc6) (w 0x68c6ad880510ee 0x22ec4a98d67131a 0x14d26adc23d134a 0x261420c8d6f8ab6))))))))) (q (q (q (q (q (q (q (q (w 0x26544c485171916 0x1b7c37086e318e2 0x145c2ad8a9498e3 0x2c9e10e8b269afb) (w 0x26346ad8c711349 0x2692638c23d1ace 0x364e11e8d5b8dc6 0x6926eac44d0aad)) (q (w 0x366a2c9c6ff0b26 0x339462f4e0d8cda 0x263463881351b26 0x317e11e89a51ace) (w 0x24da638c11f0a6d 0x145c2af86e514b6 0x263452dc6e31312 0x145c2af8c7099cb))) (q (q (w 0x317c67289a49b27 0x122262fc23d1ace 0xd746c84ce589e2 0x8f452d89a49acf) (w 0x38462c8853694b7 0x384400783830349 0xe0e37289370246 0xe0c63886d31581)) (q (w 0x1b7c37289a9126e 0xddc6d743839312 0x268437d866d0e26 0x26a44ca89371916) (w 0x261436f86e10dca 0xe0e4c483830ae6 0x36ac0618d6712d5 0x356c1c188ff0b6a)))) (q (q (q (w 0x68c0c48a5b131a 0x317c4a9823d134a 0x263428b8d6e8187 0x296e6c689a48707) (w 0x156c54e4d5b847a 0x268464589851b0e 0x67c0b387111b3e 0x1bec007871506ee)) (q (w 0x8f44d28c5f1ab6 0x367c6b94a9d8346 0x145c38a87110386 0x317c37d8a9d1b0e) (w 0x356c4a9823d134a 0x359e1e18c16953b 0x355c41087db067e 0x356c54e898d028e))) (q (q (w 0x254c62f80c31176 0x2a766cc89a08187 0x16446c588bb1b46 0xddc16381a5077a) (w 0xfb42c987150e22 0x26940d1800f0e5e 0x30c4c88953047a 0x1d2455d8d9098bf)) (q (w 0x8f44d28c5f12d6 0x3c2c980c31322 0x8f44d28d870346 0x1b94565893698bf) (w 0x8f44d28c5f0e5e 0x367262fc0c31322 0x1c5c22680110cf2 0x59c1bb8dd90aaa))))) (q (q (q (q (w 0x3c2c981a1034a 0xddc54f41a1933e 0x6842c885508b27 0x3c2c9819f02ce) (w 0x37644c641a19bb2 0x264411e89a518be 0x30dc6c845938186 0x263437189890a2e)) (q (w 0x317c4c681a10b26 0x8f44d280c31322 0x8246f840c38346 0x68e39785ce8343) (w 0x164e3a4823f0b9d 0x26824cfc21307e5 0x13646a98c670c4e 0x30c52d4c5f930a))) (q (q (w 0x37642c140c3847a 0x354e2b58d86847b 0x356e1e5820907e5 0x23fc3978e0b0ba1) (w 0x51c36f8d031352 0x35444108b230fb6 0x20744008c5f080a 0x10142ac898d1aa2)) (q (w 0x5dc379823d130a 0x1b3a11ecd5312a6 0x1b4c54e4c5f862a 0xeb455d898d155a) (w 0x262449b87490ab2 0x1b8c37289a9132a 0x8f44b586df0dc2 0x362445d423d92a6)))) (q (q (q (w 0x19b46c6423d847a 0x14f254ec25b0bce 0x35be0918d538832 0x14d42ef8d191b19) (w 0x1b4436b86e31312 0x2a76320823d153a 0x36ac45d822d11fd 0x14da6b9c4051aa2)) (q (w 0x2a746ce4d898a36 0x32c63368cb0953b 0x17a26c6c2c90d05 0x146c6e34d9984b6) (w 0x368e2eb85e89b3f 0x25ac39786d31575 0x1b7c10989a90a6a 0x35444108b2302f6))) (q (q (w 0x237c6a1898d028e 0x14f420280f50252 0x22ec37189890832 0x367411e895306be) (w 0x145c6e586f49b57 0x101437189890a6e 0x2a744d08627047a 0x36be6d5898512a6)) (q (w 0x61a6e5c7491575 0x1f24235813500c2 0x21d451388031ae6 0x145c4c686f510da) (w 0x189c20184050a6e 0x254c6d788bb1b0e 0x26846d58985047a 0x2e6c0bd4403953a)))))) (q (q (q (q (q (w 0xd6c4b547c98426 0x35444c685170f92 0x21dc4368b23144e 0x4a445d88df0dea) (w 0x3d431384050246 0x36ac2018d87130a 0x8f44a98a9d1342 0x100e3808594847b)) (q (w 0x36423e4c4cd0e4d 0x1b4c388423d847a 0x12bc2588a9d8a6a 0x35ce04d81cc9737) (w 0x1ad26acc6451ab1 0x1a0a6c3c2f909d6 0x14746bc4dab858e 0x24dc6ac86f89b5f))) (q (q (w 0x37dc11e89a506c2 0x1f926acc23d134a 0x37fc6ac4dd995ee 0x2bf211ec23d134a) (w 0x211c67785f50d0e 0x184c2028c670ff6 0x2644327898509ce 0x18e44cc8645047a)) (q (w 0x254c5138dea99df 0x22ec0028b5a9ab3 0x26544cc8d4106d2 0x1fec63386230c3a) (w 0x10144c284e71ab2 0x1611e899112a6 0x25ac4c4821f1bb9 0xd9449b85711176)))) (q (q (q (w 0x10141b086f906d2 0x319e11e899112a6 0x2632002ccef000a 0x1667780051bc2) (w 0x12677c8630d65 0x4d419f40059bfa 0x2c7c39f8d6c9ab3 0xd8449b8d5f1312)) (q (w 0x357e00289a10c92 0x192467b85711ac1 0x319a6b0c0051342 0x19246b089a90e7e) (w 0x357c4c680051342 0x141404d80d498cf 0xa641608bfe9abf 0x237c44b8b19062e))) (q (q (w 0x40447f806100d6 0x35a4681817f01ea 0xf0c1b2896b043e 0x24dc5ad833f04c6) (w 0x1ccc061840506c2 0x1f6c0a380051342 0x20746bd88211646 0x26141b488bb1aae)) (q (w 0x254c11e899118ce 0x1bec1dc8bde8187 0x2c7c39f8d708583 0x268432580c3131a) (w 0x1b32002cdd7000a 0x1cb46e840c389e2 0x267448e87c2912f 0x24763968cb28f87))))) (q (q (q (q (w 0x96c2f386d11b35 0x26a44ca866d0c82 0x144d286df0dc2 0x25ae00289a51b22) (w 0x365437a86131b31 0x24dc6cb853d0dae 0x1b8c4c484190dca 0x25ac4d08c8b130a)) (q (w 0x269411e899112a6 0x1d0c1c1499d800a 0x267407a812911be 0x1b944c489370832) (w 0x268464589850dc6 0x8f44c8895312d6 0x26946ce8005134a 0x1a643634383800a))) (q (q (w 0x237e22084868e87 0x170a4a9c21907e5 0x114c2a7496b8b6a 0x2c662b98d6e933b) (w 0x361252dc00514b5 0x38344d04c67800a 0x262458c89851916 0x22ec37086e3132a)) (q (w 0x269411e89910706 0x24dc52d86fb000a 0x10646a1400598ce 0xe0e28e8550847b) (w 0x367a4c2c5070911 0x1bec70649a18226 0x2c66045848894b7 0x150a633c72f1489)))) (q (q (q (w 0x12645c4050b6a 0xf9c1a44cb386aa 0x124c27a86849aaf 0x4c40746858e72) (w 0x27264e48011001a 0x33a2611c3e11845 0x35862aa8551089e 0x2c2c34983010d8d)) (q (w 0x162c2484d6d8e32 0x15b437c4d6f8956 0x35ee1dc88dc9ae3 0x17d42fc82d904d5) (w 0x36462eb88809b0b 0x10ba5fac4f317e9 0x87c578442f8c3a 0xaa45858ca895e3))) (q (q (w 0x365631386f49953 0x34008801310a9 0x147456a4d97919a 0xdf61be81a49b33) (w 0x1b4c6cdc72f0e49 0x13bc27d80109b3b 0x187c31389fc9ba3 0x37761f28b769baf)) (q (w 0x28a46f0c147067d 0x37c61b982a89bd7 0x37de38a8711058e 0x2b0a100c2011ad5) (w 0xdf40fa4ac382aa 0xdf63178d9083eb 0xbb617684d50d45 0x15126c8cb0f1aa1))))))) (q (q (q (q (q (q (w 0x290c0a587d9161e 0x37fe37589169bfb 0x5ea705c6eb1261 0x139c57d4c5b98b6) (w 0x33762ad8cdc9c1b 0x2482708c6df125d 0x80c1f94e138dc6 0x2f2e13e8bca9c2b)) (q (w 0x24a412d866d1a6d 0x184c312861f124e 0x38666b38d4e9c2f 0x17da70dc5f71251) (w 0x24b270ec7d71092 0x384a70bc6271c2e 0x249c2eb825b15d2 0x36a44934e139252))) (q (q (w 0x24b430d86211252 0x1cbc2b585cb0a0e 0x24a630986e31242 0x1bd44948e17123d) (w 0x1cbc70c8a2910da 0x24ba494c34b1232 0x24a64948da986c2 0x2d5a425cd911095)) (q (w 0x1f6c70c4d9184be 0x246430986f510ee 0x387e1b0892f0696 0x247c4908c13124d) (w 0x1bd470b86e30dc2 0x388419887149c43 0x1bec70c8a2910da 0x24bc1a589191246)))) (q (q (q (w 0x1b5c5744e1986c2 0x3d438a853b065e 0x2b2c46b821502f6 0x247c49089270832) (w 0x1bd470b86e30dc2 0x1e4470f8929124a 0xd04514886d0fb2 0x24bc4598e19028e)) (q (w 0x9241a5891906c2 0x1a3c5bb4e178df6 0x385e1af8e169c33 0x186c3108e13123d) (w 0x2b4c32f8a1c9c27 0xbe427682210d6e 0x1b7430185569c3f 0x21b437a8da88c07))) (q (q (w 0x1a7470d4da99452 0x2aa270dc2490d0e 0x386c27386af1606 0x248c3948c4f0d0e) (w 0x218c1af88b3028e 0x24844368873108e 0x1cac49786e30dea 0x353c1a083c30df6)) (q (w 0x246449582491b52 0x385c49489250696 0x24a4396892c9253 0x189c70949299c2e) (w 0x1cb4395892d125e 0x24a670b89290c26 0x155a496c4b5084d 0x2da2554c7290da6))))) (q (q (q (q (w 0x9cc65a4b698492 0x24c41b08e10989f 0x134422849299252 0x1a1c3574cb58c16) (w 0x36a64948dfe9a9f 0x25aa6ffc4190a75 0x1a54061496b8416 0x3846224860c8187)) (q (w 0x12c42f24e1384f2 0x38863478d0e9c2f 0x388e49486f1122d 0x389625c82c90d01) (w 0x306a713c59f1891 0x35c2714c06f0ee2 0x388c4908e2b8e82 0x1c82716cda91262))) (q (q (w 0x2c2c5ad84611c36 0x40446b86fb0e2a 0x21243c88d6902fe 0x2da40a387d70fb2) (w 0x24a448b892b0492 0x92610f8da91262 0x247c12483571231 0x2df437c88b30ae2)) (q (w 0x38b44928e231242 0x24c439583651236 0x1bbc49342499b52 0x24a448b84618c8a) (w 0xbfc5de42498492 0x16b246bc0851167 0xc845e94919894e 0x247e26c85c49237)))) (q (q (q (w 0x924492c6e5125d 0x3882124c929122e 0x1cac70549278c62 0x248c4948917163e) (w 0x24a448b84610492 0x92437889208493 0x109a124c929122e 0x14043674461806a)) (q (w 0x92449249218ce6 0x22ea124c929122e 0x12e46c648bb9966 0x248e28b8d64922f) (w 0x373a492c56118a5 0x1cb470c49298e62 0x8f62ad823c9257 0x301a497c5731341))) (q (q (w 0x185c2fb49318e72 0xb0639682c09343 0x313a5adc6531add 0x15ac33b4b698c6a) (w 0x78e10481e28cef 0x298224ec49d0d09 0x1cbc606468598f2 0x1e1e329878696fb)) (q (w 0x144a5dec6351ad9 0x4ca289c5150926 0x22aa098c1310016 0x185c45241338112) (w 0x1e44d345159146 0x165c2cf8490914b 0x92407f8c3c97a7 0x31d43698dc4980f)))))) (q (q (q (q (q (w 0x4a41dc87150e32 0x1a640098cba981b 0xa4c14684770d9a 0xd425a86810852) (w 0xb0c29b853b0552 0x197436986ff0dfa 0xee45608c750e32 0x38940e840358252)) (q (w 0x11de3978afc851b 0x1c6261ec7391b49 0x4ec2a34c4f896a 0x5ea63ac43118a7) (w 0x1f0c6354a3d947a 0xcf23e1c24905fa 0xb542fb4c6b86da 0x32ce21885f498f3))) (q (q (w 0x321a545ca8b10d9 0x1bec36e4c8793e6 0x141c2b585ca9977 0x35b609d85449acb) (w 0x336a6b7cd47106d 0x11cc29b4cdb8256 0xd026c6ccdb0a76 0xb643464da58292)) (q (w 0x3716214853a9b53 0x284c6e7c6e713ed 0x27d431289b89c17 0x1a7430749a39346) (w 0x1c6e38d86dc9c33 0x282270dc69d0e51 0x2a242a44e218dc2 0x38b637089e09c47)))) (q (q (q (w 0x284a717c6df13d9 0x1b7c4ef4e318dce 0x223c10b88d49c67 0x814106888c9c6b) (w 0x19645e2420d9c6a 0x13a44dc46118c22 0x14042e84bc589da 0x38de2ac85349c6b)) (q (w 0x1abc35a82b30f0d 0xba41628df08f0f 0x7dc55381c90396 0x37c62228bc6954f) (w 0x16e60a085b90a89 0x318a3fcc7f90879 0x19ec3884e398e5e 0x1b5c29d4e3b917a))) (q (q (w 0x38fe104817e9c7b 0x129c2e14e418282 0x1cfc37c4e438b8a 0x1d4e12487529c8b) (w 0x1d823abc2490ead 0x9243ac47618492 0x1d7e124875e8eb3 0x1efa3dec2490f79)) (q (w 0x9243dc47bf8492 0x1d76124875c8f73 0x53a3c0c2490f01 0x92455a414f8492) (w 0xa6e124829a956b 0x1a637c24918dd 0x92406c40078492 0x30661248c1881b3))))) (q (q (q (q (w 0x2772124c2491a15 0x230a685c8d10abe 0x342e685855d0aea 0x391e4df85691181) (w 0x39263af87b104d9 0x24643ddc7bb104d 0x77c02181e0904f 0x274c68889d48087)) (q (w 0x342c7234919935e 0x1bac5094d118de6 0x392e37789f69c8f 0x393603787530ed5) (w 0x28f2727c4e70d69 0x4442b4e51828e 0x215e4f38013001a 0x2a4a729c7610921))) (q (q (w 0x1b8c4604e5587da 0x396637088c69caf 0x22fa72dc6d50e21 0x23920bac8cf02ea) (w 0x74272ec1090202 0x183a72fc2c9058e 0x16440d24e61965a 0x208c2d54e6381e2)) (q (w 0x50451e45ab8f6a 0xef2733c2091ccb 0x1832734c29d0546 0x202a735c279089e) (w 0x1ca2736c5b30b5e 0x2a8450a4e6f87ca 0x39c61e5833f1543 0x14f2739c5a10a55)))) (q (q (q (w 0x106c0908e758ae6 0x14f401484809cef 0x4ac29d4e798836 0x39f602a84509cf7) (w 0x182273fc6290c15 0x10f2740c60b00ba 0x37d23f7c80b0fde 0x1b944a44e83889e)) (q (w 0x36ec28b899c9d0b 0x3a263328ab49d0f 0x119a695c42b1a55 0x51c5c94e8b8862) (w 0x3a3e3b08b5a9d1b 0x321a3fcc7610ff1 0x5242a24e918dc2 0x3a5621585429d27))) (q (q (w 0x3a5e01980e30811 0xa944f98a9b0bcd 0xa9e32d8657054e 0x1ca232dc5171c6d) (w 0x2a6e32c865d0786 0x196632c865d0e41 0x195c32e872b0e21 0xe241c787be9c6f)) (q (w 0x3a6e1cb8ab49d33 0x3a7621c814d0a8d 0x17e274fc21f07e9 0x216a750c86d108e) (w 0x1742294ea38f7e 0x3a9e3458ab49d4b 0x3782754c6ef13e5 0x1b9c1534add95ba)))))))) (q (q (q (q (q (q (q (w 0x38dc50686eb1292 0x3aae5138d489c6f 0x3ab66c2875f0f61 0x2db61fa8b6d1c81) (w 0x2522653cca707ed 0x38dc1b086451d52 0x38de02b84529293 0x362754c023000d)) (q (w 0x15642e640d98046 0x213e3ae884e9d5f 0x146c191815f1749 0x38864a48e20974b) (w 0x1904153c2a71d09 0x27ce4a48a0913e6 0x1a403387570f89 0x38844f94eb185fa))) (q (q (w 0xecc38b49f3940a 0x87c10a897d11e2 0x306a478c6570cba 0x28162e185c50b32) (w 0x388609d81450ec1 0x28344f3872f0cb1 0xfc617b83f08cb3 0x306c2e249e7872e)) (q (w 0x1ad415986ae9d67 0x184c31082a69d6b 0x3ade50e83f2854f 0x171a75cc4ab0d5d) (w 0xfc1a04ebb8b3e 0x2a6c75b4ebd828e 0x233447886570cba 0x25f41cf8716919b)))) (q (q (q (w 0x195c152865d119a 0x282437a88770fd6 0x3a1432c8a0d1292 0x282415389491412) (w 0x160a152c9f31292 0xa9e2e885cf0a12 0x252450486df0549 0x13042628466854b)) (q (w 0xa922c1c40f073f 0x49c5cf42a586be 0x19660388ac28caf 0x252450482a51d09) (w 0x19762d28cce854b 0x17da466c14d0eb1 0x1bd2478c2d705ba 0xadc35b49399272))) (q (q (w 0x132426086b4856f 0x1d8421c85468983 0x2b2c50049499c42 0x2ac22b497d91da) (w 0x27ce24180d309a6 0x35ea504c3e71255 0x1abc5014a0d875a 0x2b0e1dc8a9e9537)) (q (w 0x2502565c2f90d6d 0x24cc47c894f1c72 0x22bc56188d2973f 0x240a667c8b5118a) (w 0x297a6bdc9571c72 0x253c4a1894b0e5e 0x2b044754e859282 0x297e37d872d14be))))) (q (q (q (q (w 0x183275bce551169 0x1cbc5604ebf84fe 0x3b0637d895d11b6 0x131e25f84c70d5d) (w 0x2ff2761c0ab00bd 0x17b2762c6290d1e 0x1ee2763c66d0c7e 0x1aba764c3c7079a)) (q (w 0x296c4a54ecb8be6 0x305a766c943129e 0x1c444b2867b07ca 0x3b3e15286fb1a36) (w 0x25d2621c3d51885 0x151a768c7310e5e 0x1a3c73f4ed38292 0xf543924e7f8bae))) (q (q (w 0xf5649989350df6 0xf5276ac6d10bc9 0x11da1eac9350e62 0x52419f4ed78d3a) (w 0x6c40d683f29db3 0xf4e15283d2835b 0xf42154c2a50551 0xa9458543d1854a)) (q (w 0x2cde1528b369617 0xe82580c2a51601 0xa9453643a1854a 0xf9615283e494db) (w 0x2c0a5fdc2a517f5 0xa946014b03854a 0x36152800c9807 0x42186c2a50619)))) (q (q (q (w 0xa940094011854a 0xc6615283188027 0x31ca48ec2a51239 0xa9465b4c73854a) (w 0x32f61528cbc996f 0x2fda187c2a5061d 0xa9464b4bf7854a 0x37de1528df6992f)) (q (w 0x2ef26eec2a51bb9 0xa946e84bbd854a 0x32a61528ca89ba3 0x39ba553c2a5154d) (w 0xa947304e6f854a 0xa961528b2c9cc3 0x1abc35b82d50d19 0x23e43ee893485ab))) (q (q (w 0x2cb600688648fbb 0x1a0276dc3c90f79 0x325438b84b91cbe 0x4c41a4edd83a2) (w 0x4c4094edf801a 0xee437d8edc9dc3 0x8bc113888c9dbb 0x10ac2a3422f8f0a)) (q (w 0x4c0088b2c8f0b 0x96433885e6965b 0x96433885ec9dc7 0xfa46c04ee58c82) (w 0x3ba61f482a89dcf 0x7ea775c31d131d 0x2de0aa80b703ea 0x7d64998109116d)))))) (q (q (q (q (q (w 0x3bb6458810911f1 0xda777cc651b09 0x18bc6d14ef18126 0x340088ee09b47) (w 0xe241c787bc9dc3 0x231408489409de7 0x3bde34b8b029deb 0x3be6320866d0bd9)) (q (w 0x360a77dc4330a8d 0x4244a54d8387d2 0x43445a4efd919e 0x231a086cb29115e) (w 0x386a594c9430212 0x360c6014e1b87d2 0x3bee0a68efa9b07 0x3bfe111822b1119))) (q (q (w 0x3bfc46a8235111d 0x3bfe1c68938911f 0x32a780c25b1b45 0x7440f78b0b05fe) (w 0x32a781c0930392 0x2c2c5324f058162 0x18c0bf4a658e5e 0xc0418582a89e0f)) (q (w 0x8060a082008617 0x72c04c81910551 0xaa2784cb0b03a2 0x22e21eec3e307ba) (w 0x134439043e39d6e 0x17a786c4571e17 0x5202fc271016a 0x3c3e00680130022)))) (q (q (q (w 0x3540e882ff1615 0x1c62788c4ff0136 0x63c5534f13857e 0x3c5636c85e6954f) (w 0x3c5e283864d0d99 0x1842532ced714c9 0xaa41528e1b0da2 0x36a41e4833c8c23)) (q (w 0x4476f433d8d1a 0x2c2c5ec82a89b53 0x3b7e16b826c97b3 0xaa278ccda51db2) (w 0x5445534f1b870a 0x3c763d9826c954f 0x3c7e07d81070ec1 0x10cc2a3803d08d5))) (q (q (w 0x21d4401886d144e 0x3c8e27a85d09e43 0x3c961ee875b0551 0x346c320866d1da9) (w 0x3c9e25384669dab 0x269a794c30f07fd 0x1832795c16502be 0x234265ac639196a)) (q (w 0xda081c8f50206 0x3cbe2f68f2d922e 0x2532798c25916ad 0x3cce37183570696) (w 0x3cd60a88155134d 0x21e279bc6930c15 0x308a79cc4f70a06 0x2172611c2a9103e))))) (q (q (q (q (w 0x1a7465f4f3b9a8e 0x32fe139863b1c36 0x354279ec5b50a89 0x83c68e4f3f94fe) (w 0x17427a0c14b0b6a 0x1cbc45e87110962 0x40c62d4f438df6 0x3d1646883870772)) (q (w 0x179a7a3c7451a35 0xaa27a4c66d0c82 0x10c45b14f4b8cf6 0x10c430889fe9e9b) (w 0x2cac23f46118856 0x2c8c207842b1086 0x18e434e8d0e9657 0x124474e87609e9f))) (q (q (w 0x1fac4344a199432 0x3d4e17b86b69ea3 0x24b27aac6e91379 0x24b62f485e70066) (w 0x3d5e21c82690515 0x27b27acc2f70f79 0x9a453f4f5b8dd2 0x2f4c63789490872)) (q (w 0x165c2cf810701f6 0x137c21b8b8494ff 0x82c68e4f5d8b66 0x3d8637389769ebf) (w 0x3d8e34582670bed 0x32d2744c6631d11 0x2bdc5f34f6597c2 0xfd25f3c86100d6)))) (q (q (q (w 0x16d47af4f679ea2 0x3da6374894e9ebf 0x3dae46c83b31269 0xd847b6c6ed13ed) (w 0x2c8c7204f6f8dc6 0xbe45a9817e9ee3 0x2b0c0814b5380d6 0xf0c37d8d9a9ee7)) (q (w 0x3dd617a83f49b37 0x35fe0a38d7f0a89 0x23d47bbc213145d 0x23440a38f731586) (w 0x366c37189eb1426 0x3de63718a1313d6 0x1e1c31785d717ad 0x10c4216886313fe))) (q (q (w 0x35a45b1878f0856 0x325450784e70a4e 0x284c2ed859f0b2e 0x149e3718147043e) (w 0x2f5e19f8a691821 0x51c08182c1141e 0x3d142938c3511a2 0x284c7bc821f028e)) (q (w 0xd0a293c6e311a2 0x1e3c51488631d96 0x3c7c6b48b630f12 0x308c65f89ff1eae) (w 0x23d432f867b141e 0x16fc5e98717192a 0x1bec10f81470b46 0x1b8c2da89130b66))))))) (q (q (q (q (q (q (w 0x136445284869d97 0x35442e3841d0856 0xc7c41088430bd2 0x51c19a88890db2) (w 0x36b4323821f04b6 0x149c4dd8d7f1d96 0x160410f8a131e8a 0x3de4292853f0b7a)) (q (w 0x149e37188d1028e 0x21e46bfc6a10e51 0x2d8a6d6c6db1686 0x36b419a80f50c22) (w 0x19ec33c8c230546 0x168c47a83b90e2e 0x393a308c6fb04b6 0x1a1c431875f1eb2))) (q (q (w 0x2cc4394883d00ce 0x283c2948c1109ce 0x40c07d81070582 0x1b8c468821f0df6) (w 0x2c8c22d8ce08583 0xb046b48b63102a 0x23440a3821f0c22 0x3d4c55a42c18dc6)) (q (w 0x1e3c26285bf10c6 0x3d46b48b631ca2 0x19e46118dad066a 0x283c38b865f0cf6) (w 0x165c47a8a5f0772 0x51c37185a30b3e 0x116e37d821f0bb6 0x2c1c5ab8dad1845)))) (q (q (q (w 0x40c1dc83350db2 0x2052294c6fb01ea 0x14a46b48b631656 0xb044dd864708b6) (w 0xf141e583c91226 0x87c2c085270786 0x1ba45098f790b7a 0x23440a38f6f04b6)) (q (w 0xd6c1b0898112ce 0x3ccc002853f0a4a 0x253a160c6e3152e 0x11bc0bf445b94ca) (w 0x149e6f48f6888df 0x37da308c7350df1 0x1bec6f48b9d05d6 0x1ba44a78741102b))) (q (q (w 0xb04371894d1282 0x29962bb861094bf 0x2d4a595c80108d9 0x3d7453f4b318436) (w 0xe1c4a5894518b6 0x1be438a864b0c72 0x16844a7872b0df6 0x24d452f821f000a)) (q (w 0x2a5c45a814706ca 0xb044a68f331266 0x1cac7b44a7f8dc6 0x1bb44a186450df2) (w 0x297c2de84590afe 0x253454b853f0a4a 0x39225a9c6e30582 0xd0c6a88a19009a))))) (q (q (q (q (w 0x41c3f08a29144e 0x316c1f982cd01f6 0x1bec38a83871616 0x29fc4a788d90dee) (w 0x16842d1859f0b2e 0x24d452f821f000a 0x22d40a3894d06ca 0x3ccc49986e3152e)) (q (w 0x33146014a198582 0x32c0f881c694ff 0x349c4488089044a 0x19d415e82c91296) (w 0x4345858ccb0cbe 0xfa445a821f01ea 0x37a41f48c03186a 0x23e4374894f0e56))) (q (q (w 0x24d452f8a191ebe 0x2a5c45a814706ca 0x1b8c4a68f331266 0x7c61608b531276) (w 0x25340f883c30a4d 0x1e220f8c6e30582 0xc045f442c19d56 0x105c2f645278d2e)) (q (w 0x175c7a44a198cde 0x149c5818bde94bf 0xf8418545278df6 0x5fc035889096a7) (w 0x3cda5cec1ff0476 0x1b4437f82a9054a 0x30d637881f097d3 0x1ca2662c06702f9)))) (q (q (q (w 0x17b2665c1fb05da 0x3386323825d083a 0x3b2e12e841d1e5a 0x14aa796c7a904a1) (w 0x884693452b8b6a 0x171c54883f69a4f 0x3d1613183409e67 0x37f62da83cb1bf9)) (q (w 0x3d4e26c82f10d69 0x19a26a5c4311a95 0x13b42e3484f909e 0x374c7644f57843a) (w 0x1d6e1f0875a9eb3 0x3b227b4c4f510f1 0xbe46534f6f8eb2 0x5ea653c21b00d6))) (q (q (w 0x2c4443d4f798412 0x64c0e44a499492 0x3df63d78e6c9ef7 0x10dc7294eef9dde) (w 0xbe41fa44378872 0x1ffc3574e538442 0xc2417f82a89eff 0x88453d8e529f03)) (q (w 0xbdc1fb4f8389da 0x3e1e26688789f0b 0x34927c4c57b0b9d 0xf1476d4d2585f2) (w 0x1a741f48b769db7 0x23441168f8896ef 0x19ec54c4f8993d6 0x3e3600e832a9f17)))))) (q (q (q (q (q (w 0x31ca4f9c08913e5 0x3de25b4cb691616 0x10ac5124c738282 0x3e3e58587149ef3) (w 0x2ce63578b390b89 0x379a3b2c7650a89 0x15f437c4de78766 0x24a649483d28afb)) (q (w 0x300a590c6431641 0x305c1f48b031f16 0x3e4633a83d29f17 0x24d27c9c0891165) (w 0x3e561b286f106c2 0xaa27cbc6f1128d 0x3e443634f99816a 0x3e465fb868f1256))) (q (q (w 0x3e6e4fb8623141d 0x3e7620e82610bd1 0x182a690c69d1a41 0x96c52f4f9f8d3a) (w 0x107412e8da29f43 0x3e9637888b49f47 0x183a7d3c6f11299 0xd6c4a644418882)) (q (w 0x3eae7ca86f11f53 0x2fec1d883d31a41 0x387670e83409a43 0x2032794c3d11e51) (w 0x3eb6009800d0022 0x27ba7d5c6e31f55 0xc3a7d7c9f50c36 0xa947cf430f9962)))) (q (q (q (w 0x105c5824cb18552 0x3eac3718980960b 0x19d41544f959f2a 0x19d415d86c69f3f) (w 0x36c63488db08577 0x377248dc91b0551 0x3eae58583bb0d2e 0x2c2a7d8c21311d1)) (q (w 0x19b437d8a9919e6 0x3ba61f08ee89533 0x33269bc6291a6d 0x1a745854fb389e6) (w 0x1a746ee4fb59bba 0x3ed61dd8fb49f6f 0x246a7a5c6ff1e95 0x246e38b867b07ba))) (q (q (w 0x26e477e86430af9 0x190e33c87108afb 0x2c2a728c21f1ca1 0x22f277ec71516ee) (w 0x3d2c38c4fb98962 0xef27a5cb0b0e2a 0x3ee43884fbb86e6 0x19ec7898b569f73)) (q (w 0x3ef617a8ef29e27 0x2f2a7dfcdeb0f11 0x1a6c5c64fc18d3a 0x3a9e3448ea69f87) (w 0x105c27f809b0975 0x29ec1fb4fc58cf2 0x46c5a84a7b8442 0x3c42c8852296a3))))) (q (q (q (q (w 0xc84586838501e3 0x29601780a48b23 0x36da586c5611be1 0x18fc50c4db78ab2) (w 0x323e3978c8e9433 0x30f2490c7451241 0x8a47574df18462 0x36c63198db09d5f)) (q (w 0x1fe2743c55d1d0d 0x2cdc61147f9880a 0x3f1e3968cec9847 0x3e42765c0831d95) (w 0x1cb47d54f918e76 0x1fbe20287ee9f57 0x2da775c31b1dd5 0x194c74440b7801e))) (q (q (w 0x10de20284369d13 0x3a9a54cc72d1531 0x99c63c4ea78caa 0xe0018f1898f3) (w 0x36b2788c0891e21 0x18d45b44dad8daa 0x14a66f4852896d3 0x32ca01acc0d0069)) (q (w 0x126c05b4c0d8c32 0x4460888aa6816f 0x36b2553c1411ebd 0x2c2c48d4cb387d2) (w 0x36b61128f029237 0x3c0e60b8ed71bed 0x1e2460b8a2916f1 0x2de60a38f951ad2)))) (q (q (q (w 0x1fe278cc3e1196d 0x28b45184f5f897e 0x2d361ab8b4c9f93 0x30d27e5c2f51d3d) (w 0x1bc44a04fcd936e 0x18341318b789f9f 0x2cf45b185d70856 0x2d347ca8fcf043e)) (q (w 0xda47d2872b0c72 0x2de42f881f0967b 0x2d8c3788947128a 0x1cac7e78f95043e) (w 0xda459e8fa516f3 0x193c7e64b3d969a 0x15dc5a34fcd8c26 0x2cf45a3cfcd0c22))) (q (q (w 0x1c6437f8f9e967b 0x3f365858f9f8e2a 0x24ca7e8cf310551 0xda445a4fd386ae) (w 0x110c2414fd58de2 0x3d2612d8f489faf 0x29c259ec3611679 0x16f42bf8b790c72)) (q (w 0x2de60bb853f0a4a 0x37dc6f44fcf9f9e 0x25142eb8fd99e9e 0x30d43788e850c3a) (w 0x3f3c3a086fb0e0e 0x11643768b790ece 0x22da3b3cf97169a 0x3f525a6c36906ae)))))))))) (q (q (q (q (q (q (w 0x6023b3cb3d0ece 0x1d9a59ec21b00d6 0x2de67d3876786c2 0x1c9a047c08f0959) (w 0x30e34a80c316a6 0x151a256cee71f99 0x3c925a9c3410be2 0x3f225f6c3dd17da)) (q (w 0x3bdc6ee4e85828e 0x3bde64e872d192a 0x1bec5ef8ee71605 0x24aa792cf6d0e5a) (w 0x1cb437d8b771e32 0x3f261af88d09f2f 0x3bdc7e7c967028e 0x2de47928a0e9fab))) (q (q (w 0x34044894f258ece 0x151441087db1e4a 0x283c7ea8ef712ce 0x34063b38f9516f2) (w 0x16d44f585271ed9 0x26ec6808f251226 0x1d9c5bc8a0f0e5a 0x27fc2188a488a4f)) (q (w 0x149c48e89131b6a 0x283c3968ef712ce 0x1bec5bc8f950ece 0xe160ce83848a4f) (w 0xaa443c83e1063a 0x36cc6c88b051606 0x1bec31685d71c36 0x5ea680c9ff1493)))) (q (q (q (w 0xd2c7e74ef78426 0x3f22792c76716f2 0x3e541a589671ca2 0x1e22728c76716f2) (w 0x2d8c2f88fc99726 0x23444ff821f1ad2 0x1bb44fb835f1492 0x26ec72885b51226)) (q (w 0x3e5461a834b12ce 0x3c943b38b79140e 0x27dc2f88d009493 0x1e243768a290682) (w 0x3e241098ef716c6 0x30d41a589671376 0x23d47928a071f2a 0x27ac39786fb1582))) (q (q (w 0x29263b38b791492 0xd7c4688a2d18e5 0x3c9452489130796 0x3e543b3834b12ce) (w 0x3a8c3464a4996f2 0x32c41d38cde96c7 0x96c2eb8b57125a 0x188c30e89f713fe)) (q (w 0x292422c8c350c26 0x1d9c50385250a4e 0xc74658452796f2 0x29260c981f68ecf) (w 0x22ba0d1c1a313d5 0x3aca5bcc219043e 0x34745138597106e 0x2a247134cdf8a8a))))) (q (q (q (q (w 0x3c7c3fc84911aa2 0x394a544c0fb020e 0x1da611084ed0ed2 0x61a680c3e91afd) (w 0x2cc7d94d7f80f6 0x1a6c6874e518132 0x1742687c5d70c56 0x8a42e84ea389ee)) (q (w 0x3c966f587e09d67 0x3af40bf4f899d3e 0x3f3e514878d1f67 0x3e4a7eac7e10fca) (w 0x1bb45944f938a16 0x1cfc5b04fdb8a4e 0x3f7e5bb8f4a9fbb 0x354471385af086d))) (q (q (w 0x1fa4513883f0a8a 0xfca713c1470fc2 0x389c40b8fe1957a 0x2a642be8fdf128a) (w 0x4341ab81f50df6 0x3e5410f810708b2 0x149c084894701f6 0x29c22becfa50e56)) (q (w 0x19142be8a998afe 0x3bd4292853f1fb6 0x37f40fa457d8a4e 0x3bb477a8f9506ae) (w 0x2d1a0fac5270afa 0x25122bec1f508b2 0x1c1c594861908b6 0x7d44a381f1021a)))) (q (q (q (w 0x149c084857d1276 0x1d04200898e88b7 0xd5c22d8f4b0546 0x7d43a08f9507da) (w 0xda47d28527021a 0x7d67d3810d86c2 0xd7c08183b91929 0x10060fa810d0a4e)) (q (w 0x8940bf80631155 0x3c7c4108edd1646 0x281c07a8cdf0a8a 0x87c2938103134a) (w 0x23441a58967028e 0x116e0868f9506be 0x1c5c5a1867f0019 0x1b6c18f8db3134e))) (q (q (w 0xe412a83350db2 0x16bc70d8a891846 0x269407a845b0b66 0xee410f89bb0c26) (w 0x259c37d85270206 0x3e541af88d10696 0x30d44fb861513fe 0x1efa22dc10d140e)) (q (w 0x3f422bec2f705ea 0x14a436c831d07d2 0x244c22d825b066a 0x40c4b383b91bfa) (w 0x149c07a835f0696 0x281c61a86131f2a 0x7d42008a0f021a 0xcd222dc10d13d6)))))) (q (q (q (q (w 0xd7c08183b90ece 0x175c79881f504b6 0x188c30e89f713fe 0x3d422d8401141e) (w 0x281c61a86130a4e 0xd7c7b94401821a 0x7d4200810d0a4e 0x19d415d8712821b)) (q (w 0x1cb4495868f07ca 0x1b8c08641f58df6 0xaee2248408821b 0x100618582a11961) (w 0x1b944a186171289 0x39fc141898a88b7 0x149e3368d370e5a 0x23ea294cc6902f5))) (q (q (w 0x185c46447139f2e 0x30cc1544767918e 0x185c4da498b9606 0x187c4f74a898c4a) (w 0x1032544ca891366 0x2ca60088013001a 0x32c2520ca411f5d 0x186c4a24b478642)) (q (w 0x26e2619c6e51296 0x26d261ac8cf0116 0x1be2634c9b90c36 0x7fc2e74cdf8ae2) (w 0x1bec3958efc9a6f 0x389e27b85cc9bfb 0x1f726c4c1171b11 0x287c0bd47dd8b6a)))) (q (w 0x16d40a085c5143f 0x30b66168de89ddb 0x1b32690cd2114b1 0x2b845c44ef58d26) (w 0x31f40c04ae1884a 0x1bec44c8a4498fb 0x3d2e2da8e649133 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,11438305440071300866067),(2,1491011),(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(19,7674638256168252850309),(26,1153060607123431581),(33,86441664369572614550798343),(47,7305698870545014128775),(59,7785431306752970793092),(71,578524555094182224912445523076310490021892),(82,108313439338637),(83,720663361620533263),(91,7637672709877778292871),(97,9445818460806728720543),(108,207994783005536658841307095046),(111,1878015339741216787),(120,117661972979867),(121,7932901679850289528979),(129,9150287705672744869909),(134,16979255381),(136,720663362091032723),(142,689132662241525788),(151,954848893111279751),(152,954862087519273109),(153,1117003217701371920),(167,212945636025492529259076435972),(184,963870386419859607),(186,8855337958878606925848),(202,137453651599507),(208,3468280650071825137689),(209,9335169512762615201888),(211,2398355985748178763798),(214,11806335077677747380245),(241,86441664383096057816621070),(245,62870636590030026458628232),(248,477438740945084468),(250,1139543212447031479),(256,10330568523584068886553),(262,711654512695975969),(279,725166955476254736),(286,125908511531209),(291,1315106070263537668),(292,421967749342159459622661945971799740268548),(295,1315079681447600132),(296,1315106069726666756),(297,11437373174605322436639),(309,1324087980348203014),(310,1324114368627269638),(324,9187550532977523703905),(325,3210048754887929675798),(326,72544293960492768682025108),(333,307041168527758110209454997532),(336,633898146676441616215547707565),(338,127006076666023),(339,633900261816929527805710106769),(340,12483674284),(347,111225344837124888237309997),(348,126034501461787381667758092),(349,1040442028197036164),(352,1265568125979009046),(362,911234489795985227494806126670),(368,7047444454062500708488),(374,131957436235919),(387,72844237712862870622011528),(389,16174760113),(390,106115355779217),(391,77380587593330981445533873),(396,626470506219228780348556173457),(413,19647332212727234408218646),(414,110628149976019908373782583),(446,127008962560183),(448,100067639189659),(449,120411020517526),(450,75565944255605904046964895),(462,7010483411371250819207),(463,12101532538946816909380),(464,106115557081245),(469,8892267480221696008334),(488,106115691282591),(489,12953575596),(490,1139509666066645044),(491,8006697641899207491636),(494,105015642783903),(497,83567179104280),(498,12819292332),(504,11806425149670295044141),(512,5192893617573409778599408201949370),(513,14698561690),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(521,11953940565911115702276),(531,954875284611965060),(532,1026932878649892996),(535,1612350795918467145),(539,262474421489161483201370275844),(541,12027664488512367419431),(542,12027736546106405347334),(544,8781695141206782714022),(552,963883583378350214),(553,1035941177416278150),(554,1035945575462789254),(555,1035945575865442438),(557,1035953270701367401),(560,954875284611965093),(567,257515709381282286892631638024),(571,16980492513),(582,1153058959668330702),(584,15053020595190753755202),(586,112709740839044),(588,113809252466820),(590,9298244508218461790415),(591,120406322233476),(592,77380587593325485431103688),(598,1153060609002299549),(608,13577312602189103489072),(609,108211847831768195266109472),(611,13577312604388730724423),(649,1080987069898621072),(650,8486529173794392449040),(657,981902380739747986),(659,139104396042469),(660,1697874653382623252),(661,12986944727638753157151),(677,28412966809682178847457300),(701,977347096280104984),(702,15089945617330784911409),(705,12101951378661038481481),(712,619038331847659695132846284983),(713,1139534415279956121),(725,2150173130585465956269840052797468),(728,12986944727639021322271),(732,1540281106178498585),(733,12913148744694349021214),(745,9445746394416597770400),(748,15436906723),(767,1076488417469587590),(768,9187550532977523704007),(769,75566682310031282101698710),(770,39881383643390443131807643919503704200),(776,136904768757976),(801,1153060609606852813),(811,1031443076219117701),(812,65287861030954679141539975),(813,123709488275652),(814,12987070831176427241489),(820,13429734148748914294828),(821,13429788191944442740780),(827,1013427027636813958),(832,1080994217999302828),(833,1135039063399170220),(834,864759305693069376),(838,1648378493358686254),(849,1080995317645164718),(866,77380144857964065217847501),(898,1017933926738911415),(905,76473450461700404931903518),(909,1157556511042060466),(923,77380439978837199902269574),(929,77380144848956864486310063),(933,1121528813937500375),(934,1157562001754161216),(937,1751936540138848260),(938,138555176222805),(939,1769950938648330244),(940,1787965337157812228),(941,842261101920100502),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,11843318661460032880688),(946,423386197419933718),(947,8486529178192438960152),(948,4169401060404111065105),(951,3252489),(952,3350793),(954,3318029),(956,3318031),(957,3350799),(958,3481873),(959,3547409),(960,1769972931565568044),(961,3252501),(962,188029843726358),(963,500916249433740747871160036878566971506754),(966,3449113),(968,3514649),(969,125356406186036),(970,3318043),(971,3350811),(972,3416349),(973,3514653),(974,3547421),(975,3383583),(976,3514655),(977,3547423),(979,3252517),(981,3186983),(983,3252519),(985,3350823),(986,14352044320389790793794),(987,14499618272979467206722),(988,1783483730447679532),(989,12876304794493026664514),(990,1819512527466643500),(991,1842030525603495980),(992,14942340130748496445506),(993,2271773491464582780496249394085892),(996,140751515803838),(998,3416373),(1000,3547445),(1001,8560320698774472663204),(1002,3449143),(1005,3547447),(1006,76471199355393227235000372),(1007,1026900988382969956),(1013,3547457),(1014,3252549),(1015,262474119257666047147497807878),(1016,3318085),(1018,3285359),(1019,3318087),(1020,30830486416546749686530052),(1023,3023177),(1024,3481929),(1025,3514697),(1027,3318109),(1028,3318111),(1029,14610298737421724516418),(1030,900800198816596040),(1031,954843394345042004),(1032,864771401797632064),(1033,1134987379439861884),(1034,17181942009),(1035,16980582463),(1036,29319845686888028522807328),(1037,3449175),(1039,16845750444),(1043,20605184100368234344513846969725632540),(1044,1080944183911415920),(1046,262472003637517751443241058334),(1049,963850593599782998),(1050,819735405523927094),(1055,3514721),(1056,1035908187637710950),(1058,3416421),(1059,3383655),(1060,3481959),(1061,1616840099679887385),(1063,277331515939669825596911108140),(1066,684627416702812184),(1067,1008926177124515936),(1073,3481969),(1074,810728206269186100),(1077,657604719426961424),(1079,3449209),(1080,1044962122310148135),(1084,1117012568181407864),(1085,1396163717603188767),(1087,3416445),(1088,1044962122311188663),(1092,238048428613654),(1095,725163654659670032),(1099,139104395583647),(1100,17181941933),(1106,9150490364358582894712),(1113,7674633752569565028488),(1117,548888),(1118,9445872513900076630220),(1126,119989097627488584571437060),(1131,7674633752569565094033),(1135,70126220906302428560302216),(1136,77380587588826833606058132),(1144,1612345848116011055),(1152,711649014467035166),(1163,138554573168781),(1164,574468863618817452035002777672),(1165,76473782494087081736003741),(1166,139104395632799),(1167,1585381974309847072),(1168,9335137996365679403184),(1169,136903627808918),(1170,1013428127148531847),(1171,136905372786914),(1172,139103590424767),(1173,139104396042430),(1174,70126147164364328548991125),(1175,1031441426146336915),(1176,132506252411087),(1180,4464580475937247166496),(1188,1012738319093439244299231444996),(1193,11806353092076257116189),(1194,125358553636948),(1205,12986944727638752878617),(1206,15302557817),(1214,9445768893167710289948),(1218,72846340934460285912645768),(1219,8486403092793753395252),(1221,1153060604975890604),(1223,9445872482010615169182),(1225,8855464075059792781364),(1227,8855464076159304409142),(1229,8412616104406569263134),(1230,69521204589670402503540870),(1231,11806208975238779346969),(1232,13208413752811003355174),(1233,1080989268317249641),(1235,1116972980930379896),(1237,8412670170691841892436),(1252,981901280825409620),(1260,981902380337037398),(1267,11806479219254303899693),(1273,38552277361872608571644550915801997457),(1282,8276094665860639745236720700375072),(1284,1139543212379529375),(1286,1139514621720789020),(1290,11806208974138932191261),(1291,1540287703718486089),(1292,1085493418036633764),(1293,8855473083358559150134),(1294,139105000063037),(1295,1589788262325731348),(1296,28412966809682178847457288),(1297,3579060201952221798408),(1298,12618009843414641926169),(1299,3383639),(1300,3383607),(1301,1265545583842869270),(1302,154485544902678),(1303,2287643980713353723924),(1304,10330568524683647590420),(1305,72544293892951421138469045),(1306,17181819091),(1307,8855464092651978825812),(1308,837758051981418645),(1309,15200409883701489688605),(1310,3468379716618840883220),(1311,16711360564),(1312,1080990369707925609),(1313,1396163717401862175),(1314,17181941996),(1315,689133764974657566),(1316,8080529676185585819798),(1317,1013428127551529110),(1318,7969952822025367494789),(1319,10268639296),(1320,16980582636),(1321,8006751685094735937600),(1322,977347095474798616),(1323,2892061),(1324,16980123836),(1325,16980517093),(1326,141303955292224),(1327,1139543212379906212),(1328,9445597725044983496768),(1329,9298023808193998979227),(1330,136904768757961),(1331,16980123829),(1332,2892087),(1333,139103321890989),(1334,1153054011261550751),(1335,977365238222061640),(1336,139104932921560),(1337,1855536379099480096),(1338,118761685950614),(1339,7859218307239346413620),(1340,111225640025578959729721392),(1341,29319919473864323226796049),(1342,141295566651456),(1343,140753663000735),(1344,9335137996365948010692),(1345,8006751703236677795904),(1346,1062975421309067460),(1347,10268180534),(1348,1035953272043544681),(1349,207264250781766),(1350,3579091739247999762464),(1351,8560329705974398525606),(1352,2892097),(1353,12147228696),(1354,972894631594926281),(1355,10268639284),(1356,626472924070971603944818147480),(1357,111230030337156604477898832),(1358,9445872506201884500164),(1359,16980385980),(1360,11474167580812160262173),(1361,10268098612),(1362,972894631259349140),(1363,436899747228540953),(1364,1071974922103275670),(1365,9150274193224595308596),(1366,1153060609002873020),(1367,34155733495849772466618400),(1368,10268180532),(1369,8855126288044705611828),(1370,262470492037476332793191841836),(1371,132507191689388),(1372,968384434159108228),(1373,1153060609606557877),(1374,140754468945981),(1375,123709488275604),(1376,1153060609606459549),(1377,139103321890973),(1378,8560262140434176327816),(1379,7969952819276588228755),(1380,8855464059666629992472),(1381,111225344855152482161532945),(1382,9298023808193663434908),(1383,8449568162993141096596),(1384,7895931627206777421888),(1385,4464580475937112850464),(1386,139102919475354),(1387,148568824309665231264286933004),(1388,227055460081686),(1389,194070111248406),(1390,26296534932603932728623129),(1391,279803768798001336046537932822),(1392,8560320698775210991749),(1393,138551350526005),(1394,65289410566464070132859025),(1395,138548666081304),(1396,8560320698775009566884),(1397,1017933926738911410),(1398,138552693194805),(1399,1126020317460029597),(1400,711652310518341665),(1401,13540387581146570522690),(1402,3468379737512246435871),(1403,3449161),(1404,35727322797486039980923081407970091016),(1405,257520848017045989606123896840),(1406,17181941998),(1407,5829855722268025618455),(1408,76171182117838041390874820),(1409,139100905971886),(1410,9335097462319832735945),(1411,9335097462319832735908),(1412,1139534964633067667),(1413,139100905914525),(1414,1040455223679312073),(1415,3514711),(1416,2810167),(1417,1139534965237235890),(1418,116558433525784),(1419,1589806406750928928),(1420,8560262142083443753113),(1421,12987016787981905764384),(1422,9445818464106941382829),(1423,1153058409375523029),(1424,1153058409174278345),(1425,3547417),(1426,1261090910939324424),(1427,12987016787982039588881),(1428,124809201172684),(1429,15680200880999730036744),(1430,981897982156111924),(1431,6936818032816711508108),(1432,34154847921516098097430545),(1433,124258908332179),(1434,99136086640987943144570948),(1435,103915996954781),(1436,279807698323500492044639010848),(1437,279807093712985204193264795680),(1438,10330505479785952739345),(1439,1157562008733712484),(1440,141303955292272),(1441,120410617405597),(1442,8560320698774472466596),(1443,8560329705972250861740),(1444,1481701871268839432),(1445,968391031027835033),(1446,16710549528),(1447,900799097895395409),(1448,6936696433977102311557),(1449,103374595031311085921034262),(1450,29319845686869884097691656),(1451,9335097462319832473764),(1452,864776896871931929),(1453,15053034108739421585474),(1454,62870046267194771252543621),(1455,154487222747158),(1456,1153058409979633880),(1457,33551602663459632861003820),(1458,138555176222784),(1459,15973703870),(1460,9445872508951670079645),(1461,1396207699544694809),(1462,215421214167837361072901398536),(1463,19647258394216945212899348),(1464,19647332181193240051105812),(1465,11437274089914821238809),(1466,6715326459403781218327),(1467,1153060608331341983),(1468,702645111263600673),(1469,4868332964281059952614886513688712),(1470,76473413554725100480798930),(1471,10330505461644010881029),(1472,118761551708181),(1473,76473745654672370307825840),(1474,29319919505397767626555414),(1475,136903627808916),(1476,8560320698775009263749),(1477,19647258394216945212899336),(1478,137454926880927),(1479,116561117970485),(1480,138552692867125),(1481,227052842434582),(1482,138550679355445),(1483,6936696435076882399379),(1484,62870636653085369849487502),(1485,9445872495206566863053),(1486,5679631816447748581184259464830998),(1487,6641386365669414961182),(1488,693310805048222702762715193366),(1489,1126024165952250003),(1490,959367336615452819),(1491,15973441695),(1492,8080520668986331078804),(1493,116560313163828),(1494,99136086640974748803276808),(1495,123159530176565),(1496,1013428677307326624),(1497,13577871053491706593328),(1498,1153058409308528856),(1499,1044961022799282285),(1500,972895731307806868),(1501,11806479192864883712025),(1502,9445872508952005894301),(1503,1121523316177813670),(1504,963857191877664901),(1505,6936754982421794029713),(1506,1080973868241920017),(1507,120411020517574),(1508,972895730301067411),(1509,8781695141208258961583),(1510,13208945174268497936422),(1511,9445746394416463552672),(1512,4464580488032411901977),(1513,123314344747336099095494722),(1514,123709488275606),(1515,2292152473388247490218666768932886),(1516,76470978332270053733671060),(1517,138552693194873),(1518,16913170553),(1519,9445872513900143747260),(1520,1044962122310688903),(1521,810733703222796349),(1522,140753462124734),(1523,111527576292024697709862929),(1524,9335183037310225408172),(1525,1067447680156934276),(1526,55314702647994002919571601),(1527,5030552625516973389041000359534712),(1528,16778772591),(1529,1017928977191755954),(1530,8781582534722819711121),(1531,132506654875825),(1532,72846304040972138493051015),(1533,139101174472878),(1534,1071984270167023814),(1535,140753663148204),(1536,1130533264211607716),(1537,140749166706847),(1538,16913301625),(1539,14942159953224739758086),(1540,15302295673),(1541,5192923331761425261497769799622866),(1542,13208364209366677250121),(1543,8412616116501197168692),(1544,106389641527147772022104089),(1545,1031442526463664276),(1546,3579051193653321211912),(1547,17181941950),(1548,14647012062339038109700),(1549,123314603042287727034376258),(1550,64079746868077093224218708),(1551,1130522268155822230),(1552,911200342696349283335164002352),(1553,815247201609703581),(1554,1657386792460812336),(1555,1139531116677685405),(1556,968373436358566035),(1557,1396149973036507155),(1558,1139547607874846750),(1559,12986944727088862855199),(1560,10330559504839942021139),(1561,1080990366486700137),(1562,1080939234632204312),(1563,972894631594729629),(1564,972895731106570441),(1565,76473708644076886601146488),(1566,132506251952273),(1567,981897982156210240),(1568,9150553421901131186296),(1569,16980123831),(1570,13577871053491706593360),(1571,53199119357155448965939336),(1572,12987016787981905797152),(1573,1657386792460812368),(1574,111225344855152483168288847),(1575,1153060606586691772),(1576,1396149973036556313),(1577,1540278906014343187),(1578,130869688240410236721250326),(1579,12987070831176964505632),(1580,968391031363379357),(1581,19647332235236435579551764),(1582,127008023158985),(1583,9445818463007429755073),(1584,16980517102),(1585,140754468397215),(1586,1612345848115683335),(1587,16980476129),(1588,8855473093254163800136),(1589,1396149423549374502),(1590,9445818460808339390640),(1591,168797668150216573936684183442075429158916),(1592,972894631594533017),(1593,10330568530181138620436),(1594,12618036865012607426579),(1595,141304223629376),(1596,13208337187765825708079),(1597,86441664311034065799340054),(1598,4464580457792821952520),(1599,118211795779732),(1600,108312969494662),(1601,11806479192865621934111),(1602,99135754568056224505602065),(1603,1026940575633997924),(1604,118211795386437),(1605,1540284404713676831),(1606,968391031027835037),(1607,139104395993295),(1608,1153060609002479789),(1609,72845418376549429549342860),(1610,16980517052),(1611,8043748802220925706372),(1612,2271899778577775274351287710793772),(1613,8892375605650314944687),(1614,139104395632813),(1615,15973769406),(1616,9150287690829337731133),(1617,7969961829224622252167),(1618,118211795796118),(1619,34154847921514998585786385),(1620,1139540459775164573),(1621,129660762420795607546511374),(1622,227053312335894),(1623,140753461846175),(1624,1044962122311090348),(1625,74960927893929633567187064),(1626,75264155684703896891342982),(1627,77380587633869974691815598),(1628,65289927304997658451706002),(1629,139103389237426),(1630,8412697195593711812805),(1631,127007083323551),(1632,136905372786785),(1633,1153052362061701318),(1634,10330505457795518857223),(1635,18740379517029239962648584),(1636,1121528813937418453),(1637,75566719199002082642485398),(1638,8855446076609772716231),(1639,5608368697541545656344),(1640,118211594076231),(1641,118211593429015),(1642,29319919473846178935898120),(1643,959366236432547868),(1644,176475777458198),(1645,959376134184804486),(1646,968391031363379333),(1647,1153058409375506633),(1648,129757741654149),(1649,7969952822025031950483),(1650,72846340893922941463986312),(1651,1153060608935772366),(1652,118211661054084),(1653,7564011834922329342097),(1654,140754468872397),(1655,15680241429891399680048),(1656,62870636662092569238446220),(1657,1153058959734988959),(1658,53198639737299335484866695),(1659,136905372795096),(1660,7895918079571503816727),(1661,871608923411475773052359835680),(1662,10330505461644010897415),(1663,11806479192864883843104),(1664,137452846440607),(1665,1396151622303997977),(1666,1067478469435760772),(1667,1396172513696210991),(1668,1396172513024851975),(1669,977398225181523992),(1670,12986944721041146249247),(1671,136904701681871),(1672,1121515609998917656),(1673,3088737),(1674,1540282755446136863),(1675,1035945575395221638),(1676,1139548160853377249),(1677,1153060609606951141),(1678,3579091739247999451158),(1679,1697910392141512736),(1680,16980435137),(1681,1860043277261791305),(1682,111225344855152483302383633),(1683,34156139369260889183625233),(1684,279805582297411222430007156758),(1685,8560194581487600410695),(1686,1139548160047677613),(1687,12550660207),(1688,8892375604550803300525),(1689,1860038328989442079),(1690,12986944724889504325663),(1691,140752589619233),(1692,1121526065091354820),(1693,188026622558295),(1694,16980123805),(1695,13577600837514064396392),(1696,1121527164602982497),(1697,118761685950660),(1698,1031448024021876937),(1699,227054990180374),(1700,1540287703248609302),(1701,31435871731116695655464968),(1702,4612122917624860639254),(1703,13577880060690827116624),(1704,1540278906014588953),(1705,1031443076219478164),(1706,1126026915805282482),(1707,824256599485046934),(1708,170434436251703),(1709,11806208974138932191257),(1710,118761551708293),(1711,72845344589573134576918664),(1712,1040450275608019076),(1713,12986944727638283100185),(1714,1153054010859233481),(1715,17181941823),(1716,10330613566177009647636),(1717,10330415389651731947542),(1718,1540282755445891091),(1719,194069641347094),(1720,1153058409375604949),(1721,7564011834922329391249),(1722,11806208971389683367967),(1723,136904298922144),(1724,118761685926023),(1725,9335065921169186537502),(1726,118211795853513),(1727,65287897906426778783719557),(1728,140753663148207),(1729,1153016073345556630),(1730,108209708009455643145977862),(1731,111225344864159680946511889),(1732,118761551274131),(1733,1013427028241064089),(1734,7859258841836291530886),(1735,972894630990553221),(1736,9335097462319832539309),(1737,118211795460249),(1738,206716307120201),(1739,981897982155882520),(1740,139102919516314),(1741,16980385855),(1742,139103322136766),(1743,8449581680389965119635),(1744,1080994217999245484),(1745,127008962543780),(1746,1396163716931960851),(1747,1139543211976687761),(1748,981897982156128310),(1749,1135039063399170237),(1750,626445720472689864670775935109),(1751,120411020517511),(1752,1085494518957596873),(1753,1044962122311262409),(1754,140754267545831),(1755,123709488275589),(1756,8707908163812835532964),(1757,136903627808903),(1758,140753663287486),(1759,1153060608667033757),(1760,136903627808901),(1761,1153060609606557853),(1762,68916630976877348584063108),(1763,8449581680390569533588),(1764,1697904892972556313),(1765,1139548159779283125),(1766,1153060608667033773),(1767,136354743689336),(1768,1013429776953188487),(1769,1787984030600568836),(1770,968389382498336903),(1771,1080990362527146057),(1772,2695489),(1773,3210048738393241862164),(1774,1153060608801169580),(1775,16980582588),(1776,1396163717401862169),(1777,136905372664009),(1778,139105000169660),(1779,9335178538108174475421),(1780,16980582590),(1781,1860034479021023257),(1782,11806353092075787255839),(1783,2547999),(1784,132506251944081),(1785,1139547610493411541),(1786,968389381894430855),(1787,1153060609606541486),(1788,9335137996365948010660),(1789,140754200355032),(1790,1139547610425843869),(1791,1031441426750709908),(1792,1153045214161789085),(1793,1130540411641463015),(1794,9445818464106941382801),(1795,9335137999112780685444),(1796,10330505461644010897425),(1797,138555109965944),(1798,279805884528888644087987830792),(1799,1153045214161789081),(1800,8560329705973458714759),(1801,1044962122311213191),(1802,11806208975238779363357),(1803,8560320698774741164228),(1804,1044962120431952038),(1805,137454457053343),(1806,4058752127205888016406),(1807,7464553207366021465375787568341009),(1808,15089828501747556081668),(1809,1589822351347335190),(1810,131957302001805),(1811,1013428677307007121),(1812,153825244086824920865449173164300229984260),(1813,1139547610493493461),(1814,125359358943328),(1815,138553498476640),(1816,138555109081189),(1817,138552827387990),(1818,1153054010859167904),(1819,1035941177416278159),(1820,139103321907359),(1821,9445872513900076433581),(1822,124808865546388),(1823,10330469432297236119560),(1824,10330568530181138620424),(1825,1585320401457225760),(1826,1139547611097530584),(1827,138555109081141),(1828,30830043577577798159613956),(1829,136354743648309),(1830,21763099804354644795244548),(1831,111225344864159682557190192),(1832,512567931169877181789862240392),(1833,11806425167262682431505),(1834,12953493528),(1835,116558434082840),(1836,125354527105048),(1837,140754468831411),(1838,954848886466486293),(1839,1067448230181314708),(1840,8781695141206178611372),(1841,116010960257179),(1842,3468379716619243560980),(1843,3468379734761185419284),(1844,864795044384989340),(1845,1044962122311327879),(1846,119687567288493311217205314),(1847,137454926880940),(1848,2398346975798534316054),(1849,106390084249006641368277023),(1850,959377234703098004),(1851,117111478493317),(1852,7969952820925856006277),(1853,959382182505652357),(1854,963883583378350217),(1855,132506655170726),(1856,1071984270166999175),(1857,1040449725516734599),(1858,3210012722241076404244),(1859,9187514494833447780552),(1860,309519165997544756919495245870),(1861,99135754595085519656919108),(1862,1860034478551121945),(1863,269899643983874462136911577092),(1864,1026940575633997945),(1865,1540282755446136851),(1866,188029843783767),(1867,896324638145159302),(1868,15089914069593136472110),(1869,20771337592410081520240230993746149422),(1870,1540287703248461831),(1871,11806353092076257017881),(1872,1697914241036107814),(1873,1153045213557817489),(1874,1035941177416278183),(1875,279808000370424893023302664236),(1876,207994783005536658841172852742),(1877,1860043276791914518),(1878,7261360160767892067384578992553988),(1879,8302003224201131188381),(1880,18610672720312785016853349397329739785),(1881,1153045213624918173),(1882,13577312605488242360365),(1883,106113073053720),(1884,111225344864159682288812109),(1885,12986944723789992796192),(1886,11437373169105750794247),(1887,8560329705973257527431),(1888,9334872255941459755036),(1889,59847953106111429574983815),(1890,132506655170758),(1891,9335137994714801275044),(1892,14610298723676822274079),(1893,9298240002967754408069),(1894,810716110164623412),(1895,1153060608196608054),(1896,141304223498304),(1897,1540278906014588947),(1898,1153060609002873028),(1899,139103724904623),(1900,1396163717401862163),(1901,14905446628856175190060),(1902,9335079421528614609044),(1903,1324114369768120326),(1904,1135026966690889852),(1905,1085495068914892973),(1906,132506520682669),(1907,140753663025311),(1908,12819202207),(1909,9445872482010279600286),(1910,29319661219429147404869652),(1911,3991977687542609293825567331096167787627200535),(1912,59243416400319521383055493),(1913,14905446628856040955950),(1914,77380144830941916288123055),(1915,10330469431197724491796),(1916,1139543212245418148),(1917,1540278906215915527),(1918,9445872513899472085149),(1919,37783396443433098956726304),(1920,127008962543797),(1921,1153060609606869217),(1922,53199193144132843315757192),(1923,10330320810210796642311),(1924,76470978278226308315119761),(1925,140754267267271),(1926,9445858992104333172870),(1927,981897982155915292),(1928,76472122161007012785324177),(1929,9445872504003733766317),(1930,1062977070777655460),(1931,9445818464106471563440),(1932,633901773896662835424132448415),(1933,75564874335436931207626906),(1934,1842028325774876678),(1935,15089819494548301324294),(1936,13909313453771903762439),(1937,1153054010859184288),(1938,1445703313302937625),(1939,99135754550044025355288644),(1940,633898145016036473604085645471),(1941,9150409306713055330424),(1942,1819509227992162308),(1943,5111761501465224958596606862622853),(1944,1139538264443338925),(1945,29319845686888028388589600),(1946,9150301217023463555192),(1947,8892375605650314879142),(1948,9150598490336890331256),(1949,202865734369302),(1950,1540284404713381910),(1951,31435871731111196889497625),(1952,3579082729298489434143),(1953,1139542662422732960),(1954,170435509936150),(1955,1139548160853319905),(1956,1139543212245663925),(1957,3579060181061500870676),(1958,31133049917338538226163732),(1959,136904701657263),(1960,3023169),(1961,13577744987886713684072),(1962,138551887568968),(1963,12987016787981905371153),(1964,262473513872351464558487134212),(1965,138553498271829),(1966,34155954870289456265691158),(1967,30830597097011191943839748),(1968,125357211492416),(1969,13208377720715449131055),(1970,616564265785070718622662705289),(1971,1661864000788758560),(1972,74962293160180313788874872),(1973,9334903780586948034588),(1974,136354743648341),(1975,2150098845719631791801134055735300),(1976,15975272216736261414920),(1978,11806425149670294937632),(1979,19647332212716788175257620),(1980,12618469216075332706329),(1981,8080394567646874599564),(1982,89162190343223924555874370),(1983,12138466567739165966416),(1984,12483698833),(1985,4169401061503622692881),(1986,11806425149670160703520),(1987,9150661540731674001528),(1988,29319661151891647279530009),(1989,1153060608197173407),(1990,11363464594521126412293),(1991,1153060609606402205),(1992,1139543212447031489),(1993,8892235963271111499921),(1995,1139543212379512991),(1996,837764099362381959),(1997,9150666049822886010953),(1998,8560320698774204096645),(1999,1153060609002537134),(2000,1139543212379906229),(2001,127008962584709),(2004,136352394838068),(2005,1139543209560957085),(2006,981897982156275784),(2008,8264843959344669401113),(2009,767607452374289978878517755911),(2010,9445872503451293245597),(2011,9445872503450890526892),(2012,9445872513900076630225),(2013,7084410015749225414812),(2014,122105677222655503727239217),(2015,1265559328208117785),(2016,1044962122512392367),(2017,1126026914328666271),(2018,9335083938325132976273),(2019,16980517069),(2020,154485075001366),(2021,96718234970215894479134745),(2022,1153060609002422429),(2023,1042470337879146586326182313991),(2025,136901277696052),(2026,97019507005258390101475335),(2027,70125372315538792245166215),(2028,9445872513900680634594),(2030,1139547611097522392),(2032,96723511441684222307713056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dce1f98fbd07e9 0x3e56049812703a1 0x2ba27d2c0b303f5 0x17aa7d3c5d70c5a) (w 0xd227d7c679083e 0x50448983dd168e 0x10ac6ed8277026a 0x175c317837d1e62)) (q (w 0xd5c4c089f7043e 0xd5c4f543dd8dde 0xd5c4a643dd87ba 0x37dc60b43dd87ba) (w 0x376e5bb8b478df6 0x24aa7dec14111f6 0x3de447d4fd19bee 0x2d1c1398b771c32))) (q (q (w 0x3ef40bd8789144e 0x1cac4a8821f0c72 0xf761ee896712ba 0x5045a3ce391225) (w 0x359c62d4f7986ae 0x2d1c1048a9f070e 0x2d1e1ab89811ef2 0xc8c4408d5d0575)) (q (w 0x1e3a7bcc6d90db6 0x1ac2758b2b9656 0x1cbc5a34fbd967a 0x38ae31c8e2a968f) (w 0xf745a3896712b2 0xd944b343dd821a 0x24f21eec3dd06a2 0x1b9449a4b478dca)))) (q (q (q (w 0x3f7e37089429fb7 0x3f8e16182bd0531 0x2e226d6c07d1b59 0x250c7f2c5d704ba) (w 0x5940af86e110ca 0x32c47988c089fcf 0x3f9c6ab86d90642 0x250410f8f4b11f2)) (q (w 0x9dc08686e5127a 0x3d2e1ee8fdb07ba 0x3f9e20684091101 0x250c513878506f9) (w 0x50463986e10f12 0x3f6c3728e3911f2 0x1ef23c2cf4b07ba 0x10a27a5c38b072a))) (q (q (w 0x18bc6044fe9895e 0x1e161a883dd0f0a 0x3c0e37d872f1e05 0xf743c286e51265) (w 0x1e160398ec287bb 0xf74761c6e51169 0x3fac5a688d09fd7 0x3c0c4a043dd87ba)) (q (w 0x252a5a6c1471ad2 0x21d46ca8c090a4e 0x1b9449a8b4d0f22 0x151c2eb88709fd7) (w 0x28a45138c090682 0x24ec5a6863b0f12 0x51c7f586e5126a 0x370c0964b4d87ba))))) (q (q (q (q (w 0x351429e86d30a36 0x370e20c87490ad6 0x2d327f5c11710c9 0x35cc3404b4d9a42) (w 0xbfc1548ca90322 0x45c5cb4d738612 0x3fb627b89c8972f 0x242256cc14715b1)) (q (w 0x35a447489eb1bfa 0x3fbe0a38c731dee 0x3fc61ee833706d5 0xe3c19582ad07ed) (w 0x3fce40b8de0855b 0x3fbc3c48a291fe2 0x3fbe1ee8b4d1e06 0x2d641058efd11f9))) (q (q (w 0xf0c3924ff18df6 0x1e245148de11feb 0x25d437d8ff102f6 0x1c1c7818fef14fa) (w 0x2d361ee8b4d028e 0x35427f7c4a30d01 0x34845a64ff1809a 0xf2c1048adc969b)) (q (w 0x3fe631b8cde9fef 0x3fee45a86e511a1 0x38ac4604ffd969a 0xfa46fb4e2b821a) (w 0x16d46f488b11fff 0x3552800c72b0df6 0x32c4296871506ea 0x231c2eb8b571b46)))) (q (q (q (w 0x2af4195824b0dde 0x18e453886fb0e56 0x139c7e888ce9b47 0x3e3c45782190b8a) (w 0x20fc43d88b116ee 0x1bec3e587cf1452 0x22fc45a88b91b46 0x434460872b1ff2)) (q (w 0xf7471588c52002 0x3ff41b28b4d1ffa 0x2d362b58d5287bb 0x2dde44084730a75) (w 0x23d26d1c6e513d5 0x8c46d34e2b8dca 0x4400984069b4f 0x14ea7e8c425083e))) (q (q (w 0x3465e80130816 0x1b944e64cbd8022 0x400e10f89389ffb 0x14f22a1c4050a85) (w 0x10cc51050059fa2 0xd444b3500780ce 0x36542738d1ea013 0x402e0a290069a3f)) (q (w 0x2bba806c5191659 0x3542577c6fd0a32 0x3da4759500f8856 0x3da66f5886c9d67) (w 0x365449d8b4d1811 0x146c7088864a023 0x175c6ff8fa304c6 0x24ec60486130eca)))))) (q (q (q (q (q (w 0x1cda3b2cd950dea 0x38f426584290012 0x3cdc339866d1706 0x2ed447047378602) (w 0x10225c1c7410ada 0x112420d8e118a36 0x15c424384890a6e 0x2f8420550138c6e)) (q (w 0x14f401686d70a36 0x18dc2b890130a6e 0x2da413987368c6f 0x3f742b88631177a) (w 0x1cde39f8fcd0d26 0x2e0a5b4c21b1c11 0x368a5c1c56d1fba 0x9dc6ab4bbd9e06))) (q (q (w 0x3bf637d8efc9b47 0x3e3a16ec2dd1765 0x2ece37d88991f6e 0x1b6436d8b771ef1) (w 0x2dde13b863b1aae 0x340a7bcc6e51375 0x2d6c16a4fb78fb6 0x137c3fc42d590a6)) (q (w 0x1d5c3b082d48ff3 0x16cc29e840f1e42 0x139c6088d1f0b0a 0x16f429f84590c4e) (w 0x21cc4318875107e 0x2d6e0808e2a85ab 0x195c2108fc31979 0x368e6d1853d1e56)))) (q (q (q (w 0x5042da8adb1a69 0x26042738da31226 0x34f437d86e5141e 0x161429b85190db6) (w 0x3d42de853f08b2 0x2b6e1ee8bbd16b6 0xbfc05883e905dd 0x3c246d1c69d04e6)) (q (w 0x1a6c7e84e2b844a 0xf0c311872913ee 0x103c0358b3108de 0x340c5348d349e43) (w 0x3c844558e2b1226 0x26042738147043e 0x2b6c3728a0f12ce 0x161429b853d0a32))) (q (q (w 0x16f407a853f08b2 0x2ef45ad8d3d0df6 0x1b646d94a6987ba 0x1c5c7f1868095b7) (w 0x11cc20a8e191616 0x1bec29d85371bfe 0x1043fc4bbd8c76 0x14dc23c8bbc8ff3)) (q (w 0x1fe451244798a76 0x20fc4368a271a6a 0x51c5ba47f990ea 0x73c0f28bc096eb) (w 0x27c1a48b0b03a2 0x102443c871d0d3a 0x22046d9860b0892 0x1b6c36b851b0a32))))) (q (q (q (q (w 0x2ecc13b863b08f2 0x21dc3fc8f70813f 0x3d429f809e8ff3 0x2d6c3728a691376) (w 0x2d6c69e836b07ba 0x27e0868ffd07ba 0x37ac1c387e11ab5 0x1c544c089671226)) (q (w 0x34f45d98efd0786 0x23d437d872d1256 0x27c1ee81010dca 0x29a63958dda813f) (w 0x171446e8fb71085 0x238c47984e706ca 0x2d6e46a85b50416 0x1f6477987a118f5))) (q (q (w 0x23745218f8915ba 0x18c44958f910786 0x16d4803875f16b6 0x235446d88e30416) (w 0x2dd400288ef11d2 0x1c541d4898e8f43 0x29a43d08d3d0753 0x1bec3958ff906ae)) (q (w 0x41408080f51706 0x1e8604f83dd01f2 0x25c24c7c357013d 0x2a7c6f383871fee) (w 0x25c25adc6fb021a 0x241443d8bbd9a42 0x117c7af4bc1821a 0x5fc51285c50082)))) (q (q (q (w 0x1f643c88b0f107e 0x270410585b51782 0x5044c7895916b6 0x1e844728dfd120a) (w 0x41408085ef021a 0x27e04f83dd01f2 0x3f7a16ac2d51b29 0x57c0b288651f46)) (q (w 0xb540afc93b16ee 0x3dc49b80f50bde 0x28244a583dd01fe 0x8546318731126a) (w 0x43449e8f031282 0xdaa0b2c09f129a 0x30420b2c1651a42 0x37da16acd951a26))) (q (q (w 0x1bec396892b19e6 0x1a1c62287168f43 0x386c5c688631616 0x189c2738d9510e6) (w 0xf7407a815f0df6 0x59446c894d1296 0x24f478189410f42 0x34f41b5809f021a)) (q (w 0x57e04f816511b2 0x21dc3f58ff507e5 0x1cbc37d80f52022 0x24d41048a9f070e) (w 0x596086893d1a42 0x1cbc0b28db51295 0x23e44a686fb07ba 0xd220b2c09f02be))))))) (q (q (q (q (q (q (w 0x182c224871d02de 0x1b6c36b851b1102 0x2ecc13b863b08f2 0xf2c7b4876482df) (w 0x36cc80644798282 0x264c2eb8dff160a 0x3dc07f87f90dea 0x11e4499816f11b2)) (q (w 0x24d468f893b0c76 0x3d42f7853f1a42 0x2534086893d07ba 0x5944a085b50416) (w 0x27c4a5815f11f2 0xe1c56e893282df 0x226438a89351bba 0x250410586fb1a42))) (q (q (w 0x1cb40af88f902ca 0x5bc49583c30d1e 0x356c7e9415f813e 0x348438a8935070e) (w 0x210c3f5872b0df6 0x3fe449d84e70b8a 0x23e42da820b0e56 0x57c5c1894114d2)) (q (w 0xf7407a810d127a 0x6b44b54165813e 0x37ac46c87e1106e 0xf0c4998737126a) (w 0x18c449581f51f22 0x29a447c81651296 0x24f40af8b831282 0xf7407a810d013e)))) (q (q (q (w 0x5961bb83bc82bf 0x5be017802d0199 0x3fea0fac2251e11 0x169c55a447982be) (w 0x1bec77e83a88e3b 0x5342a243a98e56 0xf2417b87b90eb2 0x289c1f983f7078a)) (q (w 0x171442188370fd6 0x22bc08580fd0432 0x22ec1f68abd0752 0xd5c45b86fb1196) (w 0x233c27388b52002 0xf7407a8b83118a 0x11e43958ff9117e 0xea60af810d1182))) (q (q (w 0x57c1d48d211171 0x1c547348df68753 0x18c449587371f22 0x3d439586fb0752) (w 0x434460847907ba 0x109460443a982be 0x33605580cc87bb 0x11e620584070a69)) (q (w 0x18c63a2856f0b9d 0x3ca239bc35512cd 0x1c5438c86ff0cea 0x10a621485348ceb) (w 0x14d23b2c5190a6d 0x8412847f98a32 0x22060808e6684a3 0x51c10a81011479))))) (q (q (q (q (w 0x89e1138674931f 0x19d61d68a5b1811 0x3022504c6e112bd 0xd6c33a86fb17be) (w 0x1c1c3708a608ceb 0x29a6370897694c3 0x26ea5adca2910f5 0x1b725bbc8ab00d6)) (q (w 0x36c0d04b838a32 0xa7414f83ea81b7 0x102c096853a8343 0x3f44009800d0022) (w 0x39419343eb8cf2 0x3ffa5d9c6dd0a76 0x192466f4bc18df6 0x2cae59581808c93))) (q (q (w 0x3f425a4cb4908d9 0x311668d8ed50dfa 0x173a63dcf450c19 0x2fec7cf4cf387fa) (w 0x379e1ed8dbc9bb7 0xaa26fec6e51281 0x1bfc798830b0e86 0x1d0e320866d0da2)) (q (w 0x37121ecc3d90e4d 0x100c0cf800b0232 0x33b448e8e910a32 0x32444c582a3006a) (w 0x371434b8f169b8b 0x3716648898b0602 0x10a270cc45509ad 0x1d0c62244299aba)))) (q (q (q (w 0x399e2b98a948e87 0x2382748ca671811 0x14d277ec56f0246 0x15bc2c94f178816) (w 0x362c63881649e43 0x15bc54f85190806 0xf6635083d882cb 0x1f2451a8d8b1f75)) (q (w 0x173c2e58237099a 0x1b9475b44038ade 0x1a1c42585f48f93 0xf4c4a289870e4e) (w 0x299c44c86e51a42 0x212c37283d49097 0x31a21eaca6707da 0xf54690884b9bae))) (q (q (w 0xfac28c8d450f92 0x34f45338f211d22 0xf645fd43d598ce 0x3bf460447c9953e) (w 0x31a637089f4946b 0x10a2638c0e10259 0x1c543398e918da6 0x1752679ccf30e32)) (q (w 0x1c547dc8eb787fa 0x2e6c75b8c4e9e43 0x3c8436984290a6a 0x2e6c748442999e6) (w 0xfac54e4c4f9f72 0x4420543eb9fa2 0x195c3698643153b 0x3f441f585351b12)))))) (q (q (q (q (q (w 0xf2c7df8c7287d7 0x7147dd8c168c87 0x1c9a679ca9f1132 0x289c8074e919782) (w 0x5fc13187890c1e 0x262a663c147198e 0x3b9c78c4eb79922 0xe1c64a4f198e4e)) (q (w 0x235410c89391e43 0x266c49580350786 0x25124cdc90d11f2 0x1bec78c4f29923a) (w 0xc841ef83849e33 0x32dc5818fad12ae 0x1a1c34b8695181a 0x89a190c6fb1e32))) (q (q (w 0x85446442278766 0x169c2e343df91da 0x1da65bc4e111db 0x3c6629b81870a36) (w 0x3d163528a6714c1 0x3c662b98e771e31 0x14f40aa8151080d 0x3d7e73b85731e32)) (q (w 0x47c7af4f698446 0x231c48588eb1ee3 0x7fc10f820f0432 0x242c5ad8a3a9f23) (w 0x1a5c6ee895f123a 0x327464a8eb7070e 0x327607f8c6e9477 0x222a6eec2151461)))) (q (q (q (w 0x12027cfc8af042e 0x21e2b980871d2a 0x3daa240c4311515 0x10640434a0d941a) (w 0x15cc29a408792de 0x1b945584f6b8832 0x3eee6b389389f6f 0xfdc1f982f71db5)) (q (w 0x3d2c17a8c209f7f 0x3f0e3e08fbf070e 0xe1c7a582dd0e2d 0xb7610c8ad31d3e) (w 0x3fc0c080190365 0x30827e6c79d1646 0xb741c387c109c6 0x24216ec21915a6))) (q (q (w 0x2461b881b91f9a 0x30327eec4e311d9 0x4a476e4fdf8d0e 0x1eee3dd85ac9fc7) (w 0x1c5a78ccd3b1e31 0x3da449d4ff9851a 0x151a7b4c8f911b2 0x166c16e4ffb9c42)) (q (w 0x21cc43188770fd6 0x21c44a42dd8dea 0x34c1718bf4810f 0x3d4030842b03ea) (w 0x2c8c0bd817f0a8e 0x2cc4368a2710ee 0x400608f853c97eb 0xaa25fac4f317e9))))) (q (q (q (q (w 0x197c33d86af1a5e 0x3c62697c6fb1c36 0x15cc8005007823e 0x166c2e150018832) (w 0x88c7b8500d8b5e 0x404648888f3201f 0x3d2c55a80912005 0x21dc3ce82f505ee)) (q (w 0x3f743da87730f82 0x24637a8875107e 0x19d23b9c4191ce9 0x1b944a546758e8e) (w 0x39d61ae8d1f0f6b 0x17142e1859b1835 0x40561ae8c08a027 0x23f2530cb5b14c1))) (q (q (w 0x1e84794499b9336 0x348c3728a611336 0x1a9480a886d08b2 0xd7c47c47a18dea) (w 0x405e48e893a9337 0x22c3268e95090d 0x21b451390170ae6 0x1e843728a611336)) (q (w 0x1364352901510da 0x1bd443a883f0b8a 0x3d1449a50178e5a 0x1e8639687a0a033) (w 0x86408e835f1ed1 0x1b94530810d2032 0x21b480b87a10e5a 0x1e8635290150dea)))) (q (q (q (w 0x235e08f88d71e11 0x2a8a530d01514d1 0x1e863d08aa38dca 0x3c26481900711a9) (w 0xd5446d8f7112ad 0x405e1af894aa00f 0x1e8468f90198dca 0x407680889b8a037)) (q (w 0x407e44d88d711c5 0x2ace4dc8ab31ebd 0x3c647afc35f1275 0x3d2c1e48f74a043) (w 0x408e3e08f759f7e 0x137c8108123128e 0x5dc45d810d1566 0x13b41af88909567))) (q (q (w 0x266c559822b202e 0x2ace72185c5201a 0x4074276888f2041 0x2d6c3728ab3023a) (w 0x1fac086901b14c2 0x1e844368a2710ee 0x1bd443a883f0b8a 0x406e37089b28f43)) (q (w 0x255a3d0c7a11545 0x1b9408e501d86aa 0x40541078a68a043 0xd7c49a4a698f42) (w 0x261a812c2190dca 0x2364813c8911c56 0x1b94814c35f11f2 0x116453490251516)))))))) (q (q (q (q (q (q (q (w 0x298411086f5202a 0x48c6044a698f42 0x34ec5724a6994d2 0x48c7ed4ae592de) (w 0x2a0c47e889515ca 0x289c10c8205042e 0x2372102c6f510da 0x2b964b788fd1ee2)) (q (w 0x8148108f192035 0x1bd44368a27021a 0x29a43d081ff202a 0x1a1433a8e74840b) (w 0x19d668f870716b6 0x4062342c74718bd 0x1e861028d1f14b6 0x3eda534c3631fb5))) (q (q (w 0x1e863d08c5f8432 0x244269dca5b0409 0x34ec47988a911ae 0x19d426c84e9111e) (w 0x20fc43685c51a3e 0x8142ed86f510ea 0xd7c46c46758f42 0x4748148a8a91af)) (q (w 0x34cc7db82210dca 0x21b408687a10cea 0x19d655184590dea 0x1e864a8834b1269) (w 0x25bc54184191631 0x2a0e320866d0d0a 0x15cc545c6470911 0x5dc61a89b90832)))) (q (q (q (w 0x30d6372893a9633 0x21b4513808706ba 0x21d441f85c509b2 0x21e33a82050dea) (w 0x10642b9808b1515 0x2c64276808686bb 0xd7433a810d1506 0x21d441f85c509b2)) (q (w 0x2aca043c2050dea 0x21c5ad8a5b0dca 0x21b451388770fd6 0x81437a8875107e) (w 0x240a043cc5f0cea 0x226c11a901f1a2a 0xd744718a5b178a 0x3c3a541c5c509b2))) (q (q (w 0xd7427f87f909e6 0x238c44684190ae6 0x55413887849517 0x132c04981110932) (w 0x2c417f86050196 0x407c44d808503ea 0x884545811f0ee6 0x3454784836315ca)) (q (w 0x21c54181ff1a76 0x20fc4368a270b7a 0x19d410286f510ea 0x13641ae901c810f) (w 0x1bd443a883f0b8a 0x8160438675040a 0x83c10c90071e11 0x21c10281ff150e))))) (q (q (q (q (w 0x1bd44368a270cea 0x8161a58956810f 0x1d620a4c1491199 0x195454d4675807e) (w 0xd7c4a147738ca6 0x23367a58fbe8f0b 0x2a0e2738cb71f85 0x1e1637286e10f09)) (q (w 0x104a543c731195d 0x2a6e2368467003e 0x409a559cd130de9 0x12a423388d706be) (w 0x1c1c541811d0f76 0x11640bb88bb021a 0x387c62585c70df6 0x21cc4318803202e))) (q (q (w 0x296c43a883f1336 0x2ac437a88770fd6 0x16bc2da87850dca 0x2a0e37d80870b66) (w 0x296c54184e7202d 0x1e1655187850dca 0x2a0e54d87ed1cd9 0x1d5a572c4670952)) (q (w 0x1b6036876d1da6 0x2c66215854118f5 0x119c236801f00d9 0x7e45d84311d3a) (w 0xd7c4488e2b1289 0x289c401801f11ae 0x47437a886d10ea 0x2ac44cd82190442)))) (q (q (q (w 0x16d40bb810d0dca 0x2a8c04387850b82 0x47636b8b0480db 0x1aec243842b0be9) (w 0xfcc1e187270d0e 0x1cb464a8a45070e 0x3d7c045864d0ae6 0x1cb46da899b1e52)) (q (w 0xd7c4a345c18df6 0x235e7ee90228f0b 0x2ac61af8f7111b1 0x387c3c288d7111e) (w 0x17044cd8f5f202e 0x16bc2d981771176 0x1bec03680870b6a 0x21b442388770fd6))) (q (q (w 0x21cc4318875107e 0x17063728fb70dea 0x266c10c8ab11ebd 0x3edc37285c103fe) (w 0x1b603680870b6a 0x16540ce88990551 0x3b9c0618da90a32 0x1cb4676864d18c6)) (q (w 0x1b455140878df6 0x85469e88d480db 0x3722061c8b111fa 0x51c6a445c18862) (w 0x223e0a38d6a8f0b 0x22ee35784ab0f75 0x266e08280f90ec1 0x2ac62e2845f0a91)))))) (q (q (q (q (q (w 0x2f164bd835b128d 0x317e65b8e6d1561 0x152425f859b18dd 0x31ee2e285c31c86) (w 0x31ec73684e511d9 0x1d5c3b68c5f00de 0x139600d80f70eb2 0x23f446e8e2b1129)) (q (w 0x1ac3ee835b12f2 0x1aba3eec5b518ea 0x12ac4bf88ed97e2 0x171c6378c9514b2) (w 0x236262fc6fb0e0e 0x8ba63dc35b1a7a 0x2b3c63b8ff91eae 0x237449a8035192a))) (q (q (w 0x16fc63d896f11fa 0x16d41e187dd18be 0x3a4c61585b30b5e 0x2f142728a0d000e) (w 0x5fc07a801b1d7a 0x14086870702f6 0x1f760a386fb066e 0x34f41ff83131119)) (q (w 0x14f21ffc3db0e62 0x2f160948c371466 0x317e5e28acf0b09 0x4a438b8edd192a) (w 0x30c1ff88dd126a 0x854105821d141a 0x20fc43187dd03fe 0x21cc3ed8b23144e)))) (q (q (q (w 0x1bd443b886d10ea 0x1bcc29f86e507c6 0x30e37d806d0b7a 0x12b21f1c4810de9) (w 0x3e5c46443ff8e5a 0xf8e68f83e3119e 0xcdc002900d11ad 0x8945678edc8903)) (q (w 0x22bc3eec1290772 0x13b426f888b0902 0xf8c45f891d119e 0x20fc43b87eb0b8a) (w 0x2d6c45888cb10ea 0x22d406186f510da 0x2f121f1c6e500da 0x317c38b4a0d8b0a))) (q (q (w 0x4a41dc82251dba 0x387c240888b115e 0xf8c2d9891d119e 0x14fc46588b1116a) (w 0x1fac37d85bd0de6 0x20fc4368b5b10ee 0x1bd4439886310ea 0xf8e372806d0186)) (q (w 0x39340d880c515a5 0x17142e18ab1000e 0x289c19b80051d26 0x1bd443a883f10da) (w 0x1b844f841b18036 0x1c1c2728a0314b6 0x21d441f886d144e 0x1bd443b8b2302fe))))) (q (q (q (q (w 0x235439680349563 0x236262fc8f91222 0x1cb4773891d1f1e 0x2b3c6344c778df6) (w 0xee438b8bc50b0a 0x317c63b894b11e6 0x16f4379853f1562 0x3d45ad86fb000a)) (q (w 0x5fc43687db1d7a 0x1bd443b8b231ad2 0xcdc37283e3028e 0x312a558c0c300da) (w 0x3dc2728e4d09ce 0x21d441f886d144e 0x139600d887310c6 0x1e0460d82f71841))) (q (q (w 0x1164037876d0ee2 0xee438b8bc50b0a 0x14fc47c890f11aa 0x2cb2487c6a50b7a) (w 0x2bbc1128bf51e22 0xea446c89871122 0x2fd64368a270a8e 0x21d441f88bb0b8d)) (q (w 0x38a245dc87310c6 0x23bc5f888bb09ce 0x17cc17b8a7891df 0x229c00187811836) (w 0x1dac3b882250f56 0x2b3c0378ff90eda 0x1c5c5e2858508b2 0x243c5fa88ef0772)))) (q (q (q (w 0x151c16b83c3078a 0x13940038da51856 0x16bc55886a51c3e 0x3af400d81b10b66) (w 0x51c6b4817f01ea 0x43429f870707c6 0x1bec00285bd0de6 0x289c43b8b230fb6)) (q (w 0x21cc431886d16b6 0x1b419b80c30dea 0x283438b41b18dca 0x4a41dc8acf14b6) (w 0x86445a88af1fc6 0x1b940d881ff043e 0x1bcc29f86fb0186 0xc62061c06d0b7a))) (q (q (w 0x89c7cf8f9317f6 0x6c60ff87470c9a 0x9b421e87f70f61 0x22dc1a588b4844f) (w 0x1b9403680c30633 0x191c20c848287c7 0x13961a888dc887b 0x1b9449983511269)) (q (w 0x1b944a2476d8186 0x1eae0068a9c8ee3 0x32541c38d672005 0x20a2453c3e30e5a) (w 0x10f2477c0790106 0x9ac4d0490f9d2a 0x404c35382f50f66 0x170c436884705ba))))))) (q (q (q (q (q (q (w 0x21d441f85c509be 0x89466549a18dea 0x150c4a189a111b2 0x218c37d8e1f1122) (w 0x51409a894b10e6 0x15140a088f907ce 0x1bd44368a27128e 0x24ec044890f1266)) (q (w 0x252c70f8d1f1122 0x30c37d86e5114e 0x21cc431806d0752 0x171426c886d144e) (w 0x1db437a8875107e 0x1b41d4877107c6 0x17d437d8bf08a87 0x101400288ff07ce))) (q (q (w 0x3f743708786880b 0x20fc2d785b31176 0x1bd4439886310ea 0x2b4c4788f4a8f0f) (w 0x21dc3f580911d3e 0x1f0437a886d108e 0x2c2c48d8d72914f 0x236411288b301a6)) (q (w 0x139c49d8089114e 0x1e1c26c85bf09c6 0xbb44a58e1f1122 0x1bec394872d0d0e) (w 0x251c47c83e718c6 0x218c20286e51266 0x1bd44368873108e 0x30c08687070eda)))) (q (q (q (w 0x16cc03683a907c6 0x1dc42a185b50b5e 0x25422a1c06d0752 0x28ea3b6c34b06b6) (w 0x317a453c72d0dc2 0xca452d88a7123a 0x50406185430eda 0xd2c4b248a787c6)) (q (w 0x21b45138545114e 0x229e06185430dea 0x150a478c34b12a1 0x10ac2fd48ff86b6) (w 0x1a9c17a843d04d6 0x268416e87b312be 0x170c43688472026 0x2242e284df09b2))) (q (q (w 0x21cc4318e1f1126 0x255c37a8875107e 0x1f7446d42dd9a3e 0x255c5ba889305ba) (w 0x21cc4318e1f1a3e 0x15140a288a70df6 0x23c437a886d144e 0xf8c2a180c311fe)) (q (w 0x258a16ec5430696 0x150c06182dd0696 0x21c190895e85bb 0x211c3968ced14b6) (w 0x23ec2a186f510da 0x1e1a043c0c30b6a 0xfa404885bf17e2 0xee45818ad311b6))))) (q (q (q (q (w 0x16cc0868707070e 0x387c47d89630b5e 0x1db437a887310c6 0x21c4b283e30b6a) (w 0x150c06186fb05ba 0xc863238ae88123 0x139c2188ae505a9 0x1e1e37a88751006)) (q (w 0x236c2a08fdd1ddd 0xcd407a812902f6 0x1e1c4ab83210db2 0x1b844af825b0122) (w 0x4344b1808712ca 0x21b442388771646 0x1db437a8875107e 0xf8c061854305ba))) (q (q (w 0x1012043c5430696 0x21b451388471916 0x3e9a043c0870dea 0x255c370895f04b6) (w 0x1c4c4b28d1f0123 0x21b451385450282 0x25842a183e30dea 0x2bca16ec0870186)) (q (w 0x1abc46d868d1fba 0xbd438b865f178a 0x116427385851842 0x1b42de86f30a7e) (w 0x25942d785b312c6 0x23ec70d8b030e26 0x21d441f85430df6 0x254437a887310c6)))) (q (q (q (w 0x21c4b085b51a42 0x258404880c305ba 0x1b604385430186 0x1b2043c6e113dd) (w 0x12036c5430696 0x1b62a1806d0696 0x30c4a88d3d11b5 0xf8c0368215043e)) (q (w 0x139469e8fda8123 0xf8c0368215043e 0x1b6048834b0122 0x1212048c3a91191) (w 0x22c49784190576 0x25bc061cfe50ae6 0x184c310862712ee 0x1c1c3728ecc8577))) (q (q (w 0x1b430b861b05bb 0x10162938c0887c7 0x12bc2f244e58ee2 0x189c49d45278962) (w 0x1b944c9894b0186 0xf8c04884e50ee2 0xb72048c06d0c26 0x1ed403686170d4a)) (q (w 0x5dc0af87710c36 0x3d12048c06d0122 0x106476342dd8e5a 0xf8e1af825b117e) (w 0xf8c272c35f118d 0xf8e036861f0c2e 0x25ba2a1c35b12ed 0x3be420c871386b6)))))) (q (q (q (q (q (w 0x187c30b854304b6 0x28ec475476d80da 0x185c52d872d006a 0x1e1e048876d00da) (w 0x2423dac35b12f1 0x1f847f042dd85ba 0x229e1af88c88fbb 0x13967d086e109c9)) (q (w 0x231e3c38091114e 0x1f72478ca5b010d 0x1cb449583c31bd6 0x257a3eec8f10df6) (w 0x1f744b086e11f42 0x2443c382dd118e 0x1e1e1ad897e85bb 0xaec4bf47dd8c36))) (q (q (w 0x1f763ee87b48577 0x1c4a463c6e10a85 0x96c7d387870c4e 0x1b446387138fba) (w 0x242a3c3c2dd0122 0x12041e588eb1c56 0x13b426f8f891146 0x35a42e280f50d5a)) (q (w 0x2b643f08789106e 0x1b431089f1028e 0xf2402682268903 0x28a419f83410a8e) (w 0x89e0a3804d944e 0x19fc19a8adb190d 0x2bbc611871704aa 0x235c6b488eb01ea)))) (q (q (q (w 0x89c3f08789106e 0x16d44858cbf1606 0x27c424085b30b5e 0x51c37d8c690c42) (w 0x17bc22c835f1592 0x1b43098a411346 0x232430d88ce844f 0x2e4c2f885488903)) (q (w 0x1e245d045f1944e 0x17c60a385f11147 0x1e245148a2716a5 0x3e2c387833491e3) (w 0x23c447fcd6901ea 0x186c2f885b51222 0x1b6430984190bda 0xd7c24081470dae))) (q (q (w 0x1b4425825b0642 0x51c56c88a28be3 0x23fc02687889147 0x228c2d985b5121a) (w 0xd7c24081470be2 0xc842f686d90dae 0x184c4258dd70832 0x136113825b00da)) (q (w 0x22fa2f8c35f119d 0x17c62f8862706be 0xe9c18e8a330db9 0x179c451c6fb1962) (w 0x3c042eb8d9111e3 0x184c113825b009a 0x10644ab404d80da 0x25944cb8f010c4e))))) (q (q (q (q (w 0xb743c3804d1436 0x136002806d0122 0x30d2048c45b00d9 0x30fa113c06d0c3e) (w 0xd8c73387f909e2 0xb7620c857306ba 0x1a146df850b0419 0xb7445c81b10e8e)) (q (w 0x89c20c85e50dae 0x19b403686130ee2 0x1d1c6df41b18122 0x89e4b788e3041b) (w 0x8364bc820d07bd 0x1a146df850b1119 0x142c4f942dd8e8e 0xb7447e8895062e))) (q (q (w 0x83430f82270832 0x5dc10a820b043a 0x14fc048866d0362 0x2460ff806d0c26) (w 0x134048876d0f69 0x2a4c53483a88123 0x3e8446341b18122 0x2440d8817702be)) (q (w 0x121c02b8d168123 0x15cc045850b0756 0x184c54487670a2a 0x2a2c8008c3482bf) (w 0x8643b8861f1d86 0x7fc10f822102be 0x24429f806d009a 0x57c1f188a682bf)))) (q (q (q (w 0x57e0268091043e 0x87c0af84e5080a 0x399a048c04d0122 0x132c22b8011023a) (w 0x22c1ae87f9090a 0x30ca08ec4190ae6 0x57e048806d0fba 0x57c53088c70751)) (q (w 0x238c31388f28363 0xea41b182ba841b 0x1b40af81b10e26 0x474240415f8122) (w 0x6c63098a411096 0x268c7c886212021 0x3da2113c20f0432 0x47c37290170c4e))) (q (q (w 0x89c06185f1041a 0x6c410782190c26 0x244026815f043e 0x17c2061c53f00da) (w 0xea4564825b1f4e 0x57c10f81b10186 0x1b429f804d0122 0x3adc1808ef4809b)) (q (w 0xd541a583a88123 0x57e006840a8187 0x836026834b1811 0x89e4a2861f1275) (w 0x25e2106ca5b0419 0x30ca15dc97f0c36 0x834026806d0696 0x30fa026c04d0186))))))))) (q (q (q (q (q (q (q (q (w 0x226433c840302ca 0x1742036cc67153e 0x301c7a540c38462 0x3ee467985d4841b) (w 0x1bec39788e11dfa 0x1cbc5e08d9c85bb 0xd8e28c8b428603 0xeae244805508fd)) (q (w 0x38b2036c06d1171 0x150c4a143df809a 0x38521f1c6e50dc2 0x52468444058722) (w 0xf1476d87b90ebe 0x323c6e28ecc88b7 0x23ac48583cb080a 0x1d143188237045a))) (q (q (w 0x1b8416e87070d4a 0x1fac1ef83ed0ade 0xb761f186f510ee 0x12063a28c8f1b89) (w 0x302216ec2dd1cb1 0x4ac42a44818902 0xb745518e5889cb 0x14563a28d6485bb)) (q (w 0xf7c16e8a411512 0x150e24083de85bb 0x2332011c02308d5 0x17c61098ef7180e) (w 0x3ab2318c1471d3a 0x257a342c43118ea 0xd2c47582cd0c62 0x1b944a180351316)))) (q (q (q (w 0x319c3978a9f058e 0x27844ca89f113ea 0x2c8c3f5804d0dc2 0x1bd44368a2710ee) (w 0xf8c16e85431482 0x1c4e3a18f4685bb 0x1b41eac7c907a9 0x100c0b2900480db)) (q (w 0x19ec54f872f0ade 0x3f4478b474398ce 0x59408981210022 0x1cbc2b787430806) (w 0x319c33d8679153e 0x100e3a2871282cb 0x100c4d8811d1189 0x47630981b10c3e))) (q (q (w 0x1b94462835f1281 0x3b4403641b1809a 0xb740d88403009a 0x1b41f6816480db) (w 0x5d2036c2dd0362 0x1a1c35784d90186 0x285445883e90e4e 0x21dc43987eb10c6)) (q (w 0x30e46784591b2a 0x5d66a286d70641 0x197c4c583870185 0x319c3978a9f14d6) (w 0x22d40268707199e 0x30c1a588b68187 0xd6c45c8175117e 0x100c03688b504b6))))) (q (q (q (q (w 0x14fc08e86e50362 0x2502036c2dd009a 0x1344ba86e506b6 0x4762188bd08187) (w 0x17c447481291c79 0x26c420c83211ec6 0x25740a38e9d023a 0x264452d89e90696)) (q (w 0x21dc59187eb13ca 0x1bd44368847144e 0x1b944a0825b0186 0x96c6fe40c3809a) (w 0x27a44d884191df2 0x134061861b0c3e 0x370c12e81748187 0xd6c1a88932823b))) (q (q (w 0x1b942188bd10f42 0x1c4e12d81748363 0x24ea3a1c93512de 0x6c43a1835b023a) (w 0x1b406181770dca 0x1f7408e41b185ba 0x5dc0d882bb1096 0xb7403680c30806)) (q (w 0x6c63978ece823b 0x362424280790815 0x10643238d450cae 0xaee48188d50ad6) (w 0x35223a1ca270f09 0x301c5bf47678282 0x1db63d687b10eae 0x9ac17a82d707e9)))) (q (q (q (w 0x2c8c3f582130eda 0x1db61a58ec084d7 0x9ac3978bcd1d21 0x1db41a5800516ea) (w 0x1d9c5cf8eab028a 0x10c463a87430362 0x21dc061804d0e0e 0x1bd44368847144e)) (q (w 0x356c1c38a9e8363 0x1c4c766426b8fd6 0x39323b3c5db1372 0x5fc61280f705f2) (w 0x84c3188ef701fe 0xcdc0028e9d028e 0x24ec56188e28edb 0x1e141808d448f0b))) (q (q (w 0x10ac133876d0576 0x2c8c3f58d471c3a 0x21cc431886d144e 0x51c38384030ece) (w 0x1bd443b81b104d6 0x1cbc69b426b8186 0x15ac5a680f51462 0x195434586310f0a)) (q (w 0x1fac19b800504d6 0x21b451388771646 0x100c0d887670dea 0x24ea135c7070186) (w 0x35ea102cb4d040a 0x3d46398b9f0e26 0x1c1c0d8826b040a 0x21dc59180c3009a)))))) (q (q (q (q (q (w 0x47416e86e50dea 0x3744244411d80da 0x97447788290363 0x35140ba87f90a36) (w 0x186c425856b0832 0x30c201811d0c26 0x28d2036c2dd00da 0x1b404340c38e5e)) (q (w 0x1b941af8944810f 0x1dc208ec06d1192 0x17c2102c06d06b6 0xb340a3826b9f66) (w 0xd2c581821312c2 0x2a7c372894512fa 0x27ec4cc87070e5e 0x278c043840313fa))) (q (q (w 0x2c8c3ed87eb009a 0x8144bc86f510ee 0x6c208ec11d00da 0x146c12e884100f2) (w 0x10646a281750ff2 0x21c201884b0ad6 0x1b44f1811d0c26 0x1204061406d809a)) (q (w 0x18ec709408787be 0x2dfc3af40c38dae 0xa8c75b411d980e 0x39f4197829882eb) (w 0xc2c34984f50c1e 0x18d438a8eb70122 0x1d146488175054a 0x1b4479b898a8123)))) (q (q (q (w 0x5d415286350122 0x3d0a048c7451922 0xe1c6cd893903fe 0xf8c2a183df153e) (w 0x6c608e87bc82eb 0x19da102c0c316f9 0x30e2b585370186 0x24403680870751)) (q (w 0x268c1ef806d0a7e 0x8143ef408782ea 0x4ac08c856b0dc2 0x302404380c30a86) (w 0xcd2043c06d07be 0x1346fe40918bc6 0x96c4788f00809b 0x18bc798804d1f42))) (q (q (w 0x13603680870bae 0x21c03681650751 0x30c39883d48187 0x30e02680870806) (w 0x228a0b2c2e30531 0x179c7808f310806 0x30c31785d704b6 0x1360368087009a)) (q (w 0x1b639f87471301 0x21e51388470d09 0x1832061c7e92045 0x1dca0bac4450c76) (w 0x282a102ca0309ce 0xd2c4a342bb8dd6 0x258c1ab8a070dca 0x145c2ac854e85bb))))) (q (q (q (q (w 0xf7e3488bfc87ab 0x7560ea81d902f5 0x2db21f1cd2314e5 0x339a201c3cb0412) (w 0x7040cf44818e5e 0x1c540f280e906ee 0x126c25085108383 0x35147dc4543892e)) (q (w 0x18c637e85430a0e 0x1bf46cc81c10705 0x146431841c18b9e 0x277233bc9cd0c63) (w 0x172c33b810d0382 0x3912342c5cf0462 0x1aca345c5110d7a 0x2c847dc46939ea2))) (q (q (w 0x125c24d868b0a0e 0x1a14345c6fd0e22 0x1a162e782310b96 0x271473084711e01) (w 0x1acc309861b0d0e 0x21bc43183a70dea 0x1b943f287e7127a 0x3ee471d838707ee)) (q (w 0x197c4e584d90e2a 0x141c4e582f90e22 0x1d9e7a3896c8e27 0x25c444e87130a22) (w 0x125c24d810d009a 0x150c3b347138dfa 0x1bf424b849b0a22 0x36640f283828a87)))) (q (q (q (w 0x8c43428713137e 0x172c2e781ff0466 0x8cc37186848467 0x173c2e582310c62) (w 0x1a16286868a8467 0x1a143408bb50919 0x277438a8711058e 0x1bf424b849b0382)) (q (w 0x1a06371810d0b96 0x25ca342c36913b9 0x28e2345c971009a 0x14dc49f8595074e) (w 0x1c4e37e804d0a32 0x26b44e586271f75 0x1bf438a83870e26 0x150c120868b0a1a))) (q (q (w 0x173c2e581ff0466 0x70637286810382 0x14dc2ca83771471 0x3ee2286c6fd0a32) (w 0x172c37c86bd0c8a 0x1c5428689cd0e22 0x8cc2e786fd0382 0x2aec5a341c18d02)) (q (w 0x90c1fd8c168a1b 0x150e5608b4687f7 0xd7c5a343fb87f6 0x3ee4590867707f6) (w 0x8cc2e786fd0e2a 0x70428385090c62 0x11b20e0c6810b96 0x2c8c401817f19a6))))))) (q (q (q (q (q (q (w 0x150a119c87710ea 0x3d1c4e143fb8dfa 0x150e30d86171396 0x26ac3138d1b1395) (w 0x1b9449f4631935a 0xfec02685590cef 0xfee0e086fd1582 0x18944ed8f4713a5)) (q (w 0xa9c44e46258c4e 0xa9e46081ff0422 0x19de33b804d168d 0x3b5c4e285431f75) (w 0x239458182a7009a 0x1a2c1fd86f3009a 0x19dc38a83871b96 0x1b844e942a78dfa))) (q (q (w 0x125c24d85111e8e 0x150e37e81c10ad6 0x19c13785f112b5 0xbc4343817f05de) (w 0x7ec1fb86af026a 0xf0c3f58b2310c6 0x365449c887710e6 0x150c6d380b113b6)) (q (w 0x1c541c385d109b2 0x275c4c687110cbe 0x26bc31282cd0426 0x9be37e81c10ad6) (w 0xfdc17c8ee713b5 0x227c37a88770fd6 0x2c0c1c3826f0462 0x26bc31282130e2a)))) (q (q (q (w 0x9be37e81c10ad6 0x14ec68285df1975 0x67c005811901de 0x15ac28c859504de) (w 0xa9c4df88e71186 0x1a2c38a8711074e 0x70437e86771b96 0x18c47dd40ef87f6)) (q (w 0x14344b8419f957a 0x9ba0cfc19f04df 0x2304472819f0426 0xfec07785610ab2) (w 0x2712077c1c10dfa 0x36d474889c31fbe 0x3c0c4e2419f9e8e 0x67c28880bf003e))) (q (q (w 0x16f453784970936 0x21b44238a2702ee 0x26fc37a88751006 0x15e42b786310aca) (w 0x174426c86fd0382 0x262a00fc0ef045a 0x24f476b8db51c76 0x52c6a486e5138a)) (q (w 0x21b4513801f120a 0x16f453784970dea 0x26fc37e85790c62 0x70407785650ade) (w 0x25641a68b46803f 0x704077856f003e 0x3be02e8348803f 0x67e49e810d127d))))) (q (q (q (q (w 0x203a116c6f1137d 0x10a2137c04d021a 0x1b844ee42a78e92 0xfee37189a6869b) (w 0x10a64ec810d1391 0x173a286c4070cb5 0x15942c945438e92 0x164e37889cc8acb)) (q (w 0x24f2312c6e510c9 0x1b8c5a346318dc6 0x1a0660f87108cef 0x5b235ec6f110c9) (w 0x187474547138012 0x11562a684548ecf 0x1db634d844b0c11 0x1dc60b58163080d))) (q (q (w 0x6e0bf801b02f5 0x1dce13484391e7d 0x1e34615801b0ec1 0x1e163f087e51452) (w 0xfc0f18def04a5 0x39cc003803b8076 0x20dc06d801b02fe 0x16d45ad86430f12)) (q (w 0x3142e241e3828e 0x37ac3c4883702fe 0x19d40bf40c5828e 0x2c8c61583430036) (w 0x124432e88430fb6 0x1ee43df80c50b66 0xfd41cb838d05e6 0x3c940a38d4d07e6)))) (q (q (q (w 0x94e37d8716818b 0xbce2eb862b0c11 0x1976762805d1cfd 0xf0233ac63517d1) (w 0x336c29b437786ee 0x1e860948abe8f0f 0x1ed6204840b0a9d 0x16a44078c8d0029)) (q (w 0x4344ac47c98b42 0x1b8c34547dd92b6 0x226631585e8911b 0x2b7a451cd23106d) (w 0x3a9c35748a78862 0x238637789c2918f 0xb0608082c11ded 0x23ae086804d1381))) (q (q (w 0x67e49f804d033d 0x2192477c6eb10c9 0x1bbc3ef48f18dde 0x242e37087de91ff) (w 0x3c9a486c33f1069 0x1aac54d492b8952 0x83c49c46ab8cc2 0x1bec3968bde92c7)) (q (w 0x1c5c33c828c92fb 0x1354554428d992a 0x17ea26ac1fb09a6 0x1f7a21ac269086a) (w 0x114c1ea498b8dce 0x264e22985569323 0x1ca24cacf671c9d 0x265e39387510df6)))))) (q (q (q (q (q (w 0x269a4cccc4d1569 0x10ec2fa49a18dbe 0x14a437a443b8bee 0x17de24d89908a53) (w 0x264617c821b07ed 0x153a0bec03f02f9 0x102c20483fb0ac6 0x26ae203865b101e)) (q (w 0x157c2b483fb101d 0x272620584090aa6 0x27224f0c6e3101d 0x87c1078d97148e) (w 0x126424f89ab10ae 0x155a4e4c53f092a 0x1ba440749ef948e 0x3efc1cb8eda93e3))) (q (q (w 0x1bcc2c3854e93e7 0x379443c49f588b2 0x102c204817713ea 0x12644d585250df6) (w 0x24324fac49f092a 0x155c3ed813502ba 0xda44d38d9510ee 0x21524fdc40b0812)) (q (w 0xfcc1c389fb13ea 0x193c53849f59392 0x3eb41fd856713f7 0x127c24a849913ea) (w 0x14a409a855693eb 0x10242038c7f01ea 0x28364e48a038816 0x2d2c00a839110c9)))) (q (q (q (w 0x15742a740159b26 0x21545068a1b90f2 0x101c4fa880f002a 0x27241f9840b0812) (w 0x5624f84950932 0x3eb42ad80890909 0x127c6f989a70c4e 0x125424c8409080e)) (q (w 0x3c0431249f58c26 0x186c3108841190e 0x125424c8407093e 0x21e41b086bc941b) (w 0x544fa880f141a 0x26ac42b8e5310d6 0x5624f84950932 0x203430e8fd91081))) (q (q (w 0x10343098a710ace 0x5b235ec72b0df6 0x155c2468d2f1f6a 0x1c5472d88bd1e1e) (w 0x20342738c110b46 0x10242b4856710aa 0x125424c89ab10ae 0x1f9c43186a5093e)) (q (w 0x103420586dd0e56 0x1fa441f86bd0df6 0x4d41a2890c8ad3 0x103436e85690aa6) (w 0x28a437d840b0812 0xd161fd80150fc2 0x2ba40ba82870909 0x3eb44208c870ab6))))) (q (q (q (q (w 0x3654309861b0c42 0x101c24f840d0dea 0x203c24a84990812 0x21bc1a2880f1436) (w 0x102424f80150fca 0x5620584950932 0x102c204815d0aad 0x5d636f881282bb)) (q (w 0x19145804287802a 0x203c3768c87068b 0x125424c840d0aba 0x153c20386a5093e) (w 0x21e400a840b0812 0x125424f8499050e 0xa1e2ae89f0802b 0x280a1fdc9a10f6a))) (q (q (w 0x15a62ad880d0c4e 0x37a44d386e3101e 0x56442a83fb1026 0xf2c48085570f6a) (w 0xf0c4e4840b0812 0x1f2416a43fb802a 0x156c65d880d1026 0xc6c2058407081a)) (q (w 0xfec41a815d10aa 0x125424c89ab10ae 0x18864d389e1093e 0x188235ec31b1975) (w 0x20d435e8813050e 0x153c206840b07f6 0x23bc143c40b0812 0x1ed44e4856887f7)))) (q (q (q (w 0xfec4098de9134e 0x203a1fdc0150786 0x21941fd85698de2 0xf2c4f74287850e) (w 0x102c204815d106a 0x215200ac0150a7e 0x219200ac015050e 0x41c3af415d86c2)) (q (w 0x157429c40fb81f6 0x541ad8c3e850f 0x189424a849f0932 0x541b28c3e87f7) (w 0x127c24c83fb10f2 0x1fd441843fb892a 0x189604c81c68c43 0x2c0235ec13b1c99))) (q (q (w 0x321c13787b58c8e 0x11e42b886ef134e 0x2764203840d0d4a 0x126424f8fad07f6) (w 0x5760ae8569092a 0x11e62d48cd70a75 0x5d64d3826f02e9 0x127c1fd89d902ba)) (q (w 0x14d20aec4950932 0xd84478426f8ae2 0x125438383450fbe 0xd16352840d080e) (w 0x3fca2b4c3690751 0x20d46a888210fb6 0x10c41b4885506ae 0xd1440985691082)))))))) (q (q (q (q (q (q (w 0xfec4ec815d06c2 0x5d424f84950932 0x126424a83fb13b2 0x1004304415d893e) (w 0x18d436887010e06 0x5d639c8db50d1e 0x3660bf80d90301 0xd1608686e91425)) (q (w 0x2732200c7011705 0x2c8c2f84569868a 0x1cbc0e047c98fd6 0x1fd670b8b008fbf) (w 0x1d5a406c6e3137d 0x1cd4700475781f2 0x33603a80cc901f 0x3a4a418c1091cc9))) (q (q (w 0x2332001c0031efa 0x210609c8835823a 0x21e0348067010d 0x138442ac5a50b8d) (w 0xf7e22583de90af 0x133e06a84cf0195 0x2d02435c66f0bc9 0x136c5c2486f8dd6)) (q (w 0x3f240bf48ef8b66 0xa1a478c06704d2 0xf3c72442878a2e 0x37ac746801b1ada) (w 0x19c024817e879f 0x243628d8ce29203 0xe6e1cd86650e15 0x1f140a28f0705f9)))) (q (q (q (w 0xb443de87810ebe 0x173217ec3f707e6 0x88c08847c58ad6 0x72453181d08223) (w 0x129625284129343 0x3bc244cc5d71131 0x180417949c9884a 0x39420442f38bae)) (q (w 0x1ce463640e58062 0x27be04488908c03 0x27c664b843f0019 0x350a4f7c9ef0911) (w 0x21c42a449f58aba 0x21c60a38a271d1a 0x2cb2501c41f0a79 0x24f227bc50309ee))) (q (q (w 0x54c43241f183e2 0x193c66f4a0d82b6 0x37ac41b896a9437 0x2056395881492d7) (w 0x394c7264a33929e 0x4fc615817f0036 0xd5c1b48933116a 0x39246354a35926e)) (q (w 0x28ee004812c9473 0x290627a85011659 0x28ca523c6450df1 0x291c530c9430dce) (w 0x29a6325874a94c7 0x81e275820708dd 0x24fa535c6450f25 0x251c2b1856d03e2))))) (q (q (q (q (w 0x29be3748a3283e3 0x2532539cbab1465 0x2f941444a8986ca 0x28cc37483d68513) (w 0x2a2e0c98b2c87af 0x253a549c55d14e5 0x2a8e0cf8a9d8dbe 0xc3e1828bfb061d)) (q (w 0x15420e3c191038d 0x2aa628b853701c2 0x175c7358fe510ca 0x302411e8613044e) (w 0x2aee5998cb09563 0x39ac7f288651dc6 0x303c31385d71296 0x2ac42ad893b044e))) (q (q (w 0x1652113c6130a2e 0x1c0436e8ba30702 0x2aec12c85e91fa2 0x145c3b6862f0bae) (w 0x3f94432862f0bae 0x2ac631785d71cd6 0x2aee5e38daf08a5 0x1d6255ec1690aad)) (q (w 0x8cc55fc06900ce 0x2ace55985c69583 0x2cb2564c25d0641 0x312567c4ef161a) (w 0x15745d540c5843e 0x157428b854e95b3 0x20dc0438afa95b7 0x2b7e54b88b4810f)))) (q (q (q (w 0x2dcc0bf803f1469 0x2a5c1ab88b51266 0x1f6c5448935129a 0xf2c7e94a359646) (w 0x2a2449a894d146a 0x28d44218c56946b 0x315a51ac94d1466 0x28cc51a87e9107e)) (q (w 0x126c7434a35929a 0x2b9636f894c952f 0x250a579cd450f25 0x187430a893b1a8a) (w 0x143c53b826e961b 0x1a9428c84970936 0x23e41188d769643 0x119c4028b2318e6))) (q (q (w 0x144454b893f130e 0x126c26c8af31276 0x22d42f786a5092e 0x3d43fc840f147e) (w 0x2c3428c856d0a6e 0x24f457285191642 0x1fe42388bc68a23 0x67c240850f0ab6)) (q (w 0x14444a78a33129a 0x125c24d893d0bde 0x1cbc28744718d4a 0x67c55888bd18ba) (w 0x1c0424b849b127a 0x11c44a286a5153a 0x12066328d0888e3 0xc3a288c16110c9)))))) (q (q (q (q (q (w 0x8f433b430f8e8e 0x1c1c519894d033e 0x1cc44948c16833f 0x1de04080768cef) (w 0x3182040c7471bb5 0x67c6044a978d2a 0x67e3838a33129a 0x172a1efc62907bd)) (q (w 0xf2c4b14a419482 0x2bce36f8a8895cb 0x3212551c53f1545 0x24dc3c8880301b2) (w 0xe7206cc06b0072 0x23e4448816707b6 0x2c360ff820b043a 0x106428d81170a75))) (q (q (w 0x24ec2ad8d789643 0x10945304b338a2e 0x2834090894d050e 0x2d2e39e85ce968f) (w 0x157c28b83dd0a71 0xf765a38a0d0242 0xf761ee855f14e9 0x1022506c1271fd5)) (q (w 0x2b6c6dd892301c2 0x14460b3851094eb 0x28ea079c19901e5 0x3a5c2ca4a3b801e) (w 0x4d45ea4b478a6a 0x2d4e15783f4969b 0x2a2a5b6c21d1c11 0x2a2e0fd81f70166)))) (q (q (q (w 0xf4404c83af03a1 0x24d447c88d91516 0x7fc10f820b042a 0xc341d08b2e875f) (w 0x1f406543038606 0xe840c780b110ca 0x72650681d10392 0x722186c5591695)) (q (w 0x82c47c8b0d0606 0x22d40ff830d1282 0x14441d741c987ba 0x23e40e4809b0126) (w 0x25045868a0d0416 0xf7445a81ff061a 0x874448821511b2 0x22d40ff830d1282))) (q (q (w 0xf4c60b41c987ba 0x253c52c87310762 0x2d22186c8d90b52 0x22d449d83af80d6) (w 0xec644884d90856 0x2cb41e8c7010919 0xec427d8acf0a0e 0x4d42e584cb0482)) (q (w 0x154439e83d50b9e 0x89c1ee85170ab2 0x14da0e4c1c91512 0x11642ad8b33141a) (w 0x109463f43b18a2e 0x1054506853c94b3 0x2a2e49d8b330ab6 0x25041868d3d1539))))) (q (q (q (q (w 0x21da0e4ca890392 0xc3611386f51112 0x3a7c1fb83cd1d35 0x2bf2444c21f1906) (w 0x1bec3928df705d6 0x24cc46b87ba959f 0x19fc35783e50992 0x400c1c387170cbe)) (q (w 0x128c4a389370786 0x20fc43b87eb0df6 0x1bd4439886310ea 0x24ec68f858b09ce) (w 0x28cc4a6894f033e 0x20b463781d4961b 0x39414c4b2f8b16 0x1a8c2ff86030c0e))) (q (q (w 0x7da072ce691476 0x155c07282250386 0x31fc07a8529026a 0xe7c2db840f11f2) (w 0x94c1c39003165e 0x1abc35a865f05e2 0x19c58687290d0e 0x8cc448806100d2)) (q (w 0x24dc2738e1f1a3e 0x145c292853f128e 0x1bec2518493126a 0x21dc5918fc71296) (w 0x21cc43188751006 0x67c49d81c90dea 0x89c1ee88b5129e 0x250410f8a33129a)))) (w 0x22d44a78acf0e5e 0x3960e4893507ba 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,56830784629256405100430172050558476307),(2,1491011),(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,7932757550916841644097),(13,1261025489527685125),(15,9445872500154771120212),(17,99135754459968181027012613),(19,7674638256168252850309),(26,1153060607123431581),(29,232759023920552554471440326663),(33,86441664369572614550798343),(38,139102516093015),(47,7305698870545014128775),(54,1157564208629350464),(59,950370032562618505),(64,139104395731118),(67,32245539652575823152344804815021736145037803388953),(71,578524555094182224912445523076310490021892),(72,71637304308265030409142420),(79,76473081297118850762317849),(82,108313439338637),(83,720663361620533263),(91,7637672709877778292871),(97,582582189664245382157008212443590100779037),(98,20771337609743961784390301034488209425),(102,62871558931741709610090631),(108,4783754870821833779208098085210779151891636241),(109,28412155085388391460806675),(111,1878015339741216787),(114,64987622040598606389157940),(119,7342659925882862485639),(120,117661972979867),(121,7932942222692631871635),(125,14942245541958624911366),(129,9150287705672744869909),(134,16979255381),(136,87421711753363),(142,8215069157966257656968425051930630),(151,954848893111279751),(152,954862087519273109),(153,1117003217701371920),(164,14647106643980540108804),(167,212945636025492529259076435972),(174,80273342496881),(175,8043730788922128744582),(178,8818588598565124472968),(183,7674732831760427630725),(184,963870386419859607),(186,16175128801),(190,10330352335408188260359),(202,137453651599507),(207,139101711269940),(208,864796144030818462),(209,9335169512762615201888),(211,2398355985748178763798),(214,11806335077677747380245),(216,3122248619648405961909656206986831367122337798),(224,1153060607929049304),(227,56826413324834500674486412),(228,7933059324530689548340),(234,10330604557878645956628),(241,170157302114651187086601204246794580754457),(245,62870636590030026458628232),(248,9187491977932607127604),(250,9334836215053907296401),(256,10330568523584068886553),(258,13577884560991651110985),(259,2292169798806215221789559170932744),(262,2150098845719558013830939430526982),(275,7933059317379904643124),(278,117661971955765),(279,725166955476254736),(281,7647000798266015276209788128796680),(286,125908511531209),(291,1315106070263537668),(292,421967749342159459622661945971799740268548),(295,1315079681447600132),(296,1315106069726666765),(297,16980476092),(309,239480747976776573400703100599740962307555846994993174),(310,1324114368627269638),(311,1121513419298119876),(323,1121514519011033236),(324,77380440005869244704604257),(325,3210048754887929675798),(326,76473782386003438518640788),(333,307041168527758110209454997532),(336,633898146676441616215547707565),(338,127006076666023),(339,76472970819351584565690561),(340,12483674284),(342,96725429056282854917668884),(347,111225344837124888237309997),(348,126034501461787381667758092),(349,16912310325),(352,255041944922882352690147565590),(362,36574175444402937182822425),(366,876598),(368,7047444454062500708488),(374,131957436235919),(377,1121527164670107877),(382,239478005787934450217542915456459301486157282133819396),(384,139103322136735),(385,58337201664471312951812236),(387,72844237712862870622011528),(389,16174760113),(390,532378598833980833389078806550),(391,1139543212245393585),(396,83566508015640),(400,1031448573777617060),(413,19647332212727234408218646),(414,110628149976019908373782583),(418,136347495620693),(422,136353803968598),(430,1031441426616492185),(433,120410818732189),(443,9298023808193461977243),(446,127008962560183),(448,100067639189659),(449,120411020517526),(450,75565944255605904046964895),(461,14020088508101261893661),(462,7010483411371250819207),(463,12101532538946816909380),(464,106115557081245),(468,1139537711398584407),(469,8560262142083443753095),(471,257515709381291294091886379025),(472,7933059328928736583732),(487,37728824822166080827849078368070747818880938459142),(488,1153053461439013070),(489,12953575596),(490,123709488275654),(491,9187455928790596255796),(492,140751381471407),(494,968391029953863732),(495,1085494519158989007),(497,31133418946813199999639584),(498,12819292332),(501,5192923325413752957197884228796568),(504,11806425149670295044141),(509,968354193227153521),(511,139104395452573),(512,124259512524978),(513,26296534901072136656592904),(514,11806208975238309601309),(515,108311694327940),(516,109411205955716),(517,116008275722372),(518,124804368744580),(521,11953940565911115702276),(531,954875284611965060),(532,9335034403677772824780),(535,1612350795918467145),(538,108202919607636518232317959),(539,262474421489161483201370275844),(541,886463599641382996313480216648),(542,8449568166842304348296),(544,8781695141206782714022),(552,963883583378350214),(553,1035941177416278150),(554,8486479664990051819654),(555,1035945575865442438),(557,3456759802611396243640586916833856984522571780),(560,954875284611965093),(567,257515709381282286892631638024),(568,542280910222444288998589866036),(571,16980492513),(572,527425932573040667241065750621),(576,13209264929842041118727),(582,1153058959668330702),(584,15053020595190753755202),(586,112709740839044),(588,113809252466820),(590,9298244508218461790415),(591,120406322233476),(592,77380587593325485431103688),(594,11953940565911451246596),(598,1153060609002299549),(608,13577312602189103489072),(609,108211847831768195266109472),(611,13577312604388730724423),(615,7637744768020833730696),(618,7933032301282316247190),(626,64381978300462753186365464),(635,8302016732799110881332),(646,8302003224196970233988),(648,7932910687049342812212),(649,1080987069898621072),(650,1139543211977121993),(657,981902380739747986),(659,1044961022799651021),(660,4464580457792821968916),(661,12986944727638753157151),(673,1139534415279956128),(677,28412966809682178847457300),(690,1139534415212847257),(692,136353669906519),(701,977347096280104984),(702,15089945617330784911409),(705,12101951378661038481481),(712,619038331847659695132846284983),(713,136353669906485),(725,2150173130585465956269840052797468),(728,12986944727639021322271),(732,1540281106178498585),(733,12913148744694349021214),(736,13909308950172276285465),(745,9445746394416597770400),(748,15436906723),(760,3568500366793346693032449944603238202729480198),(763,69521536649080877033783430),(767,1076488417469587590),(768,8892375605650248040624),(770,39881383643390443131807643919503704200),(776,136904768757976),(784,3006815),(786,56825896815999337094086801),(792,116560313131060),(795,9187518997333227937940),(801,3210026233039891406868),(804,1153058409979486409),(811,1031443076219117701),(812,65287861030954679141539975),(813,123709488275652),(814,132506655170695),(820,13429734148748914294828),(821,13429788191944442740780),(826,1139548710609150124),(827,16980418753),(832,77380587570805837959577750),(833,1135039063399170220),(834,117658012811350),(837,9335016377178527531072),(838,1648378493358686254),(841,11843318662559812943920),(849,1080995317645164718),(853,446504301669681561009203273682086498189361),(862,1764747918831550886079651322576900),(866,77380144857964065217847501),(898,1017933926738911415),(905,6715326495144419672197),(909,1157556511042060466),(910,17614238568165740544017971682778382365),(923,136349710483510),(929,15237474523479364001817),(933,1121528813937500375),(934,1157562001754161216),(937,1751936540138848260),(938,138555176222805),(939,118779396986059571631013892),(940,1787965337157812228),(941,842261101920100502),(942,1751958533056086060),(943,1823994134176776196),(944,1842008532686258180),(945,11843318661460032880688),(946,120411020501140),(947,99136086636478846428848196),(948,4169401060404111065105),(950,1044962122311327951),(951,3252489),(952,968382234062151812),(953,3837386685925652897799),(954,3318029),(956,3318031),(957,3350799),(958,3481873),(959,3547409),(960,1769972931565568044),(961,3252501),(962,8296300305348318085153005750108166),(963,7969952822025233277062),(966,3449113),(968,3514649),(969,125356406186036),(970,3318043),(971,3350811),(972,3416349),(973,3514653),(974,3547421),(975,3383583),(976,1013428127954018461),(977,3547423),(979,3252517),(981,981900731069595794),(983,3252519),(985,3350823),(986,76171182104325591764902084),(987,14499618272979467206722),(988,1783483730447679532),(989,2515281262251981731506388558430236),(990,1819512527466643500),(991,1842030525603495980),(992,14942340130748496445506),(993,2271773491464582780496249394085892),(994,1013427028107010208),(996,589387837002604726374606239248603918024710),(998,3416373),(1000,3547445),(1001,8560320698774472663204),(1002,3449143),(1005,3547447),(1006,1139528367697477686),(1007,139103322202328),(1013,3547457),(1014,3252549),(1015,262474119257666047147497807878),(1016,3318085),(1018,76171182117838041390915780),(1019,3318087),(1020,120411020501188),(1023,3023177),(1024,3481929),(1025,3514697),(1027,3318109),(1028,3318111),(1029,14610298737421724516418),(1030,117661972242518),(1031,1121520016770195613),(1032,864771401797632064),(1033,1134987379439861884),(1034,2072825),(1035,16980582463),(1036,29319845686888028522807328),(1037,3449175),(1039,16845750444),(1043,20605184100368234344513846969725632540),(1044,1080944183911415920),(1046,262472003637517751443241058334),(1048,28412966877247718599942169),(1049,963850593599782998),(1050,239478005799084820490659234402112782990398207102697478),(1055,3514721),(1056,239478005799084820490659234402112782990398207102738438),(1058,3416421),(1059,3383655),(1060,3481959),(1061,1080990367828877417),(1063,277331515939669825596911108140),(1066,12987070831176628936736),(1067,12987070831176427577376),(1073,3481969),(1074,810728206269186100),(1077,8892375604550803497156),(1079,141303955193909),(1080,1022608598670675382811293573145),(1084,1117012568181407864),(1085,1396163717603188767),(1087,3416445),(1088,28412966787175725985407001),(1092,3568289390562598732611920067987327424508715033),(1094,1139528366354800704),(1095,84628017354219986402648089),(1099,139104395583647),(1100,1121523316177797284),(1105,1589827299619561545),(1106,9150490364358582894712),(1107,279805582297442755326731616278),(1113,7674633752569565028488),(1117,282116219941991364953770115064859973429343248240082972),(1118,9445872513900076630220),(1123,500914421643819640010504582637496452988972),(1126,8194885795656482901271741005561885),(1131,3925366735148544090211014647609288722236047389),(1135,70126220906302428560302216),(1136,125358553333813),(1141,1139533859148005463),(1142,111230399632328797704749136),(1143,29319661214948090383171606),(1144,31132533327427036212543495),(1151,1026900988382969909),(1152,10330505465492771381255),(1157,1026900988382969977),(1158,972894630655205523),(1159,846820205733622880184061116503),(1163,138554573168781),(1164,574468863618817452035002777672),(1165,76473782494087081736003741),(1166,139104395632799),(1167,1585381974309847072),(1168,9335137996365679403184),(1169,136903627808918),(1170,1013428127148531847),(1171,136905372786914),(1172,139103590424767),(1173,12101532537847171063878),(1174,70126147164364328548991125),(1175,1031441426146336915),(1176,132506252411087),(1180,4464580475937247166496),(1188,1012738319093439244299231444996),(1193,11806353092076257116189),(1194,125358553636948),(1201,36573843402994766265679903),(1205,29319845718411576177057817),(1206,15302557817),(1214,139104396026044),(1218,72846340934460285912645768),(1219,8486403092793753395252),(1221,1026900988382969981),(1223,29319919505384022590332953),(1224,11806425149670160539665),(1225,69521167673662057521266822),(1226,2292184663456931848695686485114912),(1227,9150666055327424184510),(1228,33615797797734080989287648863071428972138501357612),(1229,15089733919008555704326),(1230,69521204589670402503540870),(1231,11806208975238779346969),(1232,623979814880775734392358338700),(1233,1080989268317249641),(1235,1116972980930379896),(1237,1013428123457339524),(1252,567040919343837847599174451333),(1260,981902380337037398),(1264,954843394345042041),(1267,11806479219254303899693),(1271,574469467897426503481122258960),(1272,981902929958609095),(1273,8194885799283518799185743884771360),(1274,136903627808964),(1277,139104932790473),(1281,1031443076219510932),(1282,8276094665860639745236720700375072),(1284,125356540370998),(1286,7859123709654858776628),(1290,11806208974138932191261),(1291,1540287703718486089),(1292,1085493418036633764),(1293,140754200207561),(1294,139105000063037),(1295,1589788262325731348),(1296,28412966809682178847457288),(1297,3579060201952221798408),(1298,12618009843414641926169),(1299,3383639),(1300,3383607),(1301,1265545583842869270),(1302,154485544902678),(1303,2287643980713353723924),(1304,10330568524683647590420),(1305,136901278269492),(1306,245023244895164938704608866286573254336534),(1307,8855464092651978825812),(1308,51509653805871586026788609554301108228),(1309,810733705035423879),(1310,3468379716618840883220),(1311,16711360564),(1312,77380144799409572607852596),(1313,1396163717401862175),(1314,17181941996),(1315,140754200338648),(1316,8080529676185585819798),(1317,1013428127551529110),(1318,7969952822025367494789),(1319,10268639296),(1320,16980582636),(1321,8006751685094735937600),(1322,977347095474798616),(1323,2892061),(1324,1031442526463230085),(1325,16980517093),(1326,141303955292224),(1327,1139543212379906212),(1328,136904499953716),(1329,1153058408301494324),(1330,136904768757961),(1331,16980123829),(1332,136905372737751),(1333,1121524412400508980),(1334,1153054011261550751),(1335,136901277950004),(1336,139104932921560),(1337,136903426211892),(1338,1121514519010648196),(1339,7859218307239346413620),(1340,111225640025578959729721392),(1341,29319919473864323226796049),(1342,141295566651456),(1343,140753663000735),(1344,9335137996365948010692),(1345,29961965646353113902888719171839629873414008258626),(1346,1062975421309067460),(1347,139104194404511),(1348,106114952658996),(1349,64987622040598608603578420),(1350,3579091739247999762464),(1351,8560329705974398525606),(1352,2892097),(1353,1121515618656747572),(1354,972894631594926281),(1355,16980517071),(1356,626472924070971603944818147480),(1357,6653432566578965862614287772098630),(1358,138550545686580),(1359,16980385980),(1360,11474167580812160262173),(1361,98964167385140),(1362,972894631259349140),(1363,436899747228540953),(1364,118761685950611),(1365,9150274193224595308596),(1366,1153060609002873020),(1367,34155733495849772466618400),(1368,8523427204580276338740),(1369,4464580493531446640672),(1370,262470492037476332793191841836),(1371,132507191689388),(1372,968384434159108228),(1373,8486488680986473775304),(1374,968389381894627487),(1375,14647043593583743614985),(1376,540431042900989675176981587204691189768210),(1377,139103321890973),(1378,8560262140434176327816),(1379,7969952819276588228755),(1380,1031448573777617029),(1381,111225344855152482161532945),(1382,9298023808193663434908),(1383,2097405),(1384,7895931627206777421888),(1385,4464580475937112850464),(1386,139102919475354),(1387,148568824309665231264286933004),(1388,9187455948036076707892),(1389,136903627808966),(1390,26296534932603932728623129),(1391,98964099989528),(1392,8560320698775210991749),(1393,138551350526005),(1394,36573843402994766131421215),(1395,138548666081304),(1396,8560320698775009566884),(1397,1017933926738911410),(1398,138552693194805),(1399,1139531116543467677),(1400,711652310518341665),(1401,106114952699956),(1402,3468379737512246435871),(1403,3449161),(1404,35727322797486039980923081407970091016),(1405,257520848017045989606123896840),(1406,17181941998),(1407,5829855722268025618455),(1408,76171182117838041390874820),(1409,139100905971886),(1410,9335097462319832735945),(1411,9335097462319832735908),(1412,1139534964633067667),(1413,139100905914525),(1415,3514711),(1416,2810167),(1417,1139534965237235890),(1418,116558433525784),(1419,1589806406750928928),(1420,767592950577887046731829927991),(1421,12987016787981905764384),(1422,9445818464106941382829),(1423,1153058409375523029),(1424,1031441426146369683),(1425,3547417),(1426,1261090910939324424),(1427,12987016787982039588881),(1428,124809201172684),(1429,257515709381291294091886362632),(1430,981897982156111924),(1432,34154847921516098097430545),(1434,99136086640987943144570948),(1435,103915996954781),(1436,279807698323500492044639010848),(1437,279807093712985204193264795680),(1438,10330505479785952739345),(1439,1157562008733712484),(1440,141303955292272),(1441,120410617405597),(1442,8560320698774472466596),(1443,619036216301266860422110290054),(1444,257515709381291294091886379016),(1446,123709488275479),(1447,900799097895395409),(1448,6936696433977102311557),(1449,11806208975238846586912),(1450,29319845686869884097691656),(1451,9335097462319832473764),(1452,864776896871931929),(1453,1860034479222349855),(1454,62870046267194771252543621),(1455,154487222747158),(1456,1153058409979633880),(1457,33551602663459632861003820),(1458,138555176222784),(1459,15973703870),(1460,10330505479785952755729),(1461,1396207699544694809),(1462,10330613570575056158737),(1463,19647258394216945212899348),(1464,19647332181193240051105812),(1465,11437274089914821238809),(1466,819741999438700567),(1467,9150485859658302169097),(1468,702645111263600673),(1469,4868332964281059952614886513688712),(1470,76473413554725100480798930),(1472,118761551708181),(1474,29319919505397767626555414),(1475,136903627808916),(1476,8560320698775009263749),(1477,19647258394216945212899336),(1478,137454926880927),(1479,116561117970485),(1480,138552692867125),(1482,138550679355445),(1483,7859159740101816459411),(1484,62870636653085369849487502),(1485,9445872495206566863053),(1486,5679631816447748581184259464830998),(1490,959367336615452819),(1491,15973441695),(1492,8080520668986331078804),(1493,116560313163828),(1494,99136086640974748803276808),(1495,123159530176565),(1496,1013428677307326624),(1497,619038331810757203084573065396),(1498,1153058409308528856),(1499,1044961022799282285),(1500,972895731307806868),(1501,11806479192864883712025),(1502,1139537713545510976),(1503,1121523316177813670),(1505,6936754982421794029713),(1508,972895730301067411),(1509,8781695141208258961583),(1511,9445746394416463552672),(1512,4464580488032411901977),(1513,123314344747336099095494722),(1514,123709488275606),(1515,2292152473388247490218666768932886),(1516,76470978332270053733671060),(1517,138552693194873),(1518,16913170553),(1520,1044962122310688903),(1521,810733703222796349),(1523,111527576292024697709862929),(1525,1067447680156934276),(1526,55314702647994002919571601),(1527,5030552625516973389041000359534712),(1529,1017928977191755954),(1531,132506654875825),(1532,72846304040972138493051015),(1533,139101174472878),(1535,140753663148204),(1536,1130533264211607716),(1537,140749166706847),(1538,16913301625),(1539,14942159953224739758086),(1540,15302295673),(1541,5192923331761425261497769799622866),(1542,13208364209366677250121),(1544,106389641527147772022104089),(1545,1031442526463664276),(1546,3579051193653321211912),(1547,17181941950),(1548,14647012062339038109700),(1549,123314603042287727034376258),(1550,64079746868077093224218708),(1552,911200342696349283335164002352),(1553,815247201609703581),(1555,1139531116677685405),(1556,968373436358566035),(1557,1396149973036507155),(1558,1139547607874846750),(1559,12986944727088862855199),(1560,10330559504839942021139),(1563,972894631594729629),(1564,972895731106570441),(1565,76473708644076886601146488),(1566,132506251952273),(1567,981897982156210240),(1568,9150553421901131186296),(1569,16980123831),(1570,9445872508951535984846),(1571,53199119357155448965939336),(1572,12987016787981905797152),(1575,633901773527669420900828717256),(1576,1396149973036556313),(1577,1540278906014343187),(1578,130869688240410236721250326),(1580,968391031363379357),(1581,19647332235236435579551764),(1582,127008023158985),(1584,16980517102),(1585,140754468397215),(1587,16980476129),(1589,1396149423549374502),(1591,168797668150216573936684183442075429158916),(1592,6641530511650326749316),(1593,10330568530181138620436),(1594,12618036865012607426579),(1596,13208337187765825708079),(1598,4464580457792821952520),(1599,118211795779732),(1600,108312969494662),(1601,11806479192865621934111),(1602,99135754568056224505602065),(1604,118211795386437),(1606,968391031027835037),(1607,139104395993295),(1609,72845418376549429549342860),(1610,16980517052),(1612,2271899778577775274351287710793772),(1613,8892375605650314944687),(1614,168797668150216573936684183444274720972806),(1615,15973769406),(1616,9150287690829337731133),(1617,7969961829224622252167),(1618,118211795796118),(1619,34154847921514998585786385),(1620,1139540459775164573),(1621,129660762420795607546511374),(1622,227053312335894),(1625,74960927893929633567187064),(1626,75264155684703896891342982),(1627,12986944719391476154397),(1628,65289927304997658451706002),(1629,139103389237426),(1630,68916815457829984342179988),(1632,136905372786785),(1633,1153052362061701318),(1634,10330505457795518857223),(1635,4827787959666002072814074915397640),(1636,1121528813937418453),(1637,75566719199002082642485398),(1638,8855446076609772716231),(1640,118211594076231),(1641,118211593429015),(1642,29319919473846178935898120),(1643,959366236432547868),(1644,176475777458198),(1645,959376134184804486),(1646,968391031363379333),(1648,129757741654149),(1650,72846340893922941463986312),(1651,1153060608935772366),(1652,118211661054084),(1653,7564011834922329342097),(1654,140754468872397),(1655,15680241429891399680048),(1656,62870636662092569238446220),(1658,53198639737299335484866695),(1659,136905372795096),(1660,7895918079571503816727),(1661,871608923411475773052359835680),(1662,10330505461644010897415),(1663,11806479192864883843104),(1664,137452846440607),(1665,1396151622303997977),(1666,1067478469435760772),(1667,1396172513696210991),(1669,977398225181523992),(1670,12986944721041146249247),(1671,136904701681871),(1672,1121515609998917656),(1676,1139548160853377249),(1677,1153060609606951141),(1678,3579091739247999451158),(1679,4464621025928227135520),(1680,16980435137),(1682,111225344855152483302383633),(1683,34156139369260889183625233),(1684,279805582297411222430007156758),(1685,8560194581487600410695),(1686,1139548160047677613),(1688,8892375604550803300525),(1690,12986944724889504325663),(1692,1121526065091354820),(1694,16980123805),(1695,13577600837514064396392),(1696,1121527164602982497),(1698,1031448024021876937),(1699,227054990180374),(1700,1540287703248609302),(1701,31435871731116695655464968),(1702,4612122917624860639254),(1703,13577880060690827116624),(1704,1540278906014588953),(1705,1031443076219478164),(1706,1126026915805282482),(1707,824256599485046934),(1708,170434436251703),(1709,11806208974138932191257),(1710,118761551708293),(1711,72845344589573134576918664),(1712,1040450275608019076),(1713,12986944727638283100185),(1715,17181941823),(1716,10330613566177009647636),(1719,194069641347094),(1720,1153058409375604949),(1722,11806208971389683367967),(1724,118761685926023),(1726,118211795853513),(1727,65287897906426778783719557),(1728,140753663148207),(1729,1153016073345556630),(1730,108209708009455643145977862),(1731,111225344864159680946511889),(1732,118761551274131),(1733,1013427028241064089),(1734,7859258841836291530886),(1735,972894630990553221),(1736,9335097462319832539309),(1737,118211795460249),(1738,206716307120201),(1743,8449581680389965119635),(1744,1080994217999245484),(1745,127005338362001),(1746,1396163716931960851),(1749,1135039063399170237),(1750,76470424862388899495944325),(1752,1085494518957596873),(1753,1044962122311262409),(1754,140754267545831),(1755,123709488275589),(1756,8707908163812835532964),(1757,136903627808903),(1758,140753663287486),(1760,136903627808901),(1763,8449581680390569533588),(1766,1153060608667033773),(1767,136354743689336),(1768,1013429776953188487),(1769,1787984030600568836),(1770,968389382498336903),(1772,2695489),(1774,84628386433217747979804692),(1775,16980582588),(1776,1396163717401862169),(1777,136905372664009),(1779,1153054009651110047),(1780,16980582590),(1781,1860034479021023257),(1782,11806353092075787255839),(1784,132506251944081),(1785,1139547610493411541),(1786,968389381894430855),(1788,9335137996365948010660),(1789,140754200355032),(1791,1031441426750709908),(1793,1130540411641463015),(1794,9445818464106941382801),(1795,9335137999112780685444),(1797,138555109965944),(1798,279805884528888644087987830792),(1799,1153045214161789081),(1800,959382732462407812),(1804,589328979830612178112586301574),(1805,137454457053343),(1807,7464553207366021465375787568341009),(1808,15089828501747556081668),(1809,1589822351347335190),(1810,131957302001805),(1811,1013428677307007121),(1815,138553498476640),(1816,138555109081189),(1817,138552827387990),(1818,1153054010859167904),(1819,1035941177416278159),(1820,139103321907359),(1822,124808865546388),(1823,10330469432297236119560),(1824,10330568530181138620424),(1825,1585320401457225760),(1827,138555109081141),(1828,30830043577577798159613956),(1829,136354743648309),(1832,512567931169877181789862240392),(1833,11806425167262682431505),(1834,12953493528),(1835,116558434082840),(1836,125354527105048),(1838,954848886466486293),(1839,1067448230181314708),(1841,116010960257179),(1844,864795044384989340),(1845,1044962122311327879),(1846,119687567288493311217205314),(1847,137454926880940),(1848,2398346975798534316054),(1851,117111478493317),(1852,7969952820925856006277),(1853,959382182505652357),(1855,132506655170726),(1856,1071984270166999175),(1857,1040449725516734599),(1858,3210012722241076404244),(1860,309519165997544756919495245870),(1863,269899643983874462136911577092),(1865,1540282755446136851),(1868,15089914069593136472110),(1869,20771337592410081520240230993746149422),(1870,1540287703248461831),(1871,11806353092076257017881),(1872,1697914241036107814),(1873,1153045213557817489),(1874,1035941177416278183),(1875,279808000370424893023302664236),(1876,207994783005536658841172852742),(1879,8302003224201131188381),(1880,18610672720312785016853349397329739785),(1881,5192910949640395825658302993506424),(1882,13577312605488242360365),(1884,111225344864159682288812109),(1885,12986944723789992796192),(1887,8560329705973257527431),(1890,132506655170758),(1891,9335137994714801275044),(1892,14610298723676822274079),(1893,9298240002967754408069),(1898,1153060609002873028),(1899,139103724904623),(1900,1396163717401862163),(1901,14905446628856175190060),(1902,9335079421528614609044),(1903,1324114369768120326),(1904,1135026966690889852),(1906,132506520682669),(1908,12819202207),(1909,9445872482010279600286),(1910,29319661219429147404869652),(1913,14905446628856040955950),(1915,10330469431197724491796),(1917,1540278906215915527),(1919,37783396443433098956726304),(1920,127008962543797),(1922,53199193144132843315757192),(1925,140754267267271),(1926,9445858992104333172870),(1929,9445872504003733766317),(1930,1062977070777655460),(1931,7969952814325094727812),(1933,75564874335436931207626906),(1934,1842028325774876678),(1935,15089819494548301324294),(1936,16980516925),(1937,1153054010859184288),(1941,9150409306713055330424),(1942,1819509227992162308),(1943,5111761501465224958596606862622853),(1944,1139538264443338925),(1945,29319845686888028388589600),(1946,9150301217023463555192),(1947,8892375605650314879142),(1948,9150598490336890331256),(1949,202865734369302),(1950,1540284404713381910),(1951,31435871731111196889497625),(1952,3579082729298489434143),(1953,1139542662422732960),(1956,1139543212245663925),(1957,14905446628856040898589),(1958,31133049917338538226163732),(1959,136904701657263),(1961,13577744987886713684072),(1962,138551887568968),(1963,12987016787981905371153),(1964,262473513872351464558487134212),(1965,138553498271829),(1966,34155954870289456265691158),(1968,125357211492416),(1969,13208377720715449131055),(1970,616564265785070718622662705289),(1973,1031441426750709913),(1974,136354743648341),(1975,2150098845719631791801134055735300),(1977,1000352269977598010409617891360),(1978,1000352269977598010409147957277),(1979,19647332212716788175257620),(1980,136352864206901),(1981,8080394567646874599564),(1983,12138466567739165966416),(1984,12483698833),(1985,4169401061503622692881),(1986,11806425149670160703520),(1987,9150661540731674001528),(1988,29319661151891647279530009),(1989,1153060608197173407),(1990,11363464594521126412293),(1994,7859159740101682143365),(1996,837764099362381959),(1997,9150666049822886010953),(1998,8560320698774204096645),(2001,127008962584709),(2002,7637807818416556523665),(2003,1040457422299799716),(2004,136352394838068),(2005,1139543209560957085),(2007,9335083949870810767524),(2008,8264843959344669401113),(2014,279805883643345844957060694033),(2015,1000352269977598010409483690016),(2016,1044962122512392367),(2018,9335083938325132976273),(2019,16980517069),(2021,96718234970215894479134745),(2022,130868433726703586047631365),(2023,1042470337879146586326182313991),(2024,1031444175731146949),(2025,136901277696052),(2026,97019507005258390101475335),(2027,70125372315538792245166215),(2030,12987016787980898795549),(2033,9335079439122209964189),(2034,1044962122512638085),(2035,8560329682330267467908),(2036,1026935627428962436),(2038,68010121088617062100770900),(2039,1080994217999040589),(2040,12617964789824101752839),(2042,17181917247),(2043,3210026235790281138201),(2044,626473226597592412882832957588),(2045,123625283020393905364606980),(2046,136353669611573),(2047,1153060609606541471),(2049,36573843402994766265679897),(2052,136352394838070),(2053,3468379739159299039239),(2054,12986944727088997072925),(2055,959377232220102809),(2057,8276094662233603991441753449431069),(2061,125357748330568),(2065,435580207154399965940830382033066233430045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d411281d511f1 0x3f441768c7f0196 0x1c244a190031562 0x1a1c7c086af0cc2) (w 0x124c39287270e06 0x218c43b8b23092e 0x26c0308d1f10e6 0x139c119806b1122)) (q (w 0x89c28b894b0dea 0x2a2c0e48935043e 0x16a446c83dd116a 0xbd44cc41c381ca) (w 0xfd477f89e70e12 0x347c0e183c32006 0x2a2c3f5886309ce 0x1bd446c887710e6))) (q (q (w 0x1d4410f85a90b32 0x128c4a389371282 0x24d4072894b0e0e 0x22d40e4894d044e) (w 0x3844d541c387ba 0x15446bc8d5d0a6e 0x2e1a301c5170ab2 0x145c2ae8d5d14ea)) (q (w 0x1ad430181c28d6b 0x156439c8a408387 0x26c02b80ce9333 0x224418b85570a0a) (w 0x31f459e813500c2 0x87c07a8a0d0a52 0x2c8c2d488d91516 0x26644a086f510ee)))) (q (q (q (w 0xf7445a8517092e 0x89c0e4893501ca 0x33a4d5c6b5129a 0x290602a8057062e) (w 0x24cc186c3cb0619 0x4d40b3816b11f2 0x145c520855714eb 0x321444881c9126a)) (q (w 0x253411383dd116a 0x334c2354a418d6a 0x35c558cabf02fe 0x33ec4058a4110ca) (w 0x103c21084b7095e 0x200c41f89ab18fe 0x21dc43a8a8b1646 0x16a42cc86f511b2))) (q (q (w 0x70c4cc8941043e 0x89c28b8947126e 0x125c25183dd116a 0x24d407286b5129a) (w 0x353c39040e58392 0x252c4a0875109ce 0x70e383894b0cc2 0x25324d5c4db1a19)) (q (w 0x2b3a520c6b50dc2 0x2ac44054a8b8e5a 0x219420780d719f6 0x24dc5068a5918fe) (w 0x2c8c10f8517128e 0x21d441f880310ee 0x24ec0e489350dea 0x89c1ee88b50762))))) (q (q (q (q (w 0x24d2558c6b5129a 0x72435a894d14ea 0x6f4644846694eb 0x2c3606780cb09b2) (w 0x2c3255bcab71cdd 0xc32188c0990622 0xc4455b8933027e 0x1c042ca88f9032e)) (q (w 0x15402b8b2d06c6 0x29d42ab842b089a 0x250c55880d91122 0x200c2d285991482) (w 0x250410f86f510ea 0x89c49a85170a4a 0x24ec0d480e50392 0x22d435a894d0762))) (q (q (w 0x366545894f07ba 0x35e43808db50bed 0x3642ac89990e72 0x173206cc3b10a2e) (w 0x2c8c2ac8b4d173a 0x11c449d8d9510ee 0x25341d883dd116a 0x24d406c894b0d6a)) (q (w 0x2f2186c5250392 0xbc39480cf05d2 0x70c45d8c7f0d0e 0x28341fd8a591286) (w 0x218c0d48947126e 0x11c42c4849b10e6 0x347c2db81950a4a 0x1ac4488f8100c2)))) (q (q (q (w 0xc344a084e70466 0x89c06c894b1b2a 0x23e410486b5129a 0x24ec0e4893506c6) (w 0x65c1ee88b50762 0x34a05ec5170b2a 0x155c02b80cf037e 0x22447c080bd14ea)) (q (w 0x139c119806100d6 0x65c104830d1282 0xd8c2ca847111f2 0x365411385170a4a) (w 0xf7445a83b11276 0x72449a80d91296 0x375202bc6b5129a 0x302205ec51714ea))) (q (q (w 0x1c06b83fb14b2 0x149449b81350a52 0x8cc03380690352 0x3644a58d9509ce) (w 0x24d410f82270a2e 0x250405e8a0d0392 0x24ec0728057165a 0x22d435a894d0762)) (q (w 0x1c1c3a840bd87ba 0x134449587210f76 0x162c05e85570856 0x24dc4a0821f1a3e) (w 0x89c28b8525128e 0x365443a88030352 0xf7445a83b11276 0x72449a80d91296)))))) (q (q (q (q (q (w 0x2cb425e86b5129a 0x2e7205ec0e500ae 0x15441ea8bb1026a 0x15c59680bd0ab2) (w 0x21dc59180e50a2e 0x22d41d8893b1b2a 0x253406c894b07ba 0x1bec54e40578d6a)) (q (w 0x15e35a894d00ae 0x31bc56081370a51 0x1a429f880b105a 0x2f637a823300ce) (w 0xb1406781e701a9 0x197c0ce8253077a 0x23e435782f10b2a 0x13242608b2d0a1e))) (q (q (w 0x18405e84bd0b6e 0x347c70f82331122 0x218c49d894b09ce 0x21cc0cf86fb1516) (w 0x166c2d386f5129e 0x251c49b89410b52 0x1ad44a682270a2e 0x15c46c821301ca)) (q (w 0x72449a83dd116a 0x1cd453140578c06 0x3665358a32817b 0x35042eb80eb0e35) (w 0x37044a1894510ca 0x103c23386230c3a 0x2bdc0bd80f5050e 0x139c421883b1646)))) (q (q (q (w 0x1be467b894b1636 0x15c1ee88b50a2e 0x87c06c81350aba 0x24d421580bd1282) (w 0x157456d8dbb1246 0xf7445a894d1512 0x18bc79840d99276 0xda446940e58bae)) (q (w 0x65e0828756832b 0x3dba0dfc4ff0199 0x1d620e1c137027a 0x1d720e4c137027a) (w 0x3afa113c3cd078e 0xf942c842878892 0x2f2c1758348858b 0xdcc16242eb84fa))) (q (q (w 0xa7c18d85d70692 0x3b428f851b0da6 0x1a0c6d88012858b 0x17a42f384b5084e) (w 0x175c2c883a7065e 0x146c369829f0016 0xb12186c5210a3e 0x1b72162c30d068e)) (q (w 0x175c18d82c5103e 0x1b72162c29f0546 0x38407383490e3e 0x175c13b860b0636) (w 0x179c163833481cf 0x1bf400942c784be 0x1ba44e6430d960a 0x284a197c6df0623))))) (q (q (q (q (w 0xc346c6832f17b6 0x58c07684510dba 0xb1c15482eb069e 0x183430584d101ce) (w 0x175c00782c504ee 0x148c5f940e78636 0x19c424d83350552 0x3e742f38451125a)) (q (w 0xaa2076c00904c2 0xb1c19a8683074e 0x17a42f3892d0846 0x10241308f9d01da) (w 0x182c3048bcb04fe 0x3b6073831b0bae 0xf940788b031e35 0x364465d86fb0d3a))) (q (q (w 0x3c6076831b0bae 0x9846408287084d 0x125c3418b010bce 0x175c40f86dd0a46) (w 0x1a3c07880e70636 0xa1c20340f181da 0xb1c2f48033125a 0x39c18d85d704be)) (q (w 0x1142078c0f10067 0x183402d84091f3a 0x3c413e869f05d6 0x3b4073831b0bae) (w 0x3f44435801081db 0xd241bf86dd0a32 0xc6c303845100b6 0x175c64d8d310552)))) (q (q (q (w 0x101a078c69101da 0xdf2162c5e91712 0x98416240f181e2 0x182c304827f0812) (w 0xbae07680e70bae 0x984186c15d1051 0x14c42f44347858a 0xf9436e825f058e)) (q (w 0x183402d83490e3e 0xc6c2eb834704fe 0x3b617580ed01ce 0x3c41438f9d1fcd) (w 0x39c2eb82eb01da 0x39c12d82c481db 0x113c75f40f18bae 0x3cdc386868284ff))) (q (q (w 0x147415486dd04fa 0x108c19a800d15d6 0x9842f485e7125a 0x39c18d80330812) (w 0x11142eb827f01e2 0xce076837d0896 0xda073c51d1625 0x1b7c4c140ed824a)) (q (w 0x9860b1855681e3 0x4213ec6df1421 0xc3213fc69b0802 0xca143c115024a) (w 0x43446140338c5e 0x3f442f242c59182 0x277a175c67d058f 0x1bac4de431b8dd6))))))) (q (q (q (q (q (q (w 0x273408689dc869f 0x12e425b8d3886e7 0xdfe08c84e486fb 0xbca1d8c67f1b99) (w 0x8ec61e42f38c56 0x43c0be834287f7 0x43e3c18c190eb2 0x5f619f8edf0681)) (q (w 0xa2a1a1c72f159d 0x6440fc428b828e 0xd1637183448803 0x3f92222c73b1bcd) (w 0x1cf41ec44718c5e 0x115602d845487b3 0x3ca25bc73316c1 0x48c1bf40f3864a))) (q (q (w 0x8d611a8b5086ff 0x2722272c56b1529 0x8945f64521824e 0x68e2bd81a28a47) (w 0x23ba146c6fb0519 0x8e4181442d885a 0xc0e30e8d4a8473 0x209a2bdc20b1dd9)) (q (w 0x1ac1034591894e 0x17de0a188f0840f 0x235a303c6a90d55 0x187c50046918432) (w 0x185c4fc46a9937a 0x141c30046179402 0x245c72f89a08d57 0x1cee36f88d28e3f)))) (q (q (q (w 0x36d239ec6df12d1 0x18023abc7390e02 0xb7c305478397ee 0x284216fc6d1103e) (w 0xc32413c9bd0c4e 0x64c0c78829801a 0x21ae14e8acc90cb 0x22ee4e9810d1385)) (q (w 0x35a2477c4e11d75 0x2802478cc1918de 0x1a8c737492d8dd6 0x264a14fc29f0546) (w 0x25c24c9c00f02c6 0xdb419f49998dc6 0x175c3168a8e86db 0x6fe04d81be9393))) (q (q (w 0x1c62407c56d101d 0x4347aa47198e8a 0x43402689c4941b 0x29ae55f87b89483) (w 0x11aa53acb0b0e2d 0x27e2252c46d094a 0x1ad45764a8f8dde 0x2ac61b0894f152b)) (q (w 0x390411d806b1159 0x31443ec87910b9e 0x23dc40789150796 0x26f431c8a010582) (w 0x273c2b68a1b1ae2 0xd944c187350eaa 0x6540a38361129e 0xd5c4b48ab113be))))) (q (q (q (q (w 0x2ade28c8d449563 0x2c62560c21d1159 0x25b4566c62f0bae 0x2802576ca41009a) (w 0x35245768c05159a 0x51c36f85450a8e 0x2c063718a1295db 0xa2222dcd0708b5)) (q (w 0x1c92144c7330d1e 0x1d545804b0d8e02 0x1d8473690128eab 0x362a580c0070eb2) (w 0x110c2434b138a32 0x124460d88549633 0x215650285b30b5e 0x2bcc4a786771811))) (q (q (w 0xe340d3494f9512 0x20fc3c28854940b 0xcec3f4826515e7 0x87c0a382f51d3e) (w 0x51c57987e884cb 0x6c374810e95e7 0x210c3ed8b231db2 0x1ee43df839910aa)) (q (w 0x87c50289e707e6 0x24d44998265028e 0x24dc51986f31512 0x3f3c579410f928e) (w 0x87c08787e10fca 0x24d45198937128e 0x24cc0a386f31512 0x9960a38fd4821f)))) (q (q (q (w 0x5fc01f80410515 0xfe0a38a2d028e 0x9b463a8b111db1 0x1dbc3d7875900de) (w 0xfd417c82f50f72 0x281449b8cad0fc2 0xfc516801b02fe 0xe5c4998147128e)) (q (w 0x28cc3798a89126a 0x173428c84f68083 0x3ec49e856d0a6e 0xbd444887bd0476) (w 0xe5c020833b05f2 0x3d4502893717c6 0x251c01f8a2d02f6 0x51c519810f1282))) (q (q (w 0x1bcc54489351266 0x1bcc5448935034e 0x24f201fc933028e 0x23e446c8a6f101e) (w 0x250401f82090426 0x1bcc5448935021e 0xfe51f88b506ae 0x15dc0f8861d1275)) (q (w 0x2992020c945017a 0x184205ec0410c72 0x2d1207dc0410c72 0x300c5868b2d04b2) (w 0x23e47a787351a1e 0x24cc4a183cb0bae 0x3ec0f883570c46 0x10431c80bd1276)))))) (q (q (q (q (q (w 0xf0c3798a89126a 0x15b467b403f807e 0xfc4a580418c96 0x175c530403f94e6) (w 0x24fc2b18a62817b 0x4c201fc735007e 0x540b68ecb10ca 0x1a9435a859501d2)) (q (w 0x1222074c51d06d2 0x3a207dc41d0106 0x10fc4f883830e02 0x1c1c49a8337088e) (w 0x3a63798a891466 0x28cc0748adb1755 0x1da426c89ee81d3 0x2ee449e85a1146a))) (q (q (w 0x28cc223801501c2 0x22d410f864f08b2 0x24d401f894106d2 0x4c609a86f31512) (w 0x11fc14884b10bd9 0x5b20f8c417158a 0x23e41e581310016 0xcdc3798a89126a)) (q (w 0x7c4223841706d2 0x3ea098c64f01d2 0x4c207dcce10962 0x193c07480fb0a22) (w 0x3ec00a851f0aa2 0x24d407481f1088e 0x1e4c32786f31512 0x378c4a540e99466)))) (q (q (q (w 0x192c67b40e981d2 0x36606c8a7281f7 0x1bcc06c80e91fa5 0x35a407a853c81b3) (w 0x25043798a89126a 0x36449f8147007e 0x1efc17b8cfe81d3 0x1fa442188550263)) (q (w 0xf2407487911646 0x378c4a5810f078a 0x24dc4a383571266 0x87c06c893f1466) (w 0x2a2449a803f1282 0x7c6539840f0de6 0x1c2c23183ef1675 0x20e4591887f02fe))) (q (q (w 0x139c10f8b1b1086 0xbdc1cb8b6e84db 0x169429e8ab501ea 0x3a24374893d04da) (w 0x252c08783c50792 0x51c2168d4d01f6 0x28cc49b89471266 0x1bcc5448935043e)) (q (w 0x36449f803f1282 0xd5c0f8893b081e 0x1f041cb808e83e3 0x21fc4f9870b0eea) (w 0x20e441e87eb0f92 0x3a242738b1b1086 0x6c5b683c9078a 0x23e10f817f00ce))))) (q (q (q (q (w 0x16a42d08003000d 0x6c033808f0b4a 0x1e343ea8d6902fe 0x10b449b89471036) (w 0x87c51981471a9a 0x2a2449a803f1282 0x16943e040038de6 0x1f9441d89f31822)) (q (w 0x1d9c001408f843e 0x10b46a6808f15ee 0xd5c499810f028e 0x28cc49b894709ce) (w 0x1bcc5448935043e 0x36449f803f1282 0x3a20f8c94b03e2 0x24cc537893d14ee))) (q (q (w 0x1e340f8893b1466 0xf2409840e986ae 0xd5c499810f078a 0x3a43f2883b10aa) (w 0x28cc49b89471296 0x250410f80d9127e 0x1bcc5448935007e 0x16a479940d981f6)) (q (w 0x14aa074c2190732 0x2b7a07dc5b51c46 0x1a06cc6f301b2 0x117403385a918a6) (w 0x35a400d817f04da 0x3a2440d878d0006 0x35341e283c9011e 0xcdc0a3810f085a)))) (q (q (q (w 0x87c5198937128e 0x2a2449a803f1282 0x249c4a58fd30de6 0x24fc2f788b51276) (w 0x36401f857f0a4a 0xda405e80d91526 0x2f62d78a8c8007 0x43c047881b1aa1)) (q (w 0x16cc2d783571266 0x28cc49b8947155e 0x24d401f8941043e 0x24ca047c6f31512) (w 0x3ec2d4835703c6 0x87c51989370282 0x2a2449a803f1282 0x3b945ff410f8de6))) (q (q (w 0x1ccc6de8b0d1fa2 0x2f8c1b18fd08263 0x1f8436383f30d2a 0x32b418586711dca) (w 0x4c41e183e11dd2 0x87c51983571266 0x2a2449a803f1282 0x43c47c863d0de6)) (q (w 0x22d4047894b0e66 0x23c0a38fd2811f 0x14fc4c3857f116a 0xfc1b4893b01b2) (w 0x24fa001ca610006 0x364519800315b2 0x1bcc22c83d68007 0x18c2001c0d90006)))))))) (q (q (q (q (q (q (q (w 0x1b4c394403f87ba 0x3662d48d62811f 0x6040bf813d1e3d 0x30c4248880b157e) (w 0x4c626d85c4821f 0x30bc47789ab021d 0x46e08d8d7e821f 0x25320f1c3431539)) (q (w 0x37fa0f8c0031546 0x22421e426d8a36 0x5042a4428b8a16 0xcee1e4875c8523) (w 0x43a1ebca8b1295 0xb541eb410f8416 0x22d44a0819f1276 0x24fc02b8003129a))) (q (q (w 0x253449e8a9d03e2 0x253437189350006 0x2faa02bc94f0006 0xfc02b419f8592) (w 0xc4a681f1127e 0xe001894d03c6 0x1f1201fc1431989 0x126c1e840578452)) (q (w 0x7c62698e3683c7 0x32c25980b70a1d 0x2de055807101a6 0x2f3c3ef85d30851) (w 0xf462b585ce8593 0xf5e28386330f05 0xa1eec35b0005 0x3d4c24343ad875a)))) (q (q (q (w 0x10a60268c0487c3 0x11762eb86291a61 0x118e02686e31385 0x3c1223fc7450b95) (w 0x301211cc3a10472 0x1bc400143a188c6 0x87c58b8c1088c7 0x136e375800289a7)) (q (w 0x1d5227bc093019d 0x2842288c10d0dd2 0x1d544e745cd8dd6 0x49c08b830c8ba7) (w 0x18f637585d28c63 0x26ba3aec68f05e5 0x1dbe2b189ad141a 0x272a172c2e50501))) (q (q (w 0xa3bac04d021a 0x1dd450847838dca 0x1fc04982388eeb 0x5ac0b1830c80ff) (w 0x8e61ad878282d7 0x58c5e4838313e1 0x15ac55241638ac2 0x1e0e36f89bc86b7)) (q (w 0x27023c9c35f11a5 0x29044ea47c58dc6 0x1f5647589d08f93 0x25a426dc36109b5) (w 0x39ac554815c901f 0x175c40783a912b6 0x25941b083690c56 0x1bc44ac481b88e2))))) (q (q (q (q (w 0x206e1b080031036 0xc40d873f1729 0xea240dcbb506c2 0x15d42ae895b06c2) (w 0x19d468d45759036 0x118c4ac40e581ca 0x7ea2bac3610aea 0x1a4c1fb481b80b6)) (q (w 0x15d62ba880e8d27 0x203e31585d715c1 0x15d2448c4cd0a1d 0xbac61f457586ae) (w 0x32175c81f0e02 0x2ac44f644238846 0x22d63118e0c903f 0x57246cc6eb103d))) (q (q (w 0x1a4a475cf95172e 0x1bbc00148ef85f2 0x15d44af88f986c2 0x12cc448457586ae) (w 0x363c6c4815c8967 0x239408688e682bb 0x249e22585569123 0x3072499cb3703a1)) (q (w 0x118a49ac8e5024a 0x46419a446386c2 0x3b6c7e54937863e 0x1c4205493b9de6) (w 0x151208dc1870236 0x51c77b41878b5e 0x24fe7018728927b 0x64436e83750399)))) (q (q (q (w 0xb0c38f82a90a5e 0xb1c44c8f0106fa 0x3d3c1758fd1187e 0x18e42eb875d1a1e) (w 0x260c7b082c386c6 0x2d6447e83610752 0x14fc2bf81ff0416 0x39221bec5bd02ee)) (q (w 0x6c16b890118a6 0x21c46f08341159a 0x20dc3ed8b23144e 0xcdc00285ef1086) (w 0xb0a297c5d7028e 0x171c2d488dd045e 0x260c37389770a5e 0x18e42ba8329013e))) (q (q (w 0x16f40bb853f0afe 0x33044bf84e706fa 0xd84001422f92de 0xf3a117c22f0587) (w 0x210c41b8b23144e 0xf3e0a38337000a 0x25fc399868f1c09 0x171431c84d909ce)) (q (w 0x23f42da900b079e 0x15d42f78895045e 0xbaa117c37d12de 0x175c68787251e9e) (w 0x1b9c6f089770786 0x18e42ba8acf1306 0xe42eb8cb485d7 0xd040be897704c6)))))) (q (q (q (q (q (w 0x51c29f85ef0dce 0x297442a87b30aea 0x210c660897f05d6 0x2db43c48b231452) (w 0x25bc2bf837d045e 0x14fc2de8337000a 0x25ec2ba814702ee 0x11642888a52845f)) (q (w 0xa117c6f3045e 0x18e4538836115c6 0x2d3c477422f845e 0x268431b8225115a) (w 0x197c258867d122e 0x343c16386871dc2 0x1bbc4fc85d705e6 0xf0c1b182891422))) (q (q (w 0x18e47fb8add122a 0x23dc2e980f5043e 0x4042ba822f0dd6 0xbae0bb8329013e) (w 0x1df41a08045018d 0x1e243c7875f1452 0x1ac5988b6d1db6 0x139c10f8337000a)) (q (w 0x89401c88ea85e7 0xf2c76d89150ebe 0xdf65058337000a 0xbcc4de857102b9) (w 0x1d7c01c837d115a 0xcdc0028a0b1db6 0xdf634d893e85e7 0xf0c14482f31421)))) (q (q (q (w 0x174c2ba81471f12 0xbce0bb8329013e 0xbe4456822519d5 0xa241be8a111dc2) (w 0x7a40e7428986c6 0x311a050c0a103a2 0xbe445682250166 0x2847708cc11422)) (q (w 0xbc41b182891dd2 0x16e425f85908143 0x3d042da8af51a6a 0x5fc03080a1122a) (w 0x1f643c88b0f107e 0xe3c17983ef1bc2 0xcdc00282eb070e 0x3d410f81470c72))) (q (q (w 0x282c08280f90212 0x8bc37588f70ba6 0xca404f81010aea 0x3fc40be40a182ee) (w 0x17bc50587810f5a 0x289c0bb8329013e 0x37841e283c90682 0x51c6b487891452)) (q (w 0x1fa415686eb0aea 0x35a43c587910f9a 0x87c2ba81470142 0xacc1fb40a1845e) (w 0x1e4443f87e90e16 0x2812117c3970f16 0xe642694289878a 0x20dc69a42eb8b52))))) (q (q (q (q (w 0x28416142f396b6 0xbe453d40a186ca 0x534219854886fb 0xea46f988c2879f) (w 0x1bac0ca43ef9182 0xc31c836907de 0xf2c0d3436186c2 0x37a2219c14b07df)) (q (w 0xc946aa437b86f6 0x59430543258dfe 0xd820b2c2a50552 0x56c186436188c6) (w 0x12fe62785d488c7 0x3582231c4631ac1 0x6e2231c46302a6 0x1f4c44c41b98312))) (q (q (w 0xbce27382f28a5f 0x7e22a4ca710329 0x18920fcc0b107d2 0x63c0fc8c23166e) (w 0x51c67c457f822a 0x13bc6e8815e8bab 0x14c4048415f89f6 0x4441440918db6)) (q (w 0x131c23345318026 0x131e42f87fd09ba 0x14ba305c13f1c7d 0x25ca297c62b0bae) (w 0x69a312c971021a 0x33f42f84637870e 0xcdc00287e30f16 0x166c68e46398426)))) (q (q (q (w 0x6b40bd46ff8b5e 0x26ba38fc7e10f12 0x26fa399c5710aba 0x1cce39989ad0ace) (w 0x174e2e985711379 0xca404f86f10e65 0x1cce161836102ee 0xb3e16782d91329)) (q (w 0xca404f86ef13a5 0xb66161836102ee 0xb0c194809f0459 0x2efa3aec36102ee) (w 0x9fa3c0c4d1050a 0x29446ef867906ea 0x18ac2eb8f130552 0x146437e8d5484ff))) (q (q (w 0xb1c33c89d886eb 0x9fc151832706ea 0x1e041428cb5001e 0xca404f8575066e) (w 0x175c1b081770586 0x1ccc22c86f70c56 0xb642b689d11a82 0xb0c194809f0eba)) (q (w 0x101a13fc36102ee 0x2efc154832504f2 0x27446a084d10d3e 0xb0c194809f0ada) (w 0x2d5c5c4836102ee 0x226429685d70c56 0xc963ae82d904fe 0xdec1528f6502c9))))))) (q (q (q (q (q (q (w 0x2d5c19289d906ea 0x18ac3ae827f0a5e 0xca404f82d90bae 0x11641b081770586) (w 0x1b6c56a41658e66 0xcdc16183290702 0x1bdc388427f8aea 0x1b5413f85310cf2)) (q (w 0x14c433c8a5084ff 0x5942eb827f01ce 0x9fc39f80e484ff 0x23e44e140e59a1e) (w 0x1bc40b2855d01ca 0x3963958dfb0586 0x14c20b2c2c30c7a 0x39446c427f89f6))) (q (q (w 0x136c4ef42a58586 0x3ac00a42d981ca 0x1c6c52e8dbb1246 0x175c4078d41176a) (w 0xb0c54785170aba 0x284200ac0e509b6 0x157426d8015096e 0x3940b282a505b2)) (q (w 0x136c40f83610142 0x35c43b7401581ca 0x3c2c24640a18e6a 0x2994050861081cb) (w 0x191447c89b28143 0xa050c0a10c9e 0x1d0437c40eb86be 0x122428d815e82cb)))) (q (q (q (w 0x57e20c8ab71a8a 0xa962988dd11631 0xb660b081671021 0x14da192c3c50675) (w 0x39e2193c6fd168e 0x3f444fa433b9e1a 0xd8650f85c686bf 0xdd62a784d115f9)) (q (w 0x31fa1bdca670005 0xa25bc1270842 0x3dec65e447988f2 0x24c63f8a590842) (w 0x18cc35544db844a 0x14b63d0800289f7 0x4c2297c1290005 0x6f40fd41318b66))) (q (q (w 0x126c55d457583fa 0xc7e18f80028c23 0x271a094c1291265 0x2f42315ca0b009a) (w 0xab2319c4310c3e 0x3fb234fc2130202 0x2b0c00146ab8a06 0x8c439785d08e37)) (q (w 0x64c1808ad48e67 0x1d7a0c9c7330d56 0xed400143018032 0x95612a8002876b) (w 0xa091c1230005 0xca40964335866a 0x4960928002825b 0xa08ac1150005))))) (q (q (q (q (w 0xcc400141198232 0x4ae09580028663 0xa199c3330005 0xca41de434b8696) (w 0xcb61968002877b 0xa18ec31d0005 0xe9c00143a5874a 0x96e12d8002874f)) (q (w 0xdaa12fc25f0005 0xca41df436b8652 0xee61dc8002877f 0xa1dbc3b70005) (w 0xca41c046ab966e 0x1cce58180028703 0xa3aecc370005 0x30ec001476f9852))) (q (q (w 0x1e8648e80028f03 0xa3d6cc8d0005 0x335c00147b3949a 0x1ff662c80028fa7) (w 0xa407ccdd0005 0x336c0014035806a 0x20a672a80029023 0x39a242ace7b0005)) (q (w 0x3bac001485f8652 0x237661180029133 0xa47ccedd0005 0x3644001491d9f16) (w 0x24ce7ce80029247 0x27a49fcf490005 0xca45d9409f8652 0xfae19483ea9283)))) (q (q (q (w 0xa4a1cfe30005 0xca41d447878f0e 0x25161948c708753 0xa4a3c3291341) (w 0x3b4001490d921a 0xd1e1a3800281db 0xa1bfc37f0005 0xca451d4287850e)) (q (w 0xce01980028653 0xa4a5cb130005 0x24dc00147938f26 0x24d649a8002926f) (w 0xa22ec45d0005 0x244001457f8afe 0xe09480028123 0x4a64e680151389))) (q (q (w 0x23424a6c7c11e59 0x27524a7c4590142 0x2ac24afc129021a 0x284a39ac735159e) (w 0x1ed24bbc7350686 0x1c1c20c8dc70dae 0x1ed61ad856b12ee 0x1a4a4c3c6871cdd)) (q (w 0x373c4bb49a18d0e 0xc7436e47b58f6a 0x2843da49778e06 0x13bc13f47b588b2) (w 0x1aac5e188dc84ff 0xc741d2833489df 0x26ce6398980874b 0x29e06380a707e9)))))) (q (q (q (q (q (w 0x31e28b855b1871 0x58c4e1c51709c9 0x145c2b08d5c82c7 0x158428b8ca30a1a) (w 0x27c42a9416382c6 0x15846bc816d0706 0x111c2b0855482db 0x58c28b816c8a1b)) (q (w 0xe0c00945539386 0x270c2b080e11496 0x2494407840881c3 0x3574096438387aa) (w 0x158407085530706 0x56c28640e18a2e 0x39dc0898535080e 0x23421c1c5170ac2))) (q (q (w 0x141c757450d9cb2 0x45c6bc816d061a 0x15841c180e11b1e 0x14dc4e181630a2e) (w 0x38d2070c5170ac2 0xc741c241638452 0xe0e30f86f482db 0x1c646db8e070cb5)) (q (w 0x4343aa438581c2 0x19bc31f85e48aa7 0xe440d34417882e 0x1c6612d85ec8c3f) (w 0x8844ca47558c8e 0x1bc4688492585f2 0x275617187289387 0x27724ecc23912e5)))) (q (q (q (w 0x25cc4ec89e786ca 0x1c762cd871c93b3 0x121425884cb0f55 0x15cc20c8647150a) (w 0x24bc03b85190dae 0x4b203bcf6b06ba 0x14f436b851b15c2 0x18fc03b84190a6a)) (q (w 0x1e4672801086bb 0x14642058417090b 0x14d432b8d890dae 0xd761ae863f0832) (w 0x10641ae890d1e2d 0x121427e83aa882f 0x24cc36b87b2890b 0x106424284168ae7))) (q (q (w 0xd7631f835d0ae6 0x105e5ba85d512b5 0xd7620c87f906b9 0x227a242cac111a5) (w 0x121402688c3043a 0x19b43728754890b 0x1afc3aa45738832 0x67415486e51b02)) (q (w 0x24543808ee90b2a 0x15cc4ef8ee10b6a 0x13c427e84d90b8a 0x1b7c24284191dca) (w 0x1dc1ae855b0a16 0x234c5b58298833b 0x3b1c361896913be 0x1b9412d87550696))))) (q (q (q (q (w 0x10640ce88430fb6 0x156c23d863f00ee 0x1eaa0cec6df06ba 0x38ba23dc51b0a32) (w 0x142e2ad84858faa 0x13f4278847b033a 0x142a0cec35d0ad6 0x3f5a278c35d0ad6)) (q (w 0x142e24c84fd80f2 0x2c342b9c6b90e51 0x14c02883488caf 0x2e415440538906) (w 0x1ae634a84d7174e 0x1b7202dc05b01dd 0x97c2f640ef863e 0xf744c146c38ce2))) (q (q (w 0x156c52d8e328f57 0x1b7c48a47b386ba 0x1fe634a8c9e8fab 0xa2c26b82e90175) (w 0x11d420c863f09fa 0x3ba434a819d06ba 0x3c3205dc4191dca 0x2ec24182990d82)) (q (w 0x156c27e87f905ca 0x1b4419b819d06ba 0x18fc20c85ed0bae 0x6762ea8afe8177) (w 0x82c0bd80f51c79 0x28b43ea873b0517 0x1341e18ee9033a 0x17b43688ee50cae)))) (q (q (q (w 0x2ec594863f0832 0x1dc1ae855b1432 0x96a05dc4f10f66 0x2ee05d819d8dca) (w 0x2ec31f819d15d1 0x256c026873c8177 0xd2c1ae80bb0ab6 0x16c02940bb8dca)) (q (w 0x16e3fc845680a7 0x106436183e500a5 0x14e31f8ae90db2 0x244c5ad87890515) (w 0x2602145c1471dd2 0x15ac4f5828b07a6 0x259c20c863f0d86 0x29542ad857113ba))) (q (q (w 0x149422c835d0176 0x142c32b801085cb 0x3c004805305ca 0x1b4420c85ed1432) (w 0x21e2029c63f15d2 0x244c02d86570d72 0x1b444ee828b154e 0x259a02dc6d708f2)) (q (w 0x294c02d828b8696 0x156c292845914aa 0x17b450c8fa70d86 0x15c405d89eb00a6) (w 0x2ba420c835d0ad6 0x15c405d8fa90c7e 0x3ea44c0405386ba 0x1b44172872280b7))))))))) (q (q (q (q (q (q (q (q (w 0x14c2f686bf0d76 0xd2c20c863f15d2 0x19b43aa405384b6 0x2ec20c80531426) (w 0x14e375835d0ae2 0x2ec0298a5b1425 0x3b52029c35d0ae2 0x9fc02b40bb8e8e)) (q (w 0x27ac47a8913156e 0x260410f82130412 0xb9603b88d100a6 0x36244d386470755) (w 0x9fc2b584191b1e 0xba602989eb156e 0xd7603b812d1f51 0x2b8473c862d08ad))) (q (q (w 0x1b5c28d835d0012 0x106429a853d1c4e 0x9fc070856b03fe 0xb9402989eb156e) (w 0xba447a82111156 0x367a108c07711a2 0x11ec5a14117822e 0x7fc02981bf0a62)) (q (w 0x82c489821d1156 0x2344108821511ea 0x1fc47541bf80ee 0x110c21e407f861a) (w 0x1fc03a81bf09e6 0xb940ff8053141e 0x82c489821d1156 0x2344108821511ea)))) (q (q (q (w 0x85447a8b2100ee 0x1d603b88d10422 0x15ea03fc1271149 0x1fc6a941bf89da) (w 0x1fc71e4117822e 0x229203fc4191642 0x11f4574802b1642 0x4ca015c07f022e)) (q (w 0xbb40fe407f837e 0x1fc4898a871252 0xa4096894501c6 0x4043758a13013e) (w 0x14c507802b11ea 0xc3203fc07711a2 0x14c03c808304da 0x2644099407f80fe))) (q (q (w 0x1fa403f89810722 0x1d408081810f22 0x234401588f500c2 0xae0298a0f00ee) (w 0x259c1c381471715 0xd2c17c88a5126e 0x283c099808304b6 0x1d403b88d100a6)) (q (w 0xf74015898100c2 0x8f44ee402b8056 0x2292015c02b00ff 0x15ac20c853d0052) (w 0x14d2014c02b13d6 0x15ac20c80290a36 0xc32014c02b13d6 0x14c609880f0232))))) (q (q (q (q (w 0x1fa442186908057 0x210c348805a81c7 0x1bfc3c88b230fd2 0x259c0a38ddd1eba) (w 0xd2c4688a07134a 0xccc47a8fa713fe 0x1dc03a80f50a5e 0x14c507823d13ba)) (q (w 0x38f412d8320822f 0x57a08bc419022e 0x4b64f5856b0c8e 0x4b208bc029022e) (w 0x391c08b412d8052 0x1b645828cb282bf 0x9d437d8d571236 0x51c0a089671226))) (q (q (w 0x57c03b88d1026a 0x247c21e41bf8c8e 0x152c591842b1086 0xa403a81bf0036) (w 0x1dc4688117020a 0x5c59089a7025a 0x171426c890e837f 0x1e245918a271086)) (q (w 0xa6096802900ea 0xe44108c3511301 0xdc44a9821084db 0x404c2c68797031a) (w 0x20fc3f181b30376 0xcac3e787cd0f36 0x259c00e801904da 0xa4100888f0302)))) (q (q (q (w 0x4140008a07134a 0x4b446881bf11ea 0x14c5078075022e 0x295c0db400180ee) (w 0x1c920dfc5c30053 0x1bec489873107b6 0x1e4459180e28403 0x8419540e39bba)) (q (w 0x8463cc87cd0366 0x60400e801915ad 0x7f40c482110f16 0x3cac5c683e705da) (w 0x26041c880e312ce 0x41400b8a07134a 0x1d40298201141e 0x1dc4688117013e))) (q (q (w 0x16d448985af0b66 0x57c09680010df6 0x23d469e836a8033 0x45c03b815f0032) (w 0x355c36d8dfe84db 0xbb413d857504eb 0x3cac5c683e71236 0x2c844d386fb00a6)) (q (w 0x23d4136827b82be 0x42da89130032 0x5c0af812d013e 0x1fc08b807711a2) (w 0x5c40e982008003 0x1dc11e815f1886 0x37c3ca818a8033 0x21ec1e2845b1db6)))))) (q (q (q (q (q (w 0x28a47ae8a2f01c6 0xab43c48a27030e 0x1e2c3e687910fd2 0x38f4564407f82f6) (w 0x37e20c8f2b024e 0x244c2bd85910a55 0x1c1c29288f501be 0x61c59188431eba)) (q (w 0x259c0bd8789144e 0x4d400c898100fe 0x27740af809f13fe 0x45c0968001047a) (w 0x1dc4688a0700ea 0x38e0298a0f134a 0xe444058dd30655 0x260415680e31fba))) (q (q (w 0x281c4d285db0032 0x14c5078f5d0002 0x1fa43c587cd13fe 0x61c59188430f22) (w 0x1d40bd8789144e 0x45c04f8135025a 0x277403b88d102be 0x2b242854019847a)) (q (w 0x3f1429884190c8e 0x2c9c2e288ab09b2 0x14c507812d00ea 0x20dc03b88d102be) (w 0x3efc1c7893a81c7 0x259c0b980390ebe 0x38c2da891301be 0x38f407c80010fc2)))) (q (q (q (w 0x260428c851b0832 0x277407a8dff1a7a 0x281c03a812d047a 0x23d40298a0f134a) (w 0x1dc46880190202 0x23ba0b8c15f022e 0x341c32f88ab1de6 0x34044b38a7503ea)) (q (w 0x128c489853101be 0x10dc2da8c1b0ebe 0x151c2a289490872 0x5c45148a27030e) (w 0x146436980f90002 0x3d46ff8d3d1302 0x277404f89ff026a 0x281c03a812d047a))) (q (q (w 0x23d40298a0f134a 0x1dc46880190202 0x244a0b8c15f022e 0x15144b385b501be) (w 0x23d45148a271bc2 0x5c434387290786 0x1dc46881170202 0x1b4c096823d13ba)) (q (w 0x4d400c80f51bfe 0x34d4774891281bf 0x3a7c50e86a70cf6 0x37c3f0883707e6) (w 0x5c434387290786 0x23d43698d3d1302 0x6407a81011bfe 0x14c507812d00ea))))) (q (q (q (q (w 0x1dc468815f022e 0x14c200cc23d13ba 0x22ac33c8bef09e6 0x3a7c7298a1d05e2) (w 0x283c096807507e6 0x1dc468898100a6 0x1aca06fc15f1642 0xbe40318f571d1e)) (q (w 0x89407188ab09da 0x38f43948ccb0d0e 0x5ec0bf80f501f2 0x1d44d284191eba) (w 0x14c507812d0002 0x8f44ee809f13fe 0x217441b87890032 0x1dc46881171302))) (q (q (w 0x1bec06f83c31642 0x18e3f0815f15de 0x89477989911155 0x259c48d8ccb059a) (w 0x51409d81470ebe 0x1bec06f83c300c6 0x283c0008a07134a 0x8f44ee809f00a6)) (q (w 0x45c4c087e10032 0x57c577807711a2 0x38f42c480e280c7 0x34d47ae80f50b22) (w 0x5042da89b30a56 0x6a459080631226 0x281c4d284190a4a 0x283c096870700ea)))) (q (q (q (w 0x57c04f89ff00a6 0x20dc3c4823d13ba 0x1dc46881171302 0x26440a286bc80c7) (w 0x4041c8817b0302 0x11644c0806311ea 0x408b8075134a 0x8f44ee807711a2)) (q (w 0x1e243f08053141e 0x37e621896680c7 0x57c08b8075111e 0x8f44ee807711a2) (w 0x23d2071c0630f12 0x57c03180e31a7a 0x263c2da820080c7 0x34f447a8c4312ce))) (q (q (w 0x23440af8117025a 0x38e11e89dd00ee 0x210c1958fdd1299 0x1e2c59182f70f9a) (w 0x4041c88ef716de 0x49c173827482e3 0x645c6827b1236 0x61c0b888f50df6)) (q (w 0x27fc7ae8063144e 0x38c4c0815f013e 0x4b4000823d13ba 0x23445038075022e) (w 0x14c50789a500ee 0x268439441718bb6 0x306c17b838f0cce 0x9a43b082490922))))))) (q (q (q (q (q (q (w 0x341c1e280f90786 0x3d7403f833f0682 0x5c479e891280ff 0x61c37d807f12ce) (w 0x403a8a07134a 0x27fc0298a0f025a 0x8f44ee815f013e 0x26040318a271452)) (q (w 0x1dc468811701c6 0x169c0148fdc80c7 0x306c0378cd48053 0xa473681bf0b36) (w 0x23d41228391017e 0x281c4d280f5037a 0x62446889810b7a 0x355c14283208053))) (q (q (w 0x10646ff8e3d0db6 0xbb466581fd0052 0x116437d8b8d07ce 0x4b403a8053141e) (w 0x640af8117013e 0x259c3ac8e2101c6 0x1dac0a08913028e 0x2694000813b0ea6)) (q (w 0x8f44ee8063028a 0x36f2000c07711a2 0x97c19a40198e72 0x18e2c1853a8053) (w 0x172a037c37506bd 0x52c30f407584fe 0x4940e840778796 0x1374357407f8126)))) (q (q (q (w 0x38e5a98938813f 0x982096c6eb0aa5 0x1f7c03a415f8a3e 0x11fa03ac5610e5e) (w 0x5c603a85610a0e 0xca428d833b0815 0x21e45cd835b09ca 0x34845fd87df07b2)) (q (w 0x2a7c2b58d3d06f6 0xd9437d874906e6 0x434406418b82ee 0x1b941bd41bd8a4a) (w 0xb220c5c1710316 0x1d244608579047e 0x230c56883d0837f 0x16f40de81bf009a))) (q (q (w 0x253c0dfc74907da 0x8fc1b381a28403 0x16f40b881bf0402 0x1a120b8c18b08b2) (w 0x1c4a0c5c10d037a 0x2fec54f400b8016 0x2847bc41a387b2 0x19d44ff41bd82e2)) (q (w 0x188c30c8711141e 0x21e44fb8d050762 0x156458f81c107d6 0x184c3a4865b1b6e) (w 0x1bc409441bf8aca 0x6f437281bf0c32 0x27da100c1710346 0x1b9430982010e96))))) (q (q (q (q (w 0x248421184268403 0x1c4418780bb0dfa 0x184c3a482010cda 0x68c0de86e5037e) (w 0x34844ff40bb82e2 0x6f43728a0f0c3a 0xea205dc3650176 0x277430e89ff149e)) (q (w 0x6f41f68365141e 0xdca0dfc6e50176 0x8061b28749188a 0x12844ff856f0751) (w 0x27744fb88790c32 0xc54490836506e6 0x6fc10086130e92 0x68c0de86e50176))) (q (q (w 0x311472540bb82e2 0x68c3a4836506e6 0x1b2c2ff8680837b 0x25145cd86731242) (w 0xecc18288790652 0xe1404081c10a6e 0x164c6db85170ab2 0x15940d181710e92)) (q (w 0x1b940de8a69037a 0xff41f584be837b 0x392a0dfc7490ada 0x2a7c0df8c670cf2) (w 0x5c40d181bd092e 0x3cec35741bf8dca 0x174439384d90d0e 0x51c50783fd07f2)))) (q (q (q (w 0x23444ff89bb0862 0x279c1d480bb02e2 0x1c54388865f0dca 0x68c0df85310dfa) (w 0x2ee1b281bd0e92 0x15640e083eb054d 0x68c0b887490176 0x2ee37283650b26)) (q (w 0x27320b8cddf1ff9 0x8fc1b385430ade 0x2ec37285650316 0x8344cf40bb87ba) (w 0x22740c988e5127a 0x32b43f0878916d2 0x271c0a38337000a 0x1dcc1338d67021a))) (q (q (w 0x25b20c5c4311e7e 0x1e8448941a3809a 0x23420decd5b0586 0xb0c50741bf8586) (w 0x1e8443d89128383 0x1f840e082c31452 0x6f60e08387037a 0x1f843a18ed713fd)) (q (w 0x22ac1188f428383 0x7046ad89911226 0x6f439986a50586 0x2a7c1c381a3037e) (w 0x6f41618980837b 0x4720d1c0bb0346 0xb0c1a641bd8272 0x68e07581a313a6)))))) (q (q (q (q (q (w 0x1be43258c4f0b95 0x26040dfc56d0e82 0x6fa0e0c4590c4a 0x6fe0d18e4b08b2) (w 0x24147fb838702e1 0x8b43a0810d0316 0x257c30c8369058a 0x6fc45d8373002a)) (q (w 0x5c60d180bb0382 0x5c20c5c3391a91 0x1da0b8c1a30dca 0xd0c4f540778406) (w 0x47c47a82190347 0x11a20dfc53f06e6 0x8400e81bb0b7e 0x32dc7368149004a))) (q (q (w 0x2bdc41f8a170656 0x1fa451387990f9a 0xfcc3f087e30fca 0x762188391034e) (w 0x39b455a824d0291 0x4c42a38a170b5e 0x1f3441f832b196e 0x1f843f187e9144e)) (q (w 0xf141e484310722 0x1cb43934021803a 0x17f430e8687141e 0x10c42a383390bf2) (w 0x744238a270786 0x2f20a4c9a5140e 0x32dc0988ab50b36 0x5243e58837055a)))) (q (q (q (w 0x741e483c50042 0x7650389a50862 0x4c434885af0b89 0x8627387e1106e) (w 0x22ac05bc22b016d 0x2f650782f105f2 0xcf434982b50cd5 0x166c3e0885110b2)) (q (w 0xcac65b81310b8e 0x1f8c3f487cd107e 0x8451480bd07ee 0x27fc32e8a0f09ce) (w 0x116438385db003a 0xe4407a8a07134a 0x244c0908113134e 0x23d40868aab00ee))) (q (q (w 0x27ac0df8373023e 0x2aac725853f0686 0x269a00ec737021a 0x362432c811b1b5a) (w 0x2f629f83730a6e 0x102c23d84cb00bd 0x3fa479a853b0a36 0x22cc06580930136)) (q (w 0x7d4058808505fe 0x181208dc53f06e6 0x22cc02f84cb14b6 0x46c0fa80b105fe) (w 0x4444d3405f80e2 0x21417f80cb0126 0x22ac0fa80b100be 0x23d410789130442))))) (q (q (q (q (w 0x7fc1a189eb0432 0x275202fc459003a 0x14ec06582e10da6 0x3cd40c184250126) (w 0x2c405e811b00be 0x23d448988ab03ea 0x27ac10c820f0442 0xdcc22c81ff0686)) (q (w 0x36b202fc01d0a7e 0x143a038cf35003a 0x125c052816f060e 0x398c0d2853b0936) (w 0x7e205ec2a3053a 0xdcc22c80bd0456 0x1ec29f8151003a 0x1c411583431e6a))) (q (q (w 0x11ec29d40bd8162 0x25e04a8097014a 0x1414006847b15a9 0x32c06a8c9303de) (w 0x2cc27c80268237 0x9e18b811b012e 0x25405281850a79 0x2e9c7c040979e6a)) (q (w 0x2d7406584cd0237 0x4c603d822b0166 0x143c5ae81ef15a9 0x8ac29d8421001a) (w 0xa0c30686a28293 0x3b7a08dc11b051e 0x28a451383411df6 0x187c35180210bde)))) (q (q (q (w 0x1ccc15f83bd174e 0x46c06a84b10e2e 0x108401b8a0f07da 0x1f043d8853f06e6) (w 0x1bfc50389a50946 0x11ec4f5842d11ea 0x11440a486d30dae 0x2f401380970262)) (q (w 0x8ac03d834300e2 0x17c00e837308b2 0x14fc0aa8f35026a 0x269a00ec15712ce) (w 0x136a010c07d00e6 0x744ee4027824e 0x403c4dd401d82b2 0x17e0ac801d06e6))) (q (q (w 0x2342038c7b11b09 0xc943d2407b8dbe 0x2f63718958812f 0x46e27682170b8d) (w 0x377a098c36512e5 0x241c10488170c6e 0x1bcc34288c3082e 0x37a20a4c35712b6)) (q (w 0x1cac37d81491ffe 0x197c59c41318262 0x5462758aca8293 0x269a0aac22b1f49) (w 0xe720a9c15302b6 0x24120abc9a71e6a 0x27da0acc9c10b6a 0x302c388415b8002)))))))) (q (q (q (q (q (q (w 0x60e03684a082df 0x27c2092c1250669 0x111c28b8d7d064e 0x52c65587d8830b) (w 0x27fa0a5c5b51486 0x36220dfc61d0c4e 0x82446241c18ad6 0x23120f7caf11212)) (q (w 0x22820fccb791f62 0x2312100c88b043e 0x2342101c21b0442 0x234210bc9130412) (w 0x72a116c8f50426 0x242a08ac18f022a 0x1343ee41cb927e 0x1b8c4b3423f92b6))) (q (q (w 0x93660087168493 0xc3212fc6411501 0x116405042618c82 0x103412f830c84d3) (w 0x204c136c8ff080e 0x134161887884eb 0x204c24a8499093e 0x9ec12f88fe84f7)) (q (w 0x204c203840d061a 0x1cfc3258b1e84bf 0x269c20681ca84f7 0x20cc409830d04f6) (w 0x2784409826d04be 0x97e13a82c28397 0x9fa136c5530c55 0x1f4c49a42758a0e)))) (q (q (q (w 0x806101820084f7 0x3a8a101c7391e45 0x147c4c9427f8462 0xa1632a8b628507) (w 0x35d2147c653109d 0x1cbc48e42a38412 0xad63298c98854f 0x265a15fc22511d5)) (q (w 0x42c10842c9802a 0xb86276837c8423 0x13ba167c2d7059d 0x198c30342d7844a) (w 0x97c0e589a685cb 0x16c212fc6df0397 0x96c2f442e98b32 0xc1e37581ca860b))) (q (q (w 0x984203840d060a 0xc3e140829884c3 0x72e0e582611315 0x269a130c6410609) (w 0x182212fc25f06d2 0x1034186868f0812 0xb0a190c30d0c6a 0x14ea183c9a7060e)) (q (w 0x1f406a43258a36 0xb22193c0950612 0x1542194c3e90d3a 0x17b4199c55708e6) (w 0xcee2f6841d1882 0x3cba1a6c6410d91 0xa421aec25d083a 0xa464dd89dd0862))))) (q (q (q (q (w 0x2a21afc4b71399 0x107c2f64045808a 0x1343c143758cde 0x15ac20f865b135e) (w 0x6760ce837486fb 0xe1618a874f0d9d 0x9f20cec6130339 0x189c0ce89db009a)) (q (w 0x67620f865b06fa 0x17a433c8e4704b5 0x184c2eb85e506fb 0xe762b6819d083e) (w 0x2cf44898df11155 0xcac3e787911366 0x3d446889810726 0x346450983850757))) (q (q (w 0x96c16386d11c7a 0x14041ba866f0496 0x26ec1ce81bf141e 0x124c309819d13ba) (w 0x15bc20f865b092e 0x1b3a0cec56d0ad6 0xe1618a874f0c82 0xe7636887111c8d)) (q (w 0x2eb21d8c7491c8d 0xe721d9c8ab16ee 0x125c24982c70762 0xe721dec56d0972) (w 0x17aa1cec56d0972 0x12e420f839d0526 0xa4e2b683b1077a 0x391a1cec3b31375)))) (q (q (q (w 0x107c28184bb0cf2 0x51c80443b18ada 0x26ec27589ff0606 0xe12181cb771156) (w 0xf721c2c5010cde 0xa4e20f84bb0526 0x125c1498f390605 0x196c4ee856f11a2)) (q (w 0xe14507856b083e 0x46429d42938ada 0x1f403981cb0a36 0x90418983b101aa) (w 0x12c433c89170606 0x15ac1c28a0f0526 0x234420f865b13ba 0x284a120c56d0ade))) (q (q (w 0x92c12d8d190756 0xb1c2f686d11c7a 0x125c249866f0c82 0x107c32d89dd0ade) (w 0x9042b6856b1376 0xbd41b881b08527 0xfdc1f9814505ee 0x23d463a817b0366)) (q (w 0x1e443cd87e3045a 0x1f3c3e6809b144e 0x3ef419588ab0f96 0x10c446889a5140e) (w 0x37644c8408d811a 0x26c0a2c8ab073a 0xe4c046810111ea 0x10c4468824b04b6)))))) (q (q (q (q (w 0x51c145408d9376 0x6c45af8ef68363 0x23d437580f50862 0x3d47de88ab0136) (w 0x67404685eb1c7a 0x27fc218856f11a2 0x26042b589bb13ba 0x107c32d8293141e)) (q (w 0x2362b68a130482 0x1fac3bf80a71225 0x2d2440281350282 0x2ddc1ce821b05f2) (w 0x13642e48f391156 0x319c04640a79376 0xa4c50780a70976 0x27fc21882411302))) (q (q (w 0x27742b788d11376 0x15b40ce841f0cb6 0xd2a046c4970ad6 0x1d0c0d8c9670dd6) (w 0x6c20d9ca1310fa 0x6c65098981078a 0x1fc435787ff1535 0x2ad43de8ea709ba)) (q (w 0xfcc17b82f50362 0x269450385db1776 0x284c4c088f50732 0x27e344809e8363) (w 0x2afc0c080ff0949 0x31d404f880b0fda 0x289c57b878d10c6 0x6c43f087e50fce)))) (q (q (q (w 0x10c44d28a070bb6 0x6cc385859d11ea 0x284c4c088f50732 0x28840678b768363) (w 0x102c2c58913016a 0x1c2c0a381a70796 0xa541c3896701da 0x1b6c19a834b052e)) (q (w 0x14ec19282a9060a 0x96c29783a51c7a 0x196c4ee856b0dd6 0x3b62b6856f11a2) (w 0x6ce4b381350a45 0x35446a4839d1226 0x220c5138af70b72 0x15bc46880ed10fa))) (w 0x26ec32d89dd0862 0x76c56d0ad6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117018615965098104),(1,7859096689706898915380),(2,1491011),(3,207993875794555023565875363844),(5,819742003801809029),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,2040039),(12,132506252337342),(13,1261025489527685125),(14,5132063696043804879366335737962561),(15,9445872500154771120212),(16,1116972981668618360),(17,99135754459968181027012613),(19,532378599793567362925697572997),(20,8449455560357066211380),(21,8449577176790337634356),(25,127008962437172),(26,1153060607123234868),(29,232759023920552554471440326663),(31,10330505474288394600455),(32,136905372737749),(33,86441664369572614550798343),(34,9961593105865477586959),(38,139102516093015),(41,132506520821961),(43,8301994214252627615901),(45,136347495432244),(47,5132063696043952462329424882106433),(49,812153048819403040221221740617),(54,1157564208629350464),(55,5192923331458787892649500838895826),(56,122114716118265313477705734),(58,1139542662221324489),(59,3210026233041367851037),(61,136349643415576),(63,6936696433976565342260),(64,139104395731118),(67,32245539652575823152344804815021736145037803388953),(70,584377220226949545916372721784),(71,15973638334),(72,71637304380335269904613428),(75,10810269444492654731308),(79,111225344855152483705151561),(80,16711950408),(82,108313439338637),(83,22655784509226113431223363109380524929011830759449),(91,4868332962466785702914012541493383),(93,139103321989175),(94,116560447348790),(97,582582189664245382157008212443590100779037),(98,20771337609743961784390301034488209425),(99,118211795869897),(102,62871558931741709610090631),(108,12987070831176628543513),(109,28412155085388391460806675),(111,1139547058119573558),(112,123709488275657),(113,96718530149646271223537696),(114,1153058959668330695),(115,1139534965237276850),(116,4612122911576070422557),(117,1253428),(118,771821043876890836456293749535655931207488687296422103102910525612064),(119,1126024165750628404),(120,138551350992960),(121,968376734893375635),(125,29319845718415974894657558),(129,9150287705672744869909),(134,16979255381),(135,7140101458947501073167453675315225),(136,87421711753363),(138,6936696435076882391092),(139,9150616501986083668020),(140,117107988783156),(141,12987016787981905403921),(142,8215069157966257656968425051930630),(145,117108257234996),(146,6936777502618954014772),(148,116556286443604),(149,117107988668468),(150,5839167541),(151,954848893111279751),(152,139104932773974),(153,1117003217701371920),(162,41210124707816125652313339872011583513),(164,586817734834426487486341054496),(165,29319661138376998563078158),(167,212945636025492529259076435972),(168,111225344855152481691770897),(169,9150553418602596302968),(170,7637807817866398056593),(171,5030508047283442247975003680178296),(172,8265096195010676318292),(173,1117009819066105956),(174,7969952817074611994737),(175,118210789040275),(177,9445818456958303461533),(178,1139547610493493464),(181,1080982120351064196),(182,75565944255605904046809140),(183,633901773896658352167819321554),(184,9335079445721493610551),(186,16175128801),(190,11438305440069153112070),(193,626470505739680999422439653440),(194,9335025397028340965575),(195,1540284404982276118),(197,103366957998183282588966951),(201,76472860080309007312625748),(202,138555176222744),(203,14499438108649850052614),(206,8449622214986440482921),(207,130302598029444),(208,864796144030818462),(209,139104864895072),(211,2398355985748178763798),(214,11806335077677747380245),(216,12656157505491771114683598945048525809924596826290686276141081),(217,614070249162563805708259082263),(220,85839452097665674579779596),(222,67297846542059583574449078414430363654),(223,1117019159009239113),(224,1013427027636887699),(225,2150098845719631791801134525636612),(227,56826413324834500674486412),(228,14647012049144898576388),(229,9798992004),(234,10330604557878645956628),(241,140753596367067),(245,62870636590030026458628232),(247,1008893188150665249),(248,126457260597391),(250,9334836215053907296401),(252,1008892088639037473),(256,1008889889078911009),(257,132506252337312),(258,13577884560991651110985),(259,279805883643336819066108297233),(262,2150098845719558013830939430526982),(264,126032730542822310992363525),(267,9150296712871999447073),(275,14352044306644888551455),(278,9150287705672744706081),(279,10367633169960086642720),(281,7647000798266015276209788128796680),(282,846763051877277829),(284,1581177),(286,125908511531209),(287,1139528365683712054),(288,569521637376460095374033952888),(291,1315106070263537668),(292,136351656353846),(294,9335115476716328812708),(295,1315079681447600132),(296,1315106069726666765),(297,16980476092),(298,11611185204),(301,15369281588),(303,84122438516868),(304,1085493419445878836),(306,11843201538727830822919),(308,16711950537),(309,239480747976776573400703100599740962307555846994993174),(310,68177841971287),(311,1121513419298119876),(314,123709689569481),(317,671110017394835484),(318,138554572218480),(319,1153045213557809297),(321,8486470661089399333011),(322,4095636594410358423596),(323,1080950232232017972),(324,4611978784842451255318),(325,136347495350324),(326,9334975842585475784852),(327,33853944789819433645621292),(328,6937198167393267421107041014636569),(329,596756620619803348665363964024),(333,307041168527758110209454997532),(335,9224453027223007879351),(336,633898146676441616215547707565),(337,11806208971389683359769),(338,4868352777064750424823605132066951),(339,1139536614906912820),(340,12483674284),(342,96725429056282854917668884),(346,277331515718263861816842534956),(347,111225344837124888237309997),(348,126034501461787381667758092),(349,16912310325),(351,64382236586409380491083889),(352,255041944922882352690147565590),(353,2039860),(354,1139528367697231896),(355,71335183677961896652873934),(356,8855509139100525920446),(359,279805884528803071295477833760),(362,36574175444402937182822425),(363,6420183096313271951412),(364,7932964730244871258176),(366,876598),(367,9261337509272361509036),(368,4169401061503622676497),(370,6653432572926306143529196893814833),(372,12987070831177366765599),(373,309519165554746330809706455065),(374,131957436235919),(377,34155733464316877956636703),(382,239478005787934450217542915456459301486157282133819396),(384,14942159947176620400646),(386,1044961022799544372),(387,80273342496888),(389,16174760113),(390,131951194325124),(391,574473698178451860763951825030),(392,136353669947512),(396,83566508015640),(397,138552827101237),(398,12550823988),(399,12013690932),(400,127003392000132),(403,936843840987472005),(404,8855477610052696006815),(406,12013838388),(407,16644735101),(408,12684795956),(409,968389382096068758),(410,846774597487591476),(413,41210855092472251018873273622220497016),(414,110628149976019908373782583),(417,2072801),(418,16643711061),(419,594281345004146896826260308020),(421,1499188),(422,8892402629997059768496),(423,138551887462453),(429,1013427027905683604),(430,623994323909329221326392590469),(431,74961333839382948139171924),(432,29319845686869884097708052),(433,120410818732189),(437,1116998272919207989),(438,1396149423549374486),(441,1139547059529613432),(442,8892375604549931081892),(443,9298023808193461977243),(445,16980123700),(446,614089896900681481903039611000),(447,959348643239198744),(448,100067571884085),(449,206716307038281),(461,14020088508101261893661),(462,6653244428708837631189820144926745),(463,12101532538946816909380),(464,125352446558295),(466,842263300809064500),(467,139100906020916),(468,1139537709519003701),(470,139101174472756),(471,257515709381291294091886379025),(474,103915459944500),(475,139100905906228),(476,139100905775156),(479,9298023808194401632309),(487,12617996332615961337863),(488,1153045213960806560),(490,123709488275654),(491,1085494518890438849),(494,1581108),(495,1085494519158989007),(496,61149193859985030140541259505046765672),(497,31133418946813199999639584),(498,12819292332),(503,2398346975798601441302),(504,11806425149670295044141),(509,132506251927697),(511,139104395452573),(512,7010605009111549714574),(513,26296534901072136656592904),(514,11806208975238309601309),(521,11953940565911115702276),(523,963870386418819095),(532,125358620745815),(534,3579060206902842753046),(535,1612350795918467145),(537,3210026235790281146399),(538,108202919607636518232317959),(541,886463599641382996313480216648),(544,8781695141206782714022),(546,132505044263071),(553,1035941177416278150),(554,1035947224730230935),(558,1085494519158644788),(560,954875284611965093),(561,8855477605656192819332),(567,257515709381282286892631638024),(568,127008962683013),(571,16980492513),(573,117112150016204),(576,13209264929842041118727),(578,123159664599136),(582,1153058959668330702),(584,15053020595190753755202),(590,9298244508218461790415),(592,77380587593325485431103688),(594,6653432566578965862610439078215684),(598,1153060609002299549),(601,8855513638850856026253),(608,13577312602189103489072),(609,108211847831768195266109472),(611,125732454690528032190963780),(615,7637744768020833730696),(617,279803768724151304958333386777),(618,7933032301282316247190),(635,62870636581019528467644549),(637,1085494518890438832),(646,136354743910424),(648,712789),(649,1080987069898621072),(650,1139543211977121993),(656,69218862224589580804358277),(657,6752283037535315345553),(659,1044961022799651021),(660,4464580457792821968916),(662,1013428127953821748),(663,117108525670452),(664,131956026753228),(676,1121523865060605976),(677,28412966809682178847457300),(681,8322211925),(692,136353669906519),(697,1157562559362867390),(698,7010478906672111853710),(702,15089945617330784911409),(703,5903674262249337397300),(713,136353669906485),(725,2150173130585465956269840052797468),(733,12913148744694349021214),(736,13909308950172276285465),(742,138554572144693),(745,1135044009858662472),(748,15436906723),(760,3568500366793346693032449944603238202729480198),(763,3800358072195683131399),(768,8892375605650248040624),(769,15101255893),(773,10330469445491778330632),(776,1035948325315731656),(779,9298194966416557285481),(783,19647332212729982784610326),(784,3006815),(792,1080981019094589574),(793,4464575984432985858073),(796,69122147955566191652788911287486849046),(798,16913170485),(801,3210026233039891406868),(804,1153058409979486409),(813,123709488275652),(814,132506655170695),(820,13429734148748914294828),(827,16980418753),(833,1135039063399170220),(837,9335016377178527531072),(838,1648378493358686254),(841,279807698323392388059114111008),(847,96725429056282854917644313),(849,1080995317645164718),(852,9298194951023394496617),(853,103915527053364),(858,16711868629),(865,8892375604548789968948),(866,77380144857964065217847501),(895,3579078225696647258134),(898,1017933926738911415),(908,1062977070777794612),(909,139103321694260),(910,2150175606465101724096830399414301),(911,1020090702294815356998461366294),(921,139100905914420),(922,16711950460),(925,138548666638360),(929,15237474523479364001817),(934,1157562001754161216),(939,132506655138011),(940,1787965337157812228),(941,842261101920100502),(942,972894631594532916),(943,1823994134176776196),(944,1842008532686258180),(945,11843318661460032880688),(946,120411020501140),(947,99136086636478846428848196),(948,4169401060404111065105),(950,1044962122311327951),(951,968361341596360756),(952,968382234062151812),(953,3837386685925652897799),(954,1080932088410931287),(956,3318031),(957,3350799),(958,3481873),(960,76473708644076886600646708),(961,138551887863880),(962,8296300305348318085153005750108166),(963,7969952822025232891956),(966,3449113),(968,3514649),(969,138546787024920),(970,3318043),(974,3547421),(975,3383583),(976,139104395452468),(977,3547423),(979,3252517),(981,138546787123252),(982,968391031027638324),(983,3252519),(986,8855450582408221589624),(987,14499618272979467206722),(988,1783483730447679532),(989,2515281262251981731506388558430236),(990,1819512527466643500),(991,1842030525603495980),(992,14942340130748496445506),(993,2271773491464582780496249394085892),(994,123159530381408),(996,1139537163924217958),(998,3416373),(1000,3547445),(1005,3547447),(1006,1139528367697477686),(1013,3547457),(1014,3252549),(1015,262474119257666047147497807878),(1016,3318085),(1018,76171182117838041390915780),(1019,3318087),(1022,968391031363182644),(1023,3023177),(1024,3481929),(1025,3514697),(1027,3318109),(1028,3318111),(1029,14610298737421724516418),(1031,968391031362986036),(1032,959376132037197876),(1034,2072825),(1035,16980582463),(1036,29319845686888028522807328),(1037,7342659913237203632263),(1039,138555176222816),(1043,9298239987019668201577),(1044,12952436760),(1046,262472003637517751443241058334),(1048,28412966877247718599942169),(1050,239478005799084820490659234402112782990398207102697478),(1055,3514721),(1056,239478005799084820490659234402112782990398207102738438),(1058,3416421),(1059,3383655),(1060,3481959),(1061,1080990367828877417),(1066,959382182505259060),(1067,12987070831176427577376),(1071,864795044049289269),(1073,3481969),(1074,72543150154257864512987270),(1077,1135012671898640540),(1079,141303955193909),(1080,1022608598670675382811293573145),(1084,1117012568181407864),(1087,3416445),(1088,28412966787175725985407001),(1092,3568289390562598732611920067987327424508715033),(1094,1139528366354800704),(1095,84628017354219986402648089),(1096,1139528367697264668),(1099,139104395583647),(1100,9445872482010145210420),(1105,1589827299619561545),(1107,279805582297442755326731616278),(1113,7674633752569565028488),(1114,279804977834523933116106801160),(1118,9445872513900076630220),(1123,500914421643819640010504582637496452988972),(1126,8194885795656482901271741005561885),(1131,3925366735148544090211014647609288722236047389),(1132,138555175993397),(1134,783720903834050612),(1135,70126220906302428560302216),(1136,125358553333813),(1142,111230399632328797704749136),(1144,2433812451097579026170440964862497454156446944646926483460),(1148,9335079409983541116980),(1152,10330505465492771381255),(1163,138554573168781),(1164,574468863618817452035002777672),(1168,9335137996365679403184),(1169,9335097462319832473652),(1170,279807698175895001061485166609),(1171,1040449725517127830),(1173,12101532537847171063878),(1174,138553900974133),(1176,132506252411087),(1177,8560320698774203703348),(1179,959370085729984564),(1180,4464580475937247166496),(1182,84628017399257081986621460),(1184,619038331810757203084573065269),(1185,9335079439120800653364),(1186,5756068781163868618805),(1187,623979814585573784367605579829),(1189,1013430326977044532),(1193,11806353092076257116189),(1194,125358553636948),(1201,36573843402994766265679903),(1205,29319845718411576177057817),(1206,15302557817),(1211,124258908332084),(1214,139104396026044),(1218,72846340934460285912645768),(1219,137451235803247),(1223,29319919505384022590332953),(1224,11806425149670160539665),(1226,2292184663456931848695686485114912),(1228,116561118437440),(1229,15089733919008555704326),(1230,69521204589670402503540870),(1233,1080989268317249641),(1235,1116972980930379896),(1237,12986944720490987782175),(1249,1121515609998663704),(1252,1040457422434017446),(1260,14362001472),(1272,981902929958609095),(1277,139104932790473),(1281,1031443076219510932),(1284,125356540370998),(1290,11806208974138932191261),(1293,140754200207561),(1294,139105000063037),(1297,3579060201952221798408),(1298,12618009843414641926169),(1299,3383639),(1300,3383607),(1301,1265545583842869270),(1302,154485544902678),(1303,2287643980713353723924),(1304,10330568524683647590420),(1307,8855464092651978825812),(1308,51509653805871586026788609554301108228),(1310,3468379716618840883220),(1314,17181941996),(1315,140754200338648),(1316,8080529676185585819798),(1319,10268639296),(1322,977347095474798616),(1324,1031442526463230085),(1325,16980517093),(1327,1139543212379906212),(1333,2150116177182228783602249391816713),(1334,1153054011261550751),(1336,139104932921560),(1338,1139548160517324957),(1340,111225640025578959729721392),(1342,141295566651456),(1343,140753663000735),(1345,29961965646353113902888719171839629873414008258626),(1349,2072817),(1351,138553766936629),(1352,2892097),(1354,1135044009724444725),(1355,16980517071),(1356,626472924070971603944818147480),(1357,6653432566578965862614287772098630),(1359,16980385980),(1360,11474167580812160262173),(1366,1153060609002873020),(1368,138555177050236),(1369,4464580493531446640672),(1370,262470492037476332793191841836),(1372,968384434159108228),(1374,968389381894627487),(1375,14647043593583743614985),(1378,8560262140434176327816),(1379,7969952819276588228755),(1383,2097405),(1385,4464580475937112850464),(1386,139102919475354),(1390,26296534932603932728623129),(1393,138551350526005),(1394,36573843402994766131421215),(1395,138548666081304),(1396,8560320698775009566884),(1397,1017933926738911410),(1398,103374595103359882926415897),(1399,1139531116543467677),(1402,3468379737512246435871),(1403,3449161),(1404,35727322797486039980923081407970091016),(1405,257520848017045989606123896840),(1406,17181941998),(1408,263407994123709836569747424195309331632810708187529220),(1410,9335097462319832735945),(1411,9335097462319832735908),(1412,1139534964633067667),(1413,139100905914525),(1414,17181663422),(1416,2810167),(1418,116558433525784),(1421,12987016787981905764384),(1422,9445818464106941382829),(1423,1153058409375523029),(1425,3547417),(1426,1261090910939324424),(1427,12987016787982039588881),(1429,257515709381291294091886362632),(1432,34154847921516098097430545),(1434,99136086640987943144570948),(1439,1157562008733712484),(1440,141303955292272),(1444,257515709381291294091886379016),(1450,29319845686869884097691656),(1451,9335097462319832473764),(1452,864776896871931929),(1453,1860034479222349855),(1455,154487222747158),(1458,138555176222784),(1459,15973703870),(1460,10330505479785952755729),(1462,10330613570575056158737),(1463,19647258394216945212899348),(1464,19647332181193240051105812),(1465,11437274089914821238809),(1467,9150485859658302169097),(1468,702645111263600673),(1469,4868332964281059952614886513688712),(1470,76473413554725100480798930),(1472,118761551708181),(1474,29319919505397767626555414),(1478,137454926880927),(1479,116561117970485),(1480,138552692867125),(1482,138550679355445),(1484,62870636653085369849487502),(1485,9445872495206566863053),(1490,959367336615452819),(1491,15973441695),(1492,8080520668986331078804),(1495,123159530176565),(1499,1044961022799282285),(1500,972895731307806868),(1501,11806479192864883712025),(1502,1139537713545510976),(1513,123314344747336099095494722),(1514,123709488275606),(1515,2292152473388247490218666768932886),(1516,76470978332270053733671060),(1518,16913170553),(1520,1044962122310688903),(1523,111527576292024697709862929),(1532,72846304040972138493051015),(1537,140749166706847),(1538,16913301625),(1539,14942159953224739758086),(1542,13208364209366677250121),(1544,106389641527147772022104089),(1546,3579051193653321211912),(1547,17181941950),(1548,14647012062339038109700),(1549,123314603042287727034376258),(1552,911200342696349283335164002352),(1555,1139531116677685405),(1557,1396149973036507155),(1558,1139547607874846750),(1568,9150553421901131186296),(1572,12987016787981905797152),(1576,1396149973036556313),(1577,1540278906014343187),(1578,130869688240410236721250326),(1581,19647332235236435579551764),(1582,127008023158985),(1584,16980517102),(1585,140754468397215),(1587,16980476129),(1589,1396149423549374502),(1591,168797668150216573936684183442075429158916),(1594,12618036865012607426579),(1596,13208337187765825708079),(1598,4464580457792821952520),(1599,118211795779732),(1601,11806479192865621934111),(1602,99135754568056224505602065),(1604,118211795386437),(1607,139104395993295),(1610,16980517052),(1614,168797668150216573936684183444274720972806),(1615,15973769406),(1616,9150287690829337731133),(1618,118211795796118),(1619,34154847921514998585786385),(1620,1139540459775164573),(1622,227053312335894),(1625,74960927893929633567187064),(1627,12986944719391476154397),(1628,65289927304997658451706002),(1633,1153052362061701318),(1635,4827787959666002072814074915397640),(1636,1121528813937418453),(1637,75566719199002082642485398),(1638,8855446076609772716231),(1640,118211594076231),(1642,29319919473846178935898120),(1644,176475777458198),(1651,1153060608935772366),(1652,118211661054084),(1654,140754468872397),(1655,15680241429891399680048),(1656,62870636662092569238446220),(1658,53198639737299335484866695),(1659,136905372795096),(1661,871608923411475773052359835680),(1664,137452846440607),(1665,1396151622303997977),(1666,1067478469435760772),(1667,1396172513696210991),(1669,977398225181523992),(1670,12986944721041146249247),(1677,1153060609606951141),(1679,4464621025928227135520),(1680,16980435137),(1682,111225344855152483302383633),(1683,34156139369260889183625233),(1684,279805582297411222430007156758),(1685,8560194581487600410695),(1686,1139548160047677613),(1690,12986944724889504325663),(1694,16980123805),(1695,13577600837514064396392),(1699,227054990180374),(1700,1540287703248609302),(1702,4612122917624860639254),(1704,1540278906014588953),(1706,1126026915805282482),(1708,170434436251703),(1709,11806208974138932191257),(1710,118761551708293),(1711,72845344589573134576918664),(1715,17181941823),(1716,10330613566177009647636),(1719,194069641347094),(1720,1153058409375604949),(1724,118761685926023),(1726,118211795853513),(1729,1153016073345556630),(1731,111225344864159680946511889),(1732,118761551274131),(1737,118211795460249),(1738,206716307120201),(1744,1080994217999245484),(1745,127005338362001),(1746,1396163716931960851),(1749,1135039063399170237),(1753,1044962122311262409),(1754,140754267545831),(1756,8707908163812835532964),(1767,136354743689336),(1770,968389382498336903),(1774,84628386433217747979804692),(1776,1396163717401862169),(1780,16980582590),(1781,1860034479021023257),(1782,11806353092075787255839),(1786,968389381894430855),(1788,9335137996365948010660),(1797,138555109965944),(1798,279805884528888644087987830792),(1799,1153045214161789081),(1800,959382732462407812),(1804,589328979830612178112586301574),(1805,137454457053343),(1807,7464553207366021465375787568341009),(1808,15089828501747556081668),(1810,131957302001805),(1815,138553498476640),(1816,138555109081189),(1820,139103321907359),(1822,124808865546388),(1825,1585320401457225760),(1827,138555109081141),(1828,30830043577577798159613956),(1829,136354743648309),(1832,512567931169877181789862240392),(1833,11806425167262682431505),(1835,116558434082840),(1838,954848886466486293),(1839,1067448230181314708),(1841,116010960257179),(1845,1044962122311327879),(1846,119687567288493311217205314),(1848,2398346975798534316054),(1855,132506655170726),(1856,1071984270166999175),(1857,1040449725516734599),(1858,3210012722241076404244),(1865,1540282755446136851),(1868,15089914069593136472110),(1869,20771337592410081520240230993746149422),(1870,1540287703248461831),(1871,11806353092076257017881),(1872,1697914241036107814),(1874,1035941177416278183),(1876,207994783005536658841172852742),(1880,18610672720312785016853349397329739785),(1881,5192910949640395825658302993506424),(1882,13577312605488242360365),(1884,111225344864159682288812109),(1890,132506655170758),(1892,14610298723676822274079),(1899,139103724904623),(1901,14905446628856175190060),(1908,12819202207),(1913,14905446628856040955950),(1915,10330469431197724491796),(1922,53199193144132843315757192),(1930,1062977070777655460),(1934,1842028325774876678),(1936,16980516925),(1944,1139538264443338925),(1947,8892375605650314879142),(1948,9150598490336890331256),(1951,31435871731111196889497625),(1957,14905446628856040898589),(1958,31133049917338538226163732),(1963,12987016787981905371153),(1964,262473513872351464558487134212),(1965,138553498271829),(1966,34155954870289456265691158),(1969,13208377720715449131055),(1974,136354743648341),(1977,1000352269977598010409617891360),(1978,1000352269977598010409147957277),(1979,19647332212716788175257620),(1983,12138466567739165966416),(1985,4169401061503622692881),(1986,11806425149670160703520),(1987,9150661540731674001528),(1988,29319661151891647279530009),(1990,11363464594521126412293),(1996,837764099362381959),(1997,9150666049822886010953),(2001,127008962584709),(2002,7637807818416556523665),(2003,1040457422299799716),(2005,1139543209560957085),(2007,9335083949870810767524),(2015,1000352269977598010409483690016),(2016,1044962122512392367),(2018,9335083938325132976273),(2019,16980517069),(2022,130868433726703586047631365),(2024,1031444175731146949),(2030,12987016787980898795549),(2036,1026935627428962436),(2039,1080994217999040589),(2042,17181917247),(2044,626473226597592412882832957588),(2045,123625283020393905364606980),(2049,36573843402994766265679897),(2052,136352394838070),(2053,3468379739159299039239),(2054,12986944727088997072925),(2057,8276094662233603991441753449431069),(2061,125357748330568),(2065,435580207154399965940830382033066233430045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720983 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2afc0c080230949 0x31d404f880b0fda 0x2c8c5138af710c6 0x221c43e8883110a) (w 0x137454d40238862 0x2afc3b0880b0fe6 0x74214ac06900ce 0x1c2c37583870a5e)) (q (w 0x11b426e85ab052f 0x16f41ce823b052a 0x26ec4d28a070a4a 0x8ec14b42958352) (w 0x54404f88ab0b56 0x269450385250b7a 0x31d414a423b8352 0x21744308a2715ee))) (q (q (w 0x6c407680230476 0x269450385db0a4a 0x2774218856f11a2 0x26042b589bb0cb6) (w 0x3522011c56d1426 0x3b62188d510366 0x1bac00182ff19e1 0x8b410b821b1156)) (q (w 0x19f4509802303fe 0x23432f8679122e 0x67424b84a3014e 0x27fc218856f11a2) (w 0x26042b589bb13ba 0x196c2b68293141e 0xb1a001c241083e 0x175c249862f06fa)))) (q (q (q (w 0x107c2b68003092e 0x35402780d08007 0x175c31785e68047 0x234c02688c0809f) (w 0x29e02689ac811b 0x32a2068c38f07e1 0x67633c8b0704b2 0x183a037c51700dd)) (q (w 0x2ee20d8c44904f2 0x3e6418341b3884a 0x7dc0fd818f0322 0x27ac29f84848477) (w 0x1cc67a424186d2 0xa5618480990527 0x8945d28523060e 0xc0e63a8abe852f))) (q (q (w 0x114c65285870aa9 0xc9602a82988627 0xdf630b80530d51 0xe1631a82731e6d) (w 0x1c5425a83a31281 0x1bec1bd88bd148a 0x4400981ca8727 0x2484230400d801a)) (q (w 0x1b4418585e51bf2 0x19b45568d1b06f2 0xd444ac40118c82 0x1c62009c9710176) (w 0x35e44ce43798c82 0xeae31486c48747 0x1a3c3008b1d05bd 0xec627a800c85bf))))) (q (q (q (q (w 0xbc406984b30195 0xece34382ed14f2 0x96404c83090595 0xab47ac840484b3) (w 0x1d7c7b943bd841e 0x24aa0e1c1c307a7 0x8144db43d98856 0xf6e372834a840b)) (q (w 0x9044e840bd817a 0xfae2be84908483 0xabc15b43f19112 0xade37280ea855f) (w 0x12ac55a84c50be9 0x1ca434386af1d6a 0x141e183c50792 0x20b21fcc58b066e))) (q (q (w 0x197c215809f1256 0xe1c09a87170aaa 0x14fc1fc9003067e 0x21b44238337000a) (w 0x21cc43188751006 0x87c68f858b09ce 0x1bd443b87db1a06 0x2bb44df43fd8df6)) (q (w 0x21dc3ed89cf07fa 0xff637a886d144e 0xb9438487f11f7d 0x20b426084c5013e) (w 0x340c1fe85a50b82 0xb5410f8d1f0b16 0x26b446089c51396 0x200c43182050dc6)))) (q (q (q (w 0x21d443987eb0fb6 0x1442586f510ee 0xadc2c380bd066e 0x1f416c40bd8de6) (w 0x25e43948ccb0766 0x2f44cc42d992fe 0x292400640bd8f8a 0x33b400642e589aa)) (q (w 0xc6610f83188767 0x1b4453f8ee90ae5 0x190418283790d86 0xff652d896c86f3) (w 0x2f605e840597ba 0x14c2203c6db0669 0x8c069809b015e 0x2be1a589588047))) (q (q (w 0x1ce400c8b0d0019 0x1026059800c8033 0x2f4205c34317b9 0x169438488c6817b) (w 0x8e405e440d8b32 0x107e26f8d0c817b 0x3212cc67b04b1 0x108e61388dd1a02)) (q (w 0x1bec1dc8fc504b2 0x3444c80e684b3 0x1cb452d8ced0bb2 0x3ba2073c7a1152e) (w 0x894392848d1ca2 0xccc0b381ca884f 0x1b4436983051266 0x224323876f084e)))))) (q (q (q (q (q (w 0x39c03a80bc884f 0xbfc46e40758dca 0x334055809901a6 0x96444e40cd8112) (w 0x21cc43186fb1c3e 0x1c244c842598dea 0x109c44e8d251eae 0x241412c89cf0ea2)) (q (w 0x1f6c41f88631a06 0x21dc43a88730fd6 0x1bcc07588c10dea 0x272c30d86e5017a) (w 0x25c44ac89c1138a 0x1b941a5896d0dc6 0x4bc203855684b3 0x6d2097c44702ce))) (q (q (w 0x301c09c8c7d0602 0x341c24088cd0be2 0x408c2cd85c30b1e 0x211c41f8fdd0986) (w 0x1fac3ed8b230f3a 0x1bd443b886d10ea 0x26244e380eb1182 0x256410c89cb0c36)) (q (w 0x23944e286e50696 0x1b8c4b889c104b2 0x6d403a8bdc836b 0x1d40738bdc80eb) (w 0xf8414c40758dca 0x314c131842b0be6 0x5fc00380611b4a 0x51c74e8a310036)))) (q (q (q (w 0x289c43b8b230fb6 0x1bd4439886310da 0x2bc12d86470c36 0x87c4aa81a91312) (w 0x270415b85811182 0x25c437280bd0de6 0x27144e58075137e 0x3c5419a40e78dc6)) (q (w 0xfdc35883870cbe 0x98c2f9829905e2 0x1c0308da518a6 0x28c400d817f01ea) (w 0x21dc59187db0fd6 0x51c12d887310c6 0x1bd44368a271d3a 0xd7418641b58c36))) (q (q (w 0x64c066827b0afe 0x227448285090112 0x6a40ff821b0412 0x33632380eb1182) (w 0x191c06681b5015d 0x23040d489cb1312 0x2f4073896d01d6 0x1d44df89710dca)) (q (w 0x403205ec6e3138a 0xf2419f40cd8432 0x39e0a38e9d0be2 0x1f6c5918a27015e) (w 0x1bd443b886d0fd6 0x2f447282b71182 0x25c437289cb0c36 0x26fc4e28989138e))))) (q (q (q (q (w 0x8e420286e300ea 0x2be10a8fdc80eb 0x133c16584b10a1d 0x231205ec09901aa) (w 0xc2405e41938482 0x2c247d18320836b 0x3cc400682a90a3a 0x9e42eb863b160a)) (q (w 0x3a02104c9c904e6 0x36cc10442598d3a 0x352104c63b0bae 0x9ee11280990612) (w 0xb2e39c8c8f0765 0x162c2db85a507d5 0x347c5598ad3078e 0x83c273862712c6))) (q (q (w 0x137c2d985c48603 0x8640668fdd2046 0x330c18582a0819b 0x18d43478ba714da) (w 0x25b2150c7390eae 0xd7637280750066 0x132434686210b75 0xbd432f86af0767)) (q (w 0xca43998c2104a6 0x1f6c4318d03120a 0xb5468f887710e6 0x17bc27386271b2a) (w 0x256429f89cb00ea 0x230410f83ed06ba 0x1bec37189c1056e 0xa1c0fa435d8dca)))) (q (q (q (w 0x26b4104896c850f 0x2f74371807506ba 0x2f743718075177a 0x34d435686f486bb) (w 0x1f8441b886d1bda 0xdec4b843e196b6 0x1b941a5895907c2 0x2bb4460437b8dc6)) (q (w 0x21b43ed8a2701d6 0x272c4d68d9510ee 0x1a740d843e1937e 0x45407a832103ea) (w 0x51c10f852900fe 0xee411280eb1182 0x33470f88e5113a 0x21cc3f5883f10c6))) (q (q (w 0x271c37a887710ea 0xdec48286fb1312 0x1b8c372834b12b2 0xaa203fc0750c76) (w 0x2c3470d870f02da 0x179c49185311dd2 0x175c12d8b051b66 0xf8431d807f146e)) (q (w 0x1b941a589590df6 0x26fc1bd890500ea 0x1b8c4e589c106ba 0x1d41ee897080eb) (w 0x1d65ee86e30dca 0x1fe3dc8c190be1 0x36aa03ac40b00e9 0xff403a40cd896a))))))) (q (q (q (q (q (q (w 0x261c357407597ba 0x45637d865f0cf6 0xaa20b6c67918cd 0x2ae46fa435d92ee) (w 0x161c6bc437b861a 0xa21f0c30d06f6 0xc745754029876a 0x10162d28c4887fb)) (q (w 0x138c60d87ef1ff5 0x3ba447d440b89be 0xfa416b43e587ca 0x318434b8732884f) (w 0xeac006443792fa 0xeae34787390eae 0x375221cc6df0f25 0x2c2c15f816782ce))) (q (q (w 0x10f637d85171a02 0x1ca463786871d71 0x1bec38383c303aa 0xf6440541d58b16) (w 0xf6609a81c90aae 0xd1c14c80591949 0x178c06b842b0bbe 0x1c4958da10bc2)) (q (w 0x3d40d68c6f18fe 0x1ca40d083d902f6 0x94c32f86af0d0e 0x400c74f838705e2) (w 0x149447d89ab03aa 0xb7437d8707000a 0x21dc59187eb0b16 0x218c43a883f1006)))) (q (q (q (w 0x1a4033806110e6 0x1d428b8d1f0466 0x259427389511b2a 0x10bc41643d992ba) (w 0x110e34386af0956 0x162c273884b000a 0xedc6968a08888f 0x74c223872907ca)) (q (w 0x21cc423886307b2 0x365416a8d1f10da 0x25444ab88b70632 0x25944ae82dd12c2) (w 0x1bec42582b70a7e 0x17cc63543198dca 0x235c3dd829b1256 0x94c32f809f0d5e))) (q (q (w 0x38c1fa838705ea 0x2acc2c583f91272 0x1bec38385251a3e 0x21dc3ed87eb00ea) (w 0x20fc401886d108e 0x1bd4439886310ea 0x10f47e8409f89ce 0xf964a187ad06c6)) (q (w 0x27c0ff81f903de 0x233c4648e1f1116 0x21cc43180750df6 0x30640be44518dea) (w 0x1a1c75a87b90f5e 0xf0c1e283c90e52 0xbd451c87bc82fb 0x400c74f80e30ebe))))) (q (q (q (q (w 0x19c034817d1856 0x145c273809f0466 0x1f6c3f586fb00ea 0x1bd4439886310ee) (w 0x1a84298417d843e 0xb5c1b18717096a 0x1bec3d6852f0772 0x32dc261882c88af)) (q (w 0x1ac454845711e6 0x171455982330b16 0x1d400285170a7e 0x21d441f886d108e) (w 0x1bd44398863040a 0x116e48889fd1096 0x3292230c8f11015 0x117e215845f164a))) (q (q (w 0x1ca4343845b0bea 0x2c8c03a86fb0786 0x27f410f886d108e 0x1bd443b87db1a06) (w 0x1ac758445b9096 0x11ac1068ea888db 0x155c215846d18fa 0x31e419f81350286)) (q (w 0x30ac8018e9f01c6 0x87c0be89fd08b6 0x1d428b852508a2 0x1d4418c86e5000a) (w 0x21dc3ed87eb0de6 0x21d4401886d108e 0x1bd44398863040a 0x2aca228c84b056e)))) (q (q (q (w 0x21b442385c507f2 0x21cc4318875107e 0x137c21d43f98dea 0x238c46687f707f2) (w 0xf24394868708ae 0x21b4423853f0786 0x1bec70f889b043e 0x26e4681890300ea)) (q (w 0x1f6c4398863040a 0xfe637a88770fd6 0x1ca47748d2d2035 0x94c32f86af0d0e) (w 0x1bd443988630df6 0x17d221dc9031372 0x10ac21d845b8d4e 0xe1c19f81350aae))) (q (q (w 0x340c1fc90031d3e 0x11444dc89b5117e 0xc6437280750a2e 0x1f6c3f586f30ea2) (w 0x1bd4436884710ee 0x244221dc84b056e 0x23a2228c8cf1a06 0x1a1c22b8eb500fe)) (q (w 0xf0c1e283c90e52 0x1fe4f489e50df6 0x89421e8fd111f1 0x23a43d6852f06c6) (w 0xfd43af82f5119a 0x1a4450807f1856 0x145c119806b00ce 0x21dc59187db0fd6)))))) (q (q (q (q (q (w 0x27a44f2887310c6 0x23a419c85f080ff 0x1a1c22b84350bf6 0x1bec1e183c90e52) (w 0xfd219cc9e913ca 0x117c450833908b6 0x2c8c03a807f09d6 0x24244f4886d108e)) (q (w 0x21dc3f587db1a06 0xf94100407f8dea 0x242403f81ff03f2 0x278c4d888c51a06) (w 0x21dc3ed843b13d2 0xadc00280750dea 0x1d4418c86e51096 0x32dc00343398de6))) (q (q (w 0x5ec0ea8c6f1856 0x139c383813f1356 0xbea0eacb1b0b16 0x2afc61087c718f2) (w 0x3ba461587330556 0x111c39483c307d2 0x19c03481d511fa 0x347c58d823300d6)) (q (w 0x1428b853f0a4a 0xc6437280750df6 0x25e44bd86f30ea2 0x25d44bf896f09ce) (w 0x211c43b8b230fb6 0x218c43a883f10da 0xce445c86f510e6 0xb6217dc84b056e)))) (q (q (q (w 0x225429788fd084e 0x7fc10e8b590416 0x1bd4439886305f6 0x25d44b788b909ce) (w 0x1bec372833912fe 0xadc03a86f30ea2 0x2de404f42d99096 0x1403a86e5006a)) (q (w 0x21cc431820505b2 0x2324467884b0dea 0x1eb204fc2b7116e 0x2e6217dccfb081e) (w 0x2cc2668ee90612 0x2ce24687250e42 0xc36039807d0619 0x27e15b809f0e75))) (q (q (w 0xc0464182af0819 0x1eb42078cfb105a 0x215c2d488db0dca 0x14fc4b0831912d2) (w 0x200c43b87eb000a 0x218c1028875107e 0x347c16a858b10e6 0x1bd410f84e700ea)) (q (w 0x2352180c09f1096 0x215c2d4882d05f6 0x20fc401853f122a 0x110c39342fb8b16) (w 0x16b218cc58b0786 0x23342dd838d0916 0xbd4412882f0f72 0x3a7c0718abf0ebe))))) (q (q (q (q (w 0x1d42928c2b2006 0x19c10f8d1f0b16 0x1f6c3f58d0300d2 0x2802071c6f510ee) (w 0x5f407183190dbe 0x8cc1808d030dca 0x14fc16a84e71a3e 0xb6400280750a2e)) (q (w 0x21b442388770fb6 0x1bd44398863040a 0x38e04f821f1096 0x10d408e8c791e95) (w 0x23cc61590031d3e 0x2bf401a83c30d0e 0x1f6c3f58075182e 0x21b442388771646))) (q (q (w 0x1b9413e821f0dea 0x27c07189fd12ca 0x218c10282d9000a 0x27e42586f510e6) (w 0xfe42688d591949 0x26d403a8ce715fa 0x1bd443b87db12ae 0x22fc37287831096)) (q (w 0x27e15b82d9013e 0x14372807f1c5d 0x23144ae89b113c6 0x1fe04f884b056e) (w 0x3ba435582550369 0x1bec71740e387d2 0x7fc0fc82010166 0x2314681890900fe)))) (q (q (q (w 0x21dc3ed809f12ba 0xb6442582b70dea 0xb6456780f080ff 0x6142a7407f80fe) (w 0x14c204fc55b0a2e 0x1d440f181859afa 0x1bcc03f80c7013e 0x3344495407f80ea)) (q (w 0x6a409387bb02d6 0xcdc16e85170a4a 0x1fe1ed807e824f 0x5ac32f8d3f09ed) (w 0x57c2ab8a75061a 0x1bec28b84d10d42 0xb8c067415f8d0e 0x14c4351830d0136))) (q (q (w 0x57e176815f0506 0x70a0dacc8307e1 0x2a2c21c4137826e 0x72c04d82928387) (w 0x70a013c027001a 0xde204dc07f0dca 0x3f3423041c3884a 0x1f040c485c31e96)) (q (w 0x23dc65b8595105a 0x14fc2c4870106c6 0x282c4de821f0a2e 0xf020c4c9151646) (w 0x72c33889370ede 0x59c27c8ba7069a 0xc5c0c4800d0d2a 0xdd42078c85115a)))))))) (q (q (q (q (q (q (q (w 0x96c3208379084a 0x301468385f70986 0x200c41f8d03122a 0x21b443a87db108e) (w 0x25a44de86f510ee 0x1d428b837d1402 0x1fc54586e5000a 0x155a04dc09b043e)) (q (w 0xa620c4cea500b2 0x144100c25b0c82 0x146226855700b2 0x26a013c225004d) (w 0x2a2c71740598dbe 0x10e202cc07f00b2 0xf5426884770dca 0x145c03f85590746))) (q (q (w 0x1b94414409b80ea 0x99c2f8409b8136 0x280450588f71d42 0x1fac002898312d2) (w 0x19c36f88771646 0x103c296813508d6 0x21d440185591772 0x1e0c425834b0dea)) (q (w 0x11dc372881104fa 0x35e41ea842b09a2 0x1fc5ea85590746 0x1fe04d80750a2e) (w 0x26e0f8881b08a5 0x2cd2119c25d0a41 0x97621588111912 0x3ba03fc23900fd)))) (q (q (q (w 0xac55c87010bb2 0x153c372880f030a 0x1fc2ad80c71af2 0x118a015c0750a2e) (w 0x1fe28b855f1aba 0x31e2988679058d 0x1bec6aa838115aa 0xc8c0e540ef8bae)) (q (w 0x5ac2ab8349089e 0x12478e416b84ee 0x1a341b68c6b10b6 0x94c32f86af050a) (w 0x26ac1c382af05ea 0x22c40f78ae51bda 0x1fac46284e71172 0x21d441f88770fb6))) (q (q (w 0x233c6ca887310c6 0x162c1cf882c8093 0x347c5598fdd081e 0xdfc0fc88af18fe) (w 0x74c1948e83050e 0x218c70f888b0092 0x21d44398803107e 0x22dc45c84e71b2a)) (q (w 0x231445f88cf1196 0x145c29f86fb00fe 0x1b940158c5d0bde 0x1b9421c800500ea) (w 0xf62024c6e51052 0x3174608820502fa 0x20fc00286e50056 0x1bd4439886310ea))))) (q (q (q (q (w 0x1240bb81ef00ea 0x2574681890880ff 0x340c481417d8fb6 0x5f43ed807f12ae) (w 0x317402486f510ee 0x259203fc0750056 0x5dc03f818588a2 0x12437a88770fb6)) (q (w 0x1abc17a83b280ff 0x304468f84e70d6e 0x9541544277843e 0x3ce08c80f3126e) (w 0x79e19381e7019d 0x20fc70f82771135 0x1bd4439886310ea 0x26c40a888a084ab))) (q (q (w 0x1bd4439886304aa 0x27a464289b884ab 0x16540f382551152 0x3684298850f057a) (w 0x1084017802d081e 0x3cc190847110aa 0x3a0c39982530cbe 0x14fc03f81d30652)) (q (w 0xac62e85ef0a2e 0x1bd443a88030dca 0x95603a86fb0092 0x5fc68f806703a9) (w 0x149409f820b0036 0x21dc59187db00ea 0x21cc4318875107e 0x7ac44a41d58dea)))) (q (q (q (w 0xb45b682f10a1e 0x1adc42a8421005e 0x155c32f8321026a 0x1ccc12e825301e6) (w 0x75447e83291d06 0x25fc4bd897509ce 0x145c12a895112de 0x14372802b18ba)) (q (w 0x21d440188771646 0x12437a887310c6 0x10140da40f380ea 0xbec681841f12d2) (w 0x1d46088d1f0b16 0x21dc3ed87eb000a 0x61437a8875107e 0x7bc0be82050f06))) (q (q (w 0x218c43b87db02ee 0xc820bec6f510e6 0xe7c0b0840f10aa 0x12ac12e882d0aae) (w 0x304468f82770b16 0x200c37285ef0a7e 0x3a0c0e98875107e 0x21cc43182050a2e)) (q (w 0x1d40158c5d0dea 0xac62e8783043e 0x21042f8418580ea 0x140c28e2e836b) (w 0xac62e86e502fa 0x3c413e804900ea 0xc2406540f181e6 0xc84289807d012a)))))) (q (q (q (q (q (w 0x7cc774816109ae 0x155c34d816703da 0x1fc0be407d8896 0xb2403e80490dca) (w 0xac62e80f10d36 0x260a03fc0750a2e 0x25ec4ba86df03aa 0x23f44a8896f12fe)) (q (w 0x1a6c164807d00fe 0xac62e851701e2 0x1d402480050dca 0x1e1c1ea40498472) (w 0x1f628b85591af2 0x355418f8e6b0641 0x1db42f48fd10e02 0x268c238825b0bae))) (q (q (w 0xd2c03e80490c26 0x145c0158c5d0dca 0x3c0d2402b80ea 0x7c422a845303fa) (w 0x1640298c048093 0x1d40158a8b1306 0x16637283dd0dbe 0x175c22e827306b9)) (q (w 0x1b94602807d9cfe 0xac545851700b2 0xe8a02cc3db00ea 0x3842ac81751262) (w 0x1d428b802b00b2 0x166090825e8057 0x348433b85d90725 0x1fe28b8fc70e62)))) (q (q (q (w 0x1fa065cfd118fd 0x1024069407f86a2 0x32069c2251abe 0xc5c6af80d309f2) (w 0x1e3441f810e81a7 0x8ea070c7e50fd2 0x24e04980991dd2 0xab2078c73f159d)) (q (w 0x34a079c7eb0fa2 0x67443c40d3844a 0x1db437d8c271c36 0x1c14298410f8bae) (w 0x3cc47e0819d0552 0x35a2090c5d70eda 0x149c00641619456 0x1b3c36386d10d32))) (q (q (w 0x2ddc2748af882eb 0x392a0bec9bb1156 0x1e147b940018002 0x201c415813f0796) (w 0x22ac1788026830b 0x9e4dd8925132a 0x15d437780cb13ed 0x7c400780270786)) (q (w 0xd7c6208ca50626 0x61448983630a62 0x16f44ff86890bee 0x283c10f89a5140e) (w 0x364c468809f1376 0x3dca013c4bd139a 0x6161e5841f1522 0xd7c33c8d0518fd))))) (q (q (q (q (w 0x3a0c2988a750c62 0x61448983630652 0x281c2de83ed004e 0x1bec507821f0a2e) (w 0x27346c988d1013e 0x3e12013c807097a 0x3dcc1e682271d32 0x61620f88430fd6)) (q (w 0x22ac1ce87ff1b0d 0x2af4343842b052e 0x9c4b38b8d02d2 0xd7c4dd86fb0a2e) (w 0x61448983630a62 0x27c411882b100e 0x364c468821f141e 0x9e25e89cd140e))) (q (q (w 0x184c7cd810f037d 0x201c0c28913004e 0x1eec2d688231056 0x269450381a90e0e) (w 0x27c4dd8a0f043e 0x27346c988d11516 0x1f841e940278de2 0x31445178a2901f2)) (q (w 0x3ba087c3cb027e 0x43a077c5d70eda 0x4fc237806700d2 0x26ec50789a5140e) (w 0x2f9c0a8410f813e 0xd8c298843d1156 0x364c468810f1226 0x43e04f89bb141e)))) (q (q (q (w 0x184c7cd80ef037d 0x283c28b8337021e 0x3292077c09f1376 0x10ac63f8a590ee2) (w 0x43e245892b024e 0x219c1f981151439 0x43c40288030fd6 0x1bec50789a50e0e)) (q (w 0x23b208ac09f1376 0x45440183c310ce 0x283c4d28707021e 0x12ac04f89bb0df6) (w 0x12ac07789671c96 0x139c01384a30952 0x2a2c04f8a0f1376 0x27346c988d1043e))) (q (q (w 0x4840df410f8de2 0x259c08786131f36 0x128c25484ab01de 0x364c468821f004e) (w 0x273404f89bb09ce 0x9e5458a0f0de2 0x364c077c3ed06d5 0x2b40398b7a821f)) (q (w 0x29d431881c505fe 0x392c33c80cb04a6 0x27c37d85bd0926 0x13340af4073939a) (w 0xbd405440ad813e 0xfd402181e10ef2 0x2b439483c31ee6 0x1cc298843d1226))))))) (q (q (q (q (q (q (w 0x1fac37d8a07021e 0x20f443188430f46 0x283c4dd84e70b8a 0x87c04f817d017e) (w 0x10e4e68d9311a2 0x287417a82850291 0xfcc1fa80d10712 0x171442187eb0df6)) (q (w 0x3a0c31881f480e7 0xb22056c5171b46 0xd7c29880bf8d36 0x244c1e5896702d6) (w 0x17bc03983c3015a 0x16f41f6817d0086 0x364c468821f0a2e 0x273404f89bb09ce))) (q (q (w 0x1db40634043941e 0x184c7cd81bf0bae 0x16242c5858d0086 0x27c4dd8027091e) (w 0x2a2c50786f1139a 0xef41954027902a 0x210c03487eb0fa2 0x8641c885c519aa)) (q (w 0xf1c1f540438202 0x1f8a039cc5b16de 0x7240eb89530422 0x16dc405807303b2) (w 0x281c72585db0086 0x139c10c8391134a 0x157c07740438202 0x67c66680ce80e7)))) (q (q (q (w 0xc340048253092e 0xc4c42f82ff0092 0x7c4351829f0506 0x2e3426883e702d2) (w 0x11c40b540498df6 0x1cc55e83e70092 0x22ac02189131c96 0x342c2af8101194e)) (q (w 0xe442de83ed0a7e 0x27c4dd851711ea 0x1542021ca8b141e 0x12628b8d5d02a6) (w 0x14dc02489450aa1 0x273428b80431aba 0x18540ad89ba8087 0x10a039c9ff037e))) (q (q (w 0x23d42d185a70b36 0xfba013c815004e 0x9c7234043827e 0x2b43758a94815b) (w 0x205446c4027804e 0xc405e40ad804e 0xa4c0c7830d0396 0xa7411281f5039a)) (q (w 0xc604c83090776 0xaa477480b10ae9 0x2f6112875b128e 0x9c4f586031399) (w 0x58c0064027815a 0x2b611482030e72 0x391a013c6f1004d 0x19b40ba40c78686))))) (q (q (q (q (w 0xbfc78240d19a36 0x45635a8b8e81df 0x452090c6f111c1 0x72a08ac02706ca) (w 0x342093c63114b2 0xc5468d86410dfa 0x104a036c06d0102 0x1fc45e4025804a)) (q (w 0x1bec545807f8cee 0x454013898114fa 0x391c08a85930e0e 0x30640bf4027822a) (w 0x2ec8044081957e 0x4564c08e4701a3 0x273453e86fb00fd 0x391c378870707da))) (q (q (w 0x5262158ca480ff 0x1b61f6806d1c95 0x54620880691829 0x1b603f806d1c8d) (w 0x22ac5bb84e916a9 0x2c8c41a407f9376 0xf240a181390fd6 0x304426983611086)) (q (w 0x284a0a9c21f09ce 0x1bc44e686eb013e 0xe4408081531376 0x23444d28a07004e) (w 0x3b6c7b94153941e 0xfc09c80690ebe 0x87c1b080f30302 0x210c59187eb09ce)))) (q (q (q (w 0xcdc087415b9822 0x26ec0ad8109139a 0x26944f58981141e 0x164a087c027140e) (w 0x23d4087815f8002 0x1b44c088d102a6 0x374535410f93d6 0xd840c082d106e2)) (q (w 0x254c34f81b707ee 0x37610f83910202 0x894172835f052d 0x244a0a9c52507ce) (w 0xf40348153026e 0xd840798181026a 0x37447a821f00fe 0x1fac59187d10f3a))) (q (q (w 0x283c2738c111086 0x26944f589811376 0xc1a01ec027140e 0x2e944fb807308e2) (w 0x12c48988b51c1a 0xe4033817f027a 0x54c5b688aa8097 0x14fc0e98169029e)) (q (w 0x1fe4b389eb134a 0xf347648ef31f09 0x1d647b9807f1226 0x41407c804b0ebe) (w 0x23d44b3821f007a 0x2c8c3e8879d01ba 0x139c60888430fd6 0x27ac4c089bb141e)))))) (q (q (q (q (q (w 0x164c0138a07134a 0x2344036810f02be 0x12e5458e46807b 0x14c725403d807a) (w 0xf203fc59300db 0x342c2c9403d818e 0x31e01e81770a7e 0x1bc401e80491399)) (q (w 0x39c4489403d818e 0x2c2c0e382a88093 0xd944ba40c781de 0x1f443ce80dc81e7) (w 0x25c40ad895881bb 0x271c4c4836506ae 0x157401386f11396 0x20545c8410f807a))) (q (q (w 0xf42ae810f0212 0x42601e853f1386 0x1574087c6f11359 0x3d6a084c109007a) (w 0x157408489c1102a 0x24b2084c03d0ac6 0x145c0b74137802a 0x205401e413d8df6)) (q (w 0x140ad8b94829f 0x2cd4215854e82a7 0x54c07a8539081e 0x304441d8af70576) (w 0x24b430e851715c6 0x18f400a836506ae 0x53c01e8109004e 0x2c52013c14f0b9a)))) (q (q (q (w 0xf43958a47027a 0x9c57380270212 0x1be395806e804f 0x1cac523813d021d) (w 0x9c01e8109069e 0x1cac037813c804f 0x2eba037c0150c22 0x1bc090864502ca)) (q (w 0x236401e8109004e 0xf41b4803d004e 0x2c7c3778b3e804f 0x1be11e86eb0c9e) (w 0x159c3278a710c79 0x9e01e802700de 0x18f2037c64b1991 0xf4013806f01e2))) (q (q (w 0xf61d48e46804f 0x12ac2538f7f1255 0x1e24513830280df 0x263c6ee8b491cda) (w 0x40410a8431028e 0x281c4d285a701be 0x9c69e88f513ba 0x26ec06889eb09ce)) (q (w 0x2c8c447900881bf 0x85406f8b1b1086 0x27fc03988f513d6 0xea41b98d3d01a2) (w 0x260450789dd1426 0x37e46880271376 0x37a001c0031405 0xf44ee40df8dd6))))) (q (q (q (q (w 0x4264ff80f1804e 0x300a06fc15f01bd 0x16cc1948ab50556 0x2e046b4410f8b7a) (w 0x20143438b23011e 0x51c3dd892b00de 0x35bc60841218aa6 0x2ddc0188ee90242)) (q (w 0x2d242d7891311ea 0x229c69484310582 0x26944dd858509ce 0x27fc7ae85bd140e) (w 0x37c10f8967028e 0xdcc03989dd11a2 0x3c450780271426 0x9c50983730002))) (q (q (w 0x266c51e40f18dd6 0x486805842d0922 0x388473688a32025 0x4ec5958069157e) (w 0x87c08082c10b4e 0x1ba09dc43109ce 0x1be5c687bb0d0e 0x34a445389130b5e)) (q (w 0x149450389a5085a 0x1bec21885ef00e6 0x16cc037413d9426 0x50448983e30b5e) (w 0x281c4d2813b027a 0x17bc0398525043e 0x9c4ee843109ce 0x3042037ca130df6)))) (q (q (q (w 0x87c4d2806f010e 0x139c2f78073066e 0x9c4ee8a0f0862 0x15a400086eb1376) (w 0x9c4ee80f10212 0x15a037c0df11a2 0x1bc0d1405784ea 0x1d8c1fb406f9c8e)) (q (w 0x11147e3887880e7 0x9c06885850306 0x164c723898100de 0x1bc44e6806f00da) (w 0x1f042328070810f 0x32dc2168b850dfe 0x19c2188a07134a 0x504080888f02f2))) (q (q (w 0x244c2da88d10416 0x1c601389dd010e 0x23d44c08d3d1c8d 0x2c8c424883700e2) (w 0xa44410881d144e 0x244c2da88d113fe 0x9c4dd89dd010e 0x1c601389dd007a)) (q (w 0x1c6038807f00dd 0x1c6038811513d5 0x1b1c3678b9b1f0d 0x1cb4631407f8942) (w 0xb040a3896700de 0x277446889bb00e2 0x284a043ce47004e 0x34c5bb40d187fe))))))))) (q (q (q (q (q (q (q (q (w 0x1bac06840df80c2 0x21e037808711ea 0x27fa010c02101a5 0xb6c0544087810e) (w 0x1eec2c681dd03be 0x269421680fb1c86 0x482054c5b5140e 0x1ddc0548d4d1c86)) (q (w 0x1ac0cb87a3106e 0x20c42a58821144e 0x22045128a232016 0x21c48981410b6a) (w 0x281c4d289ff0862 0x87c01389bb13ba 0xf4468807113d6 0x259a01ec02713ba))) (q (q (w 0x26ec16081471c72 0x9c4ee83a913fe 0x21e03888d1007a 0x23d457781631d65) (w 0x1d140138373010e 0x259a043c06f007a 0x2a7c52d8fab02e2 0x244c0a082c111ea)) (q (w 0x1c403788d1010e 0xea44ff803d1376 0x1bac01389dd1426 0x1c61b180ac807b) (w 0xdca043c51506e5 0xf4037802700da 0x1b6527803d9c8e 0x1be33c867b0145)))) (q (q (q (w 0x28e088823502ad 0xf202cc11300b1 0x2b64b380a986aa 0x18bc2eb8bb70d65) (w 0x943b389ff067a 0x1edc4fb87ed10a6 0x32dc377824b1cda 0x2bdc431883f0656)) (q (w 0x1f9c3f48a290f9a 0xfdc3f087e30fca 0x86450389a505f2 0x16bc03689670722) (w 0x13a401389dd0b66 0x1943ac40259376 0x32dc0d78e6d0192 0x1fa43be883f0236))) (q (q (w 0xfdc07e810b0fce 0x2a2c50782f9004a 0x9c4ee8a07134a 0x149403683910432) (w 0x9672389bb09d2 0x2dc0fd83091dd1 0x392a032c22b0156 0x4b44e689ff08e2)) (q (w 0x332a05bc02713ba 0x108428740c98456 0x25412b84cf006e 0x32201bc309064e) (w 0x2dc2f780371dd2 0x16437d80850456 0x94455801d00ca 0x4b44e685bd0352))))) (q (q (q (q (w 0x9c4ee89bb00da 0x27406a4095807a 0x21e47e88fe90612 0x6640cd853b0552) (w 0x5540fd81f70162 0x27628d80850456 0x103c0858f8d08d1 0x32dc736853b0eb2)) (q (w 0x1fa43e68af7107e 0x5342a087e30fca 0x2741e181a707e6 0x2544d380d70a36) (w 0x283c273806500b2 0x6a42de8a07134a 0xf400e83910432 0x4b44e680251156))) (q (q (w 0x27744dd806d12ce 0x767238a8b004e 0x9440c6859b0375 0x1bbc10887a70656) (w 0xbdc3af87b90216 0xf3c3ca83c9078a 0x3efc4a983f71d26 0x1fac3e8879d144e)) (q (w 0x17144218839106e 0x961c8821909ce 0x74012804b141d 0x259c0e98a07134a) (w 0x9c4ee89bb00da 0x305a00ec03d06aa 0x1dc05640258e5a 0x2774036801d1226)))) (q (q (q (w 0x17c7d2401d804e 0xbe425188ab10f2 0x26947df83f70f82 0x27fa025c223140e) (w 0x12a443c8767017e 0x20fc2e387bb0946 0x26943f287e915ee 0x283c27385bd140e)) (q (w 0x386202cc5b30b5e 0x2423880b90d42 0x1bc43c851317b2 0x3fe414680a31cbe) (w 0x12c1c38a1d03a2 0x88c2de83ed00b2 0x43438385b30b5e 0x26ec179891315de))) (q (q (w 0x1bec4ee8a0f00da 0x23d40138373023e 0x29d2025c03d003a 0x12c77483e91cbe) (w 0x88c1b986fb023e 0x1b44dd82f31226 0x23d401389dd141e 0x259c723803d003a)) (q (w 0x47c04980c68097 0x88c1b9805f0062 0x1667238031810a 0x283c4dd82f31226) (w 0x16f400e88f513ba 0x22ac0368027007a 0x1b44b3804b0442 0x1d7c00b806e8097)))))) (q (q (q (q (q (w 0x287476d81d11ff2 0xb847c18387071e 0x88c50389a51156 0x283c03682f31226) (w 0x27744dd83cf1d26 0x9c1b9811f0df6 0xc401e801d11ea 0x259c17989130b7a)) (q (w 0x2774507806d1376 0xf400e88f5004e 0x20dc5138e470096 0x26ec50784e70b8a) (w 0x16445540318096 0xbcc48980310442 0x26ec036803d12ce 0x23d42de802713ba))) (q (q (w 0xf41aa8a0f003a 0xffc21989128063 0x12e4ee8c95070e 0x391a02cc08501a5) (w 0xc400e88f50096 0x12e0368967004e 0xf402c83630ad1 0xc400e88f513ba)) (q (w 0x244c11088ab004e 0x2a4036804b041e 0x244a000c5930002 0x27342b780771c1e) (w 0x27ac01389dd025a 0x391a00ec03d0002 0x23d400e80318e5e 0x44f5896700da)))) (q (q (q (w 0x15bc01885ce803b 0x44f5801d046e 0x1102000c593007a 0xd54000401d8d36) (w 0x51c1604001807a 0x1fac59180dc8063 0xd5c000403d9086 0x1661b480008097)) (q (w 0xf609d803d1821 0x202fc35712b9 0x9c18d4065902a 0x51c160898280db) (w 0x24b41b28ae70dd6 0x1b40008059002a 0x1660328b9500ca 0x139c4d48a0b0079))) (q (q (w 0xd4c57186eb0c3a 0x42e6813715ce 0xf6032806d00b2 0x16401e83590001) (w 0x16637588f6807b 0xd3a01ec065007a 0x236201ec03d00ca 0xf601e800100ca)) (q (w 0x401381310635 0x234c1b3898280db 0xf0c6f48b6480df 0x4040008147145e) (w 0x25a4616895080ef 0x1de00085b500ee 0x1dc4c7836512a1 0xaec46b40778002))))) (q (q (q (q (w 0xf0c3f488431bd2 0x223c56e87911646 0x2162d985af0722 0x2564049c72b1435) (w 0x2144c7409592d2 0x154c0008077012a 0x286c4e54077800a 0x42a980771682)) (q (w 0x1be4fd806e80ef 0x1dc52a864f0a91 0x1de2a984590002 0x85410c8a5500dd) (w 0xf422c800100ee 0x1bac025806d0aa6 0x15c44fd805880df 0xf400086f111ca))) (q (q (w 0x205c40f403d80de 0x17c0a386eb145e 0x9c0c989d10202 0x23a407981f90002) (w 0x4013803d0482 0x1665238170807b 0x1d341b2896f12a2 0x154c009856d004e)) (q (w 0xf42de881f00da 0x41ab86eb0002 0x9c09888d88027 0x187a02fc5bd0002) (w 0x84c4b08147102e 0x173a037c001002a 0x224c3ee82310ada 0xb046538147082e)))) (q (q (q (w 0x1d0401381010722 0x359c30f40778002 0x1bc03b8957028e 0x84c2de881f0e82) (w 0x401e801300be 0xc44b2405f8dd6 0x17c4fe89db1372 0x4c0008015004e)) (q (w 0x16445b40138096 0xc63a0856d06d2 0x207c01883690589 0x1bac01385bd0002) (w 0x40508013007a 0x2009c04b007a 0x4e009803d04d2 0x15b40b8864514e1))) (q (q (w 0xc61ab88db1122 0x1d040188a1b11c5 0x9c2de881f1122 0x1bac009803d0002) (w 0xc609889de8027 0x41b288151305 0x5440a8a00807b 0x16617f82988097)) (q (w 0x3bc39384b30045 0x300c77482bf05fe 0x17e1128363077e 0x3431884af0a75) (w 0x9ec18484cf0526 0x1b4c381805f0132 0x17e11283630166 0x3bc01184b305dd))))))) (q (q (q (q (q (q (w 0x3ba420082a905fe 0x89414a80ab044a 0xbc01b80bc8047 0x36240e581730a7a) (w 0x8c37b8631044a 0x1ac1b188ad00be 0x2d2448a826300c2 0x25a40a382f31e7e)) (q (w 0x87c1f68177002a 0x26f4273861d0862 0x9c018803d0096 0x4032881f0026) (w 0x32011c00106ae 0x24c000402f89e6 0x9bc36b87f4806f 0x2a3c2b884190912))) (q (q (w 0x15c4327815d00f2 0x40098023006e 0x8e27383e28027 0x400980650329) (w 0x154c40a89ce8027 0x4c01380010062 0x4c40a8a108027 0x4e00087350002)) (q (w 0x72a018c21d075d 0x2bea01bc08300f2 0x4a025c5a509c2 0x1bac01e40138dd6) (w 0x961e18024807b 0x87c0128f2115b9 0x544f18a0100bf 0x5603680130002)))) (q (q (q (w 0x22b2037c18b0681 0x1ae030806b01a6 0x28a4513806f1959 0xd8c035817f0f12) (w 0x16d457a406b828e 0x23dc10f806b122a 0x10c40098065103e 0x51c00080150582)) (q (w 0x273a00ac03d00da 0x9c22c80151532 0x4009864b02ee 0x174c02f89b0802b) (w 0x4c3258cf70c92 0x17e0368001007a 0x1b400980251d09 0x3040bf4025843e))) (q (q (w 0x2bd402382d30f86 0x3e243c4838f0712 0xf2c5ad80430296 0x3974256890502b2) (w 0x87c012810501f2 0x5402f89cf1382 0x51c01e80130d4a 0x25a200ac6eb00da)) (q (w 0x563758015159e 0x9c0b88d710021 0x116400080130c96 0x542de800111b2) (w 0x4c3258d708023 0x15dc53840258002 0x192c5588025135a 0x4400a80010026))))) (q (q (q (q (w 0x10400040118dd6 0x5400889590026 0x1b2008c00106ae 0x21ba008c0110a22) (w 0x4c00080110d4a 0xda40328ae68023 0x637280010022 0x239a008c7c91401)) (q (w 0x72a009c8f7009a 0xac4ef40159d06 0x9e01589d0804b 0x25a201ec5010761) (w 0xac4e94041847e 0x36cc34d8c9e808f 0x15e1b1805680bf 0x72a017c4ff005d))) (q (q (w 0x145c7e88a5902ce 0x1ae13689d680cb 0x8940fa802f1165 0x26ba036c08906c6) (w 0xd8c006406f814e 0x191c6dc405f80be 0x216370804680ef 0x26145fc841b0395)) (q (w 0x24e2b5864d006e 0xf4418b8ac70485 0x15ac049849d001a 0x1ce415083d709f6) (w 0x24e029864d0eae 0x36d2046c5530119 0x1ce41d584f505be 0x26600080ea812b)))) (q (q (q (w 0x27600083b90e2d 0x3f44154800107f9 0x11741ef838504c2 0x1f2050c0010bae) (w 0x197476284711c22 0x18cc008807d8002 0x9429f809911a6 0x102051c053137a)) (q (w 0x14fc05180418696 0x3fd2051c001004a 0x191c5748de10da2 0x21dc2e087db137a) (w 0x1d44508861b0dea 0x16f41f686f30146 0x96c04c88d3004a 0x2445c040a78002))) (q (q (w 0x16144138dab0a52 0x13c7d38305096a 0x29c00885d70c5e 0x87c2de86f304b6) (w 0x940a380a30a7e 0x104000809911a6 0x24600080250a7e 0x26f404a86330021)) (q (w 0x2444f680530c82 0x26446980250a7e 0x4c02b89bc8147 0x340c0738743122a) (w 0x1fac3ed8b23144e 0x186c37a887710da 0x14fc4f68a0b1352 0x9e45f082988027)))))) (q (q (q (q (q (w 0xaf449b834700af 0xc1425a86831b56 0x442eb862f009e 0x96c0518a110026) (w 0x14fc048809911a6 0x14fc0208001004a 0xf72009c001004a 0x4c3d540258002)) (q (w 0xac46140138002 0x264009804d0123 0x24dc3868d548147 0x2332053c001063e) (w 0x131417a8a9b0fe2 0xd2a054d0230982 0x15ac29a40ad8002 0x17d469586ae8163))) (q (q (w 0x3ba404487290d0e 0x340c6928907113e 0x21b442388770fb6 0x186c37a887310c6) (w 0x1a2a059c04d13b6 0x274405980b787ba 0x19ec36886d70162 0x1dc48c8ae90cbe)) (q (w 0x1bc02984190c8e 0x28c12d85250bb6 0x4009804d0056 0x340c44b890680a7) (w 0xeb439987db111a 0x1b441c1871710ee 0x190452f8df90022 0x134015825b0cda)))) (q (q (q (w 0x405180530026 0xee4203875c8023 0x2a2037c0010a5e 0x162c03788e71fba) (w 0xb5410f85850b8a 0x1bcc29285bd09ce 0x189c22c804d131a 0x20fc40188770fd6)) (q (w 0x3654439886310ea 0x3413f889e80ef 0x5b41c3801f1322 0x1dc4e88a9f0e5e) (w 0x14942ed8d03120e 0x21dc3ed87eb04b6 0x402689db1b2a 0x14940298011016e))) (q (q (w 0x1ac05180130132 0xac02080010056 0x1943d640118002 0x449b8c270a5e) (w 0x145c21280148027 0x7e0678244802b 0x72c28b85331af1 0x10600081190256)) (q (w 0x284c026c0010585 0x13446840538022 0x1de008806b8132 0x40268437141d) (w 0x2a609581b28147 0x11bc455806100b1 0xaa409f820704e2 0x34b420785e11226))))) (q (q (q (q (w 0x4c1d2809d024e 0x8f44dd852f0f5a 0x1a94056804d12ce 0x4e000825b126e) (w 0x1f8477b81ad1821 0x1f645148791107e 0x16609f83cb1a06 0x62417183251949)) (q (w 0x1ca42f08c41134e 0x3ba463f8a591a02 0x96c28b867b0552 0x437d804d047a) (w 0xc7402c891304a6 0x24dc0568967066a 0x6fc00988f504b6 0x28c4dd84e70df6))) (q (q (w 0x13411e8981043e 0xb8c00f40b18002 0x154666809b0d46 0x67c774872903e2) (w 0x9346968ca50cf2 0x244c0208c4102ce 0x2c409589a700b2 0x26449b801311ea)) (q (w 0x2b44b3825b0a2e 0x1a944c0821f0b7a 0x28c0df86fb09ce 0x1344dd805300ee) (w 0x4e0008011047a 0x332c1898055003d 0x294620850f194a 0x32c63f8a59092e)))) (q (q (q (w 0x13411e80110132 0xcc4774872905da 0x3ba4680872905c6 0x1ccc47a80591226) (w 0x26ec00983b9076e 0x8f42de80ad12ce 0x260403b80a30d4a 0x14c02680110df6)) (q (w 0x9644d340138002 0x25dc5ab80a70552 0x175c317804f08e2 0x14c28b80110026) (w 0xf74000804d04b6 0x180c4f540138002 0x4e008804d0026 0x25f403f83a70615))) (q (q (w 0x45c33686410e5a 0x3404399401f8002 0x146419a8faf10f2 0x1bec29b86db0dae) (w 0x169c06140538002 0x51c6ee83610f22 0x3d41458077843e 0x16bc2da891300a6)) (q (w 0x269450380230b66 0x96c03788f5043e 0x26ec00f8a0f09ce 0xcd2011c001022e) (w 0xca439982a9063a 0x1bfc489807701ea 0x248c0a382f3085a 0x175c019862f12ce)))))))) (q (q (q (q (w 0x283c273802313fe 0x161403788f5003e 0x269450385bd043e 0x26446881171376) (w 0x96c509801313ba 0x7e00080111302 0x351c3f087890be1 0x27fc0df84310ee6)) (q (w 0xb344b38ed7028e 0x1ccc1a588f5141e 0x27ac54f871b14b6 0x26ec4d28a07003e) (w 0x277404c88d1022e 0x444c08a130026 0x416180250002 0x4404c807a8023))) (q (q (w 0x13c06685e88027 0x96c00887070c5e 0x1b7c008401f8002 0xb5c18688b28047) (w 0x4118852f0afe 0x14e00080a88067 0x1dbc1bc836300c9 0x14bc009813f1226)) (q (w 0x1440c4406f8002 0x8cc10080d7134e 0x1840338b77000e 0x14940bf817b0036) (w 0x26ec0098337000a 0xc2c0508517022e 0x8c47a852f074a 0x3a6a03dc00104b6)))) (w 0x356c17489ab04ce 0x215c19b800516e6 0x7f843e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,8449622212786879889528),(2,1491011),(3,207993875794555023565875363844),(5,819742003801809029),(6,14631420108),(8,15369674876),(9,136354811519000),(10,69823915659921624908685458),(12,132506252312766),(13,1261025489527685125),(14,1044962121036144806),(15,8855477612803757088957),(16,614091105309676972557319938168),(17,15369674873),(18,193),(19,123153423269974),(20,8449410521610939695156),(21,1761401),(23,119860794826897),(24,257520847574292604987415642129),(25,72543851171092000291397777),(26,1153060607123234868),(27,13490077833),(29,232759023920552554471440326663),(30,132506252427473),(31,10330505474288394600455),(32,118211795787925),(33,2398346975798601441305),(34,9961593105865477586959),(35,125352446558294),(36,614066016482934738857478037526),(37,309516445471670216691156254728),(38,249),(39,129757876101284),(40,596756317871772051449750544436),(41,1031443076353794181),(43,8560329705971780976775),(44,279803768023138995860712693785),(45,136347495432244),(47,574474001553731012625956069533),(49,812153048819403040221221740617),(50,567042432382932489922124349586),(53,983064),(54,76472417308911642382336145),(55,5030634338023486050673675402141719),(56,1085491219549905053),(57,279807093712908628154850344992),(58,1736825),(59,10323037385189537927884459151956447897041645019156),(61,46528010486810079037683864704215384086),(62,132506655170773),(63,32156604562482535419772008994094981701403179999257),(64,8052809881137044397161287738605572),(66,15301812310),(67,76473708761177074855125112),(70,684615321202122776),(71,15973638334),(72,83571004588056),(73,76171219006820389286912152),(74,1085495069049135329),(75,10810269444492654731308),(76,153),(78,139105000063133),(79,139102651064521),(80,1085494519158989013),(86,183),(87,12987016787980898770969),(93,139103321989175),(98,20771337609743961784390301034488209425),(108,12987070831176628543513),(109,28412155085388391460806675),(111,5030634334698386401216854006898697),(112,794789545334485120562950823961),(113,39881383628532441987002146744643420212),(114,1153058959668330695),(116,4612122911576070422557),(117,1253428),(118,465547487504681314626225060976029596196889),(129,9150287705672744869909),(135,191583867708793504547205279085867705800543307397808174),(139,9150616501986083668020),(140,117107988783156),(142,8215069157966257656968425051930630),(145,117108257234996),(146,6936777502618954014772),(148,116556286443604),(149,117107988668468),(151,35727302755264309595912663932559482932),(153,1117003217701371920),(162,41210124707816125652313339872011583513),(164,118211795402823),(168,3579051196402100281349),(174,7969952817074611994737),(176,240180014953576495066407682068),(184,9335079445721493610551),(195,1540284404982276118),(208,864796144030818462),(211,2398355985748178763798),(214,11806335077677747380245),(216,1071984270166794375),(218,29233155004771096251301176074476658079882593640454),(220,85839452097665674579779596),(222,67297846542059583574449078414430363654),(223,1117019159009239113),(224,1013427027636887699),(225,8892362084951331479604),(229,9798992004),(241,140753596367067),(243,4219177004745284363123610434470021),(248,126457260597391),(256,8892362064610836152372),(260,1139537714687434953),(262,2150098845719558013830939430526982),(267,9150296712871999447073),(278,9150287705672744706081),(279,10367633169960086642720),(281,8449568138800999235717),(291,1315106070263537668),(292,136351656353846),(295,1315079681447600132),(297,16980476092),(301,15369281588),(306,11843201538727830822919),(309,239480747976776573400703100599740962307555846994993174),(314,123709689569481),(317,7674624744820420255880),(324,4611978784842451255318),(325,136347495350324),(327,33853944789819433645621292),(333,307041168527758110209454997532),(336,132506655137951),(337,11806208971389683359769),(338,4868352777064750424823605132066951),(339,1139536614906912820),(340,12483674284),(346,277331515718263861816842534956),(348,126034501461787381667758092),(357,139104395993306),(359,279805884528803071295477833760),(363,6420183096313271951412),(373,309519165554746330809706455065),(382,239478005787934450217542915456459301486157282133819396),(385,983027758150590121552694681609),(386,1044961022799544372),(389,16174760113),(390,131951194415241),(391,574473698178451860763951825030),(392,136353669947512),(399,12013690932),(404,8855477610052696006815),(406,12013838388),(407,16644735101),(408,12684795956),(409,968389382096068758),(410,846774597487591476),(413,41210855092472251018873273622220497016),(418,16643711061),(419,594281345004146896826260308020),(429,1013427027905683604),(432,29319845686869884097708052),(433,120410818732189),(438,1396149423549374486),(441,1139547059529613432),(442,8892375604549931081892),(443,9298023808193461977243),(444,1085493417432309812),(445,72543482222695878927466628),(461,14020088508101261893661),(464,125352446558295),(466,842263300809064500),(467,139100906020916),(474,103915459944500),(475,139100905906228),(476,139100905775156),(494,1581108),(496,41210936202299393645939746277921276036),(501,2292174755704676234238833057022001),(509,132506251927697),(513,26296534901072136656592904),(517,31240857634348440055852013311651984294608388538372),(518,4103507276490550193379988303330092996650025004),(527,12987016787981033013279),(529,626473225675147114010138353716),(532,125358620745815),(534,3579060206902842753046),(535,1612350795918467145),(539,139104396025908),(567,257515709381282286892631638024),(568,127008962683013),(573,117112150016204),(611,125732454690528032190963780),(646,136354743910424),(662,1013428127953821748),(663,117108525670452),(681,8322211925),(733,12913148744694349021214),(748,15436906723),(763,3800358072195683131399),(769,15101255893),(773,10330469445491778330632),(796,69122147955566191652788911287486849046),(801,3210026233039891406868),(820,13429734148748914294828),(833,1135039063399170220),(841,279807698323392388059114111008),(849,1080995317645164718),(895,3579078225696647258134),(909,139103321694260),(910,2150175606465101724096830399414301),(911,1020090702294815356998461366294),(921,139100905914420),(939,132506655138011),(943,1823994134176776196),(946,120411020501140),(947,99136086636478846428848196),(948,4169401060404111065105),(950,1044962122311327951),(951,968361341596360756),(953,3837386685925652897799),(954,1080932088410931287),(957,3350799),(960,76473708644076886600646708),(966,3449113),(968,3514649),(974,3547421),(975,3383583),(976,139104395452468),(982,968391031027638324),(986,8855450582408221589624),(988,1783483730447679532),(990,1819512527466643500),(991,1842030525603495980),(992,14942340130748496445506),(1005,3547447),(1013,3547457),(1022,968391031363182644),(1024,3481929),(1028,3318111),(1036,29319845686888028522807328),(1039,138555176222816),(1046,262472003637517751443241058334),(1055,3514721),(1058,3416421),(1059,3383655),(1067,12987070831176427577376),(1073,3481969),(1074,72543150154257864512987270),(1077,1135012671898640540),(1080,1022608598670675382811293573145),(1084,1117012568181407864),(1087,3416445),(1107,279805582297442755326731616278),(1134,783720903834050612),(1135,70126220906302428560302216),(1152,10330505465492771381255),(1163,138554573168781),(1171,1040449725517127830),(1177,8560320698774203703348),(1179,959370085729984564),(1182,84628017399257081986621460),(1185,9335079439120800653364),(1189,1013430326977044532),(1193,11806353092076257116189),(1205,29319845718411576177057817),(1235,1116972980930379896),(1260,14362001472),(1272,981902929958609095),(1290,11806208974138932191261),(1297,3579060201952221798408),(1299,3383639),(1300,3383607),(1302,154485544902678),(1345,29961965646353113902888719171839629873414008258626),(1349,2072817),(1359,16980385980),(1360,11474167580812160262173),(1370,262470492037476332793191841836),(1378,8560262140434176327816),(1386,139102919475354),(1403,3449161),(1408,263407994123709836569747424195309331632810708187529220),(1411,9335097462319832735908),(1414,17181663422),(1416,2810167),(1421,12987016787981905764384),(1425,3547417),(1427,12987016787982039588881),(1432,34154847921516098097430545),(1450,29319845686869884097691656),(1453,1860034479222349855),(1455,154487222747158),(1459,15973703870),(1460,10330505479785952755729),(1463,19647258394216945212899348),(1464,19647332181193240051105812),(1465,11437274089914821238809),(1467,9150485859658302169097),(1470,76473413554725100480798930),(1492,8080520668986331078804),(1501,11806479192864883712025),(1513,123314344747336099095494722),(1514,123709488275606),(1515,2292152473388247490218666768932886),(1539,14942159953224739758086),(1542,13208364209366677250121),(1544,106389641527147772022104089),(1547,17181941950),(1568,9150553421901131186296),(1578,130869688240410236721250326),(1584,16980517102),(1591,168797668150216573936684183442075429158916),(1614,168797668150216573936684183444274720972806),(1616,9150287690829337731133),(1618,118211795796118),(1622,227053312335894),(1625,74960927893929633567187064),(1627,12986944719391476154397),(1628,65289927304997658451706002),(1635,4827787959666002072814074915397640),(1644,176475777458198),(1652,118211661054084),(1655,15680241429891399680048),(1665,1396151622303997977),(1666,1067478469435760772),(1667,1396172513696210991),(1682,111225344855152483302383633),(1683,34156139369260889183625233),(1686,1139548160047677613),(1699,227054990180374),(1702,4612122917624860639254),(1709,11806208974138932191257),(1716,10330613566177009647636),(1729,1153016073345556630),(1744,1080994217999245484),(1745,127005338362001),(1767,136354743689336),(1776,1396163717401862169),(1781,1860034479021023257),(1782,11806353092075787255839),(1797,138555109965944),(1810,131957302001805),(1816,138555109081189),(1822,124808865546388),(1828,30830043577577798159613956),(1833,11806425167262682431505),(1835,116558434082840),(1841,116010960257179),(1857,1040449725516734599),(1901,14905446628856175190060),(1908,12819202207),(1915,10330469431197724491796),(1944,1139538264443338925),(1948,9150598490336890331256),(1951,31435871731111196889497625),(1957,14905446628856040898589),(1958,31133049917338538226163732),(1966,34155954870289456265691158),(1969,13208377720715449131055),(1974,136354743648341),(1978,1000352269977598010409147957277),(1979,19647332212716788175257620),(1997,9150666049822886010953),(2024,1031444175731146949),(2030,12987016787980898795549),(2039,1080994217999040589),(2044,626473226597592412882832957588),(2053,3468379739159299039239),(2057,8276094662233603991441753449431069),(2065,435580207154399965940830382033066233430045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720983 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xd8c4d3805110f1 0x1fc489876f0386 0x2c8c51487e91086 0xa2403d87890f22) (w 0x14bc1d2830b00de 0x145c4dd8a0711ea 0xdd405089ff022e 0x44011825b0c82)) (q (w 0x1460008013043e 0x3b6c0fe82b10371 0x1e744a98bbb0786 0xe642d4821f0fd6) (w 0xcd41bb81fc80df 0x179c15586d91dd2 0x215c385865f0cd2 0x1040378843110e))) (q (q (w 0x4740f8837910a2 0x4fc0a185571226 0x1c1c2ed81350272 0x26ec5038337000a) (w 0x190405081170a2e 0x4c10f83ed04b6 0x1441cc85a90352 0x40088023141e)) (q (w 0x1be5508b728083 0x269c140886b126d 0x70c620855700ba 0x1c1c131806f1226) (w 0x28428b8013066e 0x6a41f6802304b6 0x17600080110732 0x1845bb83170401)))) (q (q (q (w 0x1040bf406f8002 0x14402e806f043e 0x4c0118117141e 0xf2414740418002) (w 0x1c2c4a98857078a 0x8bc43f87e91086 0x1043c587911646 0x87c02885a90732)) (q (w 0x4c4dd80110bb6 0x40118a0f022e 0x401189eb00b6 0x360c11281448083) (w 0x1b5419a8029070e 0x244c652842b01ca 0x4c12d8135027e 0x4438383ed0ea2))) (q (q (w 0x1040df852f0d4a 0x401181171376 0x20fc2068c108053 0x1f5c3ec839710c6) (w 0xcdc0028d030086 0x7ea021c21f09ce 0x89462080ab01c6 0x35c4d380431226)) (q (w 0x19c5bb80070466 0x5fc0bd801b00c2 0x1a9419b80050a4a 0xa2408b89bb037e) (w 0x4c10f88f50052 0x27fc00889eb0082 0x192021c0010046 0x1fc48987ad0ede))))) (q (q (q (q (w 0x2c8c51487e91086 0xa2402187890f22 0x281c4ff81e30052 0x27ac10f81171376) (w 0x1c1c1f687510026 0x14bc02086a50022 0xa6000802311ea 0x1a0c00a81a11619)) (q (w 0xc1425a89371fa2 0x18bc027876d003e 0x96c00887070bae 0x17dc0da40158002) (w 0xf2442187eb1646 0x27fc01482eb01b2 0xfb410f8751002a 0x281c19b80050e0e))) (q (q (w 0x139c00886a50026 0x27ac08b89bb0082 0x8c02d80010046 0x310402440158002) (w 0x441cc8bd5026a 0x14b447a855900a6 0x401189dd002a 0x56000802300b6)) (q (w 0x36c8058069000d 0x142da8a230c86 0xa6000821f066e 0x244c06f8b5f02fd) (w 0x23d429787650052 0x5dc29f85850a4a 0x27ac4dd8147043e 0x8bc55a40298002)))) (q (q (q (w 0x99c037817f0096 0xcdc0028f3f04c6 0x10b46a68289140e 0x26ec2188147043e) (w 0xbf4159870a8083 0x210c41c87eb10fe 0x119407b80d901d2 0x140bf801b1ad2)) (q (w 0x51c10f8289066e 0xad2021c3990b52 0x21fc421870b10ae 0x10c3c58b23045e) (w 0xa42d483990082 0x283c03e89ff0862 0x281c19b80050bb6 0x87c008842d1a9a))) (q (q (w 0x26ec0098015028e 0x401189eb022e 0x20dc42b8a828053 0x10c44538d470ff6) (w 0xcdc00281bf13fe 0x269a020c4e7140e 0x1a0c49b82bd00ae 0x11c400f8305096a)) (q (w 0x1042eb862f009e 0x176c10f80290d4a 0x96c00887070a4a 0x45c00a81471376) (w 0x401189eb0026 0xa6000802300b6 0x22ac1e58a2d16d1 0x26ec03883fb1226)))))) (q (q (q (q (q (w 0xf0c00c4041828e 0x10465081a68033 0x2ea40104041828e 0x86000852f126e) (w 0xed419f8b1101d9 0x7fc10b822d0042 0x2da445581770082 0x51c4dd8cad0f12)) (q (w 0x45c00a80110002 0x96c1ba80190026 0x401180290c82 0x6404a89fe8033) (w 0x6601480230c82 0x1ee46f08b110605 0x69c3c4839702fe 0xa2419b8005195a))) (q (q (w 0x13ac2374021828e 0xb5c20788ab16ee 0x245c36c8cb30bd6 0x4438381d1066a) (w 0x14bc50781171376 0x3ce401940418002 0x1041c381450067 0xf2c48983630452)) (q (w 0x23d429780030042 0x51c503825b0022 0x10c479f82670052 0x283c0df80150026) (w 0x27fc08b89bb0032 0xae2001c0010046 0xbdc1cd8665035e 0x301c3d487bd048e)))) (q (q (q (w 0x18e443f8f4d01fe 0x3cfc13380030732 0x6fc4ff87730862 0x281c19b80050bb6) (w 0xa2450781171376 0x51c00880230032 0xe0008013002a 0x13ac17c868719dd)) (q (w 0x5fc455860f0f1e 0xa64030830d00aa 0x24dc15e834704f2 0xc1432f84b50d06) (w 0x175c317804f003e 0x96c00887070006 0x4c08b81471376 0x8c00c8a0f002a))) (q (q (w 0xd8c01940038002 0x86c10b822d1156 0x8c0bb80190006 0x8c02d80290026) (w 0x4011828b0002 0x395c4684003809a 0x46000800301d6 0xc42009c00300e9)) (q (w 0x10dc50940158006 0x4c0008a0f002a 0x1b5c09283e0802b 0x43b780030db2) (w 0x98c09982988033 0x2dc40b082f105f2 0x7e10f813f0796 0x8600086fb0845))))) (q (q (q (q (w 0x20fc01c841f18dd 0x340c49987d90396 0x41c19a86d9063e 0x84489801f01ea) (w 0xee438b8d2d0cf2 0x154c50989dd0df6 0x27342d085970b3e 0x191c12d8a070006)) (q (w 0x40128981043e 0x2c1c79880208047 0x284c4ee83b90032 0x96c00189cd0aa6) (w 0x244c37480198002 0x27340bb85bd003e 0x191c12d86a50006 0xa600080251302))) (q (q (w 0xaa417f82710531 0x3cc401b88ab0396 0x1b6418f87691266 0xee448983350796) (w 0x1a942de8a130032 0x412d83a50c8e 0x8c01480f50dd2 0x260400189cd02ee)) (q (w 0x444b38015004a 0x17a200cc013000a 0x96c36c86db0666 0x1b72011c0010c8e) (w 0xa6000893319d2 0xb9c17184750531 0x27c47748b670d46 0x155c33d8679087e)))) (q (q (q (w 0xa436b833b0aa2 0x1bec323825b0046 0x154c4ee8a130412 0x8e0008003139a) (w 0x1364244854d0905 0x31041b08083083a 0x7f2014c647026a 0xe9c7318ee9016a)) (q (w 0x4bc1bd83b70e66 0xa4011800f0012 0x96c2a98a1313ba 0x23d42d181770206) (w 0x1ba40008003139a 0x64081801f1226 0x191c0128981043e 0x2734008817704b6))) (q (q (w 0x1a9400989670006 0x2f4a007c001002a 0x76c20f80450ef6 0x1e24591879f1086) (w 0x4fc10f817b02c2 0xc7c65c40198796 0x6407a83350db6 0x2cc42de81770b0e)) (q (w 0x37b417a83cb027e 0x2604503800501c2 0x3c4dd89671226 0x154c4ee8011002a) (w 0x40098003139a 0xbd414d836f17ae 0xf2c6ad8ded05ee 0x14489813f01c2))))))) (q (q (q (q (q (q (w 0x259c5038003139a 0x96c00a800f1376 0xee40d480111302 0x6600080131426) (w 0x94c33d86790041 0xc4e6855313ba 0x640008a130772 0x1fac7ba40198026)) (q (w 0x19c09c88430ebe 0x5445aa83611822 0x6447a81030b46 0x5dc0028981043e) (w 0x281c00189cd0022 0x3c4dd84e712ce 0x41ee80150026 0xc00989cd0dd2))) (q (q (w 0x4297400f809a 0x5600081188027 0x4aa00cc0010661 0x4127401f8002) (w 0x8e000832c8043 0x1cca014c0010771 0x43c040338002 0x106000829a8073)) (q (w 0x1ff2003c001000d 0x401a40438002 0x11600087a0806b 0xa9a024c00111b9) (w 0x44a1404b8002 0x146000852c809f 0x1eb2029c0011601 0x44a540558002)))) (q (q (q (w 0x16e000812280af 0x1c6a02ec00105ad 0x207c50940018002 0x19603a89cc80c3) (w 0x192013c02713d5 0xcba034c0030dc6 0x9c00080610006 0x3dda000c00f00d2)) (q (w 0x12c1e18913027e 0x182025c72f182e 0x3c02580618dd2 0xc032810311ea) (w 0x2ec030404b82ee 0x44000804b1302 0x194007802700d2 0xc03283450006))) (q (q (w 0x1341244001809a 0x2b4000800312b2 0x404c850c8003 0x3e0008dce8007) (w 0x4600a801f0395 0x234200ac0011c15 0x1dd4507401f811a 0x99c106893c8097)) (q (w 0x3cfc0d387730f12 0x51c2188619195a 0x5c404389ba80c3 0x1a600080ad12ce) (w 0x6d2001c04d0005 0xa47fc403f807e 0xe84023406f8002 0x1aa023c00113ee))))) (q (q (q (q (w 0x7a035c0990122 0x1b84023401f8132 0x7e00f806a80e3 0x1a1c207808f0a75) (w 0x211c57b8c0d0ece 0x1ae27387e10fca 0x52203dc6ed00c9 0x103c68284670016)) (q (w 0x23d44008055013a 0x244c68180590fae 0x139c37d896702ee 0x2a2c50780391376) (w 0xaf4187400b8002 0x3684004802d053a 0x15404e80231a0a 0x16ec2e240238002))) (q (q (w 0x6d459188431822 0x20242738f63085e 0xfa02cc21f1eea 0x21343ed8b231a0e) (w 0x17dc7ba8c0700b2 0x166c416403f843e 0x10bc60885c51fba 0x1f843f48847107e)) (q (w 0x74c01188f5007e 0x1854273821f0016 0x283c32880271376 0x2a2c30180390dba) (w 0x142f785d90a2e 0x1bec503801f008e 0x1c44ee89671426 0x8e023807b0002)))) (q (q (q (w 0x2d6c32187e10359 0x27aa01cc3cb12d6 0x244c47a803900d2 0xdcc3968045006a) (w 0x6c00340358a7e 0x2d6c321878901b6 0x87c0a385b50072 0x31bc1558fee800f)) (q (w 0x6c0c38f630082 0x289c423836d1ad2 0x21a442e87db1646 0x13b46938d2500e6) (w 0x274455865f05f2 0x281c47a801300da 0x3d7429f83730df6 0x1c4898147043e))) (q (q (w 0xd402586150ee6 0x8c2a98a13008e 0x1c4002801f12ce 0x138c03b40398002) (w 0x87c7ba9023180e 0x3f7407b8052807f 0x1e3441f8ef70036 0x1bfc01f87e50fd2)) (q (w 0x87c7ae87730072 0x51c2a98a07000a 0x284c01a804b0c2a 0x8c00f807112ce) (w 0x643da4039808e 0xd401c89eb153e 0x14fc1b98967003e 0x660388a130046)))))) (q (q (q (q (q (w 0xd60008225009d 0x1dc1e180f500d5 0xd447a8061007e 0x139c2d780311156) (w 0x244c022804b114e 0x27ac003821f085a 0x5c430c84310ee6 0x51c1b980191376)) (q (w 0x284c011853f0aa6 0x7c0388a0712ce 0x1b9c0008047000a 0x21200cc0ad008e) (w 0x9ec024401f8002 0x8e044802f1b46 0xbe006827511bd 0x7a018cda300b9))) (q (q (w 0x7e00080750852 0xd6c01b82a502b9 0x15ac00981c10eca 0xde3768128806b) (w 0x27dc3478c611c61 0x400f801913fe 0x79449388648073 0x12d40e780090016)) (q (w 0x2740148e251a0a 0x27fc37d804f00aa 0x4c28b80030032 0x26ec7cd8051004e) (w 0x7c01c89dd0086 0x7c4fb8e310002 0x315442140098002 0x4a2005c41f0b6e)))) (q (q (q (w 0x6400f80091eda 0x27c01b40098002 0x7c4ee801913ee 0x6ac005403f8002) (w 0x2c8c040400b8e3a 0xd8442180ff01ee 0xbd43dc800b1636 0x285415183950716)) (q (w 0x2e1e5813f09ce 0x240416780f71c91 0x1e345b98ef70036 0x2c3f087e51452) (w 0x25c729400b827e 0x79c2ee88ab0042 0x34287884515aa 0xaac15e8017005a))) (q (q (w 0x341425a84bd098e 0x197c712840f1b42 0x166c38b853b2046 0xcc37d89f70b4e) (w 0x3a0c00883ed0652 0x9c00589130a2e 0xfc4dd8f9b0c06 0x23d40bb822d1426)) (q (w 0xc01c8a0f0012 0x27fc0028a0712ce 0x400f89dd0032 0x5fc0338c06801b) (w 0x50c0de401786c2 0x2c6c4218b23002e 0x281c0028f75001a 0x2411688f512ce))))) (q (q (q (q (w 0x9c273800302ee 0xfc4dd89dd0c06 0x7c01c8a0f1426 0x166c031882c801b) (w 0x20fc65b8c110b8a 0x343f287e915ee 0x2c4898e830022 0x145c301802709ce)) (q (w 0x27fc4b38a07000a 0x8b447a8a0f0032 0xe47cd81770012 0xc509803f1376) (w 0xdc000801f13ba 0x400f801913ee 0x331a004c01f001e 0xf2c2da80070076))) (q (q (w 0x114718400b843e 0x18d4347800b1226 0x644ff89f7000a 0x24001801f12ce) (w 0x182a005c0010a4a 0x1c5ad87890076 0x21c441b40078b6a 0x10540878e3d164e)) (q (w 0xf0c1e4805f0946 0x1d441448d4d018a 0x16f450383ed1426 0x244c507821f028e) (w 0x360098525000e 0xca4154867f00bd 0x38940e7819103d2 0x1bec014806f013a)))) (q (q (q (w 0x4c01188ab001a 0x2c2de83ed06c6 0xc29280071226 0x18ec00289670012) (w 0x400c801f13fe 0x51c6f5871e801b 0x1f6c591826a801f 0x5e0a388430fd6)) (q (w 0x2dbc00dc2651939 0x1efc1f59023072a 0x5c2e2901309be 0x1bfc00783c9078a) (w 0x3e2d3821f028e 0x16cc811801b00ed 0x1bfc2d3800f0b7e 0x37aa007c21f028e))) (q (q (w 0x170c41b80170792 0xbd400b401b843e 0x8610f85c71032 0x842718cd92045) (w 0x16cc10f81470dfe 0x3fc20540238036 0x1f841328b6f144e 0x1f0481183eb1e96)) (q (w 0xf1400b80af0b8e 0x6c2d980230792 0x1bfc00a8707001e 0x281c4dd800d11ea) (w 0x283c10f81470032 0x259c00480030016 0x11ba006c01f000a 0x14f4018840f16ee)))))))) (q (q (q (q (w 0x644ff801308b2 0x1c489821f028e 0x3e6c00289670a4a 0x7c0058a0f09ce) (w 0x14fc00684590b0a 0xc0bb85bd0012 0xf2400b40078002 0x1b9c0078b1b0042)) (q (w 0x34273800711ea 0x281c002800b141e 0x87c00f896713ee 0xdc00080090006) (w 0x400f801913ee 0x22c1ad802e8007 0x15c2b7805b0c76 0x26ec0b88e30800b))) (q (q (w 0x27dc4688005000f 0x14fc00c89ff12ce 0x7c00189eb0012 0x2ddc20140058002) (w 0x1b3404982f1062e 0x1d5c01e82cb1226 0x18d434782a10e72 0x2400c89ff12ce)) (q (w 0x5dc00f800313d6 0xe64349400b800a 0x22ac50982f90cc2 0x11ec26c850916fa) (w 0x7456284870d0e 0x9e422480790362 0x15ac47a822d0022 0x27dc31d80350f6a)))) (q (q (w 0xc4f5801913fe 0x2c507800502ee 0x14fc0038001003e 0x259c00189eb0012) (w 0xdc000801f13ee 0x400f89f70032 0x2762001c04d015a 0xc032802b0852)) (q (w 0x944c040058002 0x3db2001c003000a 0x4001852500ea 0x9a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  intro h20 h44 h58 h64 h81 h84 h92 h110 h111 h123 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z778,Z4152,Z778,Z778⟩,Z1659,Z2630⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,(R Z988 u81 81),Z1866,Z2802⟩,⟨⟨Z471,Z3968,Z471,Z471⟩,(R u84 Z1215 84),Z2051,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4076,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2272,Z3403⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,Z797,Z1756,Z2658⟩,⟨⟨Z293,Z3909,Z293,Z293⟩,(R u85 Z1064 85),(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨Z500,Z3995,Z500,Z500⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨⟨(R Z666 u69 69),Z4095,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1529,Z2341,Z3465⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,Z823,Z1797,(R u84 Z2686 84)⟩,⟨⟨Z359,Z3929,Z359,Z359⟩,(R u85 Z1108 85),(R u37 Z1960 37),Z2900⟩,⟨⟨Z519,Z4041,Z519,Z519⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2188,Z3302⟩,⟨⟨Z700,Z4115,Z700,Z700⟩,Z1550,Z2444,Z3528⟩⟩,⟨⟨⟨Z141,Z3828,Z141,Z141⟩,Z929,Z1828,Z2764⟩,⟨⟨(R u65 Z434 65),Z3948,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1157 85),Z2022,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z551,Z4058,Z551,Z551⟩,(R u92 (R u84 Z1435 84) 92),Z2254,Z3327⟩,⟨⟨Z748,Z4133,Z748,Z748⟩,(R u127 Z1595 127),Z2579,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z783,Z4157,Z783,Z783⟩,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123)⟩,⟨⟨(R u84 Z186 84),Z3881,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u92 (R u84 Z1020 84) 92),Z1870,Z2812⟩,⟨⟨Z475,Z3972,Z475,Z475⟩,(R u84 Z1220 84),Z2055,Z3178⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,Z1501,Z2276,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,Z807,Z1761,Z2674⟩,⟨⟨(R Z323 u5 5),Z3914,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1910 37),Z2872⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,Z1288,(R u58 Z2137 58),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,Z1536,Z2345,Z3495⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3789,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R u1 Z842 1) 21),Z1801,Z2690⟩,⟨⟨Z379,Z3933,Z379,Z379⟩,(R u85 Z1112 85),(R u37 Z1972 37),Z2908⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R Z1393 u123 123),(R (R Z2195 u44 44) u59 59),Z3306⟩,⟨⟨(R Z719 u110 110),Z4119,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1558,Z2479,Z3550⟩⟩,⟨⟨⟨Z156,Z3832,Z156,Z156⟩,Z956,(R Z1840 u44 44),Z2776⟩,⟨⟨(R u65 Z443 65),Z3952,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1169 85),Z2029,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,(R u92 (R u84 Z1440 84) 92),Z2259,Z3341⟩,⟨⟨Z753,Z4137,Z753,Z753⟩,(R u127 Z1599 127),(R Z2591 u122 122),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4163,Z788,Z788⟩,Z1727,(R Z2646 u123 123)⟩,⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u92 (R u84 Z1029 84) 92),(R u37 (R Z1888 u5 5) 37),Z2838⟩,⟨⟨Z486,Z3977,Z486,Z486⟩,Z1224,Z2060,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨Z647,Z4085,Z647,Z647⟩,Z1512,(R u101 Z2320 101),Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3754,(R u65 Z69 65),(R u65 Z69 65)⟩,Z812,Z1773,Z2678⟩,⟨⟨Z334,Z3919,Z334,Z334⟩,(R u21 Z1079 21),(R u101 Z1934 101),(R Z2881 u64 64)⟩,⟨⟨Z508,Z4013,Z508,Z508⟩,(R u92 Z1326 92),Z2152,(R u127 Z3294 127)⟩,⟨⟨Z690,Z4105,Z690,Z690⟩,Z1541,Z2386,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z906 u20 20),Z1813,Z2694⟩,⟨⟨Z403,Z3937,Z403,Z403⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z539,Z4050,Z539,Z539⟩,(R u92 (R u84 Z1425 84) 92),(R (R Z2219 u111 111) u123 123),Z3316⟩,⟨⟨(R Z723 u110 110),Z4124,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1582,(R (R Z2485 u110 110) u111 111),Z3570⟩⟩,⟨⟨⟨Z172,Z3861,Z172,Z172⟩,(R u84 Z968 84),Z1845,Z2792⟩,⟨⟨(R u65 Z450 65),Z3956,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,Z2043,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z561,Z4068,Z561,Z561⟩,(R u21 Z1461 21),Z2263,Z3359⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,(R (R Z1628 u28 28) u64 64),Z2604,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,Z793,Z1752,Z2650⟩,⟨⟨Z287,Z3905,Z287,Z287⟩,(R u84 Z1038 84),(R u101 Z1894 101),Z2842⟩,⟨⟨Z495,Z3985,Z495,Z495⟩,Z1228,(R u121 Z2096 121),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z656,Z4089,Z656,Z656⟩,Z1516,Z2332,Z3452⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,Z817,Z1785,(R u84 Z2682 84)⟩,⟨⟨Z346,Z3925,Z346,Z346⟩,Z1102,(R u101 Z1941 101),Z2887⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,Z1358,(R Z2167 u122 122),(R u127 Z3298 127)⟩,⟨⟨Z695,Z4110,Z695,Z695⟩,Z1545,Z2395,Z3521⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u84 Z922 84),Z1818,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3944,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,(R u92 Z1430 92),Z2250,Z3321⟩,⟨⟨Z743,Z4128,Z743,Z743⟩,(R u127 Z1588 127),(R Z2537 u81 81),Z3578⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3866,(R u84 Z177 84),(R u84 Z177 84)⟩,(R u84 Z972 84),Z1859,Z2796⟩,⟨⟨Z462,Z3964,Z462,Z462⟩,Z1202,Z2047,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z587 u44 44),Z4072,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1482 85),Z2267,Z3388⟩,⟨⟨(R Z774 u111 111),Z4146,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u92 Z1633 92),(R (R Z2618 u49 49) u59 59),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3658,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z780,Z4154,Z780,Z780⟩,(R u37 (R u1 Z1666 1) 37),Z2632⟩,⟨⟨(R u84 Z183 84),Z3876,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1016 84),Z1867,Z2803⟩,⟨⟨Z472,Z3969,Z472,Z472⟩,Z1216,Z2052,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z600,Z4077,Z600,Z600⟩,(R u85 Z1493 85),Z2273,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,(R u1 Z44 1),(R u1 Z44 1)⟩,Z804,Z1757,Z2659⟩,⟨⟨(R Z296 u69 69),Z3910,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1066 85),Z1905,Z2855⟩,⟨⟨Z501,Z3997,Z501,Z501⟩,(R u121 Z1277 121),Z2112,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z668 u69 69),Z4096,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1530,Z2342,Z3467⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3764,(R u1 Z99 1),(R u1 Z99 1)⟩,Z824,Z1798,Z2687⟩,⟨⟨Z363,Z3930,Z363,Z363⟩,(R u85 Z1109 85),(R u37 Z1961 37),Z2901⟩,⟨⟨Z520,Z4042,Z520,Z520⟩,(R (R Z1366 u28 28) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3303⟩,⟨⟨Z703,Z4116,Z703,Z703⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨Z146,Z3829,Z146,Z146⟩,Z936,Z1834,Z2767⟩,⟨⟨(R u65 Z437 65),Z3949,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),Z2025,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z554,Z4059,Z554,Z554⟩,(R u92 (R u84 Z1437 84) 92),Z2255,Z3328⟩,⟨⟨Z749,Z4134,Z749,Z749⟩,Z1596,Z2586,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z4158,Z784,Z784⟩,(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123)⟩,⟨⟨(R u84 Z187 84),Z3895,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u92 (R u84 Z1023 84) 92),(R u37 Z1873 37),Z2813⟩,⟨⟨Z476,Z3973,Z476,Z476⟩,(R u84 Z1221 84),Z2056,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z642 u5 5),Z4082,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1503,(R u37 Z2278 37),Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,Z808,Z1765,Z2675⟩,⟨⟨Z331,Z3915,Z331,Z331⟩,Z1076,(R u37 Z1913 37),Z2875⟩,⟨⟨Z505,Z4006,Z505,Z505⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2139 u41 41) u44 44),(R u127 Z3291 127)⟩,⟨⟨Z681,Z4100,Z681,Z681⟩,Z1537,Z2351,Z3498⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3791,(R u1 Z103 1),(R u1 Z103 1)⟩,Z883,Z1808,(R u84 Z2691 84)⟩,⟨⟨Z400,Z3934,Z400,Z400⟩,Z1128,(R u101 Z1985 101),Z2909⟩,⟨⟨Z531,Z4046,Z531,Z531⟩,(R u92 (R u84 Z1422 84) 92),(R (R Z2196 u41 41) u59 59),Z3307⟩,⟨⟨(R Z720 u110 110),Z4120,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1559,(R (R Z2482 u110 110) u111 111),Z3563⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,(R Z957 u20 20),(R Z1842 u44 44),Z2778⟩,⟨⟨(R u65 Z446 65),Z3953,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1170 85),Z2030,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,(R u92 Z1443 92),Z2260,Z3351⟩,⟨⟨Z755,Z4138,Z755,Z755⟩,Z1600,(R Z2592 u122 122),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3675,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z789,Z4165,Z789,Z789⟩,Z1737,Z2647⟩,⟨⟨Z284,Z3902,Z284,Z284⟩,(R u92 (R u84 Z1030 84) 92),(R u101 Z1889 101),Z2839⟩,⟨⟨Z489,Z3978,Z489,Z489⟩,(R u84 Z1225 84),Z2062,(R Z3206 u122 122)⟩,⟨⟨Z648,Z4086,Z648,Z648⟩,Z1513,(R u101 Z2322 101),Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3755,(R u65 Z70 65),(R u65 Z70 65)⟩,Z813,Z1774,Z2679⟩,⟨⟨Z335,Z3920,Z335,Z335⟩,(R u21 Z1080 21),(R u101 Z1935 101),(R Z2883 u64 64)⟩,⟨⟨Z511,Z4034,Z511,Z511⟩,(R u92 Z1328 92),Z2158,(R u127 Z3295 127)⟩,⟨⟨Z692,Z4106,Z692,Z692⟩,Z1542,Z2387,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z907 u20 20),Z1814,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z404,Z3938,Z404,Z404⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨Z542,Z4051,Z542,Z542⟩,(R u92 Z1427 92),(R Z2220 u123 123),Z3317⟩,⟨⟨Z724,Z4125,Z724,Z724⟩,(R u127 Z1583 127),(R Z2486 u111 111),Z3572⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3862,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u84 Z969 84),Z1846,Z2793⟩,⟨⟨Z455,Z3957,Z455,Z455⟩,Z1190,Z2044,Z3052⟩,⟨⟨Z562,Z4069,Z562,Z562⟩,(R u85 Z1475 85),Z2264,Z3372⟩,⟨⟨Z767,Z4143,Z767,Z767⟩,(R (R Z1629 u28 28) u64 64),Z2613,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,Z794,Z1753,Z2652⟩,⟨⟨Z288,Z3906,Z288,Z288⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u127 Z2849 127)⟩,⟨⟨Z496,Z3987,Z496,Z496⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u127 Z3239 127)⟩,⟨⟨Z657,Z4090,Z657,Z657⟩,Z1520,Z2333,Z3456⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,Z818,Z1787,(R u84 Z2683 84)⟩,⟨⟨(R Z347 u69 69),Z3926,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1104 85),(R Z1957 u110 110),Z2888⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,(R (R Z1362 u25 25) u28 28),(R (R Z2168 u110 110) u122 122),(R u127 Z3299 127)⟩,⟨⟨Z697,Z4111,Z697,Z697⟩,Z1546,(R Z2408 u63 63),Z3522⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3825,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u84 Z924 84),Z1819,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3945,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1143 21),Z2016,(R u121 Z2944 121)⟩,⟨⟨Z547,Z4055,Z547,Z547⟩,(R u92 (R u84 Z1431 84) 92),Z2251,Z3322⟩,⟨⟨Z745,Z4129,Z745,Z745⟩,(R u127 Z1589 127),Z2541,Z3579⟩⟩,⟨⟨⟨Z178,Z3868,Z178,Z178⟩,Z979,Z1862,Z2797⟩,⟨⟨Z463,Z3965,Z463,Z463⟩,(R Z1203 u20 20),Z2048,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4073,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1484 85),Z2268,Z3390⟩,⟨⟨(R Z775 u111 111),Z4148,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1635,(R Z2619 u59 59),Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3660,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z781,Z4155,Z781,Z781⟩,(R u37 (R u1 Z1672 1) 37),Z2636⟩,⟨⟨(R u84 Z184 84),Z3877,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u92 (R u84 Z1017 84) 92),Z1868,Z2804⟩,⟨⟨Z473,Z3970,Z473,Z473⟩,Z1217,Z2053,(R u121 Z3150 121)⟩,⟨⟨(R u92 Z601 92),Z4079,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1496,Z2274,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,(R u1 Z45 1),(R u1 Z45 1)⟩,Z805,Z1758,Z2661⟩,⟨⟨(R Z298 u69 69),Z3911,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1906 37),Z2859⟩,⟨⟨Z502,Z3999,Z502,Z502⟩,(R u121 Z1280 121),Z2117,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨⟨(R Z669 u69 69),Z4097,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1532,Z2343,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3776,(R u1 Z100 1),(R u1 Z100 1)⟩,Z829,Z1799,(R u84 Z2688 84)⟩,⟨⟨Z372,Z3931,Z372,Z372⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2906⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,(R u92 Z1370 92),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3304⟩,⟨⟨Z709,Z4117,Z709,Z709⟩,Z1554,(R (R Z2460 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨Z148,Z3830,Z148,Z148⟩,Z953,Z1837,Z2768⟩,⟨⟨(R u65 Z440 65),Z3950,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1166 85),Z2026,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z555,Z4061,Z555,Z555⟩,(R u92 (R u84 Z1438 84) 92),Z2256,Z3337⟩,⟨⟨Z751,Z4135,Z751,Z751⟩,(R u127 Z1597 127),(R Z2588 u122 122),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z786,Z4159,Z786,Z786⟩,(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123)⟩,⟨⟨Z247,Z3896,Z247,Z247⟩,(R u92 (R u84 Z1026 84) 92),(R u37 Z1878 37),(R Z2832 u63 63)⟩,⟨⟨Z478,Z3974,Z478,Z478⟩,Z1222,Z2057,Z3193⟩,⟨⟨(R Z644 u5 5),Z4083,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1504,(R u37 Z2285 37),Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,Z810,Z1770,Z2676⟩,⟨⟨Z332,Z3916,Z332,Z332⟩,(R u21 Z1077 21),Z1931,Z2878⟩,⟨⟨Z506,Z4009,Z506,Z506⟩,(R u92 Z1316 92),Z2145,(R u127 Z3292 127)⟩,⟨⟨Z684,Z4103,Z684,Z684⟩,Z1539,Z2354,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,Z900,Z1809,(R u84 Z2692 84)⟩,⟨⟨Z401,Z3935,Z401,Z401⟩,Z1129,(R u101 Z1987 101),Z2910⟩,⟨⟨Z532,Z4047,Z532,Z532⟩,(R u92 Z1423 92),Z2205,Z3309⟩,⟨⟨(R Z721 u110 110),Z4121,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1561,(R (R Z2483 u110 110) u111 111),Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z959 u20 20),(R Z1843 u44 44),Z2790⟩,⟨⟨(R u65 Z447 65),Z3954,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1171 85),Z2031,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,(R u21 Z1449 21),Z2261,Z3352⟩,⟨⟨Z756,Z4139,Z756,Z756⟩,Z1606,(R Z2593 u122 122),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3708,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z790,Z1749,Z2648⟩,⟨⟨Z285,Z3903,Z285,Z285⟩,(R u92 (R u84 Z1033 84) 92),(R u101 Z1890 101),(R u127 Z2840 127)⟩,⟨⟨Z491,Z3979,Z491,Z491⟩,(R u84 Z1226 84),Z2063,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z651,Z4087,Z651,Z651⟩,Z1514,(R (R Z2325 u110 110) u111 111),Z3447⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,Z814,Z1775,(R u84 Z2680 84)⟩,⟨⟨Z343,Z3923,Z343,Z343⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R Z2884 u64 64)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,(R Z1339 u122 122),(R (R Z2164 u110 110) u122 122),(R u127 Z3296 127)⟩,⟨⟨Z693,Z4107,Z693,Z693⟩,Z1543,Z2389,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3822,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u84 Z920 84),Z1815,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z405,Z3940,Z405,Z405⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z543,Z4052,Z543,Z543⟩,(R u92 (R u84 Z1428 84) 92),(R (R Z2221 u111 111) u123 123),Z3318⟩,⟨⟨Z734,Z4126,Z734,Z734⟩,(R u127 Z1586 127),(R Z2487 u110 110),Z3575⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,(R u84 Z970 84),Z1853,Z2794⟩,⟨⟨Z459,Z3958,Z459,Z459⟩,Z1191,Z2045,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z563,Z4070,Z563,Z563⟩,(R u85 Z1478 85),Z2265,Z3378⟩,⟨⟨(R Z772 u111 111),Z4144,(R Z772 u111 111),(R Z772 u111 111)⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2615 u49 49) u59 59),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3721,(R u1 Z38 1),(R u1 Z38 1)⟩,Z795,Z1754,Z2653⟩,⟨⟨Z289,Z3907,Z289,Z289⟩,(R u85 Z1060 85),(R u101 Z1896 101),(R u127 Z2850 127)⟩,⟨⟨Z497,Z3989,Z497,Z497⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u127 Z3246 127)⟩,⟨⟨Z660,Z4091,Z660,Z660⟩,Z1525,Z2339,Z3458⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3761,(R u1 Z90 1),(R u1 Z90 1)⟩,Z821,Z1788,Z2684⟩,⟨⟨(R Z352 u69 69),Z3927,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1106 85),Z1958,Z2897⟩,⟨⟨Z517,Z4039,Z517,Z517⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2169 u110 110) u122 122),(R u127 Z3300 127)⟩,⟨⟨Z698,Z4112,Z698,Z698⟩,Z1547,Z2435,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3826,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u84 Z925 84),Z1822,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z417 1),Z3946,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1144 21),Z2017,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z548,Z4056,Z548,Z548⟩,(R u92 Z1432 92),Z2252,Z3323⟩,⟨⟨Z746,Z4130,Z746,Z746⟩,Z1591,(R Z2564 u49 49),Z3602⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3873,(R u84 Z179 84),(R u84 Z179 84)⟩,Z980,Z1864,Z2798⟩,⟨⟨Z465,Z3966,Z465,Z465⟩,(R Z1205 u20 20),Z2049,(R u121 Z3137 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4074,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1487 85),Z2269,Z3395⟩,⟨⟨(R Z776 u111 111),Z4150,(R Z776 u111 111),(R Z776 u111 111)⟩,(R u92 Z1644 92),(R (R Z2620 u49 49) u59 59),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z782,Z4156,Z782,Z782⟩,(R u101 (R u65 Z1692 65) 101),Z2639⟩,⟨⟨Z185,Z3879,Z185,Z185⟩,(R u84 Z1018 84),Z1869,Z2806⟩,⟨⟨Z474,Z3971,Z474,Z474⟩,Z1218,Z2054,Z3158⟩,⟨⟨Z613,Z4080,Z613,Z613⟩,Z1500,Z2275,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R u65 Z62 65),(R u65 Z62 65)⟩,Z806,Z1760,Z2664⟩,⟨⟨Z300,Z3912,Z300,Z300⟩,(R u85 Z1073 85),(R u37 Z1907 37),Z2869⟩,⟨⟨Z503,Z4001,Z503,Z503⟩,(R Z1282 u81 81),(R u58 Z2136 58),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R Z670 u69 69),Z4098,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1533,Z2344,Z3491⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3784,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 (R u1 Z836 1) 21),Z1800,(R u84 Z2689 84)⟩,⟨⟨Z378,Z3932,Z378,Z378⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2907⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R u92 Z1372 92),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3305⟩,⟨⟨Z718,Z4118,Z718,Z718⟩,Z1556,(R (R Z2461 u44 44) u64 64),Z3547⟩⟩,⟨⟨⟨Z150,Z3831,Z150,Z150⟩,Z954,(R Z1839 u44 44),Z2769⟩,⟨⟨(R u65 Z441 65),Z3951,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1168 85),Z2028,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z556,Z4062,Z556,Z556⟩,(R u92 Z1439 92),Z2257,Z3339⟩,⟨⟨Z752,Z4136,Z752,Z752⟩,(R u127 Z1598 127),(R Z2589 u122 122),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z787,Z4162,Z787,Z787⟩,Z1712,(R Z2645 u123 123)⟩,⟨⟨(R Z268 u5 5),Z3897,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u84 Z1028 84),(R u37 Z1879 37),(R u127 Z2837 127)⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,Z1223,Z2058,Z3199⟩,⟨⟨Z645,Z4084,Z645,Z645⟩,Z1511,(R u37 Z2291 37),Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3753,(R u65 Z68 65),(R u65 Z68 65)⟩,Z811,Z1771,(R u84 Z2677 84)⟩,⟨⟨Z333,Z3918,Z333,Z333⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R Z2880 u64 64)⟩,⟨⟨Z507,Z4011,Z507,Z507⟩,(R u92 Z1325 92),Z2147,(R u127 Z3293 127)⟩,⟨⟨Z689,Z4104,Z689,Z689⟩,Z1540,Z2383,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z904 u20 20),Z1811,(R u84 Z2693 84)⟩,⟨⟨Z402,Z3936,Z402,Z402⟩,(R u21 Z1130 21),(R u101 Z1988 101),Z2911⟩,⟨⟨Z538,Z4048,Z538,Z538⟩,(R u92 Z1424 92),(R (R Z2217 u111 111) u123 123),Z3310⟩,⟨⟨(R Z722 u110 110),Z4122,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1570,(R (R Z2484 u110 110) u111 111),Z3569⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z967 84),(R Z1844 u44 44),Z2791⟩,⟨⟨(R u65 Z449 65),Z3955,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1180,Z2042,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z560,Z4067,Z560,Z560⟩,(R u21 Z1455 21),Z2262,Z3353⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1608,Z2594,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3715,Z35,Z35⟩,Z792,Z1750,Z2649⟩,⟨⟨Z286,Z3904,Z286,Z286⟩,(R u92 (R u84 Z1035 84) 92),(R u101 Z1891 101),(R u127 Z2841 127)⟩,⟨⟨Z492,Z3983,Z492,Z492⟩,(R u84 Z1227 84),(R u121 Z2093 121),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z654,Z4088,Z654,Z654⟩,Z1515,Z2330,Z3449⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,Z816,Z1782,Z2681⟩,⟨⟨Z344,Z3924,Z344,Z344⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R Z2885 u64 64)⟩,⟨⟨Z513,Z4036,Z513,Z513⟩,Z1341,(R (R Z2166 u110 110) u122 122),(R u127 Z3297 127)⟩,⟨⟨Z694,Z4108,Z694,Z694⟩,Z1544,Z2391,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u84 Z921 84),Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z3941,Z406,Z406⟩,(R u21 Z1140 21),(R Z2009 u111 111),(R u121 Z2942 121)⟩,⟨⟨Z544,Z4053,Z544,Z544⟩,(R u92 (R u84 Z1429 84) 92),(R (R Z2222 u111 111) u123 123),Z3319⟩,⟨⟨Z737,Z4127,Z737,Z737⟩,Z1587,(R u121 Z2516 121),Z3577⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,(R u84 Z971 84),Z1855,Z2795⟩,⟨⟨Z460,Z3959,Z460,Z460⟩,Z1197,Z2046,(R u92 Z3097 92)⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,(R u85 Z1481 85),Z2266,Z3384⟩,⟨⟨(R Z773 u111 111),Z4145,(R Z773 u111 111),(R Z773 u111 111)⟩,(R (R Z1632 u28 28) u64 64),(R (R Z2616 u49 49) u59 59),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,Z796,Z1755,Z2655⟩,⟨⟨Z291,Z3908,Z291,Z291⟩,(R u85 Z1062 85),(R u101 Z1898 101),Z2851⟩,⟨⟨Z498,Z3993,Z498,Z498⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u127 Z3252 127)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1527,Z2340,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,Z822,Z1796,Z2685⟩,⟨⟨Z353,Z3928,Z353,Z353⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z2899⟩,⟨⟨Z518,Z4040,Z518,Z518⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2170,Z3301⟩,⟨⟨Z699,Z4114,Z699,Z699⟩,Z1548,Z2437,Z3525⟩⟩,⟨⟨⟨Z139,Z3827,Z139,Z139⟩,Z927,Z1825,Z2753⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z3947,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1156 85),Z2019,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z550,Z4057,Z550,Z550⟩,(R u92 (R u84 Z1434 84) 92),Z2253,Z3325⟩,⟨⟨Z747,Z4131,Z747,Z747⟩,(R u127 Z1592 127),Z2573,Z3613⟩⟩,⟨⟨⟨Z180,Z3874,Z180,Z180⟩,Z982,Z1865,Z2799⟩,⟨⟨Z470,Z3967,Z470,Z470⟩,(R u84 Z1214 84),Z2050,(R u121 Z3138 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4075,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u85 Z1488 85),Z2271,Z3399⟩,⟨⟨Z777,Z4151,Z777,Z777⟩,Z1656,Z2626,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
