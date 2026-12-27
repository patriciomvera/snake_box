import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2595841 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 7449731087) (lf 9298240007368015970476)) (node (node (lf 112710479093893) (lf 117658213859356) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607919) (lf 1761367) (lf 2023603)) (node (node (lf 99516339626117) (lf 15772057652) (lf 99516339626117) (lf 99516339626117)) (lf 68723570745373) (lf 139103053717661) (lf 14093884496544365527102)) (node (node (lf 86441664369572064459407374) (lf 139652339056726) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 47834057990151) (lf 129757943185572) (lf 3326251))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (lf 1532077) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 113811198828687) (lf 116558836432926) (lf 113811198828687) (lf 113811198828687)) (lf 12550840499) (lf 1761493) (lf 8121147495)) (node (node (lf 1237141) (lf 138551351017536) (lf 1237141) (lf 1237141)) (lf 140200686117039) (lf 69825498701855) (lf 141304358904033)) (node (node (lf 53330676293661) (lf 983147) (lf 53330676293661) (lf 53330676293661)) (lf 57729796874309) (lf 9076870068535266394278) (lf 3178821))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 15906218149) (lf 123709085556881) (lf 13577312605488510795824)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 516119) (lf 14832853147) (lf 8389615707)) (node (node (lf 102815008776339) (lf 16107724912) (lf 102815008776339) (lf 102815008776339)) (lf 140750441922720) (lf 122609976598687) (lf 3326211)) (node (lf 123708011454621) (lf 1794253) (lf 16175145191) (lf 3490127))) (node (node (node (lf 110510650499205) (lf 116557896908816) (lf 110510650499205) (lf 110510650499205)) (lf 11745419407) (lf 14698586323) (lf 958547)) (node (node (lf 46732801187861) (lf 126455112319016) (lf 46732801187861) (lf 46732801187861)) (lf 8254890043) (lf 68725987057693) (lf 14020088513050675216444)) (node (node (lf 88521223397525) (lf 139651399532616) (lf 88521223397525) (lf 88521223397525)) (lf 11953832472922519257092) (lf 15101321437) (lf 3293467)) (node (lf 12148121765) (lf 15906513101) (lf 1958123) (lf 3211615)))) (node (node (node (node (lf 1597573) (lf 3211631) (lf 1597573) (lf 1597573)) (lf 128104447402121) (lf 16040730831) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 15771861020) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766673) (lf 12618104422856248672326) (lf 1859795)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 4362592303) (lf 9298167940976811344028) (lf 141304358953199)) (node (node (lf 7010483411371519295630) (lf 131956428636256) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 127007486189767) (lf 1892455) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 62128917192777) (lf 131407143362735)) (node (node (lf 1187857) (lf 10604077086) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 1843413) (lf 8523800663)) (node (node (lf 1319049) (lf 14227767363) (lf 1319049) (lf 1319049)) (lf 864796144299262110) (lf 69825364353055) (lf 141304224686273)) (node (node (lf 88521357631633) (lf 17046683755) (lf 88521357631633) (lf 88521357631633)) (lf 12101532530700077023240) (lf 9076870067985174806694) (lf 3375433))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 8855446076609906966728) (lf 132507191877809)) (node (node (lf 10403094675) (lf 16107044899) (lf 10403094675) (lf 10403094675)) (lf 11437512784544167936022) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 981886983818403986) (lf 16913031292) (lf 981886983818403986) (lf 981886983818403986)) (lf 1597507) (lf 8265145767599913156766) (lf 3514795)) (node (lf 303139) (lf 1925327) (lf 128108608430249) (lf 3473749))) (node (node (node (lf 11342585993) (lf 131951059927056) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 14698569875) (lf 974931)) (node (node (lf 10537312403) (lf 11275272232) (lf 10537312403) (lf 10537312403)) (lf 16845889723) (lf 123709890978005) (lf 1153060609606910172)) (node (node (lf 720662262378037388) (lf 15772319828) (lf 720662262378037388) (lf 720662262378037388)) (lf 13490495621) (lf 141302345474257) (lf 3522847)) (node (lf 6912598055) (lf 13758931085) (lf 68727060930637) (lf 3440993)))) (node (node (node (node (lf 106662426886276) (lf 3342703) (lf 106662426886276) (lf 106662426886276)) (lf 128104984289417) (lf 13893165199) (lf 69826438291535)) (node (node (lf 9961593105864873598982) (lf 139648446742556) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 132503030800529) (lf 12618104422856248573974) (lf 8389599349)) (node (node (lf 10671546515) (lf 116561118134336) (lf 10671546515) (lf 10671546515)) (lf 8523341883) (lf 53332690034775) (lf 9445881521099734106302)) (node (node (lf 8191210140627843072142) (lf 15435915366) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 118211393151111) (lf 61029808136231) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (lf 3020201997) (lf 123709085573321) (lf 9372026984762365821102)) (node (node (lf 82209907429036952849055752) (lf 138549069316126) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 99517816152213) (lf 1794139) (lf 974935)) (node (node (lf 10404224882845128286226) (lf 15033172035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221944865) (lf 140202833862871) (lf 1157564758318907584)) (node (node (lf 12953329823) (lf 139654083887216) (lf 12953329823) (lf 12953329823)) (lf 15638012103) (lf 62129454243881) (lf 3490121))) (node (node (node (lf 9731907719) (lf 86871082516496) (lf 9731907719) (lf 9731907719)) (lf 3154436111) (lf 8855446076609772716176) (lf 9445818464107210014928)) (node (node (lf 12013723795) (lf 98967321215016) (lf 12013723795) (lf 12013723795)) (lf 532521) (lf 53332555816989) (lf 17114816699)) (node (node (lf 33537051025429) (lf 117661166649416) (lf 33537051025429) (lf 33537051025429)) (lf 811075) (lf 53332689952801) (lf 3326223)) (node (lf 10773096719422698307588) (lf 1679437) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 7379454313395251101828) (lf 10469269532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695688721) (lf 12544200348022960848916) (lf 1007667)) (node (node (lf 117108525670547) (lf 12080144436) (lf 117108525670547) (lf 117108525670547)) (lf 33539064504349) (lf 121510733455517) (lf 140754468831452)) (node (node (lf 990879889489035404) (lf 139652204838996) (lf 990879889489035404) (lf 990879889489035404)) (lf 7822338331541218279556) (lf 1859683) (lf 3211559)) (node (lf 127005338443943) (lf 1695823) (lf 16980517101) (lf 3539297)))) (node (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957384) (lf 8781650092566125265038) (lf 140203907735783)) (node (node (lf 96217938927759) (lf 105563719991326) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 16577716439) (lf 8389566517)) (node (node (lf 14429642887) (lf 12885778496) (lf 14429642887) (lf 14429642887)) (lf 8523341855) (lf 69825498701911) (lf 9408965512754617893054)) (node (node (lf 53328528793617) (lf 138553901154406) (lf 53328528793617) (lf 53328528793617)) (lf 8486430125394151096454) (lf 108203214782563847118569510) (lf 3375425))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 123709085573265) (lf 62129856913489)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148048020) (lf 104576584825608357357961242) (lf 8121131113)) (node (node (lf 102815008792731) (lf 1925187) (lf 102815008792731) (lf 102815008792731)) (lf 141300197744801) (lf 140202699612375) (lf 3195139)) (node (lf 10805813393) (lf 647245) (lf 66528037642313) (lf 3260747))) (node (node (node (lf 13490004103) (lf 105562780467216) (lf 13490004103) (lf 13490004103)) (lf 12819243183) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 8120606761) (lf 68725987057749) (lf 68727329366077)) (node (node (lf 51131384602653) (lf 15772221512) (lf 51131384602653) (lf 51131384602653)) (lf 1859779) (lf 1585320401457348640) (lf 3178773)) (node (lf 99517145063557) (lf 7315497029) (lf 909419) (lf 3539287))) (node (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 14295916693) (lf 111830139851395718072385586)) (node (node (lf 14295474325) (lf 117659824472116) (lf 14295474325) (lf 14295474325)) (lf 68723839311901) (lf 139103322218701) (lf 69826438225983)) (node (node (lf 52231030448159) (lf 15772336214) (lf 52231030448159) (lf 52231030448159)) (lf 56630687899719) (lf 15906709669) (lf 3162411)) (node (lf 126455515512999) (lf 6375989319) (lf 139104396091565) (lf 3359079))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178861) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 100949364644900102929432590) (lf 1957999)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 52232641470535) (lf 2056419)) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (lf 95507501207548606221221916) (lf 139103053652125) (lf 14093884494345342271550)) (node (node (lf 87421577519247) (lf 126458870415456) (lf 87421577519247) (lf 87421577519247)) (lf 56630687883271) (lf 127558517031076) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 53331750395977) (lf 132507191861423)) (node (node (lf 927837190414786694) (lf 117658348077086) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148170899) (lf 15101255881) (lf 8121147479)) (node (node (lf 1237129) (lf 139650862661696) (lf 1237129) (lf 1237129)) (lf 140200686117023) (lf 69825364451415) (lf 141304358904001)) (node (node (lf 53330676293649) (lf 1925240) (lf 53330676293649) (lf 53330676293649)) (lf 12101532530700077023300) (lf 8781695141208057757862) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 132505178579089) (lf 13577312605488242360368)) (node (node (lf 1812111379) (lf 15033172003) (lf 1812111379) (lf 1812111379)) (lf 319511) (lf 14967070875) (lf 8389615675)) (node (node (lf 120407194820755) (lf 983107) (lf 120407194820755) (lf 120407194820755)) (lf 1153027620231053472) (lf 140202699579551) (lf 3350935)) (node (lf 12953329809) (lf 1925325) (lf 15638257865) (lf 3375445))) (node (node (node (lf 11342520453) (lf 117657408552976) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 14295916691) (lf 958515)) (node (node (lf 46732801122309) (lf 11275165736) (lf 46732801122309) (lf 46732801122309)) (lf 8254906427) (lf 68725718556749) (lf 14020088513050138345532)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (lf 11953868503918561476612) (lf 17248821471) (lf 3326235)) (node (lf 12148056197) (lf 14027432077) (lf 1925347) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 14027448463) (lf 69826572574799)) (node (node (lf 1171471) (lf 131951865233436) (lf 1171471) (lf 1171471)) (lf 132504104607917) (lf 12617996332616565440534) (lf 1859763)) (node (node (lf 5838659603) (lf 12885450816) (lf 5838659603) (lf 5838659603)) (lf 4362592287) (lf 9298167940976811278492) (lf 141304358953183)) (node (node (lf 8191075032088930599054) (lf 15033368672) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 127008023060679) (lf 61029942616163) (lf 3506485))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 128655344124076) (lf 53331750363153) (lf 140203773255855)) (node (node (lf 26940249612297) (lf 15771877406) (lf 26940249612297) (lf 26940249612297)) (lf 33538661834773) (lf 1745097) (lf 1040503)) (node (node (lf 87970997764232) (lf 14228676692) (lf 87970997764232) (lf 87970997764232)) (lf 1144019321196232862) (lf 105785658228184424664121374) (lf 141304224555201)) (node (node (lf 106113677910173) (lf 17047576702) (lf 106113677910173) (lf 106113677910173)) (lf 12101532530700077006856) (lf 1908841) (lf 3408201))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 8265082710607389065360) (lf 141303419347121)) (node (node (lf 12013707411) (lf 983075) (lf 12013707411) (lf 12013707411)) (lf 532533) (lf 1810525) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 17046683715) (lf 981886983952621714) (lf 981886983952621714)) (lf 565315) (lf 9371954918371161129118) (lf 3547567)) (node (lf 319523) (lf 1794243) (lf 16175145161) (lf 3490133))) (node (node (node (lf 13490069641) (lf 9664659472) (lf 13490069641) (lf 13490069641)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 974899)) (node (node (lf 12147925139) (lf 138549740404776) (lf 12147925139) (lf 12147925139)) (lf 12550824091) (lf 139103322218715) (lf 140754468946156)) (node (node (lf 8117288054694580748428) (lf 131955623329876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14295867589) (lf 123709890896033) (lf 3211553)) (node (lf 6912532487) (lf 15906611405) (lf 68727060930605) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 16040845519) (lf 69826438291503)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607889) (lf 14967038163) (lf 8121131093)) (node (node (lf 14429642899) (lf 117660629778496) (lf 14429642899) (lf 14429642899)) (lf 69823216705567) (lf 69825498701915) (lf 9445881521099733975230)) (node (node (lf 8191210140077751713934) (lf 15772467302) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 127007486173319) (lf 108203214782563847118798918) (lf 3178813))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 7315234853) (lf 132505178595529) (lf 1974385)) (node (node (lf 114908697059469) (lf 139648580960286) (lf 114908697059469) (lf 114908697059469)) (lf 12148162724) (lf 6376104027) (lf 17114783975)) (node (node (lf 10404369013426366930962) (lf 15033983072) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11806208975238779502624) (lf 140202833862863) (lf 1157563658807279808)) (node (node (lf 15100813471) (lf 16912449656) (lf 15100813471) (lf 15100813471)) (lf 14027399365) (lf 66527500755017) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 9663963152) (lf 92918464454791) (lf 92918464454791)) (lf 7449468967) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 991297) (lf 68725718605909) (lf 16846119099)) (node (node (lf 51131384569883) (lf 123158724870216) (lf 51131384569883) (lf 51131384569883)) (lf 1614019) (lf 53332555735073) (lf 3408145)) (node (lf 99517413531813) (lf 5436448837) (lf 1080992019110232232) (lf 3424599))) (node (node (node (lf 24740957921293) (lf 92369446043676) (lf 24740957921293) (lf 24740957921293)) (lf 62125695639569) (lf 12544308438262509879316) (lf 811091)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (lf 68723570860085) (lf 139103053766813) (lf 2089087)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 13060772241828601151522) (lf 3309863)) (node (lf 127004935774343) (lf 5436465223) (lf 16175177933) (lf 3228003)))) (node (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 1044931881915941000) (lf 1712209) (lf 132507192058063)) (node (node (lf 113810124972175) (lf 10603749406) (lf 113810124972175) (lf 113810124972175)) (lf 434227) (lf 14967038103) (lf 7852433461)) (node (node (lf 118208171532435) (lf 15772155968) (lf 118208171532435) (lf 118208171532435)) (lf 106115691405471) (lf 53332690001951) (lf 141304359002353)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 1646665) (lf 128108608643239) (lf 3408193))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 132505178595473) (lf 62129722695761)) (node (node (lf 7674638256168252850312) (lf 1597475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 516147) (lf 14967087323) (lf 1693419988264583272)) (node (node (lf 120407194837147) (lf 1597547) (lf 120407194837147) (lf 120407194837147)) (lf 141300197630113) (lf 122610245099679) (lf 3227907)) (node (lf 12953329821) (lf 12175328519692063703106) (lf 66528037642281) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 9664225296) (lf 110512261111943) (lf 110512261111943)) (lf 11879702671) (lf 6107619411) (lf 974965)) (node (node (lf 46731190509587) (lf 116559507521576) (lf 46731190509587) (lf 46731190509587)) (lf 1531963) (lf 53332555767837) (lf 68726792364093)) (node (node (lf 33537050976269) (lf 131954818023496) (lf 33537050976269) (lf 33537050976269)) (lf 1613893) (lf 12986944728738600452128) (lf 3227925)) (node (lf 12148088997) (lf 7315496973) (lf 876643) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 13087506460) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 14832804037) (lf 2056439)) (node (node (lf 12147925125) (lf 123157382692916) (lf 12147925125) (lf 12147925125)) (lf 33538661785629) (lf 139103322218653) (lf 14093884496544902529118)) (node (node (lf 86441664234464075638292494) (lf 131955757547606) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 47833655336967) (lf 15637979301) (lf 3195179)) (node (lf 126455515504774) (lf 7449731143) (lf 16980484301) (lf 3408231))))) (node (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (lf 97318121824393) (lf 14027448519) (lf 69826572574823)) (node (node (lf 918820095555379332) (lf 126454307012636) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390276241) (lf 47834326425623) (lf 2056403)) (node (node (lf 117110136348821) (lf 12080578612) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 9298167940976811344076) (lf 115457101795695841518534718)) (node (node (lf 105014032031895) (lf 15033262176) (lf 105014032031895) (lf 105014032031895)) (lf 98531217785703672605851654) (lf 129757540286628) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (lf 1532079) (lf 62128917192781) (lf 140203773452495)) (node (node (lf 927837191354318991) (lf 123155906297886) (lf 927837191354318991) (lf 927837191354318991)) (lf 12550824083) (lf 1843415) (lf 991351)) (node (node (lf 1319061) (lf 13422362691) (lf 1319061) (lf 1319061)) (lf 140200551866527) (lf 69825364418639) (lf 141304358772929)) (node (node (lf 10625612834976808796176) (lf 16912449643) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12101424440460528091144) (lf 9076843046387410583718) (lf 3227975))) (node (node (node (lf 13355901063) (lf 3408255) (lf 13355901063) (lf 13355901063)) (lf 1062946280693858444) (lf 132506252353737) (lf 13577312604388730732592)) (node (node (lf 3422724115) (lf 15435874339) (lf 3422724115) (lf 3422724115)) (lf 4228276247) (lf 14698569883) (lf 8523833435)) (node (node (lf 120409073901723) (lf 1597560) (lf 120409073901723) (lf 120409073901723)) (lf 1153027620231053472) (lf 140202699514015) (lf 3416479)) (node (lf 15101075617) (lf 1695939) (lf 15638257833) (lf 3391829))) (node (node (node (lf 13490004101) (lf 126453501706256) (lf 13490004101) (lf 13490004101)) (lf 12819226767) (lf 14698602707) (lf 1007735)) (node (node (lf 10182836931262867980292) (lf 15771959336) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8254873627) (lf 51132995575837) (lf 14020088509751603462204)) (node (node (lf 121506572230797) (lf 123159530176596) (lf 121506572230797) (lf 121506572230797)) (lf 13758963909) (lf 15101305041) (lf 3391773)) (node (lf 1368103) (lf 14832738501) (lf 2056427) (lf 3375457)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 128104984289445) (lf 14966972615) (lf 69826572574767)) (node (node (lf 25840603766799) (lf 10469965852) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 12618104422856248672278) (lf 1728691)) (node (node (lf 5838725143) (lf 13087801408) (lf 5838725143) (lf 5838725143)) (lf 8523358271) (lf 9298167940976408625308) (lf 141304358756543)) (node (node (lf 8191210140627843104918) (lf 138553498501216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127007083520135) (lf 61029942616135) (lf 3522869))) (node (node (node (lf 7231862348606289805445) (lf 3473785) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 62127843385361) (lf 9372026984762366017710)) (node (node (lf 82209907429028706310520840) (lf 131951999451166) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4094074901) (lf 1843401) (lf 7986798679)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 105785658223678075989245982) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 16107110512) (lf 123705863954589) (lf 123705863954589)) (lf 114912455614661) (lf 66528037642343) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 3539327) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 8855446076609906966672) (lf 141303419314385)) (node (node (lf 14161191059) (lf 16912449571) (lf 14161191059) (lf 14161191059)) (lf 434217) (lf 53332555817045) (lf 16980598971)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 581699) (lf 1843297) (lf 3383707)) (node (lf 811043) (lf 1925339) (lf 16175145129) (lf 3539285))) (node (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 1744981) (lf 1007715)) (node (node (lf 14295408787) (lf 139649252048936) (lf 14295408787) (lf 14295408787)) (lf 16845856923) (lf 123709890977949) (lf 140754468946140)) (node (node (lf 990879889489084564) (lf 14228062292) (lf 990879889489084564) (lf 990879889489084564)) (lf 13758931077) (lf 17248821457) (lf 3326241)) (node (lf 88859811084653856798556166) (lf 14832738445) (lf 13429734148749316948012) (lf 3490145)))) (node (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957412) (lf 14966972559) (lf 110620845065368920025317422)) (node (node (lf 96216999387271) (lf 92369580261406) (lf 96216999387271) (lf 96216999387271)) (lf 8855234388183685070992) (lf 14430134471) (lf 8121131061)) (node (node (lf 10671546503) (lf 123158187999296) (lf 10671546503) (lf 10671546503)) (lf 4228243487) (lf 53332690034719) (lf 9445881521099197104318)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 127008023044231) (lf 108203214782563847118798886) (lf 3326269))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 114912858284177) (lf 62129856946281)) (node (node (lf 97316511015049) (lf 11274616867) (lf 97316511015049) (lf 97316511015049)) (lf 12148162708) (lf 8255168603) (lf 17114783959)) (node (node (lf 10404369013426501148690) (lf 15435874371) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691323553) (lf 123710025097375) (lf 3162371)) (node (node (lf 106113677910161) (lf 17046683768) (lf 106113677910161) (lf 106113677910161)) (lf 15638077641) (lf 66527500754985) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 92368640737296) (lf 110510650499207) (lf 110510650499207)) (lf 7449600047) (lf 5839167571) (lf 8892402629997261095088)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 991273) (lf 51133398294557) (lf 2072701)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (lf 1630403) (lf 1585320401457348688) (lf 3522833)) (node (lf 95119098552453) (lf 7315529805) (lf 1925227) (lf 3473751))) (node (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446929) (lf 12544308434414017740820) (lf 811059)) (node (node (lf 10537312389) (lf 109963242962996) (lf 10537312389) (lf 10537312389)) (lf 68723570860061) (lf 139103322218709) (lf 69827243663455)) (node (node (lf 34636831121435) (lf 126458199326806) (lf 34636831121435) (lf 34636831121435)) (lf 47834058006599) (lf 1892579) (lf 3326247)) (node (lf 127005338427527) (lf 6376005711) (lf 16175177901) (lf 3309923)))) (node (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 3557187603) (lf 14430036119) (lf 2023543)) (node (node (lf 118208171532423) (lf 131954281152576) (lf 118208171532423) (lf 118208171532423)) (lf 140200686117051) (lf 69825498701903) (lf 141304359002337)) (node (node (lf 35736342732817) (lf 16107044971) (lf 35736342732817) (lf 35736342732817)) (lf 44535120453701) (lf 135805189808295) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3506557) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 114912724066449) (lf 13577312605488510992464)) (node (node (lf 7674638256168252833928) (lf 13422362659) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417815) (lf 14832853203) (lf 2056315)) (node (node (lf 102814874558611) (lf 1925315) (lf 102814874558611) (lf 102814874558611)) (lf 106115624206496) (lf 140202699612319) (lf 3252619)) (node (lf 15100813469) (lf 1695949) (lf 62129453998121) (lf 3342667))) (node (node (node (lf 9731907717) (lf 13087408144) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 5839151123) (lf 1007733)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 4228358203) (lf 68725987057741) (lf 14020088513050675347548)) (node (node (lf 85837127663781805736280084) (lf 13422755912) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 46734412161093) (lf 1585320401457250336) (lf 3326229)) (node (lf 11342749829) (lf 14027432133) (lf 1007723) (lf 3440987))) (node (node (node (lf 112711552868493) (lf 109961632350236) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 14295802005) (lf 2023651)) (node (node (lf 14295408773) (lf 126455917625396) (lf 14295408773) (lf 14295408773)) (lf 68723570810925) (lf 139103053717709) (lf 14093884496544902529086)) (node (node (lf 86441664369572614550798358) (lf 14362280022) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 56629748359175) (lf 15906414757) (lf 3244331)) (node (lf 1384489) (lf 5302181903) (lf 16980484269) (lf 3424615))))) (node (node (node (node (node (lf 1204357) (lf 3342701) (lf 1204357) (lf 1204357)) (lf 128104984289447) (lf 14966989007) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 10469859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 52232641372183) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 138550545711156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362592315) (lf 8265136760400524181660) (lf 141304358985967)) (node (node (lf 105014031999119) (lf 15772418144) (lf 105014031999119) (lf 105014031999119)) (lf 98531217821735768159698950) (lf 129757942939812) (lf 3375413))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (lf 1925295) (lf 53331750395921) (lf 140203773452463)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 102266662445202) (lf 1761481) (lf 8523800679)) (node (node (lf 1220745) (lf 13423370312) (lf 1220745) (lf 1220745)) (lf 140200551768223) (lf 69825364418591) (lf 141304224686305)) (node (node (lf 10805829789) (lf 16913358972) (lf 10805829789) (lf 10805829789)) (lf 12101532526851584983048) (lf 9076870068535266164902) (lf 3342663))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 132505178546321) (lf 141303419363505)) (node (node (lf 82814444134824463330082835) (lf 1925155) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228177943) (lf 16846119067) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 16912449603) (lf 981871590655615122) (lf 981871590655615122)) (lf 140750441808032) (lf 9371954918371161194702) (lf 3449251)) (node (lf 123708011454609) (lf 1794255) (lf 132506789404841) (lf 3424597))) (node (node (node (lf 110512261111941) (lf 15771762704) (lf 110512261111941) (lf 110512261111941)) (lf 16040583343) (lf 14430134419) (lf 974947)) (node (node (lf 10182981046450943836164) (lf 131952670539816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819325083) (lf 68725718556701) (lf 141304224653533)) (node (node (lf 121506572181645) (lf 126458065109076) (lf 121506572181645) (lf 121506572181645)) (lf 14295834821) (lf 17248821469) (lf 3522845)) (node (lf 6912548903) (lf 15906480325) (lf 1941613) (lf 3408225)))) (node (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (lf 128104447385737) (lf 16040714439) (lf 62129856700463)) (node (node (lf 43432789811215) (lf 138548935098396) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607913) (lf 12618104419007622332438) (lf 1126035161941164210)) (node (node (lf 5838659591) (lf 109964048269376) (lf 5838659591) (lf 5838659591)) (lf 69823350956063) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 8191210140627843104910) (lf 139653010145376) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 127008023109831) (lf 61029808365639) (lf 3506487))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849072136) (lf 10604183582) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 93091568025196665124454420) (lf 123159665344712) (lf 974951)) (node (node (lf 17044376608787) (lf 14362894422) (lf 17044376608787) (lf 17044376608787)) (lf 4362575905) (lf 140202833862875) (lf 1157564759124345056)) (node (node (lf 10805829777) (lf 138554572243056) (lf 10805829777) (lf 10805829777)) (lf 13490512069) (lf 62129454243913) (lf 3457353))) (node (node (node (lf 9740061023700435124228) (lf 85771570872336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4228243495) (lf 8855446076609906933904) (lf 141303419314353)) (node (node (lf 10403111059) (lf 17046683683) (lf 10403111059) (lf 10403111059)) (lf 991285) (lf 68725987057755) (lf 17114816731)) (node (node (lf 33537319477275) (lf 116561655005256) (lf 33537319477275) (lf 33537319477275)) (lf 680003) (lf 53332690051105) (lf 3211529)) (node (lf 1351717) (lf 1053962173398220994) (lf 15638012073) (lf 3359063))) (node (node (node (lf 13490266249) (lf 86871887822876) (lf 13490266249) (lf 13490266249)) (lf 62125695688745) (lf 12544308438262509879364) (lf 1007699)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 1126004372998078618) (lf 139103053766869) (lf 139105000063196)) (node (node (lf 990879889489084556) (lf 138552693194836) (lf 990879889489084556) (lf 990879889489084556)) (lf 14295801989) (lf 9445746397716005126304) (lf 3227941)) (node (lf 96218610196615) (lf 15906480269) (lf 13429788191944845393964) (lf 3514795)))) (node (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 1044928033423917192) (lf 16040714383) (lf 110621361574202983892762670)) (node (node (lf 113809185431687) (lf 98966650126366) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497320592) (lf 14967038151) (lf 8389566549)) (node (node (lf 14429708439) (lf 126456722931776) (lf 14429708439) (lf 14429708439)) (lf 8523341871) (lf 53332690001999) (lf 9445881518900173848766)) (node (node (lf 53328528793629) (lf 15436021862) (lf 53328528793629) (lf 53328528793629)) (lf 7896134315035445444742) (lf 108203214755541699262988326) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 7315234829) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 6493974569610265067656) (lf 12080021539) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 99517749035156) (lf 8255135771) (lf 16577781975)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 141300197744817) (lf 140202833862815) (lf 3187075)) (node (node (lf 123708011454623) (lf 139654889193596) (lf 123708011454623) (lf 123708011454623)) (lf 8560226109437932765320) (lf 57731273269289) (lf 3244363))) (node (node (node (lf 11342520455) (lf 98965710602256) (lf 11342520455) (lf 11342520455)) (lf 11879702695) (lf 6107603027) (lf 9445818464106941382832)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120705077) (lf 53332555767885) (lf 68727732019261)) (node (node (lf 33537319477261) (lf 13422649416) (lf 33537319477261) (lf 33537319477261)) (lf 1728707) (lf 12986944728738600452128) (lf 3522835)) (node (lf 11611218085) (lf 6241755205) (lf 893035) (lf 3490135))) (node (node (node (lf 95117487743109) (lf 105563585773596) (lf 95117487743109) (lf 95117487743109)) (lf 91880723694654925561987088) (lf 12544308438262509764628) (lf 679987)) (node (node (lf 12147990677) (lf 116560312827956) (lf 12147990677) (lf 12147990677)) (lf 68723839311925) (lf 123709890928797) (lf 69826975227999)) (node (node (lf 52229017165847) (lf 14362173526) (lf 52229017165847) (lf 52229017165847)) (lf 56630151028807) (lf 15906660517) (lf 3522857)) (node (lf 95668787273862) (lf 7449747535) (lf 139104396091597) (lf 3342691)))) (node (node (node (node (lf 13221568645) (lf 3391859) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 62127843434569) (lf 140203907735759)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 417811) (lf 9076798001593970114710) (lf 8523817079)) (node (node (lf 963857191810515078) (lf 12885884992) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115691307167) (lf 53332689936415) (lf 141304359002305)) (node (node (lf 53328528777233) (lf 16108052592) (lf 53328528777233) (lf 53328528777233)) (lf 57729796874311) (lf 9076870068535266394310) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3539325) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 132506252353741) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 14227767331) (lf 1204243) (lf 1204243)) (lf 516135) (lf 16846135515) (lf 8523849851)) (node (node (lf 120409073885339) (lf 16107044931) (lf 120409073885339) (lf 120409073885339)) (lf 140750441922736) (lf 140202699579599) (lf 3293443)) (node (lf 106113677893777) (lf 1679555) (lf 66527500509225) (lf 3359055))) (node (node (node (lf 92918464454789) (lf 109960827043856) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 14430150867) (lf 958563)) (node (node (lf 46731190509573) (lf 123156577386536) (lf 46731190509573) (lf 46731190509573)) (lf 4094124083) (lf 53332555702301) (lf 14020088513050675347516)) (node (node (lf 85837127663781805736230924) (lf 138551887888456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 46734143692805) (lf 1585320401323032608) (lf 3277083)) (node (lf 99517413499013) (lf 14832771277) (lf 1941739) (lf 3490139))) (node (node (node (lf 95118293049477) (lf 116558702215196) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783057) (lf 990909030104334484) (lf 2023635)) (node (node (lf 14295670933) (lf 12080472116) (lf 14295670933) (lf 14295670933)) (lf 68723570810909) (lf 121510330736797) (lf 14093884496544902398014)) (node (node (lf 86441664369572614550765582) (lf 138552827412566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 56630687948871) (lf 129757943185604) (lf 3309867)) (node (lf 89464347790445215167578120) (lf 7449862223) (lf 139104127393965) (lf 3457383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae24dcc3790911 0xae24ddc10103be 0x40608089bd83b2 0xc644dfc6bf0dfd) (w 0x115424649c18d56 0x1b74337846e9387 0xc74190822a938b 0x19a433786fe938f)) (q (w 0x1244334848a9393 0x12461f480868917 0x27024e5c8430f9d 0x20e441b49cd8a42) (w 0x1b744e8c7e7139f 0xcf24eac55913a7 0x9a40514205840a 0x1a0434585a093af))) (q (q (w 0x276e30286fc93b3 0x277633f86850e1d 0x1b2c374c5f10dd1 0x19ac33b848c93bf) (w 0x278e22a847293c3 0x279607580fb0021 0x20d44f3c8431081 0x149c37086ff13d3)) (q (w 0x424f5c6bf0d52 0x123a4f6c111022a 0x115435889ef821a 0x27ce4e7881493e3) (w 0x240c4fac5f1120d 0xc6c18f822a93ef 0x2574255896c93f3 0x27f6256895c93f7)))) (q (q (q (w 0x20e43b249ff9316 0x12ac47b47658fce 0x2092501c8f51403 0x1bb2502c8411086) (w 0x1f0a503c6c90e3e 0x282e3e78a099086 0x2292506c8330f69 0x237a507c1c50362)) (q (w 0x1bb2508c8db0952 0x210c3f24a138d92 0x157450bc841142b 0x122450584749433) (w 0x19e250dc4550d26 0x259240ec74d103a 0x253a50ec9530956 0x287650e84ad0952))) (q (q (w 0x25ca50fc5ad0c85 0x2542510c953094e 0x28842528a23895a 0x26d438f891e9443) (w 0x206c3ea4a259366 0x20343dc4a278ffe 0x1f123afc3bb0ebe 0x20363f387b99072)) (q (w 0x28a648784ab1221 0x155c50aca150f9d 0x28b650a84889457 0x4d23f6c7ef0fd9) (w 0x1f1a09ac4b705ca 0x19bc37d42e59056 0x212a517c489096f 0x20342ab4a318e92))))) (q (q (q (q (w 0x28d616086fe9467 0x28de48784ad1229 0x1baa51cc45508e1 0xc3437f4a3b8d92) (w 0x286e3518a1a947b 0x21ba509c71d1425 0x69c0c44a3f8376 0x21d407f887e9483)) (q (w 0x291634082b49487 0xd1a523c2830455 0x69c0c54a49851e 0x21f425688829497) (w 0x236c07f88d0949b 0x253c07f88f4949f 0x294e421881294a3 0x295648280ff12d9))) (q (q (w 0xaca52bc5f10de1 0x3fc4b54a5983b6 0x1f8c3dd4a5b9206 0x297610e83bb0efe) (w 0x297e2f086210455 0x3cc530c2a30569 0xff42008a2e81e7 0x1006147833e87fb)) (q (w 0x11da517c1d30571 0xd12238c4710cc2 0x1e02531c1b10646 0x4aa3c0c21d0e86) (w 0x271c19f4a6581d2 0x26d2534c1d314cf 0x1b341154a6b8d52 0x156c50b89c094db)))) (q (q (q (w 0x3dc07c88f694df 0x8e41154a439486 0x29ce4a2801094e3 0x257453ac4a712f9) (w 0x29e6406855e94ef 0x1fbc3e5447788ee 0x23ec0e288ee94f7 0x29fe147821a94fb)) (q (w 0x20ac4144a8183b6 0x2a163dc88269507 0x1fe2543c23d0455 0x1b1437f4a899086) (w 0x2a360d8812a9517 0x21023bfc77f0439 0x1c0c50f8a5394a6 0x7cc10c4a8f8c0a))) (q (q (w 0x1aea549c5c91523 0x74c10d4a95950a 0xa3c1a24a978506 0x2a6e4e4848c9533) (w 0x1f943a687cf1082 0x9e410c474d8aba 0xa8408f822b0086 0x4254eca9701a2)) (q (w 0x464089889d913a 0x27b44514a9f822e 0x57a54fca9f125e 0x14643a64aa189c2) (w 0x174414782188e9b 0x2a960dd83469547 0x1b82553c82b1075 0x2ec4314aa989c2)))))) (q (q (q (q (q (w 0xf741f0857e9557 0x97c12b833c955b 0x10342618546955f 0x160a206c1910312) (w 0x1b4c3474ab186ce 0xeec50688089567 0x20ac3e948098c2a 0x122455ac8470fa7)) (q (w 0x1eb641587ac956f 0x2aee1d48ab98fd2 0x1b243874abd8aba 0x2b06411873a957f) (w 0x1802561c35b0afd 0x2b162bf85830482 0x180411e82410435 0xc56087b6958f))) (q (q (w 0x274c2aa4ac18776 0x1d1441b86e093a7 0x2b2e4e886e09593 0x208c3db4acd8abe) (w 0x2b4628c8488959f 0x20e43d54ad38d52 0x17c10d4ad58f8a 0x4ec27984c880bf)) (q (w 0x2b66150822a95af 0xaca56dc5fb0b01 0x76c2c04add83c2 0x2b8650b86fe95bf) (w 0x35a3a0c7430e81 0x11c0fb47438546 0x212c3f6855495c7 0x11ba572c9cd0a42)))) (q (q (q (w 0x1fbc3eb4ac39586 0x1222574c78f15cf 0x1e841b04aeb8d62 0xeec3d983618e6e) (w 0x3be0778a608f43 0x1a3a576c6bf0db9 0x3842394aef8d96 0x1b82578c69b09b6)) (q (w 0x27442af4af38d7e 0x28b6516855895eb 0x1b7257bc80d0ab1 0x11cc3e387471076) (w 0x2bae22a8aea8f8f 0x194257ccacb0ab1 0x156257dc657047a 0x1b441154afd942a))) (q (q (w 0x2c063f787b095ff 0x1572581c1ab068d 0xb9441d4b05885e 0x1b843378472960f) (w 0x1d2441d87cb1613 0x1d1e3c4878b0e8e 0x1cee39e873b0005 0x2b4239ec6970e8d)) (q (w 0x115435484731416 0x1d2609c818c8e8f 0x17b21ecc3d90db9 0xeec3d987371006) (w 0x1ece06c84708f13 0x1e423bbc74b0eed 0xa8c00847918e96 0x2b460f8822a8f97))))) (q (q (q (q (w 0x2c2e19e83050df9 0x1b723a5c74b0f19 0x10a41d1478d8bce 0x1df63be821c961b) (w 0xeea587c66f0db9 0x19bc37047b78f6e 0x1f1441b846f1623 0x206c40c47458e8a)) (q (w 0x191441bc7eb1033 0x4ec2644b138abe 0x1eba58ac6cf0a7a 0x34c15347af9036) (w 0x10a4217885e81a7 0x2c5e03a8170854f 0x1bfa58cc5fd0b01 0x135c2374b1b8ce2))) (q (q (w 0x1cdc39a8002963b 0x2c7e09b818c8e6f 0x2c8644784db08e5 0xd8600183610e69) (w 0x1cd63eb8a310df5 0x2bfa518c4db0ab1 0x80419e4aff8bca 0x2c961ad846e9647)) (q (w 0x2b4a593c1b50679 0x1c4257ec51915fa 0x11545694b298d92 0x2cb61b785829657) (w 0x1572597c13702d9 0x642598c48b142a 0x14644764b338212 0x4dc06b4b3591ba)))) (q (q (q (w 0x2ce61928718966f 0x2dc05d807b0891 0x10a45984b3b8372 0x2cfe26d8872967b) (w 0x38434d84db0e8d 0x2d0e084812a9683 0x2ec05b83e30891 0x2d1e03480ba968b)) (q (w 0x2bc25a4c13b02d9 0x29e622a84db14f2 0x1a3a5a5c0d908e5 0x1b7a5a6c2ed05d6) (w 0x15525a7c5eb05fa 0x28542aa4b518846 0x2d56025812a96a7 0x28343f04b578212))) (q (q (w 0x2ce2296c52d0776 0x9840514a0d8da2 0x2d6613a83329673 0x1ac41648ae9091d) (w 0x2d1e1488b4695d3 0xc3e293830f0dfd 0x278c583cb070dc1 0x1a6417f80e109ce)) (q (w 0x195c1f0865296b7 0x2d7613080a687c3 0x1c162c9866d0e09 0x2d7e24786730b25) (w 0x271a5b0c4e713c5 0x1b2437583410bfa 0xd1c14489c696c7 0x8e41594b658682))))))) (q (q (q (q (q (q (w 0x2d9e11e86eb0d0e 0xd045b4c1e113f1 0x2c1c2394b6b8566 0x1afc5b6c4e7160f) (w 0x181437d4b6f8d2e 0x2dce273847296e3 0x211a5baca530c85 0x1e40b84b779056)) (q (w 0x2dee313822a96f3 0xae20ffc77703fd 0x26d23bbc3470472 0x282c2394b7d8a4e) (w 0xd6c2c24b7f9386 0x5c4276814a9703 0x7041a3823b02d2 0x1664513848e89db))) (q (q (w 0x2e1620786309707 0x184e308861314b9 0x205a5c3c6730b2d 0x148c52e4b899056) (w 0xf542f58311062e 0x18fc37e86fb07ea 0x20ac40988470c86 0x16643fc87fd1086)) (q (w 0x181435386bf03ce 0x278c505848e8ff3 0x2e2e22a86ad06f2 0x165a5c6c5271381) (w 0x1f5c33a87ef1002 0x200633685928ceb 0x1ab4247867515d1 0x2ba60db8b6a8ceb)))) (q (q (q (w 0x21025b5cb770ff9 0xa2c4fc48419412 0x2dde1a08a09868e 0x22c23ffc81b0ffd) (w 0x206e4bf89b70a4e 0xae25c7c6310b51 0xa244fc4b9181ee 0x2d925c9c341068e)) (q (w 0x1a1c15a41c7838e 0x132c06c86ed172b 0x20a25cbc46f08ea 0x1afc35d86e1154e) (w 0x2e1c2474aa78d22 0x2e6e4e588249733 0x2e761bc86bb0916 0x12325cfca050d75))) (q (q (w 0x2e8622a86bb1736 0x270a5d1c13905dd 0x2e7c4df4ba5956a 0x7415c4ba78d3e) (w 0x2a14239401b8036 0x21042394a858d76 0x1a5c2738455171a 0x2954446897d115e)) (q (w 0x210606c89b3136a 0x158c07b819105aa 0xfc01c812b094a 0x1cac39281f70086) (w 0xaa40fe8aaf0682 0xb544d14ba9838a 0x16fc2da89549757 0x2ebe2f38584975b))))) (q (q (q (q (w 0x2ec6095803903ed 0x179c1e080850489 0x1afc0c587c70292 0x210405d84e70d2e) (w 0x15b42b189b3136a 0x7143958725066e 0x25f422a888d01b2 0xeaa042ca55094a)) (q (w 0x1f1441c87ab1702 0x10b4273869713c6 0x21ac4d985bd009a 0xa2c14486eb135a) (w 0x8ac0428347047a 0x1a1c34582a10562 0x3ac07d80d91346 0x3dc44682a914aa))) (q (q (w 0x2160e284a512fa 0x132c27386ed1365 0x1e3c164866313c6 0x1f5c42187ef0f86) (w 0x43429389c30f9e 0x8ac45789b505d2 0xd1c11c89f9138e 0xac635889a3060a)) (q (w 0x1cac3928b691081 0x268c04282b30562 0x22341548a5501b2 0x714252897d01ee) (w 0x279401f803913fe 0x7140fe854d1762 0xac612f894503ca 0x198e12f804303ed)))) (q (q (q (w 0xba43c7c5f10dd5 0x25ac30289668faf 0x198c16a82b09703 0x25b2158c1fd1752) (w 0xb544be466385aa 0x129433184551753 0x78415c4bb18952 0xf3c04b80b89767)) (q (w 0x13ac2b28089052a 0x29c25dac5fb0be2 0x2e945c64a7184b2 0x2ede358810d0a4e) (w 0x36407b8b731119 0x1045c74bb98d2e 0x49c4f28085013e 0x1a0418f89450242))) (q (q (w 0x2e3e4fc8bb30d16 0x2edc45789f915ba 0x1cb439289b3136a 0x2eee254896d0e56) (w 0xba43768bb50dd5 0xacc12c8b6714e2 0x1f0c5dc89b3068e 0x149c4e187cf1086)) (q (w 0x71457488af021a 0x3dc35884a912da 0x25144f2812701f6 0xa2c5c747cf936a) (w 0xd1c12c822b0656 0x7140fe87cf0542 0x105c2d447cf9776 0x1a2c0428041014a)))))) (q (q (q (q (q (w 0xc841a382390566 0x1acc0e389c70646 0x48409389e50f9e 0x2165dd8945038a) (w 0xae4052c2a114e1 0x2140e3c347056a 0x153416a89ff1776 0xd02042cbab038a)) (q (w 0x78c4f647cf838a 0x8e4115825b0322 0xcf415a82b90542 0x26cc4da8bb7115e) (w 0x1f3c39587250ac6 0x12a44b68945038a 0x2bc0ab80ac84b7 0x20e4026842d0ea6))) (q (q (w 0x22c04987c510d6 0x26d40c88bb916de 0x158c42089b3135a 0xd04395872d0e4a) (w 0x3dc09089e5111a 0x27fc4b6825b01b2 0x714154854d128a 0x2145d584a50952)) (q (w 0x21616a82b11762 0x1ec43f7882f0d75 0x26b43fc89b4815b 0x1cac39687251366) (w 0x55e46589431342 0x2d9c4d687f91365 0x27e44da834716ee 0x19d408688af0646)))) (q (q (q (w 0x79c0ab8341060a 0x27fc4cb83790b6e 0xb544d089431196 0x7142a68bab010a) (w 0x2162528ba91762 0x2e820abca9516e5 0xac6349825b8d46 0x1d4e36e89f30c89)) (q (w 0x1f2a3d8c5750b51 0x96a3e2c2b50036 0x1a2c159425b8a4e 0x1f3e35985a48f97) (w 0xeaa3fcc7cb0b01 0x10b41d5484186b6 0x2ba634582b693e7 0x2225c7c25d0e21))) (q (q (w 0x1d040014ba187de 0x170435b85a48e83 0x4344564ba98aea 0x2ed61bc85989763) (w 0x27b45ddc1e30571 0x4ac02887c493db 0x24c05d47c593da 0x1f1409389e513db)) (q (w 0x2edc13988af10d6 0x15b44d989ad136a 0xd1c395872d0e4a 0x12944a2896d12fa) (w 0x21413681c50952 0x1aa4187408585aa 0x1a4c22a8156861f 0x15b65c4882882af))))) (q (q (q (q (w 0x1e0038005023d 0x1c620abc6a302ad 0xb5448f47c58c06 0x245a4a2c2d11053) (w 0x1e7c3ce49e586f2 0x2e2601181708f3b 0x251255acab50919 0xde45c14085810a)) (q (w 0x1c425dec6a90c0a 0xfc05b4bbf95fe 0x27e41a24bc18072 0x20ac3fe4bc3836e) (w 0x20ae3488b608ffb 0x265a5d3c691174d 0x3845b94bc58b52 0xdcc5e24bc78d36))) (q (q (w 0x2f262ba859e978b 0x1da25bfc45516fd 0xb5448247698f3e 0x2160428bcb859a) (w 0x2bfa535c6a314d5 0x188638b87130c42 0x2b3e1dd8acf0f45 0x256a5e6c5e90f41)) (q (w 0x22c25e7c5bf0b76 0xa2c1a34bd1821a 0x2f56341858497a7 0x2bfc11583250e25) (w 0x1a1c2ef86ea97af 0x71e1a082b5038e 0x1c5638a867b0e2d 0x1bb238bc10d114d)))) (q (q (q (w 0x26fa5eccb6714da 0x105c4eb4bdb8a4e 0x1246012849093af 0x2ce25aec03f16b9) (w 0x17843174b39807e 0x18b62f0862c8c5f 0xe5a1ccc3550731 0xd5c235439786aa)) (q (w 0xdc61a9837088d7 0x1802318c5e10c61 0xbac06946018bbe 0x2e162f08b8481a7) (w 0x17ba5eec0f70569 0x175c2f645ef8bae 0x7b60e581ec8bdb 0xe1a1b1c34b06c5))) (q (q (w 0xd341c24387869a 0x185e2ec8616870b 0x15ca30ac5d90c29 0x7240e845738bb6) (w 0x16e02d8a928393 0x276a0e8c6ad1371 0x1aac51e49b98d4e 0x2a4e34b8b72947b)) (q (w 0x2f6a553c69f154d 0x177c5634b738d52 0x2e4e0da8b92958f 0x2a3a12dc69304b5) (w 0x14941fe4a8f8d42 0x1d36351874c87fb 0x1f1a5c1c6ad1705 0x1ab45ce47c78d2e)))))))) (q (q (q (q (q (q (q (w 0x1c163538704973b 0x2ef25e6c5d71799 0x17643094bbd8b5e 0x13b611084ec8c27) (w 0xa39fc73f0005 0x1d5c06340038e72 0x1ce63bc821c818f 0xeea10ec77b0439)) (q (w 0x1eec1dd47578f6a 0xeee3de83ba8ef3 0x100a3bdc7bf0805 0x1f6c25c44038f82) (w 0x1eee3ef84b88f6b 0x15ca25cc7dd0971 0x1fdc2b947bd8fe6 0x15ce3fa85728f7f))) (q (q (w 0x19e23e0c81f0cf1 0x210c3bd46799042 0x1ed641c87b48ef7 0x100a3e0c8390f81) (w 0x1fbc3dd44038fde 0x1d9e3cf87668f77 0x31a3aac79f0ea9 0x20c439c40c78f3e)) (q (w 0xe41980028e73 0x1d5a10ec8330439 0x208c3ad47579066 0x1dbe411876e8eb7) (w 0x1e923cfc8230f45 0x208c3de47a39046 0x1d863f187608f4b 0x1de239fc7e30e7d)))) (q (q (q (w 0x1e5c3a847798fc6 0x1d8e3cb87628ea3 0x1d723bac7970ee9 0x1e5c3ca475d8f2e) (w 0x1db63cb876c8f2b 0x423cbc93d0021 0xd5c00843c5878a 0xd4e1a9801086af)) (q (w 0x423dec8bb0021 0xd2400847db9276 0xd561aa80108693 0x421acc3590021) (w 0xf2c00843bf877e 0x1f7646b80108797 0x423efc9270021 0x243400847e39256))) (q (q (w 0x1fce4a480108fdf 0x423fac94d0021 0x24bc00847f79282 0x208649b8010903f) (w 0x42411c9330021 0x2174008483191e6 0x4643d80109067 0xf3a007c00f079d)) (q (w 0x341e740098012 0xf3e0e687be801b 0x1e922b9c1cd0ae5 0x1aa41fe47a5839a) (w 0x1efe2d98b9c87fb 0x2d8a41cc34b1799 0x3c53948438e3e 0x21764d18009001a))))) (q (q (q (q (w 0x194243dc1db0571 0x3245dc5f3087e 0xada46bc52f0a66 0x23f2479c1db0546) (w 0x194a486c8f506f2 0xca2493c5c70c32 0x1b2455f871304ce 0x11741bd873a9257)) (q (w 0x23f2497c48d0916 0x270a499c9030c0a 0x15b432249378d46 0x15b62dc842d0d76) (w 0x16842fa81f115fd 0x1acc30c89270e22 0x24249dc5cd0aea 0x99405b40918ea2))) (q (q (w 0x9c159475184b2 0x116422b8ac0927b 0x252621483aa9283 0x1bc4376823d14d9) (w 0x29b63648712929b 0x2b06144827f0455 0x2a2a5b1c3050679 0x1a1c3774a8b8a26)) (q (w 0x2f3628a8558973b 0x1bb25edc2a11745 0x155437f84cb0d7a 0x175c2ec863e97bf) (w 0x14ec2328ad68c7f 0x46c06b4ad78d96 0x2b044354be188ce 0x20142f74be39346)))) (q (q (q (w 0x285c2ac48058ef2 0x13342898a8b17cb 0x2fa6289855897cf 0x2f325f5c6b514d9) (w 0x27242394bcd899a 0x1f9c3f287b913ce 0x14e442e4bed8ab2 0x2ca45f5841317df)) (q (w 0x9741154bf18d6a 0x2fd6049819097e7 0x1c7c2a1832317d5 0x2fa62688be897ef) (w 0x2fe61f482890111 0x1c0a5fdc1e70b2d 0x1bb25fec3190a42 0x1b2451d8bf107d6))) (q (q (w 0xfac277885c97e3 0x2ffe3648a3b0dda 0x30062a0853b10b9 0x24006800f0fdd) (w 0x2400687f49807 0x18405e4c059356 0x1544f6406180ea 0x27b62f3863c80ab)) (q (w 0x24c603c079016d 0x302e212855e9813 0xc0a189c3130dfd 0xb8439c87938f26) (w 0xb8637286dd0bba 0x1b82606c5dd0db9 0xbd617a8c0f8d86 0x29ca608c6b50e31)))))) (q (q (q (q (q (w 0x1bf2030c06100aa 0x11ba125c24b049a 0x28ea609c34f0696 0x175c6064c158e3e) (w 0x305e11686e4981b 0x306644c85431245 0x195a60dc3ff0b25 0x1ca44854c1d8c32)) (q (w 0x1bea60fc947127e 0x26a2610c5dd0bb2 0x308e4d28919140e 0x309638d871f1239) (w 0x309449187291361 0x248439189b6984f 0x167a613cc27135e 0x10741d44c298716))) (q (q (w 0x30b601583529857 0x11fa60bc22f182d 0x300a617c45f020a 0x202c30a4c039236) (w 0x30c636386fc9017 0x28ea619c7ff1059 0xf544e24c358bf2 0xa2c1a143d387a6)) (q (w 0x1c8c19181ab0c42 0x271611a87888687 0x207a61bc8110c29 0x25e40078009001a) (w 0x2ae655c83aa9873 0x1c62030c1a900c1 0x2aec2af4c3b8d06 0x30f622b846e9577)))) (q (q (q (w 0x1c0638186650e01 0x1c0e28184f310b9 0x1c0261fc6cd0ddd 0x271c3104b6b96d6) (w 0x271c5df46218e46 0x1c8c1458281177f 0x310e18b877e9883 0x1baa622c41b0aad)) (q (w 0x2f944df4c478d9a 0x3126233849e97cb 0x30b2625c6bf15f1 0x144c3bc4c4d801a) (w 0x144c3db4c4f8a3a 0x3c6024c518a3a 0x13842ac4c059356 0xa2c140822a98a7))) (q (q (w 0x179438789aa98ab 0x30d44e34c578bc2 0x2ae655c8554986b 0x2fea62cc293068d) (w 0x20342384bfb8d5e 0x1564406847298b7 0x24f649e82b498bb 0x1bea62fc2670c5d)) (q (w 0x1bea630c559142e 0x24c05b4c638d7e 0x319e39d8c5098cb 0x24a260dc3771835) (w 0xdcc1d14c699826 0xd2c1d1892498d7 0x186432a4c6d869a 0x33c0a54c6f8b8e))))) (q (q (q (q (w 0x31ce214855498e3 0x142628683c10a11 0x2342286c7ed105d 0x293c15a4c75859e) (w 0x21cc15484db18ef 0x2f7263cc68117ba 0x6845184c7b8d02 0xfb40b3808898fb)) (q (w 0x2e405d823b0042 0x8ee22a8a8482cf 0x2d9c14a87d70455 0x1f5e472834704b2) (w 0x1dde3928777138d 0x1aea63fc72b038d 0x11ac3474c818b66 0x25c21c81669907))) (q (q (w 0x1f743eb800d00a2 0x31fc07580fb0682 0x13e4275872b11ca 0x234416788e8990b) (w 0x2f62642cc85190f 0x23441a0834704b2 0x239464288e9059e 0xb4c4744bd98e56)) (q (w 0x2f64644c8d3190b 0x322e0e28c8897b3 0xb4c4694bd997b2 0x323e2a68a10991b) (w 0x55c43980f718e9 0x23ac06c84a511ba 0x1ddc1a04c9197b2 0x1f72649c7250eef)))) (q (q (q (w 0x225408881151776 0x234464988ed176e 0x4ac25288dd059e 0x239464788e91922) (w 0x234c6458bd911d6 0x16e44744c8f990a 0x12b446c88e7191e 0x2edc5bb8894991f)) (q (w 0x271a648c72d11ca 0x324e32983450bea 0x310635986191881 0x315418ec31d0681) (w 0x3214469872d1916 0x322c1a38c9591ca 0x32144698c8f0e5a 0x284464888dc992f))) (q (q (w 0x323c64b88ed094a 0x322c5ec88eb0a9a 0x31d2647cc8511a6 0xd1c18d8a710572) (w 0x1c2648c8e50682 0xcdc0c88035016a 0x1c45b4833c80e3 0x31d4472801b0572)) (q (w 0x48c4748c910ac6 0x32144698c8b024e 0x22525b4c4ad191e 0x2f644758b69176e) (w 0x324625288dc96d3 0x17cc32c4b6996d2 0x324e30c8c92992f 0x16cc47388e1192a))))))) (q (q (q (q (q (q (w 0x23942d588e90b72 0x1c9464584ad11b2 0x161a64ccc8511a6 0x8e411e842d1082) (w 0xd045b289c710aa 0x239c35d882f1602 0x23a43518347192a 0x323c0258c8b11ca)) (q (w 0x1c945ec88eb0d2e 0x23b464c8c8511a6 0x210625688d916d2 0xeac64dc35b175d) (w 0x2c0411c842d0ada 0x15d441789c710aa 0x9b435d834116ca 0x239435183470ba6))) (q (q (w 0x239c46c87250d2e 0x21044748347192a 0x322c5ec88eb095a 0x234c3928c8f0096) (w 0x2da44768c99190a 0xe42d4456d9922 0x21063a582ae8073 0x15b62a6856d1421)) (q (w 0x1232508c42b10a9 0x28542464b698cde 0x1572647c5591917 0x1baa648c6bb0a1a) (w 0x2b244224c958bfa 0x138417f89bf0d7e 0xbfc3378af89933 0x1f9c3dc869b178e)))) (q (q (q (w 0x1aea57cc4d90ab2 0x10a46484bc78b72 0x28d42464c918b72 0x1ac44e589e7146b) (w 0x1b841568472993b 0x1afc64e88350f86 0x327e22a869b09b2 0x2c4a650c42f0c89)) (q (w 0x9d613a8ca3885e 0x164a652c10d191d 0x1c02653c60706ee 0x20dc2af4ca98c0a) (w 0x271c1a04cab8c86 0x2152657cbd3195b 0x6540e1826d1946 0x24da651c341067e))) (q (q (w 0x32c644a88dd0a36 0x32c2659c10d126d 0x32c608481150232 0x32d646c85b311c1) (w 0x298265bc0fb1775 0x1efc4704cb981d6 0x237444a85a50a36 0x46408a80450086)) (q (w 0x1c8c5314cbb8212 0x16942d688e0997b 0x10c02285790562 0x4ac59a88e70212) (w 0x6ec503872900b2 0x234c37786ed0fba 0x1a04343868b0546 0x21cc15a82d30572))))) (q (q (q (q (w 0x132c26c84db11d6 0x129c46e84ab11b6 0x2eec2b688df11d2 0x330620d83b6997f) (w 0x15542d58cc386b6 0x1ee43f282b108de 0x22543e889cb0a36 0x42408a80451962)) (q (w 0x115434980590256 0x2bd657a86e4998b 0x23746628a610fb9 0x12ac46d88e9094e) (w 0x2eec2b68cbf11be 0x225428d8ca494c3 0x115453081950362 0x237435184ab11b6))) (q (q (w 0x15b446f88e9094e 0x29864748c8d197e 0x24c05d8bf90171 0x106c42a8895076e) (w 0x15541b9819f032e 0x2fe643984890ab2 0x157c391842f11cd 0x24c42a819f0682)) (q (w 0x146c44a83230322 0x234c5fc850f166a 0x1ee44e587e7190a 0x8ec23985ab0f86) (w 0x3ac43987dd09b6 0x48409380fb01ee 0x237c53080d9024a 0x236c22a86930ada)))) (q (q (q (w 0x129c46e86a30956 0x1e405e4a6191d2 0x23a45308c7497f3 0x31d636386fe94c3) (w 0x1aec642c50d0aa9 0x742646c6a30a36 0x4945d94b87970e 0xb3c14588d1068e)) (q (w 0x239435a88e90c42 0x6c45bb4cbf8e46 0x32fc46e851b112a 0x15b446f88e50e46) (w 0x31dc4684cbf8a1e 0x23a425782cf08da 0x31de2b68a610d02 0x1a1c1508bf30e31))) (q (q (w 0xcf415a82b90472 0xb3c25788d101fe 0x31dc530856d11ca 0x22540d8832311d2) (w 0x15b446f88dd0a36 0x67c4394bf38a1e 0x1364343855f17ba 0x9fc475871910aa)) (q (w 0xd0419e871f04ba 0x2cfc2af4c778642 0x283259fc1950376 0x9b456086430c06) (w 0x215444a8323067a 0x136c2af819f032e 0x2bfc3e24cc591ca 0xcf413682390c86)))))) (q (q (q (q (q (w 0x8e40f089c68473 0x331443980f70572 0x1fb440c8b3f18ee 0x1aec468882f105a) (w 0x1a4c2dc82cf0d4a 0x128435a88db11d2 0x32fc473842917e6 0x23642b688df11ca)) (q (w 0x319a11cc50f14c2 0x11c422c835d06be 0x1f7426d802f08e6 0x3dc07580fb10e6) (w 0x238c46a88b501b2 0x1c6038833c8f8b 0x2ecc00e89f90682 0x1ee43e282b90256))) (q (q (w 0x23942dc86bb104e 0x22540d8850f11b2 0x1c25f9c6930a42 0x4ac5d9801d13f2) (w 0x209c3dc87c50572 0x1a4c28788d90d76 0x23945f988e716ee 0x7629088950362)) (q (w 0x191c5a684950b3d 0x2ddc19e818d18aa 0x7842c040718d6e 0x1c44fc87c58bea) (w 0x16ac2d988e10aea 0x143c46c801d11ca 0x45c5f988e70362 0x236c4748521112a)))) (q (q (q (w 0x23a416788d10942 0x8e44768b350d56 0x76530856d11be 0x239a038c4970321) (w 0x1c8c47482398b72 0x2fce0868b7e966b 0x3242633c6a511d1 0x31de47388e90d22)) (q (w 0x894472833f18aa 0x1c8c63b4cbf8642 0x1acc30c8bbe98ef 0x16cc15c88e103c2) (w 0x2a0c65786bb024a 0x156464887e911ce 0x31dc65f88e50d22 0x31de1918340977f))) (q (q (w 0x2efe6338bbf11d1 0xc8c42a81991129 0x654472834116ca 0x1aec2148c84997f) (w 0x32fc3918b3511ce 0x319c5df88e90d22 0x32442f888e6966b 0x239c4e38ca2977f)) (q (w 0x2efc35c85f10bfa 0x179c65f8c6711ca 0x23ac38f86c90dd6 0x298446c801d166a) (w 0x1ae6474856d11be 0x215447381c318b1 0xd0259ac42b0852 0x2efc37547d78fae))))) (q (q (q (q (w 0x1bfc47586bd0cba 0x6c444a831915ca 0x15543f289e7032a 0xa4c11c86ba977f) (w 0x1bfc475865d0fae 0xd041a38305137e 0x1fa44f38a83177e 0x2cd447485550fca)) (q (w 0x298446c856d11be 0x1ae44768c67003a 0x236c25088dc8faf 0x19743308693193a) (w 0x1f943f48a830d76 0x23a421485b90aaa 0x15b446f872911ce 0x319c00e8a6111b2))) (q (q (w 0x17b41dc8614966b 0x16cc3c088071022 0x1aec11a8311062e 0x2a0c37089bf0df6) (w 0x1f943f489cf13ce 0x1afc2aa89d30fce 0x65c18146158d22 0x27e43ca82db112a)) (q (w 0x78430e88070456 0x8d42c086550bda 0x1b842ac85750bce 0x273c3f688e10dba) (w 0x211442585ab0b66 0xcf418289bf174e 0x10ac21188550526 0x1a4431986150836)))) (q (q (q (w 0x22d447288e90e5e 0xaa419688df11c6 0xb6e47688eb0d7e 0x18cc0e18a110c29) (w 0x23ac474872f05b6 0x1ae447687d7166a 0x15b446f88e3116a 0x319c00e8a6111b2)) (q (w 0x14465d812a803b 0x11fc3ee857b0922 0xad4345868d0546 0x1a4415c823f0046) (w 0x236c52781bb02e2 0x138426c887311d2 0xb6e63c84cb0552 0x1a34377857d08fd))) (q (q (w 0xae4181c2b50d0e 0x15ee15488db149e 0x4ac1f78051010d 0x78c0f087dd1962) (w 0x2cfc07b82b902e2 0x1fb434382a30dde 0x20944178bdd1396 0x1a4c26d86bb10e6)) (q (w 0x23a421485b90af6 0xb6c475872911ce 0x21ca16dc4cb11b2 0x15ec34384db17ba) (w 0xd1a2bdc4cb0dda 0xae415a8341014a 0x13644398a4f0376 0xb6c2bd88eb09c2))))))))) (q (q (q (q (q (q (q (q (w 0x237c47282a9003a 0x321c6338a610ada 0x29606c8b54803b 0x2caa00ec01d1911) (w 0x15d42c042db86e6 0x26412b80b68adb 0x1aa44df457b83ee 0x18561bc848a8afb)) (q (w 0x156235cc501140d 0x182c37d479595c2 0xdd41fe877a8faf 0xff64f389cb0c16) (w 0x2dc2408ca270b25 0x294c31e48558d4e 0x28463548b7e912b 0xcf2513c1ab18ed))) (q (q (w 0x23aa0dac1b51582 0x2a245af4a4f940e 0x97438a4a539396 0x54e0a9817c94c3) (w 0x133c288845b191d 0xd041738a7082fb 0x1a5c6094ae1868e 0xa8c6164b3589b2)) (q (w 0x11ba59fc2b9056a 0xbe4579883b05ca 0x9a40c84b5589ce 0x272c5694b5f8e2a) (w 0x2c160cc8b0496e3 0x32dc1a480c911e5 0x146c0cb8c8e977f 0x23c262cc10d185b)))) (q (q (q (w 0x2a0449f4c67859e 0x16fc2dc804b11aa 0xd341d183a50b56 0x16e45864c798696) (w 0x27ba586c34b069a 0x242a4f7c34f069a 0xe242cf4c8585a6 0x1c3a1c4c6b30c4a)) (q (w 0x51a643c6b30c32 0x2352644c1bd0366 0x1682651c3a70b7e 0x282c6094cb18402) (w 0x282e34986a513de 0x1a46514cbb9136 0x216c0e1812b0096 0xd2c1a68c790856))) (q (q (w 0x24c462c892c9947 0x1a941a784a90942 0x146c5164cbf8996 0x6c40a34a2d925a) (w 0x164c49a41478376 0x1c8c38a86030c32 0x24fc44d850f0646 0x27bc24485bf1296)) (q (w 0x24b44928ad3161a 0x12a425084ab1262 0x1a941a8834f069a 0x2c044128a891396) (w 0x2d0c2474cc5905e 0x272c352834d125a 0x24a423a80d9104a 0xd3c41387b90696))))) (q (q (q (q (w 0x24fc60f8a569687 0x24c459a8b0d128e 0x216c0e18b43094a 0x16fc1d3804b009a) (w 0x2c04196834b069a 0x1ee46628929105e 0x281c4a54b43904e 0x24b459a8ad3128e)) (q (w 0x249425684a71262 0xd3466289291686 0x272c41387b9069e 0x1c7c5134b43904a) (w 0x251c4a588791136 0x2cd456984db13de 0x12b42538931125a 0x209c3dc834f069a))) (q (q (w 0x15ba513c8251396 0x16e420d893f0e5a 0x4ac02583a7074a 0x12240e281090a1e) (w 0xd3449684af091e 0x20944e5834b069e 0x3316492882f1602 0x24fc43c828f1549)) (q (w 0x2cd458684db183e 0x249466284a51262 0x31a423a80d9144e 0x1a941a5834f1252) (w 0x2c0441387b9065a 0x289e5a188d5105e 0x1c8c662c28f14c5 0x27bc4a5893f1136)))) (q (q (q (w 0x24b44928ad3161a 0x12a425084ab1262 0xd345a188d5144e 0x20944e586a5069e) (w 0xae2513c82f1602 0x7641a44ae195c2 0x2d0e15a82b90546 0x741678bbf11e1)) (q (w 0x14043774bbf85aa 0x33262fe8a3a998f 0x1bba0e4c76f0391 0x964543476f8bf6) (w 0x2a1e49c8341068e 0xd3c1a686b1091d 0x15de2bb86ee9997 0x33360d780690255))) (q (q (w 0x28f2667c6030b25 0x2efc4a14a3d8d7e 0x334608e849e977f 0xada669c5f10b01) (w 0x4540c84cd583b6 0x1c4a644c00b1912 0x15fa62fc70f18be 0x132c634436786ce)) (q (w 0x336628c8a3c99af 0x1a44485871f128d 0x2c0441786bb05a6 0x336e3528b0d0b72) (w 0x336c49f87231909 0x15c10c4cdb924a 0x26fc15d87c099bb 0xb4c60f86910d7e)))))) (q (q (q (q (q (w 0x2b9c3d7884b161a 0x146456987d10faa 0xd344928cdb1296 0xaee3528351069e) (w 0xaca66dca1b1251 0x2a5c12b822b05d6 0x76c2e782170436 0xb5416788d511e2)) (q (w 0xaec49c890b00b2 0xaee4a18bbf05a6 0xbae36684c70291 0x2b2263c2d31285) (w 0x2492056cb0d0b72 0x33860568cdf894e 0x12844944ce38d26 0x1b5460f8ce319cb))) (q (q (w 0x27e419e4ce78d4a 0x16ac0d88a9719d3 0xa3c4e686bb1136 0x23544f3882700ae) (w 0x2cd416a87c30f72 0xb3c47884a11252 0x339c4a3872f0d22 0x1a9449c84c71216)) (q (w 0x252c496854d1286 0x1c8c671893e99cf 0x128449482d31216 0x2efc15d892d19ce) (w 0x2a0215dc9430d4a 0x16ac46a88f100ae 0x1a9435d82d5059e 0x132c52b89469503)))) (q (q (q (w 0x209c3dc8c13166a 0x1a4c671893f1502 0x321435284a11252 0x304e15d8943177e) (w 0x2e5c4a58b710f85 0xd3416788f1140e 0x3214349834b069e 0x242c0a38c7696e3)) (q (w 0x272c569894b05a6 0x282c634889b0f86 0xd345b884cb0982 0x1a4c236800b069e) (w 0x11dc0cf8878828f 0x216c06c80f7085e 0x2e4c08a812b127e 0x209c44d81b11502))) (q (q (w 0x1ee4505890b11e2 0x2cd426c82d3059e 0x12bc02c8147128e 0x24b42a6834b1272) (w 0x51e4a1869308da 0x15c0d880ff0255 0xb3c46a890b11e2 0x2cd608a82d505a6)) (q (w 0x70c05d4b719252 0x106c215828f10b6 0x328c63c893f007a 0x3fc2558925161a) (w 0xb3c00e88f100ae 0xb4c3d7890b05aa 0x2dc444d89ef0faa 0x304c49681471252))))) (q (q (q (q (w 0xaec4a186a5177e 0xaee3dc8cd6828f 0x131c485872b0dd9 0xbac0a3893109ea) (w 0x24fa27acbbf0016 0x249463685b90dd2 0x1cac2b7841b095a 0x27c6444b0d838a)) (q (w 0x13e40a4800d05ce 0x27bc44d8b0d0982 0x1f2428789cb0f5e 0xd3423a8a1b0f86) (w 0x1a941a5834f1272 0xbae349800b05d6 0x3640708ae111e1 0x24e439581c505d6))) (q (q (w 0x13d44948c8510f2 0x51c4988943177e 0x15d40f987ce85d7 0xb9c1a044f5871a) (w 0x242c39586f1150e 0xbac0de84fb098e 0x24b2175c1471262 0x51c49882eb094a)) (q (w 0x1f3e14d87c085d7 0x286e06c80ff19b5 0x15c586c2d511a9 0xc8c392834096e3) (w 0x19e435f894b172f 0x27bc665889b057a 0x11d43e18a7b1396 0x1a941a8834b069e)))) (q (q (q (w 0x12944968691038a 0x32b24f7c4a91252 0x139c392887909da 0x226c5db8a0b1296) (w 0x27bc06c812b022a 0x1294254892d1252 0x2dc40e2800b1272 0xbac4a384c71216)) (q (w 0x250c5df81471262 0xbae1478658828f 0x1a4c41382bb144d 0x2f1c49f42bb9252) (w 0x29245ec44c78d4a 0x131c39581c505aa 0x24a434984ad124a 0x324a263c4a90576))) (q (q (w 0x282444d44ed9272 0xd14276894b176e 0x235449a872d051e 0x16e42df85b3127e) (w 0x1aec0e289390b56 0x1a9415d84c7128e 0x12b449284a5125a 0x321425489290d26)) (q (w 0xa8c23380d68577 0x2c32263c11301d6 0x17c462344ed8b9a 0x2826121860093df) (w 0x24fa505c5750b05 0x1c52513c5b90f1e 0x250a5b8c4070812 0x286438042bb8576))))))) (q (q (q (q (q (q (w 0x2efe364878e9433 0x2f66221807b0179 0x304e32c84090ca5 0x226a623c6230ca5) (w 0x3fc5a18b35197e 0xb5416788d511e2 0x2cd628088791286 0xd225a1c4630e85)) (q (w 0x24b2634c05700c6 0x6c4250889b021a 0x3fc169890b0256 0x4244a182cf11e2) (w 0x31b45a18c6898db 0xb5446a81470212 0x250c16788f101fe 0x65c28d85589687))) (q (q (w 0x21e44e5889b0fca 0x1d0c5ee8ccb0222 0x131c23182a3125a 0x3fc15d8931028e) (w 0x6c413c833c898f 0x2a5c54e822b138e 0x1afc35d894b0b56 0x1f444e587c1104a)) (q (w 0xd3c49c84811996 0x250c34886a506a2 0x24b23a1c2a10532 0x251c66a87430942) (w 0x131c63480ff166a 0x242c16788f11686 0xb5446a84cb05a6 0x28b444d47439286)))) (q (q (q (w 0x4ac0ca81b10942 0x2d0c2638c690e86 0x235448588f101fe 0xd3416a82d3059e) (w 0x1a9415d8931069e 0x32ea263c4cb1286 0x2fac1a0892d0362 0x1bc25d8a97138e)) (q (w 0x289c1f589250a0e 0x16ac49c871f182a 0x242c16a88d50d76 0x209c16788f105a6) (w 0xd3c265846f0f72 0x131c49486930696 0x1d0e4a186a50576 0x24b435d8a2719bd))) (q (q (w 0x1f0c4e5834d15a6 0x132c23787b9104e 0x24a4349834b069e 0x1a9415d8931098e) (w 0x1d0e3a1894b1286 0x16b449a81db0ad9 0x1b542d58c1f0dce 0xb5452c88d49137)) (q (w 0x289e4a182cf11e2 0x1d0c37581bb150d 0x226c51386870542 0x242c16a88d50d76) (w 0x209c16788f105a6 0xd3c265846f0f72 0x131c49486930696 0x21ea3a1c9430d4a))))) (q (q (q (q (w 0x1d0c284889b81ee 0xb5416788d511e2 0x131e4a182bb098e 0x1d0e0dd80f702d9) (w 0x76c49a81f3042d 0x209c540893f0b5a 0x31a41a4846f0f72 0x3fc07580fb1252)) (q (w 0x251c348834b069e 0x138443d85ab1286 0x24c40a3874310f2 0x51e4a384c70576) (w 0x76c10d88f318d1 0x250c0a38c8490f3 0x250a0a3c943161a 0xa4443c4935961a))) (q (q (w 0xe8c215885b126a 0x24fc41784ed1602 0x12ac49280ad0d76 0x1a941a5834d01fe) (w 0x250c15d89310d22 0x136454a846e815b 0x1a44352834b069e 0x13b64a182bb1262)) (q (w 0x51c27680ad1251 0x2b64a18c67128e 0x14641a5834d1435 0xb4c4858a071296) (w 0x250c16788f1015a 0x21ec15d8931098e 0xb5416788d511e2 0x307c37841479286)))) (q (q (q (w 0x1b54263894305a6 0x2b6056893f0be2 0x24b44a1869319c9 0x338405644c7828e) (w 0x1a940a3892d098e 0x2b615d89311286 0x1aea0a3c0eb11e5 0xf042a542bb8d26)) (q (w 0x13b60a082ee898f 0x1f8a42dc32517b5 0x1f8a43cc0eb01f6 0x18c246ac0e901ea) (w 0xa84159490b84ba 0x9e4523492583b6 0x2bc40cb8af69253 0x1acc2cf493189b6))) (q (q (w 0x168c35b8396926b 0xc5c52e493f8b42 0x1afc4ea49478622 0x31824a5c69709b2) (w 0x329a50dc4d90d7e 0x1ca43784a278b5e 0x291e61f822a945b 0x265252cc2e70291)) (q (w 0x62a540c5b30b72 0xbfc5544a5994b2 0x6642ae4a878d7e 0x105424f4a958856) (w 0x12ba54ec0a3071e 0x18ba554c12b00d6 0x1ef2317c269082e 0x2bde02b806311e6)))))) (q (q (q (q (q (w 0x1562586c4291575 0x146c1584b358a42 0x2f6e61985949687 0x2fae07580fb0f79) (w 0x2f6e3028bdb0d75 0x1232222c4450ca9 0x17c446644b7896e 0x17c42b64c158d7e)) (q (w 0x16ac2d988c503b6 0x30ce16a88b4983f 0x7141a389251251 0x2cfa61fc2d31172) (w 0x17c43fc4b3f97d6 0x7cc59f4c6783b6 0x15d459fc2170b06 0x31b616988b898d3))) (q (q (w 0x307c4644c798e56 0x30fc45a4c1f8b72 0x31e446588c705aa 0x16fc45a4c3f9196) (w 0x7c410a4c1f983e 0x76c492822b1252 0x16ec2d688b5118a 0x231c2f885fd1192)) (q (w 0x78458c4c798b56 0x32260d88340990b 0xd1c1a08b6713f1 0x2ca2649c8c70362) (w 0x319a651c6190d66 0x2efc4674c678b56 0x1af460a86ea994f 0x224c29083190dfe)))) (q (q (q (w 0x230c65386a51926 0x20944f388cb187e 0xb5463388b4982b 0x3fc43d4c679196) (w 0x22d434988bf194f 0x305435d8cad85aa 0x31b446586a518ce 0x76c6344c159196)) (q (w 0x22f445a88c500de 0x16ac60f85bb0b5a 0x307e60a88c91196 0x170c03781db167d) (w 0x10a446288bd0aea 0x14845fe8bdf0c0a 0x224c16a88b50632 0x1fb441289e71926))) (q (q (w 0x305446486bb105e 0x1a9460f8c3f1186 0x232c16988b9195a 0x33244948a66967f) (w 0x22d459f88cf124a 0x232c16982d51172 0x173c3fc4a67918e 0x74c56c47f983b6)) (q (w 0x2b6646382b9056a 0x22e459fc2d31195 0x3056533871f17bf 0x232a60fc5751851) (w 0x72c39488c917b6 0x2b625edcbdf039a 0x2b660f881f317d6 0x22fc1ca8b2b1181))))) (q (q (q (q (w 0xad41b980ff17d6 0x30fc46189d90b4e 0x230416d88be9853 0x19f435b80ff0b46) (w 0x17144ec8c29056a 0x230c16a88b515b2 0x20944e58603187e 0x2f6c46288cb0d76)) (q (w 0xb6e5338c15119e 0xa34321842f10a5 0x852429cc3304da 0x22d456c85c503a6) (w 0x224c46389f905aa 0x214c41289e717fa 0x22e439488c905b6 0x1aec416881905a6))) (q (q (w 0x233c5ed88c51196 0x30fc4618a67182a 0x2f6e0d8833c95b3 0x2ff4449885315b2) (w 0x22e439488c905b6 0x20b44f3881905a6 0x233c46586bb104a 0x299c61f88c3182a)) (q (w 0xb6c65688ca85b7 0x214e64e87e485b7 0x1fe2449c0fb0571 0x16e445a88bd18f2) (w 0x1ca446488cb0b76 0xb6e16d8bdf14ce 0x232a467cb6b0b29 0xdc216dc2db0d4a)))) (q (q (q (w 0x1a1424f4a6787ce 0x146437d4ad98e32 0x49c57b4b6b8d7e 0x30560ed88b497bf) (w 0x21ea614c4d913c5 0x319e1ca8c3f97d6 0x30ca634c2d51195 0xdc2633c8cb18ce)) (q (w 0x16042c188c90be6 0x15d40ed8cb70852 0x22fc26c85550b8a 0x1fb41cd82db119a) (w 0x22d428784a1105e 0x32dc3de4c6d98d2 0x31b424f81190226 0x129446186b718ce))) (q (q (w 0x232c34886a50d76 0x2bda3dec2db119a 0x76c10d81f317d6 0x16e4464828f1752) (w 0x31a445a87bd0b56 0x319c59f88b91196 0x1ef425388bc8f7b 0xadc6348c148f7b)) (q (w 0x209c3dc8a9301b2 0x1a945ee88710576 0x2ea616d88cd1196 0x85415b81f317d5) (w 0x232445a828f03b6 0x2ea42d585b90b7e 0x117c45f84a7117a 0x232c3de868d08a6)))))))) (q (q (q (q (q (q (q (w 0x8aa3decb3f1172 0x7c42fa8ba9924a 0x15d40ed82150b02 0x16fc46488b5051e) (w 0x232c46385ab0b72 0x2ea25f5cb3f1172 0xa3c2fa821503e2 0x160459f88b9118e)) (q (w 0x2ea62e2857503b6 0x3dc45f882b10e1 0xb6c46680d901fe 0xf9c5634c159196) (w 0x16042c18af7158f 0x1604563858295ef 0x17140ed8af6958f 0xb5445a82db0aea))) (q (q (w 0x209c3dc8c151196 0x233434886a50d76 0x232c3de88c105b6 0xb5445a8ba917d6) (w 0x2ea445a47bd9196 0x33a257bc8cb05aa 0x76c5634ba98362 0x17240378af70aea)) (q (w 0xb5445a87bd117a 0x86a3dec8cb05b6 0x24a40ed85cf00de 0x231c59f88b9124a) (w 0x84c0f78c3e916b 0x249449481db17be 0x2b1e4638b3f1172 0x230c287839d0aa9)))) (q (q (q (w 0x129424f84710b2e 0x23043dc8a890fda 0x139c4138825105e 0x22fc43882bb02ae) (w 0x3fc07b86810d1a 0xacc021804701b2 0x84c56381fb10f6 0x1a940e681cb17be)) (q (w 0x22e4492892903b6 0xb6c46688c7167e 0x1ef446288cb0b5a 0x86a0e5c8b5117a) (w 0x72c46485cd17be 0x231c0ed89251252 0x232c6198b3f1172 0xa3c2e382188397))) (q (q (w 0x72c16788b6839b 0xb6e0ee821a8397 0x12ba0e5c1cb1195 0x302a3dec12b00de) (w 0xac1b8487189ae 0x15ce1a88572916b 0xf3a3d2c3510f49 0xfbc50443cf86a2)) (q (w 0x22de38f8cc887df 0x21e245cc71b1945 0x13bc4ef487981fe 0x22fe3558bfc917b) (w 0x29a2460c699150d 0x1a5c3a248c38e3e 0x20162eb88048e8b 0x32ba11dc6a30475))))) (q (q (q (q (w 0x1c8c61a48c58e46 0x232628c8c9e918f 0x2a72465c6ad14a5 0x1a5c1e948cd8d6e) (w 0xff629283fc87a7 0x113a25bc6a9096d 0x169a227c451077a 0x2daa228c5a30cfa)) (q (w 0x1a4c11d45a38d52 0xf4e27183d28477 0xff22d3c6991931 0x1a9c46743fd883e) (w 0x133426b83ba919f 0x28260078c4c93bf 0x1e92529cbad1969 0x95416e877d0c26))) (q (q (w 0x1b742be86fb046a 0x1f043da884b181a 0x270c3e88ae7139e 0x2b414f810b0186) (w 0x72c22a86970d56 0x95416e877c8187 0x1b742be86fb046a 0x2b9c4e7884b181a)) (q (w 0xdec087848f0fa2 0x2b43ac875b0e6e 0x310a534c1cb0d56 0x1b742be823505ba) (w 0x2b9c4e7884b181a 0x1df2543c1cb0fa2 0x20d461086dd046a 0xc5c3e0881d108a)))) (q (q (q (w 0x72c35582c505ba 0x3940a887ba953b 0x1f0460682ab0776 0x1bfc422884b139e) (w 0xdd41bc83cf153a 0x1cfc3a08a870912 0x1aac056810f0e76 0x4c2155c1cb14d2)) (q (w 0x182c3bc84b902a2 0xc5c39c88030bda 0x15f437d823505ba 0x212c3b08c0d0dba) (w 0x2b9c3e98a87139e 0x30c15589c30fa2 0x115434b86ab015a 0x72c1ae835f176e))) (q (q (w 0x1d041e7881c8187 0xdec1bc810b058a 0x279c244848d0afa 0x72c35580ad1396) (w 0x1b8406184728263 0xd7c09888350f86 0xf3a061c4550d2e 0xc5c11a86790f02)) (q (w 0x1b841bc82c505ba 0x12342be8c210dba 0x272c4f3883d0912 0x30c23787c314f6) (w 0x72c22a86970d56 0x4c60e583608187 0x22d20a8c3e70de1 0xde42c942ab87ca)))))) (q (q (q (q (q (w 0x197c3338a8486c3 0x14342af43cf8ce6 0x1f84295450d8d76 0xde4247452b8eae) (w 0x119424f46678d5a 0x69c0a446798d6a 0x11ba3b0c1910326 0x1d0409883bb09a6)) (q (w 0xf6423747bb8396 0xf664e787b909c6 0x72c39b875901c9 0x1d66215850c8e6f) (w 0x1f86290851b1301 0x1f8445185191165 0x29a628d8c908fc3 0x1a3a542c42b15c9))) (q (q (w 0x21aa383c7090e0e 0x189c38c4709833e 0x1a94358897c950f 0x2b1e270888c953b) (w 0x43429383191535 0x149c18c8ba695ef 0x2dae0ed8212967f 0x2146428819f10dd)) (q (w 0x21440cb8199109d 0x21462f08b7a909f 0x217a5bdc6b30b52 0x10a421789591582) (w 0x2f7e16a801c975b 0x2fae217842b12b5 0x34004800f1065 0x28544e14bfd90ce)))) (q (q (q (w 0x1cda50ac4d90aaa 0x2502605c10b021e 0x17a4239847106be 0x190a36dc1cb0db6) (w 0x1f5a124c24904a6 0x2012129c66f0cd2 0x1f5e31e8643045e 0x1bea402cb750e01)) (q (w 0x29725bac6c50a46 0x30560e585230a4a 0x184a619c68908fd 0x72c00146138396) (w 0x25060e589408007 0x1cea3a0c1cb0e81 0x72c39f473b8396 0x1dfe0e5877e8e7f))) (q (q (w 0x1df23c0c1cb0f01 0x72c39c477d8396 0x8760e5821c8e73 0xb82497c1cb125d) (w 0x72c52e42e18396 0x72e0e5894694bb 0x2c6a4a3c4bb0a91 0x12844be4b1b8cd6)) (q (w 0x30fe0748a72986b 0x310e07480f514e5 0x1dfa60fc5c3183d 0x10ac4364c4d8e7e) (w 0x10a44d64c6792be 0x31a62e785cd12ba 0x190a402c4291009 0x133462e4c6d8852))))) (q (q (q (q (w 0x344114c798a22 0x324e4c3800f0012 0x314a64cc7410775 0x10a43d04c538342) (w 0x5461f28150993f 0x1bac37886cb0a0d 0x1a042e485a09947 0x90c0b84cad8d16)) (q (w 0x32d65688450995f 0x35606a84c50291 0x1745608077016d 0x7cc1ca85a4898b) (w 0x30439b4cbb8d6e 0x11cc20e8940997f 0x25061ae835f0a1a 0x332628b85110f6d))) (q (q (w 0x2460286b518ad 0x332e1ae8c98980b 0x239266ac1f70b51 0x5a266bc99f051e) (w 0xb644724cdb810e 0x177c2f286ea99bf 0x15fc45a858099c3 0x22d62f185df0786)) (q (w 0x335a66fccdf1345 0x268a671c5bf0b72 0x170c1b34ce5859e 0x267a1b3c5e30bbe) (w 0x1142673c8670526 0x16042bf8201075e 0xebe2f185df0bc2 0x267c32883b30afd)))) (q (q (q (w 0x25641d788e50b76 0x177c2f085ab19c6 0xd6c63543b38bc6 0x31ae2e085a08ca3) (w 0x1602674cbab11c9 0x329c4724ceb8b8a 0x2404676c9a305aa 0x8346584cef99ca)) (q (w 0x167a106c5e30bc2 0x1784658c5a1008e 0x81c6744cf18bc6 0x16a41ca8c82840f) (w 0x17940058cf1040e 0x320e2f183cd0bc2 0xad434780cd0f2d 0x320c2f185e5127a))) (q (q (w 0x3366778ce51202 0xe163db87a30709 0x3dc44483b302ad 0xad44bc89a701b2) (w 0x179406686b70dd6 0x24044d183370bbe 0x336677896919ca 0x36407b81571111)) (q (w 0x1e8e3d287b68767 0x115429187c107b2 0x209c2c489390baa 0x20944f386fd07fe) (w 0x1afc35286930d76 0x1e9667885ab174e 0x1e9461c839519a1 0x1bcc5d3832b0a1e))))))) (q (q (q (q (q (q (w 0xf241e18229044e 0x33c42d58305079a 0x16a40f98ce88f4b 0x320e2f185e1072a) (w 0x25e4668c10d0561 0xc8c28788ab1906 0x268c3d289ab18ae 0x1a3414c8cef12d2)) (q (w 0xcdc2f286eb134e 0x1a0467885ab0bbe 0x127466a47a5819a 0x3ec15c812b041a) (w 0x6c2f182270bc2 0xa8c3d287970d02 0xcd46728901019a 0xcd61d883968037))) (q (q (w 0x8340fb85a10b52 0x1e5c00d80fb0572 0x33434082a30f4a 0x89c2f08ce51202) (w 0x24f200dc5e30792 0x76c67440cd8d02 0xdc42f185df0b0a 0x32dc1e184a1094e)) (q (w 0x16d40ed88e4841b 0x177c2d589a30b02 0xecc4b443b18bc6 0xb5447247a581fe) (w 0xec43d282b903b6 0x8344bc801b1326 0x268c19b8ce1134e 0x1afc28c80c28037)))) (q (q (q (w 0x83616789008187 0x16d466b401b8036 0x6c4d143b18b5a 0x315e1478cde8037) (w 0x11c24edc6bf13b5 0x17ac52e4c8386b6 0x33061b98cc0996f 0x338266acce1134d)) (q (w 0xdc266bc9a70e3e 0x16142e7802901fe 0xf0c0ed82b70b02 0x1a0410685e30bbe) (w 0x17942f089a30e22 0x33be653820c99c3 0x1fb42aa84d912d2 0xf2464986bb105e))) (q (q (w 0x1a4435083cd0786 0x5245ee820c99e7 0x6340c880a30016 0xf341e48229044e) (w 0x1e5c066820c99eb 0x1a0467a8111022a 0x143c28d87191156 0x17942f089a319e6)) (q (w 0x33843928c93085e 0xf0c1e683c917fa 0x32442538958819b 0x143c2a188ab0332) (w 0x17842f286b50e32 0x33d607c812a99e7 0x1a8467980cd12f1 0x1c9464989a30d22))))) (q (q (q (q (w 0xf341e48bfd19c2 0xa34670833b0786 0xec4674828f133e 0x33666b801b1346) (w 0x329c35d869312d1 0x205c54182cf1202 0x1cac649842f143e 0x2ff413683b119aa)) (q (w 0xf0c1e683c9051a 0x3344d586050d4e 0x269c674828f133e 0xde41d1433b9346) (w 0x10bc256898699af 0x1aec4168819143e 0x268c34886050d4e 0x3344d589a30762))) (q (q (w 0xa345fe828f133e 0x33a41e183cd0792 0x2f1a1d8c33b04da 0x10b450f88171506) (w 0x268c34883b112b2 0xf241468bfd04da 0x181435383c3079a 0x33a4147899f0676)) (q (w 0x25a2066c0cd1356 0x339a19dcb2b06ce 0x25641148bad0856 0x178c2ef857e86cf) (w 0x3341d789928763 0x24046768968875f 0x205e35d86950d26 0x177c2c081db0419)))) (q (q (q (w 0x205c2d58ce90bc6 0x268a5d6c9a30d46 0x307c4ac4ce18d4a 0x1adc2f0881719c6) (w 0xf0c1e483cd1872 0x2eb44d180cd1326 0xebc472481799c2 0x268c67185bb12b2)) (q (w 0x11441008580975b 0x256421683a306e6 0x17841d8835b075e 0x3344c985e30bbe) (w 0x2ff440b882f1602 0xf0c1e683c9051a 0x337c62b899f175a 0xec622e87c0875f))) (q (q (w 0x12325d6c0f50255 0x171466f4bfd8216 0xebe0668993075e 0x1c4438c87250a91) (w 0x5cc57b89ab0d66 0xf341e485e10bca 0x12ac4b44c1f8902 0x143c1b9839715d6)) (q (w 0x1acc38c893519e2 0x178c1e485e10bca 0x2ccc2474c578902 0x25a457584550a1e) (w 0x7dc14684ab1672 0x167c6788373072e 0x6c424082270b42 0x268c3528c1f1156)))))) (q (q (w 0x279c2f083c90bc6 0x264c40b88251396 0x1e5a599c01b019a 0x1d8266fc0eb01f6) (w 0x338600580450082 0x8a467084ad072d 0x1d82673c3cd0792 0x1d860058043007e)) (w 0x1d840fb82010565 0x6c1e68229044e 0x80634083af1202 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(3,117658348609669),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(13,129205569839281),(14,1376296),(28,74357719596934552016199815),(42,62871559003799854343397511),(45,1040442026653720711),(47,8560081976655388745861),(48,515043811359123902082040602744),(56,64987105464199555344154766),(66,1843241),(72,15089787958356128948230),(82,87970996723721),(86,67),(97,38388006895682650913808457),(99,130869245464505973024653331),(102,129205569724519),(105,12081062043),(106,116010960257179),(119,12147990675),(121,14295670931),(128,99517144998021),(152,22972247214609227875139588),(154,1270082716897075218),(163,12148088979),(168,140754468577477),(169,5801001907481576369783034735730710),(171,37783396443445195127889940),(179,66800826099900788803485832),(190,37783285731457754636484630),(218,8633945525690240852113),(227,9445872482560035258516),(228,1787953244006555652),(229,314468809833471633322033012780),(230,8892371081156141301896),(232,12618036868861838114889),(246,10847144907794660253702),(255,130870057112246264401264648),(256,74659840330823227055333535),(258,7121298989301028356233),(259,129208254079143),(262,15772057721),(270,1769972931565568044),(284,8855193826645483528232),(285,4464580490782332067860),(292,13577312602188096593959),(293,14093884496544902029359),(297,14093884491595489370191),(301,38387859353252509715259414),(314,279807093712985204192258031633),(339,900799097895395409),(341,995412079304810661),(344,4464580491881843695638),(349,1693419988264484949),(365,1044931881915711621),(368,63140865388218693927560816063139905564),(370,3449173),(373,77380144848956864553558185),(378,14020088509750529450013),(385,9335043410325191041172),(391,14093884496542821785631),(393,115457101795695840444506143),(398,1153061705292931232),(410,1049456374747553926),(413,846822019786403522899427909702),(417,77078097884006443927199901),(420,80273342496835),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(432,886400735498763035597200875593),(433,1459212463857246212),(435,8670870540683714502737),(440,954875284611965060),(450,2150187984958800258232302042628102),(451,12027736550504854511622),(452,9408884439714182586569),(459,963883583378350214),(460,1035941177416278150),(471,129205569724469),(472,1032478869355459468289835941907),(473,581886527855159041619045048405),(477,15053020595190753755202),(479,112709740839044),(482,113809252466820),(485,120406322233476),(487,4464580494630958309396),(489,14021056788617746849869),(492,126035128930346450769559629),(496,9445818464106941358256),(503,138554573168781),(510,15237582624165011775561),(512,1153054008711561385),(513,129661352860747545828704270),(518,5152286701149998147341654684778638),(546,72846562344937564032016560),(551,1080987069898621072),(552,1071984270166769830),(565,981902380739747986),(568,1531274456545656852),(571,287231408959917638049996210196),(581,1540282755446259734),(584,108313439240333),(603,115465033918161135642271766),(604,126941712488478997090025498),(610,579414275919322380636620177541),(611,9371954918370355814558),(630,9224227823600260079763),(634,9408884439712504553607),(644,1135030266232471708),(646,299617157098853710880593018912),(661,2555846082366163931527589801771038),(662,2555846082063747991168796903096350),(694,129757943226532),(697,27112816739),(699,1139548159913722021),(701,415998331756530938785947517062),(702,14093884498192559169598),(721,14093884498193632993367),(723,314474553264218049226603929629),(758,1639371844329504812),(759,1639378441399271468),(768,1135039063399170220),(777,314470321470415540720478142508),(778,12618036868861838041110),(779,13503584176538181550126),(784,77078097884013042943402156),(790,1144046262788341934),(791,131957436235919),(792,1144046262788145326),(799,1657386792460812336),(808,12101960436988187902025),(817,14227767337),(819,12618036865013211799574),(826,257522661221316976362240917526),(828,9408839397120100843670),(860,1148557007496159389),(877,31058303747766390983575673440235903327308032933894),(884,1153060609606951132),(896,1720444884026638398),(897,1139532215585316984),(898,7748766872050519959116362566647870),(899,9482775003198496850098),(900,648584323548848157),(906,1153061708313116862),(907,1035914782559625239),(922,12655038458795557503070),(923,19949194611137382822494212),(924,1751958533056086060),(925,1787965337157812228),(926,11400650838089163833364),(927,1823994134176776196),(928,1842008532686258180),(929,990898033041580186),(930,15385147558010427047996),(931,314471832406338143370275766292),(932,67102393593621030745907350),(933,3547445),(934,314473343563590139808772784150),(936,7047444454062500708488),(937,2535603292889062655211326757535792),(938,3547409),(939,14499618272979467206722),(940,2454463750953809599533817541165073),(941,3252501),(942,3350805),(943,10441334576763365851202),(945,3350811),(946,2892061),(947,3547421),(948,3547423),(950,3350817),(951,139104999932109),(954,3350823),(955,633902377769204775885487734932),(956,14942340130748496445506),(957,124825649582289029129879566),(958,1783483730447679532),(959,1819512527466643500),(960,1842030525603495980),(964,277331515939624790701357154348),(966,14020592917858611003484),(967,140754468946161),(968,3547447),(969,117268165960611931365933084),(970,314473646569853338256736239648),(971,129202415255684),(974,3547457),(975,3252549),(976,262470492037476336092465086468),(977,32040297801484556246286402),(978,71031070294819218947637335),(982,3449161),(983,3481929),(984,1108016365720617126),(985,1531305793096949828),(986,126035018123768025208995866),(987,14610298737421724516418),(988,3416405),(989,31058303747765227422242107913627348262702691696644),(990,67707742059738821945376916),(991,36574286151890077655572502),(992,126035018231867610875183154),(994,1085495068713197741),(995,37783433354950489835978772),(997,15235195044),(999,126035018231867610875183157),(1001,3449175),(1003,61147003104704681136571173945312116802),(1005,80273342496875),(1006,756685010740740136),(1007,900800198816596040),(1008,1144031963700273247),(1009,954843394345042004),(1014,3514721),(1015,864771401797632064),(1017,1134987379439861884),(1018,1143994578694602878),(1019,1080944183911415920),(1020,129755862442153),(1022,3449191),(1023,3481959),(1024,108203399286036679835312198),(1026,2576145827361938038853907807453232),(1028,2271904730338006202848682145497134),(1029,14610325770565971460142),(1030,2892117),(1032,103669742959008987713650758),(1035,206723958186161),(1036,3481969),(1037,9372081014208897974367),(1038,124826092412252981700476978),(1039,963850593599782998),(1040,1035908187637710950),(1041,1008886589873487968),(1044,12885426217),(1045,102763306898245296610058260),(1048,810728206269186100),(1049,657604719426961424),(1051,3023201),(1052,309519165997544756919897989124),(1056,130870499888153826834022420),(1057,1148557008905445536),(1063,711654512695975969),(1064,1148549312122667180),(1065,13023973340268137734226),(1066,14093884496544566927454),(1069,9408965480315199152285),(1070,119860593524856),(1080,12987016787981436035104),(1084,99515802632276),(1085,12148088980),(1097,12148048005),(1098,14130714927699797540944),(1101,12148088989),(1102,711649014467035166),(1114,129208187257032),(1115,140204712665261),(1116,1148557009375518910),(1117,9445818464106941522125),(1118,1153060609002791125),(1119,1720444884026662943),(1120,14020097521897922011165),(1121,631425893227580086235621040293),(1122,1148550411835678880),(1123,9408979020804452262079),(1124,4686035998007800537141),(1125,124825649627337670324174870),(1126,571993285661066193087746924678),(1127,314470019275912684102266372134),(1130,954849442665644116),(1131,9408893443614701092999),(1145,99517144924307),(1157,1144046262788145329),(1158,8486403092793753395252),(1170,12550840489),(1171,77380661380311127124476073),(1172,1053948428160475305),(1173,633902378470275642222282490014),(1175,8052963399303364416785811996065796),(1176,29319919496391666742583325),(1177,8855473082259450224692),(1178,9408911461862038323398),(1179,12618117933655130808342),(1181,77380661380308375593943209),(1182,12148162693),(1183,589329584920792348176835461254),(1184,2084284489306912934298869815546212270455846172042507485190),(1186,1572905),(1187,8265145769249180598430),(1188,99136086640987943144554504),(1189,38388006945224996063715360),(1190,9445872505102641012910),(1244,14093884496544566927422),(1245,99517413433477),(1246,99517144924293),(1247,14093884498194169839678),(1248,1720444885033271327),(1249,12618104422856248696854),(1250,277331515939624790701357154365),(1251,1148546560793501868),(1252,1720444882952806462),(1253,3383639),(1254,1720444885033295903),(1255,3416445),(1256,3121505),(1257,309521886338974382107604516944),(1258,309521886338974382107604516896),(1259,131401304367238),(1260,1071984270166614182),(1261,115457101809206640602046526),(1262,1153061708313116883),(1263,123314344747336099095494722),(1264,1540282755446104086),(1265,12544308438262644121620),(1266,8486367012868504215616),(1267,3383679),(1268,3137917),(1269,314474553190408551085338230815),(1270,13577871053491706593360),(1271,140754468872379),(1272,1540278907021344799),(1273,99136086640974748669059080),(1274,1085497814404792372),(1275,1067452076055724084),(1276,1053948428495978655),(1277,8053751880),(1278,15100477512),(1279,8053850184),(1280,110512998875188),(1281,98961684234292),(1282,3137913),(1283,140204712886465),(1284,8634058124478226407589),(1285,127558852575396),(1286,9408947493956987871391),(1287,106113677393950),(1288,314471832295657678928018063380),(1289,140204712927452),(1290,309520676712115436784521445398),(1291,3137889),(1292,38387453493361538668937248),(1293,314474553264276597673174933536),(1294,6443139144),(1295,111225640025578959729721392),(1296,6443155528),(1297,123709420126280),(1298,1157494381789249600),(1299,108203214796074095909396553),(1300,105558754000960),(1301,12654903335411828523040),(1302,1139543212715376833),(1303,99517413531796),(1304,12986944728738130296861),(1305,12581116359116990316576),(1306,945889557857630079571628580946),(1307,105559559307328),(1308,12544200349122673803284),(1309,140754603188460),(1310,1720444885033271361),(1311,869283249371987996),(1312,7010478906672380297358),(1313,81919253839900),(1314,16577372308),(1315,9335115479466718380204),(1316,1153054008711389344),(1317,8191070527389791600782),(1318,85768350007324),(1319,9408830375624040218664),(1320,900801844728102964),(1321,1035937876733272169),(1322,81921670021172),(1323,140754468872412),(1324,4503234731599910820776388678795406),(1325,1080945831702069300),(1326,262470492037476332793191841836),(1327,1148550412171165868),(1328,9445881505702812721327),(1329,1153061705292841119),(1330,720662262109593736),(1331,1067469673342738564),(1332,2454463750954141640924395534024735),(1333,17046626391),(1334,9445881522749001416894),(1335,314474552489441286233616810015),(1336,1053947328648847525),(1337,80273342496888),(1338,13489864790),(1339,8053768264),(1340,29319661241973535297241117),(1341,3514709),(1342,810736450055700532),(1343,8892375584755768656008),(1344,1080990362527146057),(1345,3449209),(1346,38388006895682649973841937),(1347,77078245480481981489201327),(1348,3383655),(1349,14093884494344469831742),(1350,869282149324456072),(1351,314473344153958015459305963568),(1352,8560329678483520290951),(1353,12544348966810663755796),(1354,12986944728737324982289),(1355,8560158544446727987336),(1356,9445818439365110866080),(1357,945889557857612051978509598742),(1358,1753207),(1359,83021986971678),(1360,703187724824897537175839735820),(1361,8892235973167320187016),(1362,140750441808029),(1363,4686036011203080978492),(1364,67707742059733873471946897),(1365,529901207450737286334504419344),(1366,127558517137613),(1367,106114617499808),(1368,1044959372659728548),(1369,9076816018191502762162),(1370,14130737436900431904790),(1371,14130737436900431904838),(1372,257520848090887012944982867976),(1373,257520848017045989606123896840),(1374,257520848090832965900962103304),(1375,9445881522749001547998),(1376,1053948428160475281),(1377,841870561897722977547578941522),(1378,76171182126846889913057476),(1379,702630269400391773),(1380,15385147574505182036028),(1381,13023964333070359429180),(1382,309521886338924839761984585760),(1383,11990861078954968186946),(1384,8634116660276118233255),(1385,12618144956902162448454),(1386,2793801),(1387,1139531116677685405),(1388,631423777755100336306609701014),(1389,1139538264241840292),(1390,12148162733),(1391,1062977070576345257),(1392,77379886400857007874859156),(1393,109413085282471),(1394,4686035998008136040479),(1395,3514711),(1396,124806717800596),(1397,1540282755446382662),(1398,14020097521899197530204),(1399,9335160511064878760114),(1400,12544222866021097578525),(1401,14020097521899197399100),(1402,309520072655047512638869700640),(1403,14094852773213566066719),(1404,37782510954692559136620573),(1405,9445818464106941382829),(1406,38386973855493775927328800),(1407,140204578291884),(1408,3514697),(1409,1153027619291390109),(1410,12987016787982039638033),(1411,309521886338902317915691253780),(1412,940937193163764738970586939412),(1413,945844527178801495593928540270),(1414,279805884528888644087987830792),(1415,14020088509751603462227),(1416,14020088509750529646652),(1417,279807093712985204193264795680),(1418,9408830389920510238877),(1419,8117288054694178070661),(1420,1139538264241578148),(1421,1720444882952634419),(1422,102762974748764479068676164),(1423,67102393472023290916814995),(1424,6896643234174050055772321172045844),(1425,7121298989301028397216),(1426,12544673243026936209490),(1427,869299193499607185),(1428,9445881522749001547966),(1429,12618144956902162473030),(1430,1044959372659425413),(1431,8117288055794293702803),(1432,29319919505397767626555414),(1433,9076856557733833744471),(1434,12987079838376688615455),(1435,63475173286816934754680979),(1436,113260906021007),(1437,4868332964281059952613237246247048),(1438,279803768798001336046537932822),(1439,4686036011203080937503),(1440,38386973832974677473402909),(1441,36573843403006862436851734),(1442,4868332964281059952614886513688712),(1443,8892267485169968095374),(1444,8117553768722198667412),(1445,12544457070244822425682),(1446,1108009767241474203),(1447,114852565098911132782338093),(1448,12986944728738600427593),(1449,1544788004811014224),(1450,314474553190377023139570262045),(1451,87970862522377),(1452,96718234826099057001496593),(1453,4612235505416387600413),(1454,113260906135695),(1455,633902377326325282232486584470),(1456,102763306875727298473205780),(1457,106114684551231),(1458,9445881512300083675281),(1459,1153060604975915181),(1460,12618126954048994861078),(1461,815248300920062088),(1462,309521886338870791067555569684),(1463,38388006841633956014825492),(1464,1153061706366836926),(1465,14093884498192089202719),(1466,14093884494345342246999),(1467,9445818461905300488351),(1468,8117346603139205333137),(1469,77077544414117043620905126),(1470,1143980282425827359),(1471,292188911588520833979833827348),(1472,8855473099851636269140),(1473,272378244514514778272773226518),(1474,1144046262788087982),(1475,59489889687644719326842746525016703014),(1476,8117310574342186369157),(1477,287233222348656069942127542292),(1478,1720444885033213983),(1479,77380661420849018577494191),(1480,12148048029),(1481,1153050160420610193),(1482,16845807764),(1483,1148541612990922911),(1484,7261949424761318277198634274832406),(1485,3088727),(1486,139104060407987),(1487,1724945185656176744),(1488,1067447680156934276),(1489,9224227823600260079773),(1490,14130737436900431929366),(1491,4686036011203080994878),(1492,1053948427489345695),(1493,1925161),(1494,720662262109503621),(1495,124257968619629),(1496,1080950779504418839),(1497,12148121748),(1498,886400735498763035596462563366),(1499,572025877991956511),(1500,102765373059703234716409938),(1501,12147916933),(1502,314470925933311840535187865622),(1503,140754603188465),(1504,6494006103054195196039),(1505,77379886544978794094362783),(1506,74357719574383563295735879),(1507,13872496543863466238025),(1508,1108016365787996358),(1509,1474601),(1510,12986944727088862855199),(1511,1080973869852729385),(1512,1134993975838171159),(1513,1153054008711422112),(1514,138004548583588),(1515,633902378211967181993612247199),(1516,72845344589573134576918664),(1517,106115624206495),(1518,12148162717),(1519,1376377),(1520,7932901679850289528979),(1521,869296994543140880),(1522,314474553264218049228617269280),(1523,38387748641265069089865760),(1524,12987079838376621506589),(1525,1080973868241920017),(1526,2576153251072795879983591515750420),(1527,9408843898520101027960),(1528,9445881522746920779896),(1529,292188911588520833979833901076),(1530,67102393472023290447011975),(1531,1148557007630377119),(1532,62870636653085369849487496),(1533,13208337187768711561257),(1534,12618104422856248672275),(1535,9445881522746786693240),(1536,1004420928095117432),(1537,981897982156210240),(1538,633892403540852115988185915518),(1539,53199119357155448965939336),(1540,435807185773826451725500874887),(1541,26296571781038489540403204),(1542,1711436585663029340),(1543,14020088509750529458235),(1544,9408965508355497582782),(1545,9445818463007429746864),(1546,2576128491667288936085707345477676),(1547,14020088509750529368109),(1548,8228216236355917185054),(1549,886400735277397600364078424137),(1550,77380661380308928101482672),(1551,7748727290614724469476588425764895),(1552,1720444884563615838),(1553,990861195576434752),(1554,1157565308946219072),(1555,1157494381789184064),(1556,102763306875732796166021140),(1557,99135754568059523376398344),(1558,292183169117068167445876023318),(1559,8117535783463230546077),(1560,14093884494345342009403),(1561,1022438075987951764),(1562,14295171158),(1563,15053047628335000698926),(1564,981902380337037398),(1565,9408947493957323702462),(1566,12544308438262912557124),(1567,707147064107106424),(1568,9408924973760431792305),(1569,86321663099000),(1570,12987449133546267705376),(1571,77380144848956864486310063),(1572,9076798001593164415123),(1573,314474553190431072933779046432),(1574,262463237744553761983627837444),(1575,122408425186410819356295234),(1576,119688342092277903713206338),(1577,12987070831177568362525),(1578,1085496166010273969),(1579,103372566475001857593294935),(1580,35666890761360860283920413),(1581,1589821251701473300),(1582,287231409033736142291944603668),(1583,633902378359595187678180262094),(1584,314473646569911886701293961248),(1585,14093884498194169970782),(1586,53198639737299335484866695),(1587,9298059812248247607377),(1588,1049431629963731025),(1589,9076883582632683389094),(1590,111225344864159682557190192),(1591,77077913394052657503928489),(1592,981886983952621719),(1593,12987016787982040137801),(1594,14093884494344268267579),(1595,1153061705292710047),(1596,287231408923033159851550441492),(1597,16577372317),(1598,12986944728738130567197),(1599,9335065917328211574932),(1600,13872496543863466156105),(1601,1531332181376016404),(1602,1139538264241643693),(1603,9445881521099398504670),(1604,140750441922719),(1605,13023932792477858807830),(1606,299616552193190517850470219807),(1607,292183169190877664491052728342),(1608,299617157098894243277373513760),(1609,1008926177124515936),(1610,140754468946093),(1611,9445818460806795862192),(1612,262470492037476332790507159556),(1613,124255820685381),(1614,15237582629113283928146),(1615,18777495616067495222860178119912341508),(1616,111225344855152483302244369),(1617,77380587570810235804811420),(1618,292183169190877664491052728351),(1619,14295670953),(1620,14093884491596093440062),(1621,279807698175895011507852148768),(1622,8781690621112601616550),(1623,8744747577974843482260),(1624,9076870068535266394247),(1625,12618117933655130808351),(1626,589330189420618157237992784041),(1627,20771479616327491572077834781940203566),(1628,1482899),(1629,8560329705974398263431),(1630,1148550409084076191),(1631,19949194611138482535448580),(1632,8560194581487600410695),(1633,8560194582587112038469),(1634,9445881516148374446239),(1635,1139548160517644445),(1636,119687567288493311217205314),(1637,17614096571487847391846150224063021060),(1638,761195758267564177),(1639,108207678930658481849253958),(1640,4464580491881843695647),(1641,1139543212446990500),(1642,17181794428),(1643,99135754595085519656919108),(1644,14093884498192760496193),(1645,505131525742343834614237364356),(1646,1044931881915957383),(1647,129204764188806),(1648,67103426665348848495616135),(1649,8670839006686471856201),(1650,1925173),(1651,71032693937109411688857759),(1652,1925288),(1653,1062976520820433060),(1655,129206911836281),(1658,959354692097458312)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595841,get4 s2595841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339c1cb833b1925 0x804228837319c2 0x307c45584810452 0xf241e689a30d4a) (w 0x26ac4f385e10786 0x205c41289cb18ae 0x2ccc00d80cd1326 0xcee042801c8403)) (q (w 0x25e425685470401 0x168449f86b30d6e 0x178c1e683c90bc2 0x25e2100c0cd1326) (w 0x8042ce838b1666 0x1c22cec0cd1326 0x45c0fb828d0146 0x89c100859d072e))) (q (q (w 0x1c60d8801b0792 0x4ac07b80eb0291 0x6340c880a3016a 0xf341e48229044e) (w 0x45c24b81b10036 0x1c61e48071066a 0x1c603883af1201 0x272c4f386b1183d)) (q (w 0x6c4bc8817104a 0x1c445580cd1326 0x4aa05ac4a500e3 0xd540e1811301d6) (w 0x16142e281e3052a 0x12c1ad88b50b82 0x261c1b383a90746 0x89c111846d016a)))) (q (q (q (w 0x24041b985e30bbe 0x205c4178b01075e 0xe2c4ac89a319c6 0x2d6066899300e2) (w 0x2d4100c4a112d1 0x3384455407180e2 0x272c57589f10a1e 0xf341148817104a)) (q (w 0xe544bc83730036 0x2d6066899300e2 0x4ac60f81b11155 0x3fc4e589e70d62) (w 0xebc40b8901104a 0x25e4022803b0036 0x3344c98071072a 0x167a00dc0b512d2))) (q (q (w 0x1784038c5a9040e 0x6c06689930bc6 0xebc48080ff148a 0x132c37789a6816b) (w 0xad406c84731056 0x25e4444869308aa 0x1a0435b8bdd1346 0x1bba103c5df0bca)) (q (w 0x269c66a872b0a0e 0x177c1e683c30bca 0x1ee41038070866b 0xebc40b8901104e) (w 0x3344c985e30bc2 0x6e05a89690036 0x2b7a038c2d31345 0x2e205ac5e30bbe))))) (q (q (q (q (w 0x45c09540cd8112 0xe2e1bc8b8686cf 0xebe1c1810f1731 0x6c24bc0711235) (w 0x167607487968037 0x1d8636084d30db9 0xe2a40bc6810565 0x29721c5c9cb1512)) (q (w 0x13642ac482b8c12 0x24fe35f86de916b 0xad2561c7b91585 0x14642aa4adf81fe) (w 0x21525c3c4291667 0xd8255bc6a7156e 0x2adc42386730ffa 0xde430286a710aa))) (q (q (w 0x2e660208398956f 0x1bea60fc0b511c9 0x30f2308c51d0c22 0x1ce44014c3d89a6) (w 0xfcc12984889007 0x190c117863c98af 0x338e26b855e99c3 0x1dc60f6821d0ee1)) (q (w 0x339e30288011371 0x33564d3872b19a9 0x1a441ecc45507b1 0x71400d8b6299db) (w 0x25a410385a899e3 0x7dc25684a9072e 0x178c1e482270bc2 0x4ac01d803883ef)))) (q (q (q (w 0x12a44b483b3040e 0x7144d185e30bc2 0xece3d289a28073 0xe5c2d482090b3d) (w 0x178401c820703ee 0x4ac24085e30792 0xecc2548969095a 0xd7c3a04039838a)) (q (w 0x199c1d3810f0216 0xeec01c899306f2 0x25644b4845519da 0x4ac25684a90096) (w 0x1ee44d189390baa 0x1e5a01cc3b3038a 0x44408a81f7937a 0x1bf41ff85230072))) (q (q (w 0x2e3467888ab137e 0x20bc4e589e71602 0xecc35d8827104a 0x1afc4d186910d3e) (w 0x12944bc403999aa 0x83419d84970072 0x1e5a01cc9871346 0x81e02b8063028e)) (q (w 0x71400d8725068d 0xe44d58987092e 0x268c2df8c1e8073 0x178422242098b56) (w 0x16ac4c3801b0bbe 0x16ec60f43a78072 0x8244ac83a7133e 0xe601c85ab1346)))))) (q (q (q (q (q (w 0xe41d3cce51201 0xece21588668073 0x1652222c0f70f79 0x181442a85e38cda) (w 0xac465389688f4b 0x2eac16088e5130f 0xe44d585191346 0x3dc08487bc9327)) (q (w 0x25a419a89bd8562 0x239448d8ca70362 0x264c5d38bab05a6 0x12042a68ce51202) (w 0xe44d585191346 0x23944c38900866b 0x22ac5d582cf021a 0x268c4d58519066a))) (q (q (w 0x18c5d643358072 0x264e265816c930f 0x86c10985c703f5 0x307e1918bda971b) (w 0x4345a14cd58036 0x329c4b48cd51156 0x240424b8bab11ca 0xcd619a89a30072)) (q (w 0xeba480c10f0e75 0xb3c19a43af83d6 0x7c1b843359346 0x2d0e0ca833c803f) (w 0x28c266ac1c30679 0x49c5b54ce5833e 0x28c44444b6b8036 0x33b601c81950376)))) (q (q (q (w 0x28c45e0819f10cd 0x337c5b588890112 0x81c09580fb01ee 0x33b400d83c30446) (w 0x33b601c8ca712d2 0x4640898cdf03ed 0x1aec41787ed19da 0x33a465389690d26)) (q (w 0xcd44bc89a30d4a 0x7de4d1820d092e 0x14322cec0f50b39 0x268c0ca81c30766) (w 0x179460843b38072 0x143c19a89790bc2 0x26ac19485e583ee 0x8a411388ab0a42))) (q (q (w 0x4aa194c1f70072 0x6ec07b8207840e 0x268c1068ce9092e 0x2f040c5884e99db) (w 0x25645b58941007e 0x6c49c85d5094e 0x7dc287833512f2 0x136c06c847119d2)) (q (w 0x1aec41387b91112 0xe44d186930d4a 0x3ec0448cdf005e 0x3ac0a482230786) (w 0x49467683cd0452 0x25641d982068447 0x25e43528223094e 0x125c4d18693066a))))) (q (q (q (q (w 0x33b444484db19d2 0x25e410083a70072 0x16740b64207866a 0x301419c822918e2) (w 0x46408987970a1e 0xca41e683c30792 0x22ac29089ab0bca 0xcd44bc8207022e)) (q (w 0x219a111c03903ee 0x143420d842f0176 0x18c1118889032e 0x11b426c850519d2) (w 0x89c053854d0036 0x267c2f283390d4a 0x1c7c4d386910e46 0x44c3cb850f180a))) (q (q (w 0xf341e183c90232 0x7dc45585211356 0x81c08b83290072 0x8044d1833512f2) (w 0x1cea0fbc33512f2 0xfec3dd420181c6 0x168c06080170066 0x279c237847315a6)) (q (w 0x1f943dc83d91396 0x14642aa8a150fce 0x269c4d586bf09b2 0x194c20d87290e46) (w 0x16ec2df899f0caa 0x24e42ef85d50bc2 0x1a4c0fb85ab0036 0x11544d186a30072)))) (q (q (q (w 0x7dc2d580b48037 0x246c4bc801b11ca 0x83200dc3a700e2 0x6c25389590412) (w 0x239200dc9a303ee 0x6c4b48bab19de 0xfd4321401b9346 0x43c3a0403987fe)) (q (w 0xf4c2f4864480e3 0x7de0f285a4816b 0x1912103c63d1339 0x4e40c44209845a) (w 0x1afc1ec83ba841b 0x3262111c5230a4a 0xd1a113c35f06ea 0x8b60e282298e56))) (q (q (w 0x31d2189c6c70625 0x17f42c243298622 0xe9e0498048866b 0xece36382dd0dfd) (w 0x170430c85751269 0xdd41bc87a28787 0xf362b9881c8793 0xf4e4c78a071319)) (q (w 0x89e1ae837b044d 0xfd60c884170e31 0x2e7224bc08302e1 0x42c24745738bfa) (w 0x15d430c8c6a8b3b 0x18141e645d58d66 0x1a0c2bf43cd8dea 0x17862e0857e8bbf))))))) (q (q (q (q (q (q (w 0x242447e85d51205 0x6c0e287768bcb 0x17862ba85e08d8f 0x1bd647e89f71206) (w 0x8aa3bbc01b138d 0x6c4fc422b8036 0x1e8e00d88c28f2f 0x210a3ddc01b1589)) (q (w 0x6c5bb48438036 0x222600d8a7090cf 0x2f5a455c01b1785 0x6c00448c38036) (w 0x239600d8b648013 0x2b0248dc01b1299 0x6c00649398036 0x3e00d800e801b))) (q (q (w 0x188246bc01b11ad 0x6c5c946218036 0x253600d8c549283 0x231a462c01b1189) (w 0x6c62048c78036 0x6d600d81b492b3 0x24a24b4c01b15c1 0x6c52349298036)) (q (w 0x267e00d8ba892f3 0x32d24d1c01b1411 0x6c26249a78036 0x6e00d8ad0898b) (w 0x4aa4d5c19f0abd 0x1c9436349c7941e 0x21c49c899e8d8f 0xae409c8023047e)))) (q (q (q (w 0x220a11fc74302e2 0xcf24fcc1bb038a 0x244184a0984da 0x1e4e39c8792948f) (w 0x1fca1e9c3d31229 0x6b45cb4a71801e 0x31e09780c69583 0x4be44b8cc51205)) (q (w 0x1cb41478bd31155 0xa0c3bb83409157 0xb3c4814ac5868e 0x2b862f3892695a3) (w 0xd2c2868871193d 0x1a4c35d882f0fda 0x9340aa82e090e3 0x2d4372863d182e))) (q (q (w 0x5c1a587a11072 0xb863618792816b 0x291e007800d148d 0x2d960eb85f50b01) (w 0x36443d4b6b8b9a 0x146c167812e96ef 0x29f407089f89727 0x249c02b81fa972f)) (q (w 0x75c2fa821b042a 0xa3c39185cd0eee 0x2e4c5cb83450642 0x2ddc5688723051e) (w 0xe6c2574b9397be 0x11b448380b5173b 0x5c4388551059e 0x1ee44e7881908de))))) (q (q (q (q (w 0x144435d8827105a 0x1154240854d0a2e 0x2f7c5bb86a30d26 0x1c9456240b59726) (w 0xb3c5c9c8fb10e3 0x2f7c5bb80b5172e 0x75c2fa8586816b 0xb3c4844b978b9a)) (q (w 0x36405a887b1753 0x23ba05ac23b17be 0x2f0643d8bab859e 0x19b425a8c1b0a55) (w 0x234c06c8bc0896b 0x8ec05a852b85aa 0x2f06494833c816b 0xa844944bc38f2e))) (q (q (w 0x1e8e15c82b50f46 0x1c7c44b81b11589 0x2f5e38f8ac497a7 0x36411d4c0594fa) (w 0x28fa620c7a31837 0x31565eb8a3f8362 0x2f4c62a80e10475 0x2d428d8bdf1882)) (q (w 0x24a43bb833e9883 0x31ae38f8925116e 0x2f7c63582cf1809 0x1fd2620c0b51882) (w 0xae4151811503b2 0x306c63ac2b50f7a 0xb54476848108da 0x86a60dc1b10a9a)))) (q (q (q (w 0x2ea264fc99f03ae 0x32d624087e11836 0x8a4662c9251251 0x263c0e28ba90453) (w 0xb5462088ed196a 0x77410b40b5816a 0x32d6193822a9883 0x24ae34082a11255)) (q (w 0x64266fc87b11a5 0x296608a809f14b2 0x2d605a852b0475 0x1a1c1508a5f0e31) (w 0x2d616980b48a57 0x29c2505c5c51415 0x161a52fc009001a 0x123a538c5cd0be2))) (q (q (w 0x18bc0c84ce986f6 0x8ac35983250e2a 0xc9c5af48c39186 0x1acc1938a8696bf) (w 0x230e5af88c2950f 0x24825afc10f19d1 0x4043f94ce985a6 0x69c3de8111022a)) (q (w 0x337e5038cde99db 0x23ac44780f719d9 0x3dc66f4ced9162 0xb4c66fca0710ee) (w 0xb54240846d19da 0x136428d854d0996 0x2b12676c0b509b6 0x237a677c7250382)))))) (q (q (q (q (q (w 0xb4c1e94cf18f7a 0x293e52788d287a7 0x33ce50988711241 0x245267bc89b1105) (w 0x33dc46f4cf985a6 0x139c1e94cf785aa 0x33b405a84cb19ee 0x33b6169887687a7)) (q (w 0x33de27381c5037a 0xd6c67dc1db1415 0x33fe44d8bde99fb 0x33dc67f887119d9) (w 0xf4c05a84e717be 0xb541698a4e99db 0x21ea527c0b50996 0x33ca67bca4f024a))) (q (q (w 0x33b45278cf705a6 0xf4e05a84cb07a6 0x23ba527c0cf02d9 0x23444388ced85a6) (w 0x139c43a81bd05aa 0xf4c05a84d911f6 0x146c5e98cec837b 0x6f448382d511a2)) (q (w 0x23ba679c3d311f6 0x33cc2a682d3180a 0xb5446881bd120e 0xa1c11541bd87a6) (w 0x69c44c43d384fa 0x4e41154c05947e 0x6f616781bc99e7 0xb54476889b1751)))) (q (q (q (w 0x6f405a84e71122 0x33fe09c8bc099ef 0xb3c48480f718e9 0x1f8426d8891034e) (w 0x2d4240846d0a9a 0x2d60de82d511da 0x263c0e282d31245 0x248a63ac1bd016a)) (q (w 0xb4c680c98f0452 0x33dc4db82d511da 0x2ea463a80b5037a 0x6543de40b5837a) (w 0x20bc06c87ed0ab2 0x120423686bb0476 0x6f62a686a30d26 0x29b459484130a91))) (q (q (w 0xac408481bc8a93 0x2ca61678906837b 0x315451f888f088a 0x11b41588109021a) (w 0x136c26c854d0902 0x315605a8bdf037a 0x301643b8c050889 0x31d629e85451805)) (q (w 0x33de5ef80b50379 0x24845d582d519bd 0x33dc26584db09b2 0x69c2224c5598aa) (w 0x12604e804899bf 0x340084cf783de 0x3152681c009001e 0x2d41584c5585a6))))) (q (q (q (q (w 0x341e08482b09a0b 0x8ec06c88710f79 0x3426507848108da 0x27962448cfd13c9) (w 0x20943dc89cb08de 0x1a8c3498455104e 0x4346848a370d76 0x1a8c34982b10212)) (q (w 0x342e0e288709a13 0x139c4fc89bd1105 0x11b45038d0b131a 0x1fba441c4cb0902) (w 0x5b40098057026e 0x36443b8c0b0256 0x33f4490847509ce 0x12241bc89171426))) (q (q (w 0x209c41287b91396 0x2b4351869308aa 0x22640d981090996 0x341451b86bb021a) (w 0x1a4c6848883122a 0x2d462a8bdf0d46 0x29f45c988ee9107 0x220e62a8bdf1106)) (q (w 0x20c23dac6c10f69 0x18c02b89bd826e 0x220a4fcc12b02da 0xa74063488385a6) (w 0x220e1678882818f 0x22425c9c35b172d 0x6c460d844509b6 0x3414084810d1166)))) (q (q (q (w 0x23b4240846d131e 0x220c484892305aa 0x15c0a387f49167 0x22424e3c9c700c6) (w 0x271c06c80f702ae 0x26dc1588109021a 0x22cc2a681c51a02 0xb5447680b51212)) (q (w 0xb4c16788831246 0x220e1e4881c816b 0x22ce0c7803d0319 0x22ca4e3c1391785) (w 0x5b2459c9c70f2e 0xcf41418bc3938e 0xfb414680869837 0x1e5c5e18169067a))) (q (q (w 0x3240c64bc3938e 0x20742c7838498ab 0xfec08582c5044e 0x122437d834b0066) (w 0x1ee44e589e708ea 0x209c41284e309a6 0x2e9c35d823b0562 0x1a8c34984550d7e)) (q (w 0x43412d42c5816a 0xa7c441848e84b7 0x29341af87410216 0x88c4e5802f08ea) (w 0x209427180110f72 0x3dc07580fb104e 0x55c43d86bb0476 0x1a8c34984550d7e)))))))) (q (q (q (q (q (q (q (w 0x2d42918519015a 0x79416444e396ee 0x173c494821a8b1f 0x12bc441c1db124a) (w 0x11b44118a4d80ae 0x2d428c8d018902 0x341643d80fb01d6 0x123c1e6839d0fad)) (q (w 0xd7c3a0810b053e 0x20643bc83bb08ea 0x13944af87b91396 0x12b44138825105a) (w 0xbc4d786bb0476 0x206c44787f31156 0x1a4c22a84810452 0x148c05686f30d46))) (q (q (w 0x14642938a0f0a4a 0x3dc2718b77016a 0x341443d80fb01d6 0x454095439d97be) (w 0xa8c3f744e380ae 0x138c15c82b503b2 0x245429388990366 0x199a40dc0b50a32)) (q (w 0x33f43a089170216 0x272c1dd847506be 0x209c41284e50f72 0x1a4c22a86bb0476) (w 0x2d429285230d46 0x21dc3f7802f146e 0x36407b80eb01f6 0x2b45ef839d1036)))) (q (q (q (w 0x1f021cec0b50a32 0x1d0414f84e58792 0x44424788310026 0x138c05686930212) (w 0x206e22a86a316be 0x37c26589f910e9 0x1cec1af847508de 0x4ac0318831017e)) (q (w 0x1a4c22a8b5f1036 0x1ee427180ad0d46 0x88c1ec89cb0f6e 0x1afc35d8827104a) (w 0x148c05686a30d26 0x23d429388970a4a 0x29f45ef88fb095a 0x206e1ce80b50a32))) (q (q (w 0x32241a382830f2d 0x123a5afc72b13f3 0x1d04085829f09ca 0xbc25688f506be) (w 0x11d407a80e91062 0x88c1ec89cb10ea 0x209c41281570f72 0x1afc40d86bb01b2)) (q (w 0x23bc44b8b5f120e 0x148c1ce88fb14fa 0x1a4c22a85190a4e 0x2b45ef80b50d46) (w 0x28fc4e58cb282af 0x6f435d84db104a 0x283a111c6a30d26 0x55c5ef822319a2))))) (q (q (q (q (w 0x3ec52680108447 0x42422287bd01d6 0x15340de82b109b6 0xcf214fc48108da) (w 0x4ac1cec2b90416 0x2e9c15883050212 0x2f7c0ab8223016a 0x11b46838cf0888b)) (q (w 0xe72272c2d50902 0x4245e8812b0f2e 0x8a415882b903a6 0x88c14f844509ca) (w 0x34021cecbdf02ae 0x42c113429f853e 0x223c26a84ad12be 0x272c23a8489015a))) (q (q (w 0x8ec41388250f72 0x1a4c22a86bb0562 0x89e14f82290d46 0x8ee0f780570425) (w 0x3ac07d82c5044d 0x88c1ce80d901ee 0x3012111c15717be 0xac426d8109021a)) (q (w 0x12042368915037a 0xa7e26d81bc844f 0x11d21cec87b17bd 0x1ee44e58a3713ca) (w 0x115435d8827104a 0xe7406c86a30d26 0x2f7c11182270a9a 0xa7c43a422382ae)))) (q (q (q (w 0x89e4778a7d0376 0x12042368d070f79 0x8141088450873b 0x318c1828603067a) (w 0x43444b4205974e 0x1a8c102890716be 0x4ac2448373121a 0x209408489cb13ce)) (q (w 0x1a4c22a86bb0562 0xe7425688ef0d46 0x2d45ef8157044e 0x173410c42058446) (w 0x19142f389788423 0x327c20d826d0506 0x1ca42e78903076e 0x43444b89f919ee))) (q (q (w 0x15c1ad8373095e 0x2064418847515a6 0x3d407487b91396 0x209c412882d0212) (w 0x1aec15884cb10ea 0x11b447d81bd053e 0x1a8c34984550902 0x2d45ef822711de)) (q (w 0x81406c82c5120e 0x225a0dec22302ae 0x241c0de8b5f04b6 0x89c10280d9058a) (w 0x2f7c0ab822311de 0xd7c66540b5816a 0x6f63ba81ec82af 0x1bf2102c34b0f41)))))) (q (q (q (q (q (w 0x171410b42238c1a 0xb4c05a422783e6 0x1c9c21b856e816b 0xa7e09e80d684b7) (w 0x1ba42e685f10bbd 0xb1602b87de8563 0x2d21cec41b0ab9 0x282431f40b5859e)) (q (w 0x24640db88ab133a 0x1464182830d130a 0x2bdc37d86fd1152 0x20b44e589e71032) (w 0x177435186bb104a 0x2d447186930bb2 0x33bc4c2444585aa 0x1b7427384d9110e))) (q (q (w 0x1e8a272c5dd0bae 0x308c4d284cb1696 0x273c169891909ca 0x115435d88270f72) (w 0xb5447186a30d26 0x2d422289a911fe 0x1aec3e78826888b 0x1a4c22a85dd0d46)) (q (w 0x2d605a84450bb6 0xbba222cb850b41 0xfbc01644e5819e 0x190a2efc5870adf) (w 0x65c457463f906e 0x1e4e11a87928eeb 0x1b7416e87a384aa 0x13644df8c630dc2)))) (q (q (q (w 0xbe45b647cf8d7e 0x212c3d2481b8d7e 0x20de3ea8ae70ffe 0x29ca443c1d71631) (w 0x1f3a454c111022a 0x212c3708a3d02aa 0x323c3e88ae7139e 0x146426c8b7f1386)) (q (w 0x2f0a3e7c6bf08aa 0x1682080c101145e 0x2bfc42d48ab8c3a 0x146c4e1485b8456) (w 0x66c64749e5821a 0x96a507c10d0a36 0x17dc42e425b8a6a 0x96c37686f10d96))) (q (q (w 0x96e0d989b30e4e 0x3ac07d8a5914e5 0x17de02b8a728a6b 0xc3a517c53d10b9) (w 0x277a187c527174a 0x182c30682c9037a 0x6f63808b1b1952 0x2d4273889b1119)) (q (w 0x2e2c3fc895c946f 0x89c37289970bce 0x29ec17c8057107a 0x3ec5dc888d14e6) (w 0x51c43d80d901ee 0x2d451b81db08aa 0x4ac0318a72946f 0xf541d14a3d89c6))))) (q (q (q (q (w 0xd841ff84b502ae 0x1b84372866d0d82 0xde424482f906f2 0x1ebc41e8227132e) (w 0x206c02b89cb1512 0x1f0c3e48a7b09ce 0x3ec5dc888d14e6 0x51c51e80d901ee)) (q (w 0x43c45781b313fa 0x28dc084810d0216 0x2a7405684551316 0xd8605a81db0902) (w 0x86c184826d0665 0xf6c11b8c6914ba 0x2a842af82f50dca 0x1e743b387e7107a))) (q (q (w 0x1f343dc8a7b00ae 0x36407d8bb914e6 0x5f4647851710f6 0x226c44682f90342) (w 0x115426c81db028e 0x4d428b875e82fb 0x314c37086e507b6 0x1f9c41e8aa102ba)) (q (w 0x1f343dc8a7b0ece 0x21ec06c8bb918f2 0x337c44682f90342 0x424086810b115e) (w 0xd842a684d902fa 0x2a74056845508da 0x40209ac0b50902 0x1f2c675417d81ee)))) (q (q (q (w 0x1f1c5c585e7132e 0x2234273887b01b2 0x2edc45789fd02fa 0x71443889b50d7e) (w 0xcf20bec1db08aa 0x307c45742378646 0x26d444d888d185a 0x5f44c584d90f9e)) (q (w 0x5f6492892908aa 0x5f2184c0531811 0x4d448f8481153a 0x18144da417d816a) (w 0xde443889ad0b32 0x257425781e50b9a 0x220c109821b132e 0x1f0c02b82271512))) (q (q (w 0x28f407d8bb914e6 0x43445781b1028e 0x2494494817d0212 0x11542368135123e) (w 0x2d40ed8481153a 0x1ffc4258ce6826b 0x96c3ea8ae7135a 0x5f64fe866706f2)) (q (w 0x32a41ad8a711359 0x2b9c3dc884b08ea 0x22bc29389c30fa2 0x15c113899702fa) (w 0x21ec06c80fb14e6 0x26cc0ed84550996 0x5f618680b5028e 0x96e2f885cd0b01))))))) (q (q (q (q (q (q (w 0x89c4fe8667132d 0x29cc3e180571396 0x21ec06c80fb08e6 0x51c0ed845502fa) (w 0x2e2c4ff417d816a 0x89c4cb8a130996 0x36407d8a7300ae 0x2a740be89b510f6)) (q (w 0x15344d981db0902 0x8b20bec0b5028e 0x247c199c9251252 0x5f605a89b302fa) (w 0x8aa1b0c25f0455 0x25743fc89250bfa 0x265c1b9837919ee 0x15c4e58227091e))) (q (q (w 0x11cc53988a90f86 0x76c22a80d901f6 0x30b4457887b028e 0x11545c8888d09b6) (w 0x262c0ed8481153a 0x5f605a89b302fa 0x27410982590321 0x17f42b1822b03de)) (q (w 0x21721edc6ef0dda 0x13ac27c85610a6a 0x2494159868707b6 0x28f407d8a7300ae) (w 0x76c5c881470366 0x16143dc8b2487b7 0x9d42af85e70fce 0x96c43589ad085e)))) (q (q (q (w 0x68426d8ae9199a 0x9d60ed8b91111a 0x24941ffcb190455 0x7940f785970ae2) (w 0x265c2438c69042e 0x1f9c11385590abe 0x1f0c3dc80571512 0x36407d847314e6)) (q (w 0x51c22a81a104ea 0x4241ed898b09b6 0x2d40ed8b91111a 0x16141f28370844f) (w 0x2c642fe85cf0dde 0xacc4cf80fb0d0e 0x249449482b90f96 0x4344578227123e))) (q (q (w 0x76c09a89b302fa 0x120454e80b508da 0xf6c44988a8826b 0x434187417d83b6) (w 0xccc48f817d115e 0x89e45483da82fb 0x235c113892b0565 0x3ec5398a1309f2)) (q (w 0x5f44da871d10f6 0x51c0ed8481153a 0x1f2c1ff417d8666 0x85c10d8257124a) (w 0x76c03785cf044f 0x9d40be84ae84eb 0xcf20bec48108da 0x19740be430f837e))))) (q (q (q (q (w 0x4d405a86971366 0x30e26c80c2826b 0x5f603180570fe5 0x31621edca670b01) (w 0x76c11343ff8d62 0x16040148a66844f 0x1a0415b80298b06 0x7ac33a44b58cfa)) (q (w 0x74c11545358706 0x158615a82b90542 0x1652184c2850611 0x32da2b8c60903d2) (w 0x44441845958bd2 0x2d409a89048e3b 0x1d7e3158718826b 0xdc23cec3710f75))) (q (q (w 0x149c50847cf83ba 0x206e14789ac8ff3 0x96c031805706b1 0x76c0a385cd044e) (w 0x1fe626587f89137 0x235e2f983650b0d 0x28ba495c57504b5 0x226c4d64a138a8a)) (q (w 0x21ec3e58028945f 0x28fe0ed8816946f 0x2936115801b1155 0x299e27584f9148d) (w 0xe5a538c0570fed 0x18bc38c4aa18c4a 0xda42c34ad38322 0x2cba58dc5cf03ba)))) (q (q (q (w 0x6b60d68a3d0ace 0x15bc58d4a3d81b2 0x4d2592c1dd06d2 0x69c4c34b4b8596) (w 0x2dde12b81fa96db 0x212c5a781cb0df9 0x1494291883507b2 0xde446587d115ce)) (q (w 0x11543028667156e 0x5b21ecc6bf0d36 0x2e1660d8185830a 0x2d6c44680f50ace) (w 0x22a435f81c5026a 0x1c944da8bb7115e 0x2e9605a898b016a 0x279c2cc82c70df9))) (q (q (w 0x55c23a87c31512 0xf6429285230216 0x11543028ab706f2 0x22ca1ecc6bf0d36) (w 0x171466e45998506 0xf644cb81f30b32 0x3a4539802f0ac6 0x22344c38a3d035a)) (q (w 0x2e94256895d16b6 0x26d435f8bb7115e 0x1cb439281c5135a 0x12044c5891f153a) (w 0x2d2c05680b5026a 0xf660338b24835b 0x28f614189c702dd 0x6b605a81ad1365)))))) (q (q (q (q (q (w 0x212c5b1cb63137d 0x270c147819515ce 0x1aa428c872f191e 0x247c2a684550de6) (w 0x2e725d2c9b309b2 0x2f462a6848108da 0x257403781211649 0x104442e4b25816a)) (q (w 0x173c03d84b1076e 0x11bc05e835b0f42 0x21ac3dc828d0176 0x109421087d101c6) (w 0x22340ca81990836 0x323c50a89c316fe 0x22a4457851b07fe 0x2f444ae806f164a))) (q (q (w 0x13644a1869b08aa 0x26d439189ad1366 0x2d2c48f8109174a 0x2a7405a8135035a) (w 0xfc1a947a18902 0x179c10b85871636 0x173c15786e5039e 0xbfc67f888c942b)) (q (w 0x25740378a15942a 0x6440c680c917a2 0x29ec287874b107a 0x3642398b7f0f9a) (w 0x11b419181b10f7a 0x153434d84550902 0x4d414d84d9016a 0x2c9606c87bc9637)))) (q (q (q (w 0x146c6478b7f032a 0x2e944da8b1b115e 0x1a6c22a848108da 0x136448f854d026a) (w 0x2d2c3d081ad1366 0x279c5b14b1b816a 0x1ef406c84730f86 0x2d8e22a848108da)) (q (w 0x6540dd8af91119 0x1cbc28c828f16c6 0x13642a6869b136a 0x32450a4af99366) (w 0x285606c8191031a 0x12242aa83651981 0x173c50a850f1426 0xa6c5e8895d00de))) (q (q (w 0x1d2c4e587e7107a 0x1f343e187b914f6 0x6c43de80d908e6 0x1154240846d0646) (w 0x26cc26c854d0d36 0x4d40d687a115f2 0x6b605a8b4b123e 0x6b43d0c10d115d)) (q (w 0x120454e80b51636 0x17b640185ec835b 0x200e2148b5303a1 0x1afc2d186370f8d) (w 0x1f9c2aa84d908aa 0x11cc3e187b913ce 0x204250ac4d908aa 0x2adc1bc81d10cda))))) (q (q (q (q (w 0x2be630285191023 0x1d2250ac5191429 0xb2c48f4749864a 0x2d4e05a81351637) (w 0x27a657989e919b1 0xd1a579cbb7115d 0x10ac5194b63838a 0x70c446886b15e2)) (q (w 0x22ba519c1950376 0x2e960e28bb713f2 0x7145d28ac51369 0x2d40d689b316a6) (w 0x11cc4068554974b 0xe6c5d284ae901b 0x26d25d2c48108da 0x67c53c4c059192))) (q (q (w 0x30260d889f894f3 0x43464781951589 0x2a7460488af0a36 0x2e944ff84d9180a) (w 0x6b409a84550902 0x6b65a980b51366 0x32625a9c1bb1589 0x2c6a1c1c38306fe)) (q (w 0x2d40d68ba58e56 0x120423684af026a 0x307e1658a24980b 0x10bc435828d00c1) (w 0x2e1426585550836 0x6ec454811101ea 0xcdc272892880c3 0x114410c804506aa)))) (q (q (q (w 0x7944cb86bd195a 0xb2465486ff0c06 0x1c14d8319117e 0x1ca44d68061115e) (w 0x212c578888d1636 0x2b9c3c887b90fca 0x270c3ec87d11396 0x1bc22a84810212)) (q (w 0x262c28c85cf0d52 0x30fa030c0b5174a 0x13960dd87bd130e 0xf0427980871479) (w 0x271c52084150a8e 0xa0c14683370b32 0xf060dd8987193e 0x2b9c3c8884b0379))) (q (q (w 0xc644e18b7f0fb2 0x3641e088af021a 0x6ec27287bd005e 0x250c0fe848108da) (w 0x262c28c86a90de6 0x327a272c729135a 0x67c4358599851a 0x1ee445787e70ab2)) (q (w 0x223457884db1262 0x14640308b1b09ca 0x11542e78ba51316 0x2d40d681350d36) (w 0x173c27a406180de 0x1b540308c1e89eb 0x301405a8135035a 0xa1413d822a80c3))))))))) (q (q (q (q (q (q (q (q (w 0x1cac28c898a84f7 0xa1636a891f144a 0x2d7c5eb8b7d115d 0x16a24c3c91f038a) (w 0x2c1445749c7872e 0xa3c4fc886b135a 0x22340dd8aa5051a 0x272c3dc87e515e2)) (q (w 0x115453589c30fa2 0x2c6e070888c947b 0x2df655282791235 0x1c120a9c15902a5) (w 0x282c4cb86050706 0x54c15781cf0032 0x13541ad82b1135a 0x31c508847507ae))) (q (q (w 0x11545be888d01c2 0x4d414d89430d36 0x1d2c3b489b50632 0x1ffc3e887b90fb2) (w 0x270c573884b0faa 0x2d7c4578061021a 0x247c0e28bd714d6 0x6b44c58b4b130e)) (q (w 0x2c6c5084019816a 0x43400c84cb09f6 0x2d7c5eb88af136a 0x2d2c48f8987038a) (w 0x6b409a869b1316 0x43451e4019816a 0x27e428c80c7915e 0x6b60dd8b53136a)))) (q (q (q (w 0x3024457851b17e5 0x6b444680e109b6 0x645a5891f153a 0x2d409a869b0902) (w 0x4cc0c0401980c2 0x277c00080310ec6 0xc4c30582c9037a 0x626688bf0632)) (q (w 0xc635486051021 0x22fa030c51b16fd 0x1464358810d156a 0x6063cb83408267) (w 0xe5a0d6c2591235 0x22dc3bb40418082 0x29b2158c713037b 0xc4e36487110826))) (q (q (w 0x6020abc34b02ad 0x17e43bb4383836e 0x1c1604e822a89ab 0x281c1f584bb10b9) (w 0x1ddc53683131476 0x1b9c0b84711916e 0x1d8e2c1857f0046 0xac0a8c15106e1)) (q (w 0x17c42e0857f0b02 0x136c446402b8aea 0x1c423ffca330376 0xb3447447118d66) (w 0x2d44fcc0191023 0x6ec07b81c69467 0x1e5c1ff88ae956b 0x2c6e1a0834716ce))))) (q (q (q (q (w 0x2c6c1ff81b1115d 0x136c5a5cab5111a 0x28cc4828ab5111a 0x270a5afc0b508aa) (w 0x21ac086842b1456 0x6540d881c3115e 0x136c28c84551636 0x262a515cab5111a)) (q (w 0x644748b5f010a 0x1945d64b1b816a 0x2d7e3068a5c80cb 0x6c44468931115d) (w 0x3d43b149318376 0x164095476386d2 0x26ec53988a9170b 0x1224ddc0f701de))) (q (q (w 0x22a41c6805903ea 0x1d8c1508a730456 0x15d45ee80ef1376 0x95c22840498b86) (w 0x190c0f08603052a 0xdcc2f388190b02 0x155457e8b130fd6 0x15d4054842f033e)) (q (w 0xef406649bb84da 0x24c0c88547080e 0xad406488a914e6 0xa841778145127a) (w 0x2f8c03582890d9a 0x12444689bb10d6 0x1ca44d6871f0902 0xcdc2e1872b1316)))) (q (q (q (w 0x4340cc8c8e8193 0x3365ee82a117c6 0x22bc06683ff1119 0x1aa4395898b0192) (w 0xa642c789d88193 0x22343ec8bdd0f22 0x4cc1ff89c30c06 0xc143cb88af021a)) (q (w 0xcf22a3c6a908aa 0x1e8464740c98192 0x151c06481950362 0x2d4395898b08aa) (w 0x15d42e18c850d52 0xe340fa85a48193 0x1a041508a730456 0x2f740dd80ef0ec6))) (q (q (w 0x321406484db111a 0x28cc48285750b86 0x28944cb801912ba 0x1cac4c582850daa) (w 0xffa064c0b51636 0x2234457858f89b6 0x32249ec1bb0362 0x11b458d872b173a)) (q (w 0x2dd41c240c98902 0x15542128c570c72 0x23a460480c69377 0x31e28c86f3059a) (w 0x272c4f387e71375 0x1f0c3dc80331377 0x3845788b4116fe 0x1464354869b08aa)))))) (q (q (q (q (q (w 0x18e4000855493b3 0x1e443b487e51096 0x1f644e58ae70266 0x42445489c3115e) (w 0x11540a684e50ec6 0x14642a686a90b56 0x1bc0fe8729135a 0x1d8e26d89d88003)) (q (w 0x1a6c14d80011021 0x115428c893112ba 0x1d8c44689970aea 0x3240638729135a) (w 0xcec4c54001815a 0x13ee27d8b7c818f 0x194a000c00113fd 0x256430c88b909aa))) (q (q (w 0x289438889b489ab 0x265c36a80010e23 0x11b41cd802a8003 0xabc0e78a0a8ec7) (w 0x2dfc23a815306b6 0x1ee427d888d01c2 0x1f643e887690e96 0x43418c829b1386)) (q (w 0x23a46048987115e 0x262c3b189ad0b7a 0x1aa434d845517a2 0x54c39584ae82a7) (w 0x1c441cd848108da 0x265c06486d50002 0x136c22a8b4a8003 0x31a0a9cab5111a)))) (q (q (q (w 0x11d60a9898b0666 0x22ba27dc06f152d 0x1cac4c58049019a 0x364554886a8093) (w 0x11b46478a11033e 0x1aa44c584550902 0xa8c02c8a72819b 0xae415a812b03c6)) (q (w 0x1f0c3dc89ba8e23 0x1c4406c874708e6 0x257422a80cd021e 0x160a066c6a91316) (w 0x1bea3b1c36903c6 0x1f9442585550c72 0x115451a89cb15ce 0x330c2aa46398d52))) (q (q (w 0x212c3dc87ed1472 0xe3402c8639108a 0x364075865d14e6 0x22bc4548711019a) (w 0x1d8c4c5845507fe 0x16ac4ae89970aea 0x151c19e8049111a 0x1aa4395898b08aa)) (q (w 0x26b44cb8575190a 0x1262d5895d0e52 0x29cc1c680430b49 0x3dc07786810e22) (w 0x12426d888d17ba 0x15d43b1872b1316 0x1262d5895d132e 0x262c02484551279))))) (q (q (q (q (w 0x11d43958a25050a 0x241406480ad0daa 0x78c0a840498002 0x17c42c0857f019b) (w 0x16ac2de89ad0aea 0x54c4c544758736 0x11b423a88e90666 0x21ec0ed802888eb)) (q (w 0x16f447485478aea 0x11d231cc39b0b56 0x12431c89ad0e52 0x11b44cb8001120a) (w 0x12616780018192 0xd944d184330cb1 0x16042bf86cb129a 0x11d616c801c8867))) (q (q (w 0x236231cc9ef1299 0x16ec4454763979e 0x424592481190e6 0x22e6494821890e7) (w 0x1e3c4f786830865 0x16ec4d844338be2 0x10cc4b0493191da 0x12ec2a444d589aa)) (q (w 0x1acc0de8a0714da 0x15266048bd7038a 0x265249ec6270b41 0x261e36485bb0f1e) (w 0x16042bf80cd11e9 0x11b42ba85f10866 0x33602480c90b56 0x26ee48185bb11a1)))) (q (q (q (w 0x3643cb8bb11421 0x15d464281c70682 0x6c45d88c8e838f 0x146422a81c7032a) (w 0x27662dd801c838f 0x1a8c2d584db038e 0x71e55a88110d26 0x3645d887f91235)) (q (w 0x31fc1a08259115a 0x26240e2822d0706 0x71c4ec8575190a 0x3344dd85ab0d26) (w 0x33602480010192 0x32920e3c1db1255 0x215c48d81990996 0x21d21c1c28d04f2))) (q (q (w 0x11541c18aa50b1e 0x23ea1c1cc09112e 0x225c2938383095a 0xe0e35188f51812) (w 0x221c494801b0429 0x163e2ba892503b6 0x12400085ab0706 0x2652066c0c9019a)) (q (w 0xe0e2d585bb0866 0x23f41c1827511c1 0x406480cd12aa 0x16ac26a40cd8092) (w 0x7140d889468707 0x281c4218a6d0626 0xe0c49881bd0d66 0x266c4c388e08707))))))) (q (q (q (q (q (q (w 0x152448443838706 0x13562d584810b1e 0x13544aa827511f9 0x120402480cd0706) (w 0x239a024c0010192 0x15fa015ca530056 0x96c2f881dd02a2 0x54623680cd8aea)) (q (w 0xb3c0a8858f1205 0x102422541518b56 0x194c0e281c307be 0x17c452b83470cb2) (w 0x16ac0a88a81051e 0xe6c2df85b90056 0xb3c47e402b88da 0x324015804882a3))) (q (q (w 0xb54473402b8002 0x32400e85bb0e52 0x282a024c02b0002 0xf021c1c36903ba) (w 0x1b9c56143c1822a 0x24dc0b687d10996 0x3a43de8109019e 0x1a4c22a848108da)) (q (w 0x225c301813289ab 0xe340f983c108a2 0x12040dd84d51062 0x15d4037871f08aa) (w 0xe0c39588fb0a32 0x323c4398c5c8707 0x327c1468857033e 0x1154240846d0362)))) (q (q (q (w 0x225a1e0c8fb09b6 0x21d426d83c107fe 0x23ec03785190706 0x16ac22a82cf11ea) (w 0x2ea439586930d46 0x6c45c43838e3e 0x42c783828783 0x3242d580490056)) (q (w 0x1bc44181508707 0x4024838312aa 0x1ca42c78ad08093 0x16fc2dc8a8111ce) (w 0x401587290092 0x2672000c0c90b56 0xae2d585bb0866 0x238c2c782cf11fd))) (q (q (w 0x2d42d589910056 0xae00089571342 0x163c3e0829b11fd 0x146461088e3108a) (w 0x26744c289a90b76 0xac394872b0e3e 0x26442ed85dd08aa 0x2d42d586930d46)) (q (w 0xf02015c0011342 0x1ca4066404980de 0x16fc2dc88e3133a 0x2d42d5802b0736) (w 0x11b400089a11322 0xae4d089f88003 0x268400c8153018d 0x2982064c02b120a))))) (q (q (q (q (w 0xcfc28382950976 0x26b2066c1c50386 0x54e2d585b10866 0x1bcc2938a3d13fd) (w 0x3024457810d120a 0x262c07080608707 0x281c0e2888d0996 0xe0c4da8ac516a6)) (q (w 0x1a6c60488af021a 0x54c4748275120a 0x257400086ad0192 0x2a244f387a480c3) (w 0x197c16088ce8193 0x136c06487c308e6 0x1c4406c80f7111a 0x6c441b848d0212))) (q (q (w 0x11540f38133115e 0x6447486050d5a 0x257401589051342 0x1cac4c58729135a) (w 0x179c26589788057 0x20643f286410aaa 0x22320a9c7d51396 0x123408484e514f2)) (q (w 0xa0c435842f02a6 0x327c136828d04f2 0x268422a8133115e 0x1cac4c58729135a) (w 0x1bc13a89050d36 0xac2d585b111d2 0x289414289ad0c0a 0x1b544ae80610e52)))) (q (q (q (w 0x239a015c0010d5a 0x227a030c8d90866 0xf7c32c41538866 0x7142f88a571946) (w 0x11b41478aa5068e 0x2b42142c0b50b56 0xa144ad838384ea 0x18605a85ab00c2)) (q (w 0x1ca44ad838311cd 0x2d42da85ad00c2 0x1ffa015c0010056 0x6c44c588af0a36) (w 0x206a030c455038a 0x23a400c83470b5e 0xac0008061059a 0x28ac4c540619342))) (q (q (w 0xa164f7894d045a 0xa144d68af9018d 0x16dc0fe86ad08aa 0x1e3c1f580cc850b) (w 0x281c42188b7037a 0xa144da86c91476 0x33655a846d03fa 0x23a409a85af145d)) (q (w 0x40308905019a 0x2be2030c9a10056 0x28944d6898b0b5e 0x115403087290e56) (w 0xac00086ad0daa 0x1842d980b480c3 0x1692000c0010056 0x17ec51d402b888a)))))) (q (q (q (q (q (w 0x3362e5843280c3 0x3c004800d0fbd 0xe0e0ed8a36850b 0xf060008bab123d) (w 0x1acc115801b1279 0x243c13a88d28867 0x20a226ac5b9088b 0x11141e044e58002)) (q (w 0x245a222c00109ca 0x2d422285b3038e 0x139446983c1123e 0x135448e41c78002) (w 0x2d41e084e5038e 0x8aa000c001123e 0xc9465a41c78bf2 0xf062e0856c864b))) (q (q (w 0x2c5a222c6071055 0x45462144d581ea 0x130c0a544e582da 0x27413489c68987) (w 0x3e446a40a18142 0x152629c867884d3 0x318a2b6c5cb11ad 0x1a4457645cb8d3e)) (q (w 0x197e05687368bbb 0x2f1a098c34b0261 0x1a9c4ed434b8d22 0x1c460568cbe8cf3) (w 0x2d3a37ac6d50de9 0x1a9c30847378d32 0x15c635785708c23 0x2c12024c5c90091)))) (q (q (q (w 0x1aa457b47f98a42 0xe2e356838a8fff 0xe121d7c6b1075d 0xd441e44385869a) (w 0xf26340852a86a3 0x1652295c00b14b1 0x43c29a45958bae 0x163e2e2858e8a6b)) (q (w 0x1112064c6a70191 0x98405044458bb2 0x98635387a48143 0xc23d2c5af156d) (w 0x1ac450740318b5e 0xf3637b83cc9023 0x2f0a37bc1ab1835 0x69c11f481b8356))) (q (q (w 0x1b6636c86da847f 0x41415c85010605 0xc0e0d48308820b 0xd42184c1c30989) (w 0xf1c29543518bb6 0x14ae0748b2e898b 0x22ca080c1ab0201 0x3dc11f45db8356)) (q (w 0x1b662eb86d8847f 0x71a36dc45518b9 0x71e37686f10d9a 0x1bb600082cb1209) (w 0x7a414c94511d1 0x76c67d822715b6 0x514177401f8aea 0x41968828828b))))) (q (q (q (q (w 0x1bb413a895c9053 0x7c4cb42759052 0x28bc1cd85ab0b5e 0x1bb4414801904ea) (w 0x63200cc9a108da 0x8944bc401f8276 0x1514193875e84eb 0x1bb638d8bbe864f)) (q (w 0x1d8a38dc545148d 0xdc211ccbcf0472 0x21d6c3ad07ba 0x1222000c01905a6) (w 0x16b447e458d8b1a 0xa94177475f9206 0x1c7608a871c8ec7 0x2552414c06f12b5))) (q (q (w 0x1572415c95b0b5a 0x40c0b8463f8c7e 0x26c0c8410380ea 0x15d42e18ab0906f) (w 0x64420380ba9087 0x6b41a348738136 0x13f442e41ad8682 0x96411548b389de)) (q (w 0x15d40ee8b2c916f 0x116c36284b8919f 0xbec3bf46c58a46 0x3c459748d385e2) (w 0x2356006839681e3 0x235246bc5b90c79 0xdac2d285a1081e 0x1b34365847f0036)))) (q (q (q (w 0x17142ba867b0d0a 0x340078352881f 0x202a1b5c36f06d6 0x122c25b892f07f6) (w 0x1f941ce480b8d52 0x123412a89c8873b 0x202e354880b096e 0x202a46ac6a91535)) (q (w 0x291a405c9cb13ce 0x1232277c4ef09fa 0x2366291845b88b6 0x17da470c45d17f9) (w 0x1e0461b45f780c6 0x246e2b1819091c7 0x2a8a495c1bd0625 0x79c1c5492f80de))) (q (q (w 0xb5465388ec9263 0x2efc48e48ed9212 0x24f60e982b2926f 0xad44a3c6870f1d) (w 0x87c110832a930b 0x14be2978c86930f 0x221c1e98c470455 0x17342f886830d9a)) (q (w 0x237e16a88de87a7 0x18a40fa83930b51 0x18a6540882a8727 0x157a219c5c50865) (w 0x20c2415c42309be 0xd3c244499180a2 0x19bc018434d869a 0x3fc23f40318f4a)))))))) (q (q (q (q (q (q (w 0x2656028812a8f4b 0x1c61a688e100e1 0xe121a6c4ab11e9 0xe16244848d0066) (w 0x16142c385750ba5 0x1ca45df88ec9353 0x271e07e883091db 0xbaa49bc9371245)) (q (w 0x21ec48142eb8e52 0x7cc067811e93b3 0x17c41758a28823f 0x23b448149db8b9a) (w 0x1ffc6138937194e 0x198435d882513ce 0x1a8c36a810d091a 0x23b616982cf17be))) (q (q (w 0x225c48187291811 0xe741754937994e 0x226c47688ef1396 0x2f7c31985cd0be2) (w 0x15721cec2d3059e 0x324421486611916 0x329c48148ed8d46 0x2f7c086839d11da)) (q (w 0x24dc477439d859e 0x15724fcc6331136 0x242432e866110a6 0x24dc5e98c910852) (w 0xb3c5ef86a3194e 0x245c219892290a7 0xb0c3f2838b193a 0x89432e86610aba)))) (q (q (q (w 0x10a44768ae9043e 0x76c07f85611922 0x27e442988ef123a 0x1a8c16782d3073a) (w 0xf1c59d42c397be 0xb9c418814b007a 0x1ca4095833d019e 0x5b40818069051a)) (q (w 0x21d442b850116fa 0x664521887b11de 0x6542a68173032e 0xe7649b891c8297) (w 0x10ce2e280690b31 0x67c521881b10e9 0x233c443843310ae 0xc447e85750b8a))) (q (q (w 0x225c4778bd31212 0xe6c0a589f9073a 0xb3c1698ca70002 0x280a0a5c2c317be) (w 0x52c5ef8001194e 0x329c47a414b859e 0xe7608589008587 0x15866538bd31211)) (q (w 0x81e2eb85d9040d 0xea41d1801506c5 0xb4c65388ee86c7 0x14645ef82cf0ac2) (w 0x16720a5c14b0a36 0x13c3a7800308ba 0xebc1d183a9002a 0x9aa001c0ad06f2))))) (q (q (q (q (w 0x120c2c9404f8c56 0x173c55843af8ce6 0x30945df8ad088bb 0x276a2b0c14b0b5a) (w 0xc64086874d0836 0x52c2d98bdf0002 0x16ac5ef8c0902a6 0x2ea4394814b0b66)) (q (w 0x16b456841538ac2 0x15840a98a288ac3 0x54e0a585b30002 0x22f41e984fd1345) (w 0x1e3c52b825b0afe 0x1ca42d585750be2 0x2b445ef814b02a2 0xb3c161415182a6))) (q (q (w 0x52c2dc8bdf0956 0x16e44b0415182a2 0x16e4255890e82a7 0xb4c0a88baa84b7) (w 0x54444d8bde82a3 0x272c4f388d48587 0x76c3e5845c87a7 0x96c48e445d8c52)) (q (w 0x13f62c7891c84b7 0x13f42dc858f121d 0x2f7c22e81db1086 0x54616181510296) (w 0xb0e0a38a71044d 0x16e40a382c5044d 0x542113c5ab0586 0x1ca41a3415185a6)))) (q (q (q (w 0x6545d5828f0587 0xb4c5ef81511136 0x11762558628858b 0x26c227ec2c50296) (w 0x10cc456415382a6 0x10cc44f456190d2 0x67c2b085b910be 0x16e44454433832e)) (q (w 0x47c10c456190fa 0x1a4146812b193e 0x5b466385fb010e 0x140407c840f02e2) (w 0x12ac12d84330ac2 0x13f42ba88cf110e 0x52c2d58bdf0902 0x47e1628151032a))) (q (q (w 0xb5c4ec85b90699 0x12ac113856101f2 0x11740d085ab119e 0x52c1628151023e) (w 0x16cc487411f97be 0x16cc4b0414b922e 0x16cc47a41519336 0x16b448b422791fa)) (q (w 0x47c46f425b923a 0x118458a42c58676 0xb3c65388fa85af 0x47e254811f058a) (w 0x247a162c28d164d 0x1ce43c1434d8e52 0x10ce2608504881f 0x5c40b483df0aca)))))) (q (q (q (q (q (w 0x10a4103445d817a 0x186c5e44207933a 0x1684571859e88c3 0x19ec3408ba289fb) (w 0x6457989b28b27 0x244408f89128033 0x23dc00088f88b33 0x47c00087e28b3b)) (q (w 0x18ae34f82ba8c37 0x5bc0b68021010d 0x5be1678830810f 0x1a56349869511ed) (w 0x1b8e371865d0dc9 0x1b9628e860b0e01 0x335a16bc4f105ad 0xe3c49a47398b5e))) (q (q (w 0x4d4521474f8c4a 0x32423c1c8ff11f2 0x245448b891d0d42 0x1b24398481b921e) (w 0x13b2378c6f10dde 0x11c2ea44ed8d9a 0x30bc00845d58786 0x132c26c84e10fc6)) (q (w 0x1b8c17086dc9087 0x214e05a891285c3 0x17be3c088070bdd 0x2102403c5190061) (w 0x1b042ca466b8cd6 0x138417a86e11083 0x2106361884090bf 0x25920e0c1c10681)))) (q (q (q (w 0x84a44dc001023e 0x47c2ce489f998a 0xde459e459d91f2 0x23562f883c0917b) (w 0x1efa46fc2d30fdd 0x17ec2c242c7858e 0x104420b8ad891db 0x802480c1910d6a)) (q (w 0xe6424f40dd81ba 0x1c4c38a86850c3e 0x10141cc42018d6a 0x211c54182ba8733) (w 0x1c4e28f85548c3f 0x9da49bc4a10fc5 0x316c2aa440f881e 0x26761888c3092c3))) (q (q (w 0x20b41e688190fad 0x16e434982bb104a 0x268e18b8594879b 0x127a4ecc3ef02e1) (w 0x134c37049db8a86 0xf14169885c93f3 0x1b72507c3cb077e 0x14846494a118bd2)) (q (w 0xf2c24f8a9f094a 0xd5c1df83c506aa 0x289c52e4a2b8902 0x93c33682e3045e) (w 0x32450f88550c7a 0x2a242dc869f0c0a 0x6c450440c993ce 0x8fc16c8830849f))))) (q (q (q (q (w 0xefc6818a730fba 0x4e45e083c50796 0x6940548b391482 0x182c2d483bb0eda) (w 0x208412786430c06 0x133426d8d030192 0x20642aa84cb09ae 0x2094417882d0fda)) (q (w 0x16e421482bb1922 0x5cc0d8869f0d26 0x152c53987e30fbe 0x1284253849b1926) (w 0xd243ed8359094a 0xf145078c0306aa 0xc1437983bf0796 0xc6454f40c98a1e))) (q (q (w 0x1264064423f8902 0x19b451389de8193 0x93e21488550aaa 0xd7423880a50755) (w 0x93c28e8c4f13be 0x18f4117877f0f02 0x1fb440c81b118da 0x1ee454489e71602)) (q (w 0x2094417882d113a 0xc6418b8605104e 0x208415d84290622 0x29cc3f187df0c52) (w 0x129c34e86b71926 0x32424f84a50942 0xd243ed8633047e 0x283c601835706aa)))) (w 0x3261df83cb078a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,487341180580526220116010055510389334278160),(3,117658348609669),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(12,711638568166678613),(13,1040433780048076967),(14,1376296),(15,67103463518288104782012566),(20,8560307180278673342613),(21,628947897750361596845895303334),(24,4685981958111276752969),(28,13577312602189103489072),(32,963883583378350223),(36,8523301091694270054569),(39,77076658808259823610937486),(42,62871559003799854343397511),(45,1040442026653720711),(47,8560081976655388745861),(48,140754603188429),(50,905311496569012357),(56,123625283160018689361895428),(66,1843241),(67,66498447125093785481199760),(72,15089787958356128948230),(80,609136323133382041685091147919),(82,87970996723721),(86,67),(90,66527433515093),(97,4686035998007800537161),(99,11275272288),(100,64985149857110767688359999),(102,1153060609002643649),(105,12081062043),(106,116010960257179),(110,14647097636781151133702),(119,12147990675),(120,8117526747124434444435),(121,14295670931),(128,7121258456903845126292),(129,8117526747124300128389),(130,139102516584605),(143,139102516093015),(151,633902376256369086659301900318),(152,2804229396311381688324),(153,4685968444013389955103),(154,6235476935654773530676),(162,9224358429639325401247),(163,12148088979),(165,8486403099393105141824),(168,9371981927318366920809),(169,9372026963314640625769),(171,262470492295739760873408970758),(179,66800826099900788803485832),(183,810728206269186169),(190,1135000024628928636),(192,1153027619022962847),(194,66497967455704123748573332),(214,1153060607593291936),(218,869299194170695825),(222,140204712665279),(224,1153045212618539165),(227,1153060609002799278),(228,1787953244006555652),(229,314468809833471633322033012780),(230,8892371081156141301896),(232,12618036868861838114889),(246,10847144907794660253702),(251,9076843046387410583591),(255,130870057112246264401264648),(256,42540468476322859470383818767812706438),(258,32039854985043498058162180),(259,13577884560991651110985),(260,111225344855152482161500205),(262,57430876234641815261855886),(264,1085464278562291848),(270,1769972931565568044),(273,115457101795695841719599151),(275,8486403092796035375156),(276,9335065917328211648672),(277,12483674284),(278,139103321989296),(283,1148524019664027807),(284,1080973873006977129),(285,792729753027379335),(292,13577312602188096593959),(293,14093884496544902029359),(297,14093884491595489370191),(301,8855473088856117289024),(304,945894393560867997995703713830),(308,86321663098964),(314,1139540462862295212),(317,102266461036689),(322,981897982156275784),(335,63475505413778654446649491),(339,900799097895395409),(341,995412079304810661),(344,77380661434362020241326273),(349,1693419988264484949),(353,1139543209829335200),(354,869299193029845137),(355,299616552156283516154450272295),(363,1148538315798208669),(365,1044931881915711621),(368,517249969260287544886851645555066150420508),(370,3449173),(373,76473450484245892672528553),(378,14020088509750529450013),(385,6383334645262242160775),(388,7121280977100065587333),(391,869299193499590801),(393,9445881522749001294014),(398,1153061705292931232),(402,140200551743647),(403,9408965512752537133215),(404,1720444884563509307),(409,1139534413736353961),(410,1139534963693428900),(413,1843368),(417,77078097884006443927199901),(420,80273342496835),(421,13872514559911377379401),(422,1157564208629350464),(424,3652860698394811244615),(425,108311694327940),(426,109411205955716),(427,116008275722372),(428,124804368744580),(432,105015844110503),(433,812186592599899358982828531782),(435,968361891486400648),(437,119861063303365),(440,954875284611965060),(449,1044951675205755049),(450,465525886210969631695190643370592223985736),(451,12027736550504854511622),(452,9408884439714182586569),(453,124825428261900238379884582),(457,9076838540037728886919),(459,963883583378350214),(460,1035942826683719814),(462,1787976885251268612),(467,59847953106111429574983815),(470,954878033323925636),(471,886400735498763035596999549011),(472,1032478869355459468289835941907),(473,14093884494344268259387),(477,15053020595190753755202),(479,112709740839044),(480,132506990731428),(481,140203907670214),(482,113809252466820),(484,77077913330979720920457388),(485,120406322233476),(486,20288371409303381973151787009894535060836958485031385360252978),(487,4464580494630958309396),(489,15237582613719651172374),(492,9298239987572444135557),(493,70126036420842894237401220),(496,9445818464106941358256),(503,138554573168781),(506,5172633493307947841262007134445718),(510,15237582624165011775561),(511,3579082729299630088221),(512,1153054008711561385),(513,129661352860747545828704270),(518,5152286701149998147341654684778638),(519,262462633281657466569179332624),(537,9298167940976408625307),(546,279808000370424893023302664236),(551,1080987069898621072),(552,1071984270166769830),(557,12618104422856517148694),(558,5111692159895517676365050385891464),(560,9076883579334148350150),(565,981902380739747986),(568,1531274456545656852),(570,11275280437),(571,287231408959917638049996210196),(581,1540282755446259734),(584,108313439240333),(587,8117490725474308169876),(602,9113736524087724253348),(603,115465033918161135642271766),(604,126941712488478997090025498),(609,1004404982089474194),(610,8191286701821508419719),(611,9371954918370355814558),(618,990879889489010821),(625,761196308627357831),(626,66496823753066854416048248),(630,9334908288042517389459),(631,9335047913926496256052),(634,1148544912062750855),(637,8560194579841353621673),(638,74357719601440902301991080),(644,1135030266232471708),(646,299617157098853710880593018912),(661,990879889623326867),(662,2555846082063747991168796903096350),(663,77380661420846272550281435),(666,3837386685927465140231),(675,8560329698276810334377),(676,1148538315932745878),(688,8855337961076086874140),(694,132504910110884),(695,623994324093648022934819766405),(696,13208377720715449483311),(697,139102986330285),(699,1139548159913722021),(701,415998331756530938785947517062),(702,14093884498192559169598),(710,846786654278528858547206938706),(711,1139537712271237289),(713,1112493574115811485),(714,309519165997544756919495245870),(716,9335016377178527531072),(718,1139528365549494324),(721,14093884498193632993367),(723,314474553264218049226603929629),(741,14093884498194371297374),(746,140203907670151),(749,67102504206536426394984583),(750,14020097521899533074524),(751,623994323909180582197724250245),(752,132506990731460),(753,108203399286036679835312166),(754,6641575533350331662388),(758,33853944816841031409844268),(759,37480722275684918933962796),(763,92918531563640),(768,1135039063399170220),(776,14093884496543895789647),(777,314470321470415540720478142508),(778,12618036868861838041110),(779,13503584176538181550126),(781,9334710100518767632471),(783,1724945185656078421),(784,9408947495606255362220),(788,1080990367828877417),(789,1693423287000694869),(790,1144046262788341934),(791,131957436235919),(792,1144046262788145326),(796,1153060609002578097),(799,279807698175895012607363776544),(808,12101960436988187902025),(815,1918587496001439842308),(817,14227767337),(819,12618036865013211799574),(821,130870610820823696716103700),(826,257522661221316976362240917526),(828,14093884498193834369086),(842,116560313131125),(860,1148557007496159389),(866,15495837029652341907482),(867,1148541612991094932),(876,462804790492092631454458246583918480490502),(877,287231409033736143391657558036),(881,1711436585126035516),(882,14093884491595690663998),(884,1153060609606951132),(886,17114833137),(888,9335133494965008302272),(890,9334935305787561263156),(891,66498041377793905100300436),(896,1720444884026638398),(897,1139532215585316984),(898,837764099362381959),(899,9482775003198496850098),(900,648584323548848157),(904,1918587497101152796676),(905,12986944727638283509791),(906,1153061708313116862),(907,1035914782559625239),(909,77077249230186365381238836),(910,810735354235617332),(922,12655038458795557503070),(923,14020088513050473570349),(924,99136086636478846428848196),(925,1787965337157812228),(926,11400650838089163833364),(927,1823994134176776196),(928,1842008532686258180),(929,990898033041580186),(930,15385147558010427047996),(931,314471832406338143370275766292),(932,77077212197062438848536726),(933,3547445),(934,314473343563590139808772784150),(935,9408884439714182652111),(936,7047444454062500708488),(937,2535603292889062655211326757535792),(938,3547409),(939,14499618272979467206722),(940,2454463750953809599533817541165073),(941,3252501),(942,3350805),(943,8855473082259047522356),(944,14020088509751603454037),(945,1126004372997882003),(946,2892061),(947,3547421),(948,3547423),(951,139104999932109),(952,262474118076930293647676858374),(954,711634718332035101),(955,140200686117036),(956,14942340130748496445506),(957,124825649582289029129879566),(958,1783483730447679532),(959,1819512527466643500),(961,64684172938439453906993180),(964,277331515939624790701357154348),(966,14020592917858611003484),(967,140754468946161),(968,3547447),(969,269902967459890680502558244892),(970,314473646569853338256736239648),(971,106115691282591),(974,623994323909315716578583052420),(975,3252549),(976,86869472370711),(977,2251617368972795316747496375877660),(978,990909030104334517),(982,3449161),(983,3481929),(984,1108016365720617126),(985,1531305793096949828),(986,126035128804232467466305562),(987,14610298737421724516418),(988,3416405),(989,9298240004618700030148),(990,67707742059738821945376916),(991,36574286151890077655572502),(992,126035018231867610875183154),(994,1085495068713197741),(995,37783433354950489835978772),(997,15235195044),(999,7822338331541218074789),(1001,3449175),(1003,61147003104704681136571173945312116802),(1005,80273342496875),(1006,756685010740740136),(1007,900800198816596040),(1008,1144031963700273247),(1009,954843394345042004),(1014,3514721),(1015,864771401797632064),(1017,1134987379439861884),(1018,1143994578694602878),(1019,1080944183911415920),(1020,12987079847173117173777),(1022,3449191),(1023,1720563082667417631),(1024,108203399286036679835312198),(1025,279805582297442758076450619465),(1026,2576145827361938038853907807453232),(1027,4685981958111478079561),(1028,2271904730338006202848682145497134),(1029,68623971425745345577507974570825662468),(1030,287231409033736142291944996884),(1032,3579082729299630366751),(1035,16577372324),(1036,3481969),(1037,39881505382413907046237537927111901216),(1038,124826092412252981700476978),(1039,963850593599782998),(1040,1035908187637710950),(1041,1008886589873487968),(1044,1080956828496298056),(1045,12986944719391476154397),(1048,810728206269186100),(1049,657604719426961424),(1051,67103020796430335752716433),(1052,309519165997544756919897989124),(1056,37783470270965980770877486),(1057,4361203391989789400602839052197981),(1063,711654512695975969),(1064,1148549312122667180),(1065,7896071221203576725568),(1066,14093884496544566927454),(1069,9408654724793481027741),(1070,119860593524856),(1071,517249969260299925194123394567616422330397),(1075,1153054008711315615),(1080,1148541612990996640),(1081,512564606734553706001419346056),(1084,99515802632276),(1085,12148088980),(1089,905329640121639048),(1091,1139538264241578153),(1092,105015844151461),(1097,12148048005),(1098,14130714927699797540944),(1101,1139533859148005463),(1102,711649014467035166),(1103,7121258456904314945672),(1108,87421308928120),(1109,74357830281905344559308966),(1113,1139532216055480440),(1114,12987070831177568526368),(1115,105015844151468),(1116,8560158547195238596744),(1117,9445818464106941522125),(1118,279805582297442755326731616278),(1119,1720444884026662943),(1120,14020097521897922011165),(1121,633902377990552182424838856854),(1122,140203907358880),(1123,1148557009375207615),(1124,4686035998007800537141),(1125,124825649627337670324174870),(1126,571993285661066193087746924678),(1127,1044962121438535813),(1129,14905446626656480772125),(1130,139104396042404),(1131,111225640025578960065265737),(1132,12618144968447303016470),(1135,864771401797632121),(1136,1540295950055694355),(1137,277332120402588641210264829996),(1138,1153061705292710033),(1142,1139534964297597092),(1145,99517144924307),(1152,631416523351564853400065794198),(1157,1144046262788145329),(1158,8486403092793753395252),(1165,77681785800844994575253646),(1170,12550840489),(1171,77380661380311127124476073),(1172,106115355779241),(1173,9445881522749001294017),(1175,1085478024068276390),(1176,124825428261900238379884585),(1177,8855473082259450224692),(1178,9408911461862038323398),(1179,968354193227153492),(1180,106115355779217),(1181,77380661380308375593943209),(1182,99517749108905),(1183,14020097521899197530172),(1184,140750441668753),(1186,1572905),(1187,140754468872371),(1188,99136086640987943144554504),(1189,38388006945224996063715360),(1190,132504104681649),(1196,1148550411634352305),(1200,29319919527918515213860884),(1204,9445602259983913934996),(1212,1139540462862188716),(1218,1153060609002479764),(1219,139650795937950),(1224,6641485471804822683700),(1225,720662262378037341),(1226,720658413684662407),(1230,1720444884563640379),(1231,106114684649631),(1233,2576175538829759688598220408610874),(1235,71939646596761015184359593),(1236,8855500114856961704100),(1237,12986944727638283100177),(1244,14093884496544566927422),(1245,8855247895680609230900),(1246,54407528654424115141181492),(1247,14093884498194169839678),(1248,1720444885033271327),(1249,12618104422856248696854),(1250,277331515939624790701357154365),(1251,7859123705256610938932),(1252,1720444882952806462),(1253,3383639),(1254,1720444885033295903),(1255,3416445),(1256,3121505),(1257,309521886338974382107604516944),(1258,309521886338974382107604516896),(1259,131401304367238),(1260,76171182140351087295832212),(1261,77078097766906256881344662),(1262,1153061708313116883),(1264,1540282755446104086),(1265,12544308438262644121620),(1266,12618104424505516138527),(1267,3383679),(1268,314474553190431071833931915324),(1269,314474553190408551085338230815),(1270,13577871053491706593360),(1271,140754468872379),(1272,1540278907021344799),(1273,99136086640974748669059080),(1274,1085497814404792372),(1275,1067452076055724084),(1276,114852565098911131306205244),(1277,8053751880),(1278,15100477512),(1279,8053850184),(1280,110512998875188),(1281,98961684234292),(1282,3137913),(1283,140204712886465),(1285,127006747730084),(1286,9408947493956987871391),(1287,80273342496833),(1288,114852565098911132782657613),(1289,1148540514217484408),(1290,314474553190503132176749076500),(1291,3137889),(1292,38387453493361538668937248),(1293,314474553264276597673174933536),(1294,6443139144),(1295,111225640025578959729721392),(1296,6443155528),(1297,123709420126280),(1298,1157494381789249600),(1299,108203214796074095909396553),(1300,105558754000960),(1301,609133602644153258086407069791),(1302,1139543212715376833),(1304,12986944728738130296861),(1311,16577372329),(1312,7010478906672380297358),(1313,81919253839900),(1314,16577372308),(1315,981897982156111924),(1316,1153054008711389344),(1317,8191070527389791600782),(1318,609139345669368582630597296297),(1319,8117288054694379421843),(1320,900801844728102964),(1322,81921670021172),(1323,140754468872412),(1325,1080945831702069300),(1326,262470492037476332793191841836),(1327,1135026966690889852),(1329,1153061705292841119),(1330,720662262109593736),(1331,9335065932723052249140),(1332,2454463750954141640924395534024735),(1333,17046626391),(1335,314474552489441286233616810015),(1337,80273342496888),(1338,13489864790),(1339,8053768264),(1341,3514709),(1342,810736450055700532),(1343,8892375584755768656008),(1345,3449209),(1346,38388006895682649973841937),(1347,9408965504507206557855),(1348,3383655),(1349,14093884494344469831742),(1350,869282149324456072),(1351,314473344153958015459305963568),(1352,8560329678483520290951),(1353,12544348966810663755796),(1354,12986944728737324982289),(1355,8560158544446727987336),(1356,9445818439365110866080),(1358,1753207),(1359,83021986971678),(1360,77077839584549018143350918),(1361,8892235973167320187016),(1362,140750441808029),(1363,4686036011203080978492),(1364,67707742059733873471946897),(1365,529901207450737286334504419344),(1366,127558517137613),(1367,106114617499808),(1369,9076816018191502762162),(1372,257520848090887012944982867976),(1373,257520848017045989606123896840),(1374,257520848090832965900962103304),(1375,9445881522749001547998),(1376,1148541612990914717),(1378,1153061705292783776),(1379,702630269400391773),(1380,15385147574505182036028),(1381,13023964333070359429180),(1382,309521886338924839761984585760),(1383,11990861078954968186946),(1385,42374213577184149730500987348122329238),(1386,2793801),(1387,1139531116677685405),(1390,12148162733),(1391,14295670962),(1392,77380661380308374654361709),(1394,4686035998008136040479),(1395,3514711),(1396,124806717800596),(1397,1540282755446382662),(1399,9335160511064878760114),(1400,12544222866021097578525),(1402,309520072655047512638869700640),(1405,9445818464106941382829),(1406,38386973855493775927328800),(1407,140204578291884),(1408,3514697),(1409,1153027619291390109),(1410,12987016787982039638033),(1411,309521886338902317915691253780),(1412,940937193163764738970586939412),(1413,945844527178801495593928540270),(1414,279805884528888644087987830792),(1415,14020088509751603462227),(1416,14020088509750529646652),(1417,279807093712985204193264795680),(1418,9408830389920510238877),(1420,1139538264241578148),(1422,102762974748764479068676164),(1423,67102393472023290916814995),(1424,6896643234174050055772321172045844),(1425,7121298989301028397216),(1428,138550545711225),(1429,12618144956902162473030),(1430,1044959372659425413),(1432,29319919505397767626555414),(1433,12987079838376689066064),(1434,12987079838376688615455),(1435,63475173286816934754680979),(1436,113260906021007),(1437,4868332964281059952613237246247048),(1439,4686036011203080937503),(1441,106115624206369),(1442,4868332964281059952614886513688712),(1443,8892267485169968095374),(1444,8117553768722198667412),(1446,1108009767241474203),(1448,12986944728738600427593),(1449,1153061705292783773),(1450,314474553190377023139570262045),(1451,87970862522377),(1452,96718234826099057001496593),(1453,4612235505416387600413),(1454,113260906135695),(1455,21103786620225480697445307646606786604),(1456,102763306875727298473205780),(1457,140752589430960),(1458,1085495068713132201),(1459,1153060604975915181),(1460,12618126954048994861078),(1461,132506319167657),(1462,761195758737342597),(1463,38388006841633956014825492),(1464,1153061706366836926),(1465,14093884498192089202719),(1467,126455716831366),(1468,8117346603139205333137),(1469,77077544414117043620905126),(1471,292188911588520833979833827348),(1472,8855473099851636269140),(1473,272378244514514778272773226518),(1474,905311496099233927),(1475,106390158108042179981795401),(1476,8117310574342186369157),(1477,287233222348656069942127542292),(1478,72844274669414608440197254),(1479,77380661420849018577494191),(1480,12148048029),(1481,132502762364997),(1482,16845807764),(1483,132504305901737),(1484,1035941177416278159),(1485,3088727),(1487,1724945185656176744),(1488,1067447680156934276),(1489,9224227823600260079773),(1491,4686036011203080994878),(1493,105565196853312),(1495,124257968619629),(1497,12148121748),(1498,886400735498763035596462563366),(1499,572025877991956511),(1500,102765373059703234716409938),(1501,12147916933),(1502,314470925933311840535187865622),(1506,74357719574383563295735879),(1508,1108016365787996358),(1509,1474601),(1510,12986944727088862855199),(1514,138004548583588),(1515,1148557006153785504),(1516,72845344589573134576918664),(1517,106115624206495),(1518,12148162717),(1519,1376377),(1520,7932901679850289528979),(1521,869296994543140880),(1522,314474553264218049228617269280),(1523,38387748641265069089865760),(1524,12987079838376621506589),(1525,1080973868241920017),(1526,2576153251072795879983591515750420),(1527,9408843898520101027960),(1528,9445881522746920779896),(1530,67102393472023290447011975),(1531,1148557007630377119),(1532,62870636653085369849487496),(1533,13208337187768711561257),(1535,9445881522746786693240),(1536,1004420928095117432),(1537,981897982156210240),(1539,53199119357155448965939336),(1540,140750441750687),(1541,26296571781038489540403204),(1542,1711436585663029340),(1543,14020088509750529458235),(1544,9408965508355497582782),(1545,9445818463007429746864),(1546,2576128491667288936085707345477676),(1547,14020088509750529368109),(1548,8228216236355917185054),(1550,77380661380308928101482672),(1556,102763306875732796166021140),(1557,99135754568059523376398344),(1558,292183169117068167445876023318),(1561,1022438075987951764),(1562,14295171158),(1564,981902380337037398),(1565,9408947493957323702462),(1566,12544348983853698424900),(1568,1044928033423687813),(1569,86321663099000),(1570,12987449133546267705376),(1572,9076798001593164415123),(1573,314474553190431072933779046432),(1574,262463237744553761983627837444),(1575,122408425186410819356295234),(1576,119688342092277903713206338),(1578,67102393472023290447044755),(1580,35666890761360860283920413),(1582,287231409033736142291944603668),(1583,633902378359595187678180262094),(1584,314473646569911886701293961248),(1585,14093884498194169970782),(1586,53198639737299335484866695),(1587,9298059812248247607377),(1589,1148557006153883817),(1590,111225344864159682557190192),(1591,77077913394052657503928489),(1592,981886983952621719),(1593,12987016787982040137801),(1594,9408843892471847182400),(1595,1153061705292710047),(1597,16577372317),(1598,12986944728738130567197),(1599,9335065917328211574932),(1600,13872496543863466156105),(1601,1531332181376016404),(1603,9445881521099398504670),(1606,299616552193190517850470219807),(1607,292183169190877664491052728342),(1608,299617157098894243277373513760),(1609,1008926177124515936),(1610,140754468946093),(1611,9445818460806795862192),(1613,124255820685381),(1614,15237582629113283928146),(1615,8560158541697680400520),(1616,111225344855152483302244369),(1617,77380587570810235804811420),(1619,14295670953),(1620,14093884491596093440062),(1621,279807698175895011507852148768),(1623,8744747577974843482260),(1624,9076870068535266394247),(1625,12618117933655130808351),(1628,1482899),(1629,8560329705974398263431),(1630,1148550409084076191),(1635,1139548160517644445),(1636,119687567288493311217205314),(1638,761195758267564177),(1639,108207678930658481849253958),(1641,1139543212446990500),(1642,106115624206481),(1645,505131525742343834614237364356),(1648,13577312605488242360365),(1649,12986944723789992796192),(1650,12986944728738130272273),(1652,138551351017593),(1654,105565196853300),(1657,783720903834050715),(1658,959354692097458312),(1660,123158188204128),(1661,127006747828393),(1665,981897982155915292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16942cf82630c61 0xd044448346847f 0xd6431987ba849f 0x33ec3ee426386a6) (w 0xd4c654882105aa 0x28aa064ca730192 0x143c16a87dd147e 0x21e2064ca730192)) (q (w 0x20842d686bb0d26 0x29cc34f86b7148a 0xb6606488471506 0x16ac2d6823f1041) (w 0xf141aa83590c66 0x1aec3498936847f 0x1bcc16c823f05c7 0x211c5418a730d3e))) (q (q (w 0x326539816f0192 0x1fca11fc4d90aa9 0x10a463585551086 0x129c16a87df0fba) (w 0x20c42878a0f1806 0x1fd42988c93059e 0xd4c1e283bf0192 0x129c14242d98796)) (q (w 0x1fa454182e30b72 0xefc1e286a505b2 0xf2c1e2885d0796 0x21ec3ee42d9877e) (w 0x29cc16782d51062 0xd5416c849f0242 0x3243fa86b506ae 0xb6619182c48193)))) (q (q (q (w 0x32461c861b04c5 0xefc1e283cb14e6 0xefc1e282850b9e 0x12ac14242638796) (w 0x1f8c1df83c50796 0xf140648c39016a 0xf2c42e83cb077e 0x2172142c3bf078a)) (q (w 0x98c3ee82850b76 0x98e1df83c50796 0x133c142c4a91925 0x10a4288855485c7) (w 0x1f8c17184a91926 0x20bc3f685b9016a 0x1a8c30d87f30696 0xefc1e280c91872))) (q (q (w 0xb8e1318a730796 0x8ac0f084751061 0x1a3c2ca86d1048e 0x1714359829905be) (w 0x120c1a88821103a 0x16143cf836306f2 0x1fd428b8cc90f76 0x2e1c2aa85e70bd2)) (q (w 0xd6431986e10dba 0xd5c1a983490fb6 0x20942dc80b50d22 0x1fb45808827139e) (w 0x186c3f9834b105e 0xf140648c390d46 0xb8c53983cb077e 0x11fa14cc2630852))))) (q (q (q (q (w 0x132c2708d0304d2 0x1f8c1ab83530532 0x186c3f985b9016a 0xefc1e280c91872) (w 0xa141318a730796 0x30e42dc80b50fc6 0xf2c1df83c50192 0x2082134c26314e6)) (q (w 0xd8c1bc84750b8a 0x17a466487bb0f3e 0x1f6c1ac86330dc6 0x16e405a83530692) (w 0x15545808827139e 0xd2c41787ed0852 0x29cc351861b0fe6 0xefc1e280c91872))) (q (q (w 0x8da14cc2630796 0xbdc3228c0304da 0x146c44e82990dae 0x10a42af8555032a) (w 0x206441787ed0b72 0x98c351834b105a 0x1fcc13486bf0fea 0x32461c8a730c36)) (q (w 0xa141e583bf078a 0x98c2dc80b50fc6 0xf140648c3914e6 0xb82142c3cb077e) (w 0x191460b824d0662 0x216a126c6d70c7a 0x2104123858503c2 0x227412686e30bce)))) (q (q (q (w 0x15540a685170a36 0x324c28584290abe 0x20c407f847f0952 0xd243ed8359050a) (w 0x1f8c348835706a6 0x209c4e785b9016a 0x20b440c882f0fda 0x1fd413186a30696)) (q (w 0x186c3f982690d7e 0xf140648c3914e6 0x5ba126c3cb077e 0x1f8c12684cb0f4a) (w 0x98c53985b9016a 0xefc1ab80c91872 0x3261e58353078a 0x5be332866f091d))) (q (q (w 0x93600086971365 0x1ce2134c5bd1359 0xa1622a846f15aa 0x207a14cc43d076d) (w 0x207a16fc0eb01f6 0x207a02ec05d00a2 0x2c1a170c05700c6 0x1cf415786710cee)) (q (w 0x14c54842e38d2e 0xcc60ed890885ef 0x2da1a4c38f08c1 0x6fc1abc0bd0816) (w 0xefe28d88bc876f 0xf1628b841d1661 0x1b8a0a2c6d30289 0x1d62230c3010bd6)))))) (q (q (q (q (q (w 0x14aa23ac69109c2 0xb3c1984483834e 0x65c2ac4331936a 0xcc45ef452b89c2) (w 0x67c23a4331936a 0x23543e785e088eb 0x152e14782148a63 0x9e01380cb06a9)) (q (w 0x142a065c7211839 0x312a30dc3bd078e 0xf7c52346318a32 0x291a338c4bb080e) (w 0x20c2220c4410872 0x291a34ec1190226 0x10fc52346d38876 0xa3402f443f886e))) (q (q (w 0x155426c88f680bf 0x136434b86da8daf 0x1cf656585548db7 0x291a3b6c69709b2) (w 0x1e0c09544438886 0x1eee15280d68f03 0x17821a4c6b70691 0x16e448147cf8be6)) (q (w 0x2d447b47db91ea 0x1f7625284a911f2 0x1a440ecbcb11a1 0x240c06283cc9083) (w 0x15fc3ad864d01ca 0xd741af8c51189e 0x534237847306b6 0x35447b869511ea)))) (q (q (q (w 0x114c344845f094e 0x62c0c8849f05ce 0x106c47f88f1022e 0x10141f886710996) (w 0x225c289869f0816 0xd842d440c58a42 0x206431e89330bfa 0x240c2dc82bb105a)) (q (w 0x179c47b88f50d3e 0x3960d188ee81ab 0x10ec2fc88570f2e 0x1a1434486eb01aa) (w 0x62c0c8849f05ce 0x654338841b022e 0x35620584050812 0x240c54185b90575))) (q (q (w 0x215c2aa843b0fd2 0x35444b81990a42 0x23ec265841b11ee 0x128425388f50d3e) (w 0xf36253859c86c3 0x16ac11386b71791 0x16745fb8cec88bf 0x1bac49989ec8c9b)) (q (w 0x1cc406a867b0d6e 0x21d421d85011206 0xcb40d181a110ae 0x10141e6845f0836) (w 0x24242ce84090a9a 0x64464a879681ab 0x654338840b022e 0x264233dc59d0cf6))))) (q (q (q (q (w 0x5943cb80b70612 0x64428382e7026e 0x19c408b84a10316 0x102c1e3859d07be) (w 0x113c499864304da 0x1adc33d87291206 0x10141e6845f0836 0x6542ce84090a9a)) (q (w 0x1b9c062430991de 0x242406a830906c2 0x1fb440c864d0aaa 0x20bc41681950f72) (w 0x106c35d850d104e 0xf3422f86d50996 0x1674204854d080a 0x31425288fa818b))) (q (q (w 0x1bfa062c59d0d4a 0x2a0c35d865d0632 0x15543f287e913ce 0x117c265841b0a42) (w 0x159447d8405079a 0x1a5206ac59d0812 0x66c28683098942 0x1ad455f871f11de)) (q (w 0x132c20d80d51212 0x23ec20283cd08be 0x19c42ce84090aca 0xc2406240d58d4a) (w 0x3162ce80d5112e 0x112439485f91945 0x45c0c68797094e 0x65c0d0889711de)))) (q (q (q (w 0x106c352850d032a 0x13042ce86710996 0x291c27988750d2a 0x299c47d84ef07be) (w 0x14c446840d5818a 0xd8611385bf0be2 0x3541e688f50892 0x31453384ef07be)) (q (w 0x3561b088f4818b 0x270c00b80330e21 0x272c239846f0912 0x15543f387e50f72) (w 0x8aa1b0c4550a32 0x2e5c07480d7054a 0x23445b683711062 0x112c22485bf0126))) (q (q (w 0x6340c5826511ea 0x23e408b86710982 0x1a440a686a506c2 0x106c5728897034e) (w 0x12f447d84cb120e 0x23dc1ef8505078e 0x23e425380c50a12 0x1a44265841b06c2)) (q (w 0x1a940a688fb120e 0x35e47b80c50a12 0x89c643872319d9 0x12fc33884a70892) (w 0x3141ef8505078e 0xe5a22fc0d71212 0x89c1cbc3c30baa 0x2d4c46844ef8892))))))) (q (q (q (q (q (q (w 0xb4c47787231796 0x1ddc3b182628a63 0x86c0eb81dd0092 0x13d4036839b051a) (w 0x11344dd875f19da 0x117c27785311206 0x12fc26080d71212 0xf7c2828509078e)) (q (w 0x1262b285ab018a 0x291c21f84310fb5 0x35e02483df09d2 0x4dc0d5831b031d) (w 0x2b9441888ef112e 0x269c48481f305a6 0x101420583c308a2 0x106c523850b0812))) (q (q (w 0x241c1ef86710996 0x2d9406b88fb018a 0x233c2ba85b91206 0x12447a85bf11a2) (w 0x225a131c5ab044e 0xc1418c88ef058a 0x1f944f386ff05a6 0x242435f85190aaa)) (q (w 0x98c1e384ef0896 0x106c47a85bf11a2 0x241c35183df0996 0x23e406b88fb018a) (w 0x12425580490942 0x35e2368a008093 0x2d4131c4a711f1 0x113602480d711ee)))) (q (q (q (w 0x1a8c22fc4a111f1 0x59438e818a89df 0x16122fcc1b900ea 0x2dc4341888908f6) (w 0x191439985e70e1e 0x17e405b826d1272 0x225c48486b3141a 0x132c20d8c8d170e)) (q (w 0x102c20488fb11ea 0x186c22781b91082 0x20b440c882f0fda 0xf1c28284ef0d76) (w 0xf7c22685650892 0x1a4448180490ce2 0x141422f80c5120e 0xf7c2b28449078e))) (q (q (w 0x321a204c44d018a 0x3d41e5444d8e46 0xe54059816901d2 0x225c08b849f0316) (w 0x20bc3f685550a42 0x1adc348869f0d76 0x23ec25e81b90982 0x132c33889070092)) (q (w 0x14141e3844b0836 0x1594062850907be 0x17945cb857a81d3 0xe5405983a306b6) (w 0x15240c5822b06e6 0x225c08b8a0d150e 0x1434417819b1602 0x18cc2c486910d76))))) (q (q (q (q (w 0x210447a84c10d6e 0x241c02488fb0372 0xf1c225841b0996 0x113447786190a12) (w 0x141425f80e91212 0x102406283df0aca 0x128425386a50ce2 0x11340d088ee81d3)) (q (w 0xf2e27884bf10ea 0x10ec1a180e510ad 0x1acc1e58a470a16 0x1fb42aa85191212) (w 0x1aec2868897105e 0x2d43518c8d11ee 0x132c20d80e911f2 0x12434883df0ce2))) (q (q (w 0x241c2b288fb0812 0x148453740e5818a 0x114049818a81d3 0xd7423840458732) (w 0x147422e875701b2 0x152452589090166 0x69408b80450ed6 0x132c47f88f1112e)) (q (w 0x65447a80e50ce2 0x129c06288410152 0x53419684c10962 0x2a92022c4f111ee) (w 0x148448480a98e46 0xf7c21d8a47008a 0x128428440458526 0x33b2059c54d018a)))) (q (q (q (w 0x209c3dc80b3008a 0x1aec41787ed0aaa 0x39447e86a10a1a 0x31448386910092) (w 0x1412022c4cb0836 0x112c059c3c70942 0x3141ef854d008a 0xddc0ab4045894e)) (q (w 0x1142b288fa834b 0x15940598448808b 0x3141ef84a7008a 0x6d4255844e808b) (w 0x63c09c889711de 0x102c0ca88970646 0x23ec523850d191a 0x132c20d84f709e2))) (q (q (w 0x2d447b83df0ce2 0x124319804511f2 0x1a8406289070d22 0x2ce47780e511fa) (w 0xea40268ac511a1 0x10c442b88f5121a 0x15ac2748a470882 0x23dc1ef841b0ad2)) (q (w 0x2c0402288f9016a 0x1a4402486bb105e 0x23f435080c5120e 0x11221a1c8ef01ca) (w 0x2cc1a1861b0956 0x23e405a88f707be 0x3143198049008a 0xb5c36940b385a6)))))) (q (q (q (q (q (w 0x68444b885710ea 0x106c2868c8d0346 0x1a8434883df0996 0x2d447b80e511fa) (w 0x240c024804511f2 0xd0e06289070166 0xd121ccc4e9087d 0xc8c39187150c92)) (q (w 0xd0c0ca889711de 0xe6447d850d191a 0x132c20d80b31206 0x31448386910ce2) (w 0x23dc07288fd0d42 0x12402288f9016a 0x190c1388c148167 0xbd442b88550bd2))) (q (q (w 0x21d422089031266 0x23ec27b84e90732 0x20642ee82351666 0x20b44e789e70fda) (w 0x1aec4138825105e 0x2cc48486bf154e 0x11447c80b511ee 0x12407288fd0d42)) (q (w 0x23c406289070d22 0x2414265841b11fe 0x1261698904808b 0x132444b813b10e9) (w 0x157c287852109b6 0x150452340b38aba 0x1ca431c40c58a76 0x4ee00b820481cb)))) (q (q (q (w 0x2412102c6b51255 0x1ad41584271879a 0x1c7c10242b18e3e 0xd0e5028700840b) (w 0x291a1ccc3bd098d 0xd7458e43bd8136 0xd262e083488797 0xf3628e841d0aa9)) (q (w 0x279c36e87a30b95 0x209c41282dd139e 0x1afc35d8ba7154e 0x89c3ee44098d3e) (w 0x7cc48288fb095a 0x14842178a8e8863 0x225c182890310ae 0x2424136828f051a))) (q (q (w 0x2d4c5528c090682 0xa341a3443f920a 0x1674483847510ae 0x10fc43a81070942) (w 0x1a9447e80050016 0x10c02b812b0862 0x24140f9822711ea 0x2c0420d80028883)) (q (w 0xa3405d89cb1512 0x1aec42b8825105e 0x89c483869108ea 0x12ac50188f90b3a) (w 0x534083846d0942 0xfc002800b03fa 0x241435281f311fa 0x10c02b812b0862))))) (q (q (q (q (w 0x24245db88968897 0x1d7c1478723193e 0x241c47c87830b56 0x290c4828271094e) (w 0x116422b81a488bf 0xf3c23984710b2e 0x2a2441387b90d26 0x1f5a0d2c2bb104a)) (q (w 0x10a413089330a3a 0x1ca45eb89031212 0x136426b84cd120e 0x2a244f38819034a) (w 0x89c15d8825105a 0x364521845f11ea 0x23c443a81bb0256 0x79402b802f11fe))) (q (q (w 0x1a940f988fd0086 0x3242021c431120a 0x240c48486950a42 0x1674394871f0942) (w 0x23d41138475120e 0x115462c41a5920a 0x129c50188f909b6 0x241435281a50736)) (q (w 0x70c0d88857112e 0x7cc021844b032a 0xc2435d40438862 0x9c411387e91506) (w 0xc2625088f6834b 0x10ac0d2855f09b6 0x65c482827111ea 0x23d41138474834b)))) (q (q (q (w 0x69448384a7079f 0x7cc22581c310ae 0x69621889050d4a 0x1aec18284010ebd) (w 0x1fa43c88a830592 0x30b42ac86770fe2 0x434483869109c2 0x69447c859d0a36)) (q (w 0x1a940f981e5032e 0x6960218431120a 0x138c22084ab020d 0x10c002800b0362) (w 0x10040d288968803 0x6ec21f41a5829a 0x10c0d288750803 0x10e0f988fd0862))) (q (q (w 0x13e04a804f1675 0x146c26c830911f1 0x215c0cc8a950a1a 0x20bc19087ed009e) (w 0x1b54348834b0e5e 0x23d421489050a9a 0x14841a1404f9206 0x242418282bb1266)) (q (w 0x128438f833d11ee 0x6ec02789070b3a 0x241447e86a110ea 0x13c4cf8896809f) (w 0x22e410885ab0b9e 0x15c10f822504f2 0x21d447e84010086 0x17ec2818978809f)))))))) (q (q (q (q (q (q (q (w 0x1e0c2a180c50e5e 0xa0c14784e30bb6 0x31643a81bb067a 0x1364484871f120d) (w 0x1a4c648850d0a42 0x23e20d2c429120a 0x4ac2508109077e 0x6640d288f71486)) (q (w 0x240c42b80c5112e 0x15c19e828f051a 0x1004350854d0376 0x23d443a804f11fa) (w 0x1c02062c905044e 0x24cc29088f70c3e 0x24243978897198e 0x8ac3bb879705d2))) (q (q (w 0x84c2e6857903ae 0x31418283370432 0x1a842a6804300ae 0x21d402788fd0802) (w 0x98a027c905044e 0x2a8c3af8a01026a 0x15c48288ff009e 0x10bc1b0404f8086)) (q (w 0x215c48486a511f2 0x13d44818cbb09b2 0x170c483828d0aea 0x10c138805b1546) (w 0x2414349804f00ae 0x15d42e28cba80b7 0x4d40d2c8f9018b 0x23d448288ff0b72)))) (q (q (q (w 0x13c0e6890300b6 0x29a202dc0570086 0x1a8c48386910332 0x31442b88f90b3a) (w 0x240c4828219051a 0x171402b8043039a 0x280427188f5112e 0x6ec027805b1486)) (q (w 0x12b447a404f90ea 0x10c0e689030b72 0x15c02788fb0fba 0xa3c3af405b920a) (w 0x1f742d5821900b6 0x15c482804f11f6 0x4cc44b404f8086 0x12b4271860311f6))) (q (q (w 0x41c228890908aa 0x12ac1c684f511ee 0x16e406288f511f2 0x86414789030ebe) (w 0x1400589050b56 0x13c0a6804300ae 0x241c23a8a0280b7 0x23e42ce86a3026a)) (q (w 0x86414680c510ae 0x10c02b890511fe 0x11d44834133809e 0x84647c859d0d46) (w 0x4ce02d85c50265 0x173448184290005 0x84442b828d0432 0x13c021805703fa))))) (q (q (q (q (w 0x2c044128a891396 0x16c34886bb105e 0x241c09988fd0d42 0x280c48288f90b3a) (w 0x16c47f88f9026a 0x4ac25081068267 0x2e002800b0232 0x2c09987dd11f5)) (q (w 0x53402b890500b6 0x10bc481400b809e 0x1a442708aa30a1a 0x1674108890711ea) (w 0x16e48284810d46 0x1d7c2dc84f511e9 0x16ac10c828f1206 0x318431a8902820f))) (q (q (w 0x138435f828f13aa 0x16ac48382190d22 0x1a7c240805b0b3a 0x1a944824133920a) (w 0x23d426d87588423 0x128425388f70d2a 0x16e482805b11f2 0x10c02b81071209)) (q (w 0x1d7c09981a4820f 0x864484828f0a42 0x84402d85ab020e 0x70c0d88857112e) (w 0x13c005819514fa 0x241419680570086 0x10e35a86208017 0x3102027c15708dd)))) (q (q (q (w 0x70c676405b80ce 0x19e437287d6820f 0x23c448189330852 0x4ce34f8a8b11fa) (w 0x317a0d2c691127d 0x34438342118d9e 0x302416c872e81a3 0xba617388b685b3)) (q (w 0x221a184c1b10f79 0xdc21a1c5750b8a 0x832012c02507d2 0x8360d489390636) (w 0x2aca1b0c1e50f61 0x3243fb437188d2 0x10062328aee87d3 0x78c004836d11d9))) (q (q (w 0x10c6012858486db 0x15fa19ac1e10669 0x9a44ae436b86d6 0x23e211cc23911d2) (w 0x9a647b8905016a 0x10fe4b6800112f9 0x110622b84d30f69 0x2352225c2dd0f25)) (q (w 0xaae2f885e10556 0x265222fc5c70a8d 0xa8c0644469822a 0x32615c81e3056a) (w 0x1af43368ccf0e31 0x12c6233883088f7 0x12f62be825518c5 0x93225fc139031d)))))) (q (q (q (q (q (w 0x1714467424d8d26 0x6e60dc84d4898f 0x13b2264c6b111c1 0x1aac194431b8636) (w 0x134e355899c8653 0x33226ac6970ec1 0x1ca40e340cd8e52 0xebe33483ae838f)) (q (w 0x17ba271c5451201 0x175c22544e98bae 0x13b62ec88e28897 0x219a038c6b100e1) (w 0xdd41e244ef8e5a 0xe3568002878b 0x13d64af85b31331 0x247227bc2d31755))) (q (q (w 0x16cc2dc891708be 0x11b427b84ad121e 0x13de169833b016a 0x714282c72d1491) (w 0xb3c3ed450b8676 0xcec2d583830a16 0x11b427b84ad0a17 0x16ec4d744f7816a)) (q (w 0x1bc441453b91d6 0x249400d854a8a8f 0x152e2ba87c503b6 0x11bc2398c0d0275) (w 0x15961b287ce8277 0x19542d0825709f9 0x1c84367852e89fb 0x15a62c68c628a5f)))) (q (q (q (w 0x1a0c57f82570b41 0x16e44d7456b8d66 0x241f4457992be 0x33ec0ed83da8af7) (w 0xc6450c43db8aea 0x108c671458d8a42 0x5c1658c0a8bb7 0x323c3f387b908de)) (q (w 0x136422a88b518ba 0x17be1ef81708bcb 0x247c48884f71225 0x18dc1fb84ec8bf3) (w 0x172c2aa861304aa 0xda42c143f7974e 0xeb427e45c38b86 0x1adc2cf81e303b6))) (q (q (w 0x17042f083c10aea 0x1064133862c875b 0x47608e83910322 0x236a1c8c3d71421) (w 0x7a1e0c8eb023e 0x8521ebc53d034e 0x10660ed89251252 0x2ca227ec1c519d1)) (q (w 0x15e42e5c06f1106 0x33a44d980b50a76 0xb4c4d9453b9366 0x16d42e588ea8bc3) (w 0x26cc05a899909ea 0x241c2a588ea8b97 0x16ac2e582cf05aa 0x178449089b3016a))))) (q (q (q (q (w 0x17d43bb453b8a76 0xa3c39189271276 0xa661b282988b97 0x178606c80f71641) (w 0x23aa309c65d0f29 0xf8c52f461f85aa 0x2dc0c880bb0a7a 0x1c8c60e462190e6)) (q (w 0x46408987f28c5b 0x26cc653861e8c6b 0x15e422f84f48c3f 0x13f44c6445f8c3e) (w 0x14ec253897e89eb 0x28c227ec61f12de 0x33ec4cc4579832e 0x143423b86a106b6))) (q (q (w 0x1a4c4d784290c73 0x1a4c31c464992be 0x319c0e18ce88c73 0x26cc22f80d90c72) (w 0x25bc26d84fd032a 0x21ec07b888f0c3e 0x188227ac9b309ea 0x22c414680930646)) (q (w 0x19240cf819710da 0x1fcc06c8ce9118a 0x263407b888f09b6 0x13d44d9845f094a) (w 0x3ac0be80fb0c6a 0x25bc29d897f10f6 0x55a0bec4fd0c3e 0xf3427ac45708b2)))) (q (q (q (w 0x1ee43f685e108e2 0x26dc3158827105e 0x136c349845f02fa 0xbc252898d1366) (w 0x3ec075888f0fe6 0x257c43d80d901ee 0x14ec4bf89a509fa 0x11ca0bec61f12de)) (q (w 0x2f7a22fc47109ea 0x12320bec9b302fa 0x13d6330865b0a32 0x1ee4413850b0d75) (w 0xe6c34984e708be 0x2a9c0a7840889fb 0x2a0c26786c50ab2 0x102628c882f0fda))) (q (q (w 0x157a285c5190979 0x187e21785e18332 0x5a2310c3751855 0x2b2231ac16d07da) (w 0x112c37046398cde 0x192635f86910bba 0x1572135c62704d5 0x2e4c238464d883a)) (q (w 0x32045cd86668cc3 0xf5436e46718d42 0x20c21eac4dd0aaa 0x111c02a467794ca) (w 0x19c16d40558526 0x16140ee85d285b7 0x148454a44478afe 0x6c40e1889710ae))))))) (q (q (q (q (q (q (w 0x11c405289488ba7 0x1b74337813a814b 0xde430b467b89aa 0x1de43cf880f06c6) (w 0x185e28b85111992 0xc2414782db0e39 0x2ccc31d80d91206 0x1f0c3f285dd08e6)) (q (w 0x120426c8691106a 0x225c05a85ab08aa 0x35c47b88ef176e 0x9c448382d3103a) (w 0x146464e890511f6 0x35c47b86bf08aa 0x98c138890711f6 0x167c328857e81af))) (q (q (w 0x180c49986b70aea 0x1bf433783ca84e3 0x23dc47882710fae 0x1a9454584a10d2a) (w 0xb6e4818429120a 0x1e144a480ab04ed 0x8bc274821d06ba 0x155437c8c6d11ae)) (q (w 0xcf210ec4290abe 0x35c3ed8277851e 0x225c0d88305103a 0x241416988ef0632) (w 0x9de13b881c8613 0x15542ee85130b29 0x9dc4818429043a 0x2c043f68819079a)))) (q (q (q (w 0x209c417882d139e 0x225c0d883090d76 0xc141888319062e 0x7f435288f111fe) (w 0x35c47a88fb103a 0x23bc250869511ee 0x302210ec90505a6 0xc2637986d50e5e)) (q (w 0x282c3cb8b230b41 0x241c3eb83430c06 0x1adc2ba85c50612 0x2941ad835d0266) (w 0x15542908897022e 0x207447889030852 0x2c0441387b911ee 0x279c545882d1032))) (q (q (w 0x174c1e6821d104a 0x1a9435d882f0fda 0x35c47a84a10d2a 0x23ec48282d311de) (w 0xa3c1618906814b 0x207448282d311de 0x10ac5c983aa8587 0x4ac666804b10ae)) (q (w 0x45c3cb866101b2 0x9dc16189cd112e 0x2c043f685d3014a 0x209441787b913ce) (w 0x207435286bb104e 0x23dc06b88f511f6 0xb4c47784a10d2a 0x9412240a5920a))))) (q (q (q (q (w 0xa3c2fa81d7172e 0x215c0ca8b4684ef 0x29c20d87950856 0x225c112852115ca) (w 0x1a9413b8797149a 0x35c47a88fb120a 0x1afc2ba881d0016 0x14845a18794844b)) (q (w 0x2f6c44b42778d7e 0x23ec352822504ee 0xa3c2d5821d0942 0x1adc40e82d311de) (w 0x29411387db0692 0xbaa10ec90501ae 0x27dc06a86f507ba 0x16e42d9821d120e))) (q (q (w 0x23bc05285ab0fb6 0x23d440e890505a6 0x2932052c4a101ae 0x1adc2ba834304ea) (w 0x1f6c2dc822713ee 0x241c47a89050b56 0x87621d844281ab 0x241c516804911dd)) (q (w 0x128447b88fb09b2 0x27d2112c0a50996 0x29447b822509b2 0x13a2112c4a111f6) (w 0x134c46b8317045e 0x4ce4998133143e 0x279c26b85c511fa 0x1aec4168819104a)))) (q (q (q (w 0x132c47b84d901aa 0x1a54352881d014a 0x240c21489050942 0x35c47a88fb044a) (w 0x24142c4813284eb 0x31b2099c9030852 0x179c2748271045e 0x20b440c882f1602)) (q (w 0x128434a86a50d76 0xc444818429120a 0xe3c5234277862e 0x180c138859f0bf6) (w 0x225c56b827711ae 0x10a44178b010632 0x15d435b89071206 0x20b440c813311fa))) (q (q (w 0x1a9435d882513ce 0x9c648284a10d2a 0x282c013819502d9 0x119420080b3027e) (w 0xe8c52386cd06b6 0x16841b9838f0036 0x1f5c2fd86030b3e 0xd0c13886e505b6)) (q (w 0x23f435b80c50aea 0x133426b88f10266 0x279c41387b9120e 0x20bc3f68b01104a) (w 0x35435d882d1032 0x23dc26c84db10ea 0x1a9440e80a50996 0x10a448284a10d2a)))))) (q (q (q (q (q (w 0x23d447d82251206 0x692013c27501ae 0xf542ca81cb0412 0x273c1fe87ed1032) (w 0x20b42048311062e 0x2e9c4138825105e 0x240c3ed84290696 0x23d435288f111fe)) (q (w 0xb4c35f86910a32 0xb1c1c540a5920a 0x65427087808167 0x1884025855d1666) (w 0x122c084881d1602 0x18cc059880906ea 0xf541698409014a 0x20bc3f68827139e))) (q (q (w 0xc5c4f385a30d7e 0x23d447f88f1174e 0x1aec41289cb01ae 0x167448386910d4a) (w 0x23ec01388f90a32 0x2cc404841d120a 0x279c3f683d50b46 0x20bc2048317139e)) (q (w 0x1aec5d38827104a 0x23d435288f111fe 0xb4c35f86910a32 0x167448380a50c66) (w 0x35c01388f9120a 0xb0424540b391f6 0x133c3c640c58fa6 0x168c30188090caa)))) (q (q (q (w 0xc5c062883b108e 0x18cc35f86910a32 0x4ac3f685d2818b 0x122c418810901da) (w 0x212c3e982f700d2 0x215c062857d108e 0x10ac211841d073e 0x146447888ff0836)) (q (w 0xb4c47780a5051e 0x23dc26385b30b56 0x23e42ce89070186 0x207447a88fb004e) (w 0x35c48280b3044e 0xe945ab848a818b 0xaf424287c081ab 0x1a0414f822a8267))) (q (q (w 0x7342d282470246 0x278416481e503da 0xd443bc87730266 0x3541b9837506f6) (w 0x118c23f887506b6 0x132c26784e101da 0x2c1ea8b331062 0x1f4c3d687ed0ba6)) (q (w 0x211c4258791139e 0x23fc2be884d108a 0x14640fe86a511e2 0xb4c47786bf0d22) (w 0x2dac26385b30b56 0x2cc40e82270aea 0x29447a80c311ee 0x23e4482859d120e))))) (q (q (q (q (w 0x31447d80d7004e 0x23bc147899e818b 0x89c2ba8b6b05a6 0x167448380a5103a) (w 0xc6444b88fb120a 0x2cc01388f9018a 0x1c8c54c402781ae 0x108425586d6814b)) (q (w 0x1aec3f289030fb6 0x23ec41286910d4a 0x14ac43a40b3920a 0xa3c391812f154a) (w 0xb4c47780b30c66 0x9c484881d0fca 0x2414240859d120e 0x23f2059c8fb0a2e))) (q (q (w 0xdfc33789d315c2 0x122c24684e107e6 0x4bc552810d10ea 0x1a94319828f0e46) (w 0x241c34880271212 0x145c48284810b3a 0x207405989cb11f6 0xe0400b8130818b)) (q (w 0x1154575847308de 0xd2c3ed84ab11ee 0x1fa43dc8a830d76 0x1a4435285550fce) (w 0xee4240859d120e 0x241405989cb0992 0x23ec48184210a2e 0x4ac025862081ab)))) (q (q (q (w 0x122c41781091602 0x23d43ed83750696 0x21d452181bb0956 0x35426c84e111ee) (w 0x241c35280c51206 0x145c48284810b3a 0x33b405989cb11f6 0x1ec1de40b3920a)) (q (w 0xa4403480bd0176 0x1c8c5a940c5834e 0x9c298890881ab 0x241c47d84e110ea) (w 0x35e48284810b3a 0x225c098c3230ded 0x280447a8c910a36 0x35c48182d311de))) (q (q (w 0x9c484881d0d4a 0x290c43a84cb0d22 0x241c47d84d909c2 0x35e48284810b3a) (w 0x20c40eb82a50035 0x16042cf85a50e0e 0x17142ba800b16a6 0x114c4ec82d311de)) (q (w 0x132c40e86a5091a 0x13642708a4310ea 0x9c48486b3032a 0x272c26487410026) (w 0xeec06b854f104a 0x241c47d84cf09ba 0x23fc48284810b3a 0x23ba099c8f10166))))))))) (q (q (q (q (q (q (q (q (w 0x21d4265881d0262 0x23ec26c84e11486 0x2414240859d120e 0x43444b80271212) (w 0x230c03d871a8263 0x26f40b5407b82e2 0x215c03d80790606 0x4c419681a30e66)) (q (w 0x424086889705ae 0x132c0138909103a 0x1384521887511ee 0x167448388fb09b2) (w 0x35c0ca89050902 0xdec3a080130266 0x13741dd8373121a 0x23fc05988f1099e))) (q (q (w 0x20944e584c90736 0x12042ce89070696 0x153c48289030d4a 0x1c203dc8fb01ae) (w 0x122c1d183a9002a 0x20bc4e58b0100f6 0x1a941a585b9104a 0x241c26784dd0776)) (q (w 0x23fc48284810b3a 0x154c2a780b311e2 0x5648188fb01ae 0x241c47d84d91405) (w 0x1c648284810b3a 0xb5c03dc21d0189 0x66c0d1889710ae 0x1c400a80d511de)))) (q (q (q (w 0x138447b887501ae 0x242440e88fb09b2 0x12042ce8907004e 0x2b844ea4015920a) (w 0x65c3df866f11fa 0x21d4086851b185a 0xa3c39180d5025e 0x9c484881d0d4a)) (q (w 0x12042ce89070d22 0x18cc00a88fb120a 0x4ba038c90519da 0x207402488ef0e46) (w 0x31631980271212 0x21d461684551401 0x242440e86a501aa 0x23d400a8905004e))) (q (q (w 0x23ec062810d00e2 0x271a038c90519da 0xea4025812b01da 0x10a41348555090e) (w 0x241424088f50fb6 0x4243f68b011206 0x23dc06c89e2818b 0x1bc06bc4ab0256)) (q (w 0x43444b81b1018a 0x241c34888fb0212 0x5448284810b3a 0x124477800b00e2) (w 0x209c3dc882f103a 0x241c34880d6818b 0x5448284810b3a 0xf6206bc81d00de))))) (q (q (q (q (w 0x23dc22a847301b2 0x16744838691103a 0x1c400a89050902 0x6c406b871d0956) (w 0x20c206bc04911de 0x185a098c71d163e 0x1ce40b786090722 0x131c47e890d1196)) (q (w 0x23fc0cf88750262 0xe6c40e800b11e2 0x65405a8269018a 0x273c2dc86910a1a) (w 0x2c0441289cb104e 0x146c44b83230a1e 0xd2c41787ed0aaa 0x12042ce89070d4a))) (q (q (w 0x1c44818429002a 0x9c48488fb120a 0x215a062c04911de 0x225c062813185b2) (w 0x20bc3f685550a36 0x241c35284290696 0x23ec48284810b3a 0x23bc0388903002a)) (q (w 0x4aa062c81d0092 0x4ce38e883118aa 0x17c59c81210321 0x4cc0ee83d900b6) (w 0x6c419185750712 0x2424287851b112e 0x2414240859d004e 0x23bc005807111f6)))) (q (q (q (w 0x23d42e4806f0092 0x4c202dc81d018a 0x1ee43f38555085e 0x2414240859d01ae) (w 0x1c4481801511f6 0x23d440e804911de 0x18ec33d405f818a 0x273c3f28555084a)) (q (w 0x32cc3e889cb0f72 0x241c34884ab11ee 0x23ec48284810b3a 0x1c448180150166) (w 0x17c44b80c511ea 0x12ac134401580b6 0x23d4240801500b7 0x1d7c02d4015818a))) (q (q (w 0x1c406288f5002a 0x98c00ac9050902 0x89c2e58cec80b7 0x242440e89050fb6) (w 0x21d202fc05b004e 0x10a40cb890301aa 0x241c26c85550ab2 0x2a5442b81c317ae)) (q (w 0x23dc0138909103a 0x20bc3f6805b11ea 0x1a9447d805f0d76 0x5447c84a10d2a) (w 0x1c602488ef120a 0x29426c8c731205 0x2fdc0d88323120e 0x1244778071112e)))))) (q (q (q (q (q (w 0x17c35d882f0fda 0x242440e88fb0d4a 0x128434a88f7004e 0x23d4482801511f2) (w 0x10a4286405f80b6 0x1c602d88f50fb6 0x240c5eb890709b2 0x23ec35280d50376)) (q (w 0x23dc0138909103a 0x5447c84a10d2a 0x12c424f40a5920a 0x242435a8411012e) (w 0x1a7402f850f004e 0x33b2059c01511f2 0x2964828875014a 0x1522062c2431741))) (q (q (w 0x242452384a71732 0x35e00a88f9004e 0x35c03e804319d9 0x241405980c518de) (w 0x17c28780271212 0x5447c80a5029a 0x1a414880bd168e 0x84095407d903a)) (q (w 0xa4403480bd00fa 0x864828107103a 0x1f614785c70c59 0xf3c10081bd120d) (w 0x1a94010885700fa 0x294482805f0a1e 0x2c47d801511f2 0x1244778723103a)))) (q (q (q (w 0x8602d80271212 0x106c28685cb044d 0x2074352805b0042 0x241434a80271212) (w 0x128447b80a509b6 0x23bc47d801511f2 0x7545c640218092 0x87c010869d00c6)) (q (w 0x23bc005828f0086 0x9c484881d0092 0x17c287801511f2 0x241425387da8043) (w 0x240a024c01511f2 0x29426d802100e2 0x1a5447b88fb0d4a 0x241400a88f90942))) (q (q (w 0x20c407a85ee8043 0x11420584830892 0x1e418180bd016e 0x1a402d87331186) (w 0x23e408b874904f6 0x21d402f850f002a 0x6540cd88970342 0x68c42b80271212)) (q (w 0x207401088fb11de 0x8ac2ff86f080e3 0x2cec52380990a06 0x143c3a4827b00d2) (w 0x215c0138909032a 0x16c08b881d0346 0x225c0388ad700be 0x21d400a88f90336))))) (q (q (q (q (w 0x23ec01088ef0342 0x2dc03c832480e3 0x9ec038809b09c6 0x225c03481170e92) (w 0x6840cd885710ea 0x207447d88ef0346 0x5447c80271212 0x840ca805f0a1e)) (q (w 0x45c19184e280e3 0x1d434e867680fb 0x215c43a828d076e 0x1f444b861f032e) (w 0x153c0ca80271212 0x1aec41787ed1206 0x23ec02f80210092 0x23e425086950d4a))) (q (q (w 0x1c40058905002a 0xc8419e407d903a 0x21d41468b3b014e 0x225c30f819710ae) (w 0x20bc3f689030a9e 0x23ec02f80490d76 0x23e425086950d4a 0x2c02d8905002a)) (q (w 0x2424010819500e2 0x1f603e881d004e 0x3d443a819f0261 0x45c191812b0266) (w 0x5447c850f00fa 0x2f5c005805f11f6 0x2424010819500e2 0x312203ec81d004e)))) (q (q (q (w 0x1a74418809986e6 0x1f402580630752 0x16c47a80710016 0x12435d882f1602) (w 0x242435a881d0d4a 0x128434a850f004e 0x1544482801511f2 0x2e47d805f0042)) (q (w 0x1c8c43a8197025d 0x242440e88fb01aa 0x2c3198021004e 0xc940228bf88093) (w 0x45c23283d7162a 0x225c034829100f6 0x6840cd885710ea 0x2c02488ef0346))) (q (q (w 0x5447c8021032a 0x23ec40e80271212 0x23dc27b88f88017 0x2c48284a9094a) (w 0x29740e582228017 0x861e38210802b 0x18f4321822f081d 0x11606d8c4c804f)) (q (w 0x15e2024c4111731 0x207a02dc8a30fc2 0x24c03b8aa901d6 0x1e5c05d80bd030e) (w 0x237202fc941066e 0x2ec146807185aa 0x3ac07d881f0126 0x2a7a03bc06b0836))))))) (q (q (q (q (q (q (w 0x11b403b8aa91776 0x65c43184af1146 0x15544898195033e 0x11b43f68c7d0ab2) (w 0x1de4b9888109b6 0x1ac02f82c500e1 0x51202fc1b10956 0x1c203dc1b50542)) (q (w 0x1ac03d8797152e 0x10d421e83b51872 0x17e53a84ad00be 0xf8c22484070989) (w 0x24c02880bb016e 0x2ec1f1808880d7 0x1f610f827f0ea2 0x1a7c07f82bb12c5))) (q (q (w 0x29e27e8a20814b 0xbc4b189770c16 0x29a059c54d0d3e 0x25dc05986fb0072) (w 0x3ec40f802f01b2 0x153434f86bf01d6 0x206441289e704da 0x3fc4b180a5105a)) (q (w 0x288a01cc0f71102 0x228c4e0852909fa 0x220406c897709de 0xbc07f896301ee) (w 0x1a7c07580fb103e 0xe44bd40a7838a 0x29441289e7014e 0x1a7c0598b0a8073)))) (q (q (q (w 0x36401c86bf038a 0x3fc07580fb103e 0x1062052c0f71102 0x16b446e897503e6) (w 0x292053c5ab0b76 0x3fc4b18693173e 0x3ec40f80a70d3e 0x17405c40a581d6)) (q (w 0x22414a8439012e 0x13e427582591872 0x6b4114834116ce 0x2940be872b045a) (w 0x3ec40f80f70c66 0x8b202ec1c501d6 0x16fc511408981ca 0xd1c282803911ba))) (q (q (w 0x25ec396808902fa 0x261201cc1c500ba 0x6541828bed01b2 0xd1c0d887e11302) (w 0xcfc463808912e6 0x2b7a02ec72901ca 0x1ca402e8963128e 0x17432d861280bb)) (q (w 0x1f844c08195060a 0x2244b983470362 0x132c072833f118e 0x2a02ec72914ae) (w 0x2ecc3cb4089924a 0x15d42e087c4812f 0x29e26d896e814b 0x117a059c4f11691))))) (q (q (q (q (w 0x94c0e540b9879a 0x1e5c25f40c59392 0x2fba06ac9390512 0x1a8c35d40d78a7e) (w 0x2bc43378acc820f 0x1f9c3dc869705fe 0x25ba097c4d90abe 0xd1a098c97f0a76)) (q (w 0x14e4010413381ca 0x4fe26c84728043 0x1b6a0a2c25f03f5 0x44b5414d8a32) (w 0xb3c4d6416b823e 0x239c414888282df 0x5bc005895b05aa 0x10540c4416f935a))) (q (q (w 0xa741d84187831a 0x260427b89708337 0x220427b887e8347 0xfdc0ba8440834b) (w 0x2e9c1d9855907aa 0x20944f386bf0a42 0x177411a882f0fda 0x1a4c35d8827139e)) (q (w 0x224a0bac4d90d3e 0x138443f41b583be 0x174427d41cd89b2 0x77e44d897283ab) (w 0x7a0f6c371001d 0x1a5c50a401f8a7a 0x80656487d083fb 0x429d86971851)))) (q (q (q (w 0x84621981688413 0x1cf210ec51108b5 0x190210fc4cf0d82 0x1792111c33d04da) (w 0x2b428c89e9065e 0x89626c86970d62 0x2452113c11907d1 0x65c3ca422985a2)) (q (w 0x8b635585210632 0x2a117c6b113c9 0x7d45bd4243856a 0x3c006857a848f) (w 0x97e3058a1884a7 0x98e48880011225 0x9a6312853f157d 0x1bf2138cbeb10d1))) (q (q (w 0x20f442586dd1346 0x134c35f86ab015a 0x9d63e189e714f6 0x9de279850304a5) (w 0x72a0f6c2a503d9 0x10bc074427b8c16 0x272c4f3856881d3 0x136423742898d4e)) (q (w 0x2d8429d429588aa 0x17a41b1429d8002 0xad6302858c853f 0xaf621085170aa9) (w 0x1dea161c42b0bc1 0x46c58f42c586ee 0x46e0d583230a86 0x20da163c54507e9)))))) (q (q (q (q (q (w 0x5d455342d18a8a 0x3dc005417589b2 0x64c0b0819081ef 0xa8e151800a82c3) (w 0x92e306824b0c85 0xb5400585470781 0xb6600086d5059e 0x2c2216dc5c50705)) (q (w 0xbae34b87cd107e 0x2a0e9c1d30015 0xacc00542f797ba 0xade15b800a8567) (w 0x2a07fc0ff0015 0x3ac00542b98572 0x3ee07d800a81d7 0x2a0ecc1d90015))) (q (q (w 0x76c00542a18542 0x7860f0800a83b7 0x2a0f1c1e30015 0xaa40694303952e) (w 0xaa65b3800a81a7 0x2a184cbb90015 0x2ba400543118f96 0xd0e479800a865f)) (q (w 0x2a1a8c87b0015 0x21e4005437192d2 0xe063a1800a86ff 0x2a0a3c1470015) (w 0x329c005438b948a 0xe4640b800a871f 0x2a1d1c6c70015 0x31fc00543a58792)))) (q (q (q (w 0x406080800a8757 0x2a199c3330015 0x2e4400543b198d6 0xed625a800a8767) (w 0x2a077c0ef0015 0x163c0054105820a 0xe0e1c1800a876f 0x2a1dccc7b0015)) (q (w 0x24f400543bd95be 0xf2644f800a8783 0x2a1e5c7a50015 0x3cc00543cf972a) (w 0xf5e2a5800a81e7 0x2a1b6c36d0015 0x32400543d987b6 0xcd619a800a8193))) (q (q (w 0x2a1d6c3ad0015 0x5f400543db8832 0xe601c800a82fb 0x2a03bc0770015) (w 0xb7c005405d80ba 0x17e02f800a85bf 0x2a03dc07b0015 0x6d40054097812e)) (q (w 0xf7665c800a836b 0x2a0eac1d50015 0x29400543e38a8e 0xfce56e800a814b) (w 0x26d2005c2db0015 0xcea00cc97d0032 0x68c16dc725158a 0xfde2ba85c287eb))))) (q (q (q (q (w 0x21c40d1803906a1 0xe60e2833b059e 0xcf4200c0891251 0x13c427f8252880f) (w 0x47c00088a084a7 0x1b44150868e8813 0x105615082b6881f 0x217220cc6650bc5)) (q (w 0x2472211c4bb07be 0xf8c00e443382de 0xe6c16c89fa886b 0xb64253896285b3) (w 0x1b3c29c870e85b3 0x429d44398d6a 0x6960d2888c8877 0x54c00e82cf07ad))) (q (q (w 0x2d42d585bf02a2 0x5461cd843b176e 0x640a88039095d 0x2cd20a8c1730736) (w 0x2f8c6034153832e 0x31c221ec22110d6 0x11065a6849f022e 0xe3c46e82d51869)) (q (w 0x9fe13f8cd48887 0x11263918281067d 0x70c2af842b10c5 0x1ca4433445b832a) (w 0x11960ed83b288c7 0x22fa242c1db0475 0x1b62243c555142e 0x217c1be80b102b6)))) (q (q (q (w 0x2aec3aa87b9139e 0x1fc43f386090c0e 0x157c6558b13009a 0x10bc2d8869714ee) (w 0x78415c415b84e6 0x12c64be82cf0eee 0x3fa25ac2cf12f9 0x12ee258897d059e)) (q (w 0x143420d842f1555 0xc0c10985ab007e 0x25f40e9828305c2 0x25ec26d819700e2) (w 0x231416f80eb1102 0x1a4c4b984b501ee 0x12c425d89630072 0x228c4be87770d4a))) (q (q (w 0x12d404442df8646 0x260416f833d1252 0x25f216fc97d00e2 0x17c25742e185a6) (w 0x25cc4b187ed00b6 0x2204379897d0072 0x23741f1838280b7 0x17e35d82d50b56)) (q (w 0x110c4b18693153a 0x12c6170891312fa 0x1c607b835100e1 0xb7c258882f00b6) (w 0x110c17089130386 0x2714370405b92fa 0x1744bf86bf0bba 0x157c217842712f6)))))))) (q (q (q (q (q (w 0x136c0cf851d0a26 0x24b44bb888100ee 0x273c4b9897d0d26 0x1c441787ed104e) (w 0x25f4221803912c6 0x244c16f805b10c6 0x1a4c54e805f05c2 0x110c170891312c6)) (q (w 0xf8c46e405d92fa 0x1bcc0a8895105aa 0x228c4be844312c6 0xb84489805d0362) (w 0x1b74180878880bf 0x25fc09d866f0dc2 0x147c213897b0dda 0x116c2af8bcd0c3e))) (q (q (w 0x1ee44e787ed00ee 0x26042588827105e 0x220445184db00be 0x1740ca81bb0362) (w 0xe44b9805b10c6 0x258c34982e11226 0x25f449689770886 0x16e0db84ee8073)) (q (w 0x12da02ec67d1875 0x200202fc9cb13ce 0x1c637186e10c6e 0x12da03bc76502b9) (w 0x4ee4f389cb0a32 0x8fa0a8c1c918a1 0x107c31e415d8852 0x14408c812a836f)))) (q (q (q (w 0x92c12484188393 0x279c54486050d4e 0x8fe4168819104a 0x842124c02f08bd) (w 0x846284802507ca 0x37634d80dd08bd 0xada112c2250875 0x18544be42df8f66)) (q (w 0x129421f42e192ba 0xcea1f2c4a9059e 0xe0a199c3e50666 0x16fc00e83838b56) (w 0x76415c43e5929e 0xccc1698598883f 0x6bc03544278002 0x116e2408a768887))) (q (q (w 0x26e2061c0c30875 0x181454489e70832 0x12c636089f88833 0x1714044801b07b5) (w 0xc0e2e2801b8606 0x29e0e680a7111d 0xf6e2d08aa10b49 0x5c225ac19f025d)) (q (w 0x10bc4d542118422 0xc601889fe896f 0x69c0c38b391481 0x12ee0ed801c830f) (w 0x244a262c8950df9 0x25f419984c785a6 0x138e25080388993 0x262a275c21b0039))))) (q (q (q (w 0x13ce00e84ef85aa 0x78e07d81e30571 0x16fc41083d70039 0xf5e1f485ab0b66) (w 0x208c075834317bd 0x262c01c81e3094a 0x7227cc039094a 0x16fc4c184fb8016)) (q (w 0x76c5ef44fd8b66 0x121400e45038572 0x140c4c5448585aa 0x142634582428a0b) (w 0x13ca282c1250a09 0x100400e44f38016 0x144e4c5833d05aa 0x9840be84631311))) (q (q (w 0x1c344c78987137e 0x794023849f0a1e 0xf041c883c90d1a 0x279c044822b03a6) (w 0xd1c35d88251512 0x1a4c08c80570802 0x2f7c4c586a5060a 0x13cc4c142619316)) (q (w 0x254c27e851304c2 0x9864b2898b094e 0x144c13082590909 0x138c27c85051316) (w 0x96601c84a50072 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,59489890207579535826670932936966340624),(3,117658348609669),(4,119860593524869),(5,1040448075578286132),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,4259615216634865396632448276750481455678177324),(12,1144031963700461653),(13,8560329687829369126964),(14,1376296),(15,77077101530108795473338518),(16,77380661402831324217827543),(18,116561655931021),(19,500914421684389411279827512961182669799440),(20,8560307180278673342613),(21,628947897750361596845895303334),(24,38387822500305555774226519),(28,14362001460),(32,963883583378350223),(33,9408924967162288283820),(34,17613995112392062015314716584002502660),(36,126457260597391),(39,462803294968578417748619403378311259373574),(42,72845197092181738700021895),(45,132506252222623),(46,1148548762098712766),(47,15237582622516214161430),(48,140754603188429),(50,905311496569012357),(53,4868332962466785707419261637632135),(56,4237628892841830226480252541472067797706653756),(59,106691098052134158999961620),(61,8080543203477142249524),(62,3914977999496187675971710406951044),(66,1843241),(67,66498447125093785481199760),(68,12550742068),(72,15089787958356128948230),(75,869299742114480180),(76,9076798001589943164999),(80,609136323133382041685091147919),(82,132506654711860),(83,1135023664799686749),(84,1148550409084076189),(86,67),(89,8080633258977015341204),(90,66527433515093),(92,479174067390655469274019513644941710622726),(97,572010484829167689),(98,63473212944555885574409613688323981356),(99,11275272288),(100,81372853968948),(101,77077913376038260135559344),(102,139104395796673),(104,77682892826202086195781779),(105,12013756469),(106,549703714644373313368162967694),(107,1148540514956050552),(110,65969835572562788519445135619644628998),(114,139104395731121),(116,314474553079750607387983339537),(117,10000425012),(119,10537295924),(120,8117526747124434444435),(121,14295392308),(123,10537312308),(125,10000310324),(127,14295408692),(128,7121204408210624249908),(129,8117526747124300128389),(130,139102516387892),(131,1693419988130267223),(141,9408807857625299656851),(142,345766766297050945559740203866483701432455),(143,139102516093015),(151,37782510914157413711216669),(152,138552828133500),(153,1153060609002578080),(154,6235476935654773530676),(157,15237582622516415488022),(159,102763306875732796031778836),(162,126456656355462),(163,11342602292),(165,8486403099393105141824),(166,38388006895679902000087060),(168,21103644608692608973194857235114926084),(169,12987079838376688607261),(171,262470492295739760873408970758),(173,11419319740184336512186234692483185628452908933137),(174,106390084321065885277790281),(176,67102393467518591308046478),(179,66800826099900788803485832),(181,1139542655241158743),(183,131954348261448),(186,314474553374930040517063884831),(190,16912449588),(192,1153027619022962847),(194,66497967455704123748573332),(195,57430138360374167539466384),(205,1032478869355459468289835966483),(209,9371959417022582866041),(210,1013427578130890780),(214,1153060607593291936),(218,11610923060),(219,111225344864161882050256969),(220,120956816334981),(222,140204712665279),(224,1153045212618539165),(227,1139543211641413806),(228,968361890748178567),(229,314468809833471633322033012780),(230,954848891298914397),(232,12618036868861838114889),(233,95119098552372),(234,8892235973167588646964),(236,92919806599220),(237,11342749748),(239,1139533865389334624),(240,11611185204),(241,1089588),(246,9076816011044274528403),(251,9076843046387410583591),(254,38388006967742993730805780),(255,130870057112246264401264648),(256,12655029451596168396860),(258,1148557007630491841),(259,13577884560991651110985),(260,1531277205459083284),(262,58337201659966613343051918),(264,5111721881338268821699790271316108),(270,12618104424505784590358),(271,37783211944483109334548540),(273,911182206595319674263233724496),(274,4685909891720541642780),(275,1080982118203539588),(276,123158187999273),(277,12483674284),(278,4686022487209253527581),(279,1540284404713824287),(283,1148524019664027807),(284,131954818482281),(285,792729753027379335),(287,113945944480637461352546351),(289,11946590260),(291,631419243840446821342656168071),(292,6896353544114934889762060889563156),(293,7748791630851748451635522590867503),(294,7852449877),(295,1153027619962527904),(297,1080985420899664029),(300,106109315235892),(301,8855473088856117289024),(303,314470925711982435748956061728),(305,1139528367697559616),(308,77380661434359820211380431),(309,77077544251975361669415054),(312,8855337954478413062225),(314,6916616149398410117705336598773838),(315,1139542661952815261),(317,2576145827664243249198766473338924),(319,106115624198289),(322,2353039319605706712966174352154692),(324,1022576860456655824562393112658),(330,102763306875732796166021188),(332,8560212598639050236040),(334,12544308435513730375700),(335,54504919637412299927881258994663759942),(336,12550823988),(337,12013690932),(339,900799097895395409),(340,1153060604707446836),(341,9335137995815655211208),(344,9408979025751449460929),(345,11946721332),(346,38387564200849227957665823),(347,97867541938228),(348,11007066164),(349,1693419988264484949),(350,12987016787981905879119),(353,12986944727637813354513),(354,1022571721710216170903888797710),(355,631424986976000288374280937622),(360,77076658808251026444042385),(363,1148538315798208669),(364,1139527267447742548),(365,140202833617056),(367,102765262446774642578849844),(368,103371053684300245210218518),(369,37782326446705681499455508),(370,3449173),(372,105015240130715),(373,15938549880221713530900),(378,14020088509750529450013),(379,11946663988),(385,1040437628137177140),(388,102764192359993375120310324),(391,869299193499590801),(392,15235055668),(393,9445881522749001294014),(397,9334921798841399500947),(398,1153061705292931232),(402,140200551743647),(403,9408965512752537133215),(404,210015244501051),(407,124805576818740),(408,17047003262),(409,16980385985),(410,1139534963693428788),(413,1843368),(417,92918665863220),(420,132506655056079),(421,13872514559911377379401),(422,1157564208629350464),(424,11342610484),(425,108311694327940),(426,109411205955716),(427,7637744768020833730696),(428,124804368744580),(432,1108016365720616999),(433,812186592599899358982828531782),(435,968361891486400648),(437,8707908162163903733966),(438,9335070434673411792948),(440,9445602248438706241588),(447,81922609545268),(448,990898031430942772),(449,954873083507580980),(450,465525886210969631695190643370592223985736),(451,12027736550504854511622),(452,9408884439714182586569),(453,16577101876),(455,14295572532),(457,9076838540037728886919),(459,9408924972110023606472),(460,1144037465621373086),(462,1787976885251268612),(465,1148541612990824500),(466,77077913330979720786182196),(467,59847953106111429574983815),(469,9335065917326802190388),(470,72846562344937013605204020),(471,108202919607636519708975187),(472,1148557006153785396),(473,11007139892),(474,9113736524087724113972),(475,1139537712271138868),(476,16577175604),(477,15053020595190753755202),(478,14295646260),(479,279805582297411222430007156758),(481,140203907670214),(482,3579060206902842753046),(485,990909030104334388),(486,12987079838376689000521),(487,16845537332),(489,15237582613719651172374),(490,940940819941250617650820399181),(491,477888985900894673508411973684),(492,70126220888283629453606964),(493,5172623585556725316543522345894022),(494,1204276),(496,9445818464106941358256),(497,110513871986740),(498,7822320273705824583732),(500,131951194325124),(503,138554573168781),(505,11946795060),(506,68009973514655673378390137),(507,127007083233413),(510,15237582624165011775561),(511,3579082729299630088221),(512,106114751733812),(513,129661352860747545828704270),(515,869299193029853236),(516,1139497575264215070),(518,5152286701149998147341654684778638),(519,9408947487359112798260),(522,102815344263220),(524,124826276857169123924754470),(527,92918665748532),(529,1004424226965930104),(531,1139534415145148503),(536,8707881132868349755533),(537,131948912115776),(538,110513871028264),(540,1153061708313092311),(541,8322211925),(542,477897147109520365625875038224),(543,139102583947384),(544,609134811828551593456142172315),(545,594278926082371301625245606023),(546,279808000370424893023302664236),(547,72544257076032713923264645),(548,1148550409084190895),(549,32945590051500394952376348),(550,9408965510005369061569),(551,1080987069898621072),(552,1071984270166769830),(557,14429388872),(558,5111692159895517676365050385891464),(559,6896306499370610955911931900362758),(560,14020088508101261893661),(561,1139543209829204127),(562,11342684212),(564,720663361486987399),(565,981902380739747986),(568,1531274456545656852),(570,309521584181288440345229762577),(571,287231408959917638049996210196),(573,59488125434957518210115935308151054406),(577,120956950651027),(579,38387453493361539474391071),(581,1540282755446259734),(584,108313439240333),(587,8117490725474308169876),(600,14020088509750462554172),(602,37782510914157413711192081),(603,12987016787981905403921),(604,126941712488478997090025498),(605,11073388584),(606,115457101809206639326847023),(607,67102393593621030745907342),(609,1004404982089474194),(610,2576168112700828914875934930763838),(611,117660630065238),(612,139103322161238),(617,210015244632123),(618,1711436585126027349),(626,66496823753066854416048248),(628,4575283464424686731308),(629,1044931881580167208),(630,33854018585804027250196524),(631,15033172009),(634,12618144967897949855766),(635,123703179010133),(637,1040448075577327656),(641,9933103156),(644,15234924596),(645,115457101809206639528173615),(646,299617157098853710880593018912),(662,2555846082063747991168796903096350),(663,1148550411634614491),(666,3837386685927465140231),(688,8855337961076086874140),(690,132506654974153),(693,77078282337941882249027756),(694,132504910110884),(695,623994324093648022934819766405),(696,13208377720715449483311),(697,139102986330285),(699,1139548159913722021),(702,14093884498192559169598),(710,4685968444012919783455),(713,1112493574115811485),(714,309519165997544756919495245870),(723,314474553264218049226603929629),(746,140203907670151),(749,12986944723789791436832),(751,623994323909180582197724250245),(758,33853944816841031409844268),(763,92918531563640),(764,1013427578131185728),(768,1135039063399170220),(776,14093884496543895789647),(781,1135030266232430748),(783,12987016787981905420305),(788,1080990367828877417),(789,1693423287000694869),(791,131957436235919),(792,314474553190431071833931874336),(794,923325895078527124),(796,15385147571205036466236),(799,279807698175895012607363776544),(804,63140905975324750946952262498361131036),(806,12986944728737727979552),(815,1918587496001439842308),(817,14227767337),(819,12618036865013211799574),(821,130870610820823696716103700),(824,36574286151886229029330966),(826,257522661221316976362240917526),(828,14093884498193834369086),(860,1148557007496159389),(877,37782510954693660795731988),(881,1711436585126035516),(884,1153060609606951132),(886,17114833137),(897,1139532215585316984),(898,837764099362381959),(900,648584323548848157),(905,12986944727638283509791),(907,1035914782559625239),(922,12655038458795557503070),(923,14020088513050473570349),(925,1787965337157812228),(926,309521886338924840862301683772),(927,1823994134176776196),(930,15385147558010427047996),(931,314471832406338143370275766292),(932,77077212197062438848536726),(933,3547445),(934,314473343563590139808772784150),(935,9408884439714182652111),(937,2535603292889062655211326757535792),(938,3547409),(942,3350805),(947,3547421),(948,3547423),(950,37783433305411993446514748),(951,139104999932109),(952,262474118076930293647676858374),(954,711634718332035101),(955,140200686117036),(956,14942340130748496445506),(958,1783483730447679532),(959,1819512527466643500),(967,140754468946161),(968,3547447),(971,106115691282591),(974,623994323909315716578583052420),(975,3252549),(976,86869472370711),(982,3449161),(983,3481929),(987,14610298737421724516418),(988,3416405),(989,7748474768760792842387),(991,36574286151890077655572502),(995,37783433354950489835978772),(1001,3449175),(1003,61147003104704681136571173945312116802),(1007,900800198816596040),(1008,1144031963700273247),(1009,954843394345042004),(1014,3514721),(1015,864771401797632064),(1018,1143994578694602878),(1020,12987079847173117173777),(1022,3449191),(1023,1720563082667417631),(1025,279805582297442758076450619465),(1026,2576145827361938038853907807453232),(1027,4685981958111478079561),(1028,2271904730338006202848682145497134),(1029,68623971425745345577507974570825662468),(1030,287231409033736142291944996884),(1032,3579082729299630366751),(1036,3481969),(1037,39881505382413907046237537927111901216),(1041,1008886589873487968),(1045,12986944719391476154397),(1049,657604719426961424),(1052,309519165997544756919897989124),(1063,711654512695975969),(1064,1148549312122667180),(1065,7896071221203576725568),(1066,14093884496544566927454),(1070,119860593524856),(1071,517249969260299925194123394567616422330397),(1075,1153054008711315615),(1092,105015844151461),(1102,711649014467035166),(1108,87421308928120),(1109,74357830281905344559308966),(1113,1139532216055480440),(1114,12987070831177568526368),(1117,9445818464106941522125),(1118,279805582297442755326731616278),(1119,1720444884026662943),(1120,14020097521897922011165),(1121,633902377990552182424838856854),(1122,140203907358880),(1124,4686035998007800537141),(1125,124825649627337670324174870),(1126,571993285661066193087746924678),(1129,14905446626656480772125),(1132,12618144968447303016470),(1135,864771401797632121),(1138,1153061705292710033),(1157,1144046262788145329),(1165,77681785800844994575253646),(1172,106115355779241),(1173,9445881522749001294017),(1175,1085478024068276390),(1176,124825428261900238379884585),(1178,9408911461862038323398),(1180,106115355779217),(1184,140750441668753),(1186,1572905),(1189,38388006945224996063715360),(1190,132504104681649),(1196,1148550411634352305),(1200,29319919527918515213860884),(1212,1139540462862188716),(1219,139650795937950),(1225,720662262378037341),(1231,106114684649631),(1236,8855500114856961704100),(1247,14093884498194169839678),(1248,1720444885033271327),(1249,12618104422856248696854),(1252,1720444882952806462),(1253,3383639),(1254,1720444885033295903),(1255,3416445),(1256,3121505),(1259,131401304367238),(1260,76171182140351087295832212),(1261,77078097766906256881344662),(1262,1153061708313116883),(1264,1540282755446104086),(1267,3383679),(1269,314474553190408551085338230815),(1271,140754468872379),(1272,1540278907021344799),(1273,99136086640974748669059080),(1277,8053751880),(1278,15100477512),(1279,8053850184),(1283,140204712886465),(1289,1148540514217484408),(1291,3137889),(1292,38387453493361538668937248),(1293,314474553264276597673174933536),(1294,6443139144),(1298,1157494381789249600),(1299,108203214796074095909396553),(1300,105558754000960),(1317,8191070527389791600782),(1319,8117288054694379421843),(1320,900801844728102964),(1322,81921670021172),(1323,140754468872412),(1325,1080945831702069300),(1326,262470492037476332793191841836),(1329,1153061705292841119),(1333,17046626391),(1337,80273342496888),(1339,8053768264),(1341,3514709),(1343,8892375584755768656008),(1345,3449209),(1346,38388006895682649973841937),(1348,3383655),(1350,869282149324456072),(1353,12544348966810663755796),(1354,12986944728737324982289),(1358,1753207),(1362,140750441808029),(1364,67707742059733873471946897),(1366,127558517137613),(1367,106114617499808),(1372,257520848090887012944982867976),(1373,257520848017045989606123896840),(1374,257520848090832965900962103304),(1376,1148541612990914717),(1378,1153061705292783776),(1379,702630269400391773),(1382,309521886338924839761984585760),(1383,11990861078954968186946),(1385,42374213577184149730500987348122329238),(1387,1139531116677685405),(1394,4686035998008136040479),(1395,3514711),(1397,1540282755446382662),(1400,12544222866021097578525),(1402,309520072655047512638869700640),(1405,9445818464106941382829),(1406,38386973855493775927328800),(1407,140204578291884),(1409,1153027619291390109),(1410,12987016787982039638033),(1414,279805884528888644087987830792),(1415,14020088509751603462227),(1416,14020088509750529646652),(1417,279807093712985204193264795680),(1420,1139538264241578148),(1429,12618144956902162473030),(1430,1044959372659425413),(1432,29319919505397767626555414),(1433,12987079838376689066064),(1435,63475173286816934754680979),(1437,4868332964281059952613237246247048),(1439,4686036011203080937503),(1442,4868332964281059952614886513688712),(1446,1108009767241474203),(1448,12986944728738600427593),(1450,314474553190377023139570262045),(1452,96718234826099057001496593),(1453,4612235505416387600413),(1454,113260906135695),(1455,21103786620225480697445307646606786604),(1457,140752589430960),(1460,12618126954048994861078),(1463,38388006841633956014825492),(1465,14093884498192089202719),(1467,126455716831366),(1468,8117346603139205333137),(1471,292188911588520833979833827348),(1472,8855473099851636269140),(1473,272378244514514778272773226518),(1474,905311496099233927),(1475,106390158108042179981795401),(1476,8117310574342186369157),(1477,287233222348656069942127542292),(1479,77380661420849018577494191),(1489,9224227823600260079773),(1495,124257968619629),(1498,886400735498763035596462563366),(1499,572025877991956511),(1502,314470925933311840535187865622),(1506,74357719574383563295735879),(1514,138004548583588),(1516,72845344589573134576918664),(1517,106115624206495),(1519,1376377),(1520,7932901679850289528979),(1521,869296994543140880),(1522,314474553264218049228617269280),(1523,38387748641265069089865760),(1524,12987079838376621506589),(1526,2576153251072795879983591515750420),(1528,9445881522746920779896),(1530,67102393472023290447011975),(1533,13208337187768711561257),(1535,9445881522746786693240),(1536,1004420928095117432),(1540,140750441750687),(1543,14020088509750529458235),(1544,9408965508355497582782),(1545,9445818463007429746864),(1548,8228216236355917185054),(1561,1022438075987951764),(1562,14295171158),(1566,12544348983853698424900),(1569,86321663099000),(1570,12987449133546267705376),(1575,122408425186410819356295234),(1585,14093884498194169970782),(1586,53198639737299335484866695),(1590,111225344864159682557190192),(1592,981886983952621719),(1593,12987016787982040137801),(1594,9408843892471847182400),(1595,1153061705292710047),(1601,1531332181376016404),(1603,9445881521099398504670),(1607,292183169190877664491052728342),(1611,9445818460806795862192),(1613,124255820685381),(1614,15237582629113283928146),(1616,111225344855152483302244369),(1617,77380587570810235804811420),(1620,14093884491596093440062),(1621,279807698175895011507852148768),(1623,8744747577974843482260),(1624,9076870068535266394247),(1630,1148550409084076191),(1641,1139543212446990500),(1645,505131525742343834614237364356),(1648,13577312605488242360365),(1650,12986944728738130272273),(1657,783720903834050715),(1658,959354692097458312),(1660,123158188204128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98607582a3056d 0x24c03583370321 0x9c61538270856f 0x4ca153c1b106cd) (w 0x8b44d841338e52 0x3221b3c88b115a 0x70c15b43918392 0x2d342bb82b2856f)) (q (w 0x124c24c82a105da 0xadc19b89390312 0xfa408c806b0126 0x70c09983dd03c6) (w 0xcac04a807c85db 0x70c002805100d6 0x4ac0678226800b 0x82c15086d105de))) (q (q (w 0x74c3bb833d1252 0x3dc0dd83b3083e 0x46420f83e880fb 0xd0c1f440958226) (w 0x254095805700c6 0x127c34683f2812b 0xcdc0e98213008e 0x101c35a87770e1a)) (q (w 0x3ac1f4811900ae 0x82e562809501f6 0x2a0c35283830d75 0x89e138855f0fd2) (w 0x70c1f181950d22 0x5f403e81cd0416 0xae203ec38f0762 0x1f40ed88c5024a)))) (q (q (q (w 0x1f612c8bdf0072 0x76c5ef85cd14fd 0xf5c0ba420b97be 0x1fd43f187df113a) (w 0xe3c1f180ad028e 0x2f7c105806300ae 0x5d60be825900fa 0x11d2080c0f70201)) (q (w 0x443ef883307ae 0x5d43528101028e 0x18c02b825907c6 0x5f45ef820b00d2) (w 0x40610581290266 0x3dc0dd83710701 0x132c2a6872f014e 0x16341db8b80814f))) (q (q (w 0x21fc4508429032e 0x2212094c97112d6 0xc644f38ca90016 0x222c43788250a42) (w 0x4a426d82bb1122 0x253c26d887c82eb 0x5d426d85608417 0x267a0bac20b0252)) (q (w 0x76c49482b30ae6 0x119435281750112 0xe3c05384cb094e 0x1a4c0948a50814f) (w 0xd44094c38f044e 0x6540dd81b10386 0x4a20bac4a7014e 0x12094c0f7109e))))) (q (q (q (q (w 0x4a4146833d0112 0x3ec1f480f70a9a 0x10c4122400587ba 0x74c2fe81298622) (w 0x14200820b933e 0xe3c2538175012a 0x70c1134005814e 0x10041c78347032a)) (q (w 0x1a442a6872f014e 0x4041f1800502fa 0x96401c8bdf00fa 0x8b460488ae800b) (w 0x26d4397888d0d7e 0x153436a81db0766 0xad203ec259000a 0x223410588af032e))) (q (q (w 0x76c4cb89290766 0x10a41c783b70112 0x5f44da89ad12ba 0x96400283e300fa) (w 0x136c232888c80fb 0x1403e838f12da 0x136c116407d84b2 0x17342fb821a8113)) (q (w 0x1f4147814703b6 0x224457407d800a 0x1af4053c88d012b 0x4cc3c78aa50362) (w 0x396196834d01ca 0x2fb43dc80db009d 0x197433787e70c16 0x2240a9858d17ce)))) (q (q (q (w 0x14844d084db032e 0x13e18c86ab0852 0x127c1cc84c319b5 0x78434682a10076) (w 0xee417b83910256 0x13c44680f70766 0xbc2a684a712ba 0x78c1ee8a730232)) (q (w 0x12844b680e5135a 0x116a06dc8af136a 0x36c0dd888d009e 0xf74539802f115e) (w 0x25b407289ad03c6 0x13a2027c9b50942 0x18fc058860d00e6 0x9cc0cf804d1942))) (q (q (w 0x108c0b340738852 0x1444a082ed0126 0xca4039886b0392 0x1fac3aa89e71032) (w 0x15541e887f10fca 0x153428785411802 0x257421481b10daa 0xadc4a04051911a)) (q (w 0x2bc04887a680e7 0x18143068755070e 0x32ac55d87f10c16 0x9cc0cf804d0abe) (w 0x136c028807310d6 0x464017854d111a 0x25744d6842902e6 0x9640028039094e)))))) (q (q (q (q (q (w 0x3004381876e80a3 0xf3c01a81910a82 0x14407b8097054e 0x13c0d884a70472) (w 0xf74539811901ca 0x26d403e801d04b2 0xe4250896d03c6 0xa844444035800a)) (q (w 0xecc17b83470682 0xd6c4d4404f8376 0x3640f0819f08ee 0x250404b879710d6) (w 0x2243a988af0bce 0x8e44ae826d0852 0x136425383470682 0x1afc250896d0d2e))) (q (q (w 0x146027888d135a 0x70c45780e910d5 0x1cbc02881950362 0x13644da854d135a) (w 0x146250896d02fa 0x24635f81b10129 0x223404888670129 0x1afc250896d009e)) (q (w 0x21ac54288ae8123 0x4a204ac1c9012e 0x22bc3cb81e10bea 0x25407b888d0112) (w 0xce419b84a712ba 0x12844b684d90122 0x78c1ee8a730d7e 0x79c0ff87f08113)))) (q (q (q (w 0x265c2af81cf0b6e 0x134215819f0566 0x192c43582a1075a 0x9b4149894d0c8e) (w 0x1284253833d12ba 0x3dc44681250682 0x224250896d09b2 0x2f6c0dd80a68123)) (q (w 0x90c150894d067a 0x1afc02880890122 0x12844b6803502fa 0x1f400e82590072) (w 0x29ca01ac005136a 0x722028c1130232 0x1124115407d81ee 0x124c0f0840f0eee))) (q (q (w 0x49435a82b90a12 0x7840214089918a 0x231409282b90112 0x22bc039886a8113) (w 0x1ce2878197033e 0x1a5c2a6896108ee 0x24607b888d01b2 0x1ee44e78b0f0611)) (q (w 0x1ac43540958d2e 0x65c0cf826d115e 0x1f9c40a855f0c8a 0x22344d6854d012a) (w 0x1cc2af406b81ee 0x26b4214854d02ba 0x9bc3214073911a 0x1ac2f5877f0c1e))))) (q (q (q (q (w 0x7411c89ad1342 0x289c39f89970016 0xbd4334867308b2 0x2a2440c830908be) (w 0x1f943f587b9139e 0x2441af80730fce 0x36407b8125111a 0xbc21489a1015a)) (q (w 0x1a5c0f183dd14e6 0x91a005c9ad12da 0x56c55d899706e6 0x8ac21480ad033e) (w 0x18d2035ca77009a 0x127c2a180d70986 0x22340dd812b0076 0x8ac13f886b00d6))) (q (q (w 0x8e434682a10eee 0xd4412181e1003a 0x1ad400582b90a12 0x29cc02889ad094e) (w 0x29dc04481e307ba 0xd401c84a112da 0x2fc2005c259000a 0x2c0be8a25037a)) (q (w 0x1401a86f3065a 0x281c0be400b8072 0x2c01dc4cb09b2 0x1401a84a112da) (w 0xffa002c03904b2 0x1112005c00508aa 0x22a45fa403588c2 0x21ac1ee81e314e6)))) (q (q (q (w 0x8243dc87e7096e 0x22bc0d883230a1e 0x270a035c0050a36 0x1f9409589cb0212) (w 0xec257855500b2 0x226002848108da 0x11fc4cb839304a5 0x2ae43f2835b1262)) (q (w 0x2464d685bd0aaa 0x132c0b884910795 0x25b44fd804d0122 0x10bc38c850f0112) (w 0x2f8c12e89ad0e5e 0x262c19e827f0502 0x6ec07b822b000a 0x122c1708bc48113))) (q (q (w 0x211c4b687d30956 0x1f845b98bb7021a 0xc7c13389b5115e 0x2abc04483050642) (w 0xa840f08a9d0456 0x1a04343868b0d1a 0xecc0278a730902 0x78c00282f70376)) (q (w 0x1b5404280ef1316 0x2460fa85a88113 0x180c4cb86b30aea 0x2c34655837306f2) (w 0x13444684e1033e 0x10bc04482730b7a 0x76c13c823a812b 0xf745398095003a))))))) (q (q (q (q (q (q (w 0x9fc435800503c6 0x4aa04ac9ad0eee 0x1ee408a81b10612 0x12dc00587e7115e) (w 0xec22a8059111a 0x744b68a730112 0x78c1f184ab07ba 0x21ac4d6809512ba)) (q (w 0x143bb827f0892 0xbd4022403b8456 0x2a32022c69708c2 0x22341ff88af022a) (w 0xf7453980050112 0x1ac4da408983c6 0x3dc40681fd111a 0x115434b84d901b2))) (q (q (w 0x166c0fc4095800a 0xe9c3858299169a 0xbbc0c8885d08d6 0xb4404983730542) (w 0x8ac57f811500f6 0x239413f88af15d6 0x1ddc005806b0386 0x10bc4da89cb10d6)) (q (w 0x2540fe888d0f86 0x22406c80f70612 0x13641f1801d0902 0x14255896d08aa) (w 0x78c1ee8a7300b2 0x22bc0e182368017 0xffc4da886b17c6 0x36404a81fd085e)))) (q (q (q (w 0x7841d982b9111a 0x136422a800b0442 0x2e00284ab12da 0x29ca03dc6970c61) (w 0x22a42348aa901e6 0x3641048a548113 0x1bfc42287b90112 0xcf435f81b5060a)) (q (w 0x1ca414989b3133e 0x146424081b10a9a 0x322044c941000a 0x1cbc0008a5508d2) (w 0x15344a08089135a 0x1453581b1136a 0x8ac12b85a88113 0x7843018373133e))) (q (q (w 0x201c31f8abd132e 0x67c2de8273009a 0xa84217801d13f6 0x90c4d6838f111a) (w 0x118c000843f020a 0xe2c15c84810362 0x144da85190a12 0x267a026c08910d6)) (q (w 0x93c397894d03c2 0xae40d883bd0542 0x12ba026c04d0a9a 0x29cc026812b00b2) (w 0x12040d8898b1152 0x4545c2404d800a 0x1cbc08f84ae80b3 0x267c1a082a1129a))))) (q (q (q (q (w 0x6c40f080970486 0x22615c80050902 0xd04327864b0afd 0x25c1f48353133e) (w 0x6c4044805903c2 0x78c1ee82b90a12 0x78c1ee804c80b3 0x13641ff404d80b2)) (q (w 0x10ec4c5888d115e 0x2e3c19f405988aa 0x784044c7770456 0xae41c583cf0542) (w 0x28940f0803a814f 0xcb4150898b014e 0x90c15c83a30de6 0xee1a8801d05aa))) (q (q (w 0x65c4a784290e99 0x21fc18c82d9021a 0x77c204811f02d6 0x8aa053c0050902) (w 0x32430183730122 0x265c2c68b3103c2 0x14241c588070852 0x2572048c10d0a32)) (q (w 0x65c04880af8956 0x25b44c588af111a 0xcc405382430542 0x1421d82b90076) (w 0xcc405389ad02fa 0xae4002817d0876 0x13841b340918076 0x26c44c4888b0d7e)))) (q (q (q (w 0x2c64e088ae814f 0x212c3f68ac7170d 0x2c600285190162 0x14058805913f5) (w 0xae405383311316 0x16628180910076 0x164027803b0e5d 0x41416c84ae809f)) (q (w 0x120402c804f0002 0x2cfc450404f800a 0x120427b81a307ca 0x24600c896c80b3) (w 0x12b4002848100b2 0xeac0be803b0952 0x246a027c04f038a 0xfa41158115013a))) (q (q (w 0xa8c0f181e1012e 0xae412182a1049e 0x13c026804f0362 0xec026404f8076) (w 0x25e16a895c80b3 0x122c1bc82d5132d 0x16dc3398bfa813b 0x27438b837903a2)) (q (w 0x211c3e987fd012e 0x29ac24087e1137e 0x25c2e088aa812f 0xc141958aaf09de) (w 0x74150894d067a 0x12bc1c783bd0662 0xec284838b0902 0x164027813302fa)))))) (q (q (q (q (q (w 0x8b202cc0050572 0x1afc457888d09c2 0x7427782d5012f 0x120419884af071e) (w 0xec02c81b10376 0x1e3a02cc2b9000a 0x16404ec17d0e52 0x259202cc04f079e)) (q (w 0x13bc5db801d071e 0x29e002898f114a 0xfec05a828909d9 0x8d412a87e505ba) (w 0x22d403d8afd012e 0x6ec5f2894b1436 0x2c626c8455032a 0xcc3be80df0e75))) (q (q (w 0x8d412a82dd0896 0x2bf464780c10bae 0x5344a58a1b00f6 0x1ee26c845517ca) (w 0xa4c15082f7109d 0xcc32f40c9929a 0x2cac060801702aa 0x82414a86e11386)) (q (w 0x211c3dc89cf0fa6 0xcf418286ff108a 0x1364058807b0192 0x14056832d049a) (w 0x198a00bc6bf0c66 0xd4400e80170956 0x13405387e114d6 0x120401d804f00b2)))) (q (q (q (w 0xec15c8331000a 0x5e02783cf013a 0x1cb412782a10485 0xae40278017038a) (w 0x120427b8018802f 0x25ac2dc8b3e8033 0x253c4b688a112e2 0xf5c3ef40338032)) (q (w 0x1b8c15e885e8077 0x16ec05a404d89c2 0x2d44d08134809f 0x12b43388a5080b3) (w 0x215433c83af0582 0x1a4427b8a8913ce 0x1ee30285ad0d7e 0x16b403d8825020d))) (q (q (w 0x14199817d0d22 0x1efc50e407b802e 0x16c450810d0a4e 0x1a442a6807b14b6) (w 0x1427b833302fa 0x12041fa801701fe 0x714002801701fe 0x26d40e282da80f7)) (q (w 0x16c00c409d80f6 0x5c0028a55135a 0x29e04e86f300f6 0xc24291852504e9) (w 0x1154302854d0062 0x3dc0d284e70d2e 0x1ec21f817d14aa 0x14240801701fe))))) (q (q (q (q (w 0x2952018c09d014e 0x2c4c5407b85aa 0x16c40188005016a 0x10fa04ec01700f6) (w 0x120404e817d05aa 0x7400b80ff000a 0x2d40fe898a813b 0x67c0a640a78876)) (q (w 0x231443589b50163 0x30645781b100aa 0x8243e189cb045e 0x3644c5888d14e6) (w 0x5c07580f701f6 0xc41cd832d0866 0x2d2064c0050876 0x7400280c90b6a))) (q (q (w 0x5c00e807b013a 0x1204257409d87c6 0x3fc00280310193 0x1d1a018c017013a) (w 0x27621d8697039a 0x36e02b81db14fd 0x7406d83d90c51 0x3ec1cd85bf07ae)) (q (w 0x16ac00b80eb01fe 0x7402b801a81b7 0x18a200dc005009e 0x13c00e801b07c6) (w 0x3ac07d83e902de 0x36c00285ab002e 0x2194058899a8037 0x229c0d88055118a)))) (q (q (q (w 0x22144aa81cd07fe 0x3fc07b80d91306 0x115421d8031002e 0x24ba058c00509ee) (w 0x6c0588bdf03e6 0x15c00e40b181b6 0x120405884ae81b7 0x1427b801701fe)) (q (w 0xa3c0ea899e8163 0xffc44e82d5003a 0x208c008803b039a 0x3ec27b801b0162) (w 0x5c07580ff01ee 0x46002843b08aa 0x14008800b0875 0x10cc1ff80c08017))) (q (q (w 0x115406c832d0016 0x139c07580fb14e6 0x5c07b8011111a 0x27fc002839b0876) (w 0x8e2005c0110736 0x6200dc5ab07b2 0x140e2805b118a 0xc44cb800b0036)) (q (w 0x5c07d80ff0022 0x14641cf85548033 0x8bc457403b813a 0x26d44ac872314c6) (w 0x6c00c898b0076 0x1f0c3dc89cb0fce 0x139c005895d053a 0x364008888d132e)))))))) (q (q (q (q (q (q (q (w 0x5c07f80f701f6 0x1421d86970062 0x22a446280728017 0x29cc11788af0362) (w 0x272c27380eb01f6 0xa743dc87e70f86 0x10ec34b80d912ba 0x3dc00580b5111a)) (q (w 0x17b2008c005002e 0x1b841ea82f50602 0x14642858b870f8e 0x4453589b50d7e) (w 0x279c27389a108aa 0x20f43dc87e70f86 0x3644ae829d14f6 0x2d4446843b0d2e))) (q (q (w 0x1400b80f70016 0x2c05a8059018e 0x662568011800a 0x1b04258814f0971) (w 0x109421086db070a 0x25403589cb107a 0x8243e18a7b05ca 0x115406c80191316)) (q (w 0x223427389a10d2e 0xc454e843b01ee 0x120400b800b016a 0x66008839b000a) (w 0xcb400c85d50865 0x3ec53980110736 0x2d44cb801701d6 0x6601880050016)))) (q (q (q (w 0x6540cf805510d5 0x12b44c5814d012e 0x3dc446843b01b2 0x5c07580fb14e6) (w 0x2d400c89b50022 0x29a00dc0050016 0x26d400d89ad095a 0x2c05a80110032)) (q (w 0x2e00b80d9000a 0x4621a801700f6 0x32419d80570605 0xc44b380050022) (w 0x5c07f800b06fe 0x2e10b801c800b 0xe5c4ac84050cad 0x170439183c30c32))) (q (q (w 0x1d3c341844c8023 0x1b344a640178a7e 0x91200cc6590dd6 0x2e44ae401b8516) (w 0x824017897d094e 0x22343dc87ed1886 0x27342d388451096 0x14844d083190d56)) (q (w 0x1364002869b01b2 0x16bc2dc89968063 0x21ac27b88608077 0x174400e405590c6) (w 0x1ad408b89da80af 0x16e152831a80b3 0x9a2010c6b50041 0x1a5c61e406b8d66))))) (q (q (q (q (w 0x1ee190844880e7 0x10ea04ac6970961 0x232421d409d96b6 0x2c636482b0814f) (w 0x4fa05ac6a90979 0x176440440b98d2e 0x31e0d580d48183 0x2952064c6b307b5)) (q (w 0x199423d40d58612 0x3a604f811c81cb 0x312077c6d513b1 0x1a5c23940c5869e) (w 0x72079c4550876 0xa1c00e40f78506 0x4160e9801c8203 0x72083c2790039))) (q (q (w 0xa3c00e4113851a 0x4762e6801c8233 0x7208fc5c50039 0x171c00e41258b9e) (w 0x4ce2e4801c8253 0x7209ac2910039 0x1a400e413f84fa 0x1b6036801c80d3)) (q (w 0x72037c06f0039 0x14c00e406380c6 0x51e0ec801c80a7 0x720a6c1ef0039) (w 0x7cc00e414f83e2 0x5560eb801c82a7 0x720adc1dd0039 0x83c00e406780ce)))) (q (q (q (w 0x5ae101801c82cf 0x720b7c2150039 0x86400e41738426 0x5d625d8582803b) (w 0x68e53982cf0975 0x6d6167800511bd 0x29ca0bac11d02e9 0xd542cf41b5836a)) (q (w 0x1fd41ac83e90c32 0x1fd435983e90252 0x7260aa8172837b 0x4fe080813f0455) (w 0x11020e8c34d14ad 0x63434186850092 0x150c00f8ad30322 0x7e0d381170d6a))) (q (q (w 0x69e0ad83690bbd 0x16920dbc607036d 0x12a401941d3823e 0x1c94395897d1366) (w 0xb3c00240338e5a 0x6d2019c03303ab 0x33e20ebc1150222 0x1eea0ecc2cf000a)) (q (w 0x54c228413d827a 0x4d427541db871a 0x15d40ad8b2c83bb 0x51c15c41df823e) (w 0x2ddc005414781f6 0x40427541e189d6 0x4e438281b48203 0x78e0c68191026e)))))) (q (q (q (q (q (w 0x720f3c1d91315 0xfe424641ef8252 0x9840da41f1891e 0x59e06d806302ce) (w 0x2a92029c05318c9 0x18640ed41f38232 0x33415541db80ae 0x53c45540cd94ae)) (q (w 0x3c0da41f58252 0x1fba004c009001a 0x22ea006c14707ba 0x2bec2b5400f8b82) (w 0x8aa065c6190196 0x132c37741f981ee 0x17f40aa858083ff 0x36c03181b48407))) (q (q (w 0x8f412084ea8417 0xd5c5ae80b6841f 0x84e25d83b2816f 0x2442103c20712ad) (w 0x181c162421590a6 0x6dc2f381fe842f 0x176c28684b30a5a 0x81c24086f31036)) (q (w 0x10a448b86c90c52 0x21da0dbc90f123a 0x320ffc4db0426 0x65c42c887700fa) (w 0x7fc286861f032a 0x20bc3f684290d26 0x18a4487891d0576 0x3646418334801b)))) (q (q (q (w 0xc9408282b90622 0x6dc0ff819515a6 0x1ee435a86930d92 0x206441787ed104e) (w 0x306431482bb105a 0x3444c81170de6 0x1244ee805880fb 0x8840a4818b0c5e)) (q (w 0x12ec46183b304c2 0x8426c850d032a 0x45c03e873302fa 0x10a400688991832) (w 0x243c48e82150d26 0x18a437982d31222 0x76416780ad0d4a 0x16625d82b8801b))) (q (q (w 0x9423880d90421 0x1f626c87b906b6 0xa20a4c41d0e25 0x47425d80590622) (w 0x289a006c00d059e 0x12942fc41b78ce6 0x1652006c00d05a6 0xb4c48841d9944e)) (q (w 0x81e08a89d683ff 0x7a04dc09b0011 0x180c608401f8646 0x3dc0838c6d15fe) (w 0x3210cc33d04da 0x4940d3400d83aa 0x4060828100834f 0x852082c4a70019))))) (q (q (q (q (w 0xb7a10dc10505a6 0x161c2c0835b0d16 0x2c4405c42218bce 0x89e26c87b9139e) (w 0x8b619283a50565 0x22640378c750202 0x84c43b845507fe 0x96c26c84bb0ada)) (q (w 0x98c48989151242 0x16ac167800d05a6 0x17e2006c1050436 0x7fc082800d05a6) (w 0x2c02381e0801b 0x840308008808f 0xc3a010c71f040a 0x1b427541058226))) (q (q (w 0x754006406d8226 0x1b6092806c801b 0x243c48e85b90429 0x7fe0ad83f683ab) (w 0x18429c82770a0d 0x1c7c03580b1140e 0x10e400b800880c3 0xae200bc6190e46)) (q (w 0x1054115406b8052 0x29425d81f50052 0xaca014c1290aea 0x129c27d40b18542) (w 0x131a102c2cf001a 0x75210dc2050876 0x1bc10741d585a6 0x16042c183e70c02)))) (q (q (q (w 0x4cc11ac5750976 0x3410d86d503aa 0xa2099c205059e 0x75600682cf0d66) (w 0xe2411581ed0379 0x12ec2b283f703ea 0x1acc3798575014a 0x340ea81db0252)) (q (w 0x5a006c133059e 0x1c8c30c812907c2 0x1400640178232 0x146c582400d859e) (w 0xb4c00289108267 0x3616a800d059e 0x1ee40398c9b09a9 0x1840104073939e))) (q (q (w 0x230c29e80088043 0xbcc607406185a2 0x14bc0078008837b 0x32007c6190e42) (w 0x6fc5a241d58942 0xf401b8b44837f 0xf608e8c96806f 0x9120edc72903e5)) (q (w 0x26c05d41ed82aa 0x1a409a81a917b2 0x2ee0d884628137 0x267c04185ff0489) (w 0x5b409b820a8353 0x942c341f3854e 0x6e2fa81550036 0xac1158139030d))))))) (q (q (q (q (q (q (w 0x267c3cb8113020e 0xcf2015c5750406 0x147412f41878376 0x21aa102ca1916be) (w 0x26e20d842b0136 0x1a0c3118aad0011 0x2ba10dc6590ca6 0x136449040af8076)) (q (w 0x86a11cc911122a 0x131210dc6e90be2 0x86a11dc6a70c0a 0x464374811d0d96) (w 0x1dc20e3c34d038e 0x9ec4df421b84a2 0x273c4f3873718c6 0x1aac35f87e70fca))) (q (q (w 0x40e0d58102847b 0x1204120cc3512d9 0x1adc08b802a8487 0x54c621402b823e) (w 0x44c028801d0256 0x9160dd81b900d2 0x310c34780d302d9 0x167c65886bd092a)) (q (w 0x16344f386030dfe 0x21ac3fc81990fca 0x22bc2908319048a 0x47c2ba86ab0056) (w 0x29dc21481bb0d6e 0x281c4da89ad0902 0x247c12184db111a 0x78a069c4cb0596)))) (q (q (q (w 0x240d480f7066e 0x2b5c08b81bb01d2 0x3dc0838978848b 0x14a0d4c5fb0352) (w 0x113c52580c702c6 0x300442e82450816 0x6ec0d68a070352 0x310c07a8ad7022e)) (q (w 0x25e42fd8c0080a7 0x267c3cb810703c6 0x7cc07a805302aa 0x136c44681bb022e) (w 0x247c4c584cb0486 0x22c5a240c78596 0x1f5c1f883770806 0x9b4435881900d2))) (q (q (w 0x20140cc88491096 0x2b418c82b5117e 0x14844d686050852 0xec06388af1316) (w 0x281c4da80d3132e 0x6ec26b84cd135a 0x26cc12184db111a 0xb2c48f898b0996)) (q (w 0x31e2408a77094e 0x1b2407b831d0111 0x26d451286b5154a 0x22648f81bb1366) (w 0x742063c2cd018d 0xb2c4d980c70996 0x31c26c8240818f 0x31e25284811316))))) (q (q (q (q (w 0x4742f88c131165 0xcb41a68119038e 0x13fc278800881a7 0x21e67980868013) (w 0x312033c067034d 0xabc0af823102a2 0x147400a41518536 0x54417d82f1018a)) (q (w 0x279c239866f08ae 0x1f943a587670f72 0xd7c1ae87f10fce 0x1a6c21484770abe) (w 0x51200ac6ab01c2 0x5cc27580c5823e 0x110c19e899f02aa 0x21ac45780690226))) (q (q (w 0x540ca819f032e 0x22344a189a1018e 0x564ae898b135a 0x11b400a80211369) (w 0x56166891f0486 0xd12010c4811869 0x654379872f018a 0x73c0b984eb025e)) (q (w 0x38406382ff05c6 0x12d4435811300d2 0x262c4d989ad0852 0x31411b89b4818b) (w 0x65c08988af0886 0x12d4097886b032a 0x10a448f802112da 0x544d9888d12ba)))) (q (q (q (w 0x129c16689ad1316 0x6200ac4a50596 0x17c40e88ca307be 0xd34236891f023a) (w 0x12d44354019802a 0x165c27583a100d2 0x19cc0f5837d023a 0xf342388af108be)) (q (w 0x1f9c3fd81cf05ca 0x230411382e31076 0x46400c89b305fe 0x247c00a89a1018e) (w 0x2234070869b0d5e 0x257412182cd1316 0x36c0fd4019932e 0xf2062c16f09d6))) (q (q (w 0x143c06b87ed188a 0x55415780430f16 0x31c08e80c5039e 0xbfc08c87230536) (w 0x65c37689b300f6 0x1c8c08c8a63115e 0x38434d891f002a 0x844b682cd111a)) (q (w 0x664c58019136a 0xd34121846d0199 0x64a01ec91f002a 0x8ac0a087971802) (w 0x82c2fa85f30146 0x161c017814f00d2 0x55c0b784eb0692 0x73c22c845706b6)))))) (q (q (q (q (q (w 0xb8c05c8471079a 0x45c010896d01c2 0xb943f689cd115e 0x20d441d883d13ce) (w 0xf44d982ff1182 0x46400b8129136a 0x5444689a1018e 0x64166898b123e)) (q (w 0x129c16584a512ba 0x127c0248a4a802b 0x6608b8467026e 0x62c106816306ad) (w 0x310c074809f089e 0x6410582a70043 0x45c00a81bb0a82 0x25e4083899e8033))) (q (q (w 0x7cc02985fb02aa 0x2b5c0dd870310ba 0x2cdc105403d802a 0x1a0433f8117054e) (w 0x10c09380208087 0x540dd85410032 0x121a00cc03d022e 0x3dc0c040218a42)) (q (w 0x10e3978b03007b 0x31c01088af0032 0x18144c5895d0852 0x6ec4cb89ad136a) (w 0xb2c166891f002a 0x3641248c428033 0x2641d440499342 0x124095804b0416)))) (q (q (q (w 0x5406383f10a7e 0x1ee4250896d0d6a 0x14e3f487ad0fce 0x10a428f808f042d) (w 0x117c156809480f7 0xea405f837d02ae 0x4ac025820b13e6 0x273c3d6807b0092)) (q (w 0x1f9c3f287e90f72 0x10a42d789a10c3e 0x1ddc072407b8d32 0x16542c881550dba) (w 0x7940f4802702e6 0x206441e82c9037a 0x1f2453d87911512 0x5dc02487cd0f86))) (q (q (w 0x157c0a4850f0a2a 0x16bc4d0894302ba 0x1abc14d86990852 0x21ac034812b0226) (w 0x23e48f81bb00f6 0x124045851f042d 0x1f9402987b91676 0x16bc00a80c70fce)) (q (w 0x25744c589ad0852 0x1a409584a112da 0x157c0bc808e80a7 0x21ac089805302ba) (w 0x257421480c700f6 0x26b44c581bb0d6a 0x247c37980890d32 0x14e250896d002a))))) (q (q (q (q (w 0xb403f87770431 0x1f9c3f5807d1032 0x5ca03dc15b0daa 0x21ac0898075016e) (w 0x126c0ad807b0c3e 0x14c090812300a2 0x16bc06384a112da 0x22bc48f81bb12ba)) (q (w 0x262c37980150112 0x247c00f82cd135a 0xb2c00c8997002a 0x267c08e801a8033) (w 0x14200dc4a10232 0x1a405e812b00ea 0x2b9420d842b10d6 0x25b400d88af0062))) (q (q (w 0x6ec4ae80c70942 0x540ed89b30232 0x6c05489b48037 0xb3448f80150232) (w 0x129c4c580190596 0x247c0158019894a 0x247c0dd8043002a 0x5ac2d0401b802a)) (q (w 0xd6c2ba811f0b06 0x1244e4812b08de 0x180c30587b913ce 0xc6401087e70fca) (w 0x6c45785210aaa 0x10a400c86b7018e 0x5448f81bb135a 0x26d4250896d0d36)))) (q (q (q (w 0xd84164401b9316 0x155430187f10f22 0xa6c18c80210d56 0x45c24e88af0a42) (w 0x31c4da801b0212 0x26b421480190d6e 0x3dc0c3401b9316 0xa9c07a801f83c6)) (q (w 0x150c191811b0416 0x74a010c0150376 0x1adc1ca81530aea 0x8ac65785868057) (w 0xc608f814f02d6 0x168431384970455 0xc608f85750062 0x5ac0aa88510b41))) (q (q (w 0x1e7401883eb0b0e 0x1f9c03e8575023e 0x119c09e886b0586 0x4ac105806300d2) (w 0x84457802b1886 0x6ec00c86b7018e 0x1b54250896d123e 0x257400d86f30112)) (q (w 0x842010c98b002a 0x47c0ad85df004a 0x84090812300a2 0x6c37980890daa) (w 0x5448f81bb0942 0x6e165895d0032 0x49c62181530039 0x62c0418c008043))))))))) (q (q (q (q (q (q (q (q (w 0x7d411588cd02d2 0x22bc09b8be10d16 0x4f4435842b15ca 0x82c06d806908ce) (w 0x6ec35b80c70256 0x5c4da81db1366 0x4a448f81190042 0x21aa012c0150032)) (q (w 0x2b94011842b08ba 0x14409188af09d6 0x26d40108025022e 0x76c00b84a11366) (w 0x31c48f81bb0232 0xb2c00c8129002a 0xb3400d895d1316 0xf200ac4a7094a))) (q (q (w 0x10fa00bcb030356 0x6600a89b30956 0xcf200dc1130039 0x6c463b40218356) (w 0x22ca012c71f0047 0x265c50386b31256 0x8ac02d83e88057 0x114458c814f02a6)) (q (w 0xc608f81df0aea 0xf600a843f039e 0x1144454816b0255 0x6c408f81df0062) (w 0xf415780d90087 0x13d430187ff115e 0x272c4f3805f13c2 0xdcc3f887e50e96)))) (q (q (q (w 0x14644cb8b310aba 0x10a421f89b5100e 0x257400a897d135a 0x22bc1df802a807b) (w 0x10fc01e871f004a 0x257400a897d1366 0xae48f82cd135a 0x146c4da8025115d)) (q (w 0x1dd4446403d8a32 0x68a024c6b9004a 0x10c22880ed02a6 0xc60ef811f0062) (w 0x13d2021c5e70445 0x73c157865d0e6a 0x1e1c40980430b02 0x1e5c01886030276))) (q (q (w 0x10fc08f85750406 0x265c4d9803d0852 0x26b400a897d100e 0x67c09b888c8087) (w 0x1a44eb886b0312 0x4ac3cb820b01b6 0x15d401888a90406 0x5421f811f03be)) (q (w 0x102028c0d9032a 0x10a020c40d0822 0x80c3cb804100a2 0x47c0ef85751152) (w 0x265c53581950a9a 0x10fc02489b5100e 0x26b400a897d1366 0x247c015829b12ba))))) (q (q (q (q (w 0x29cc1e380368087 0x4ac17380cf18e2 0x1a40dc8113020a 0x21ac07c850102da) (w 0x22bc0cb8199111a 0x10fc48f854d0086 0xac0ca80151366 0x26cc21f84ab059a)) (q (w 0x34c48f402b802a 0xb3401bc015087e 0xae4d9802b0087 0x1460d881bb012d) (w 0x138446089d118e5 0x79408f801a80a7 0x1e443fc82c910d6 0xc6426e884d047a))) (q (q (w 0x22a44578ae51382 0x1aa44d089430256 0x265c0ef8699043e 0x14c44680f9100e) (w 0x10a435f876d12da 0x14414d851912ba 0x2a5200dc01512fa 0x1a443589c1142e)) (q (w 0x25f428c895d0036 0x223400b88af002a 0x1bcc28c872f00a6 0x153400a897d0daa) (w 0x63a00dc9ad12ba 0xfb4317885d0982 0x111c619805d0c36 0x56c1b7802d07de)))) (q (q (q (w 0x16e36a854d01fa 0x21ac0cf8077096d 0x3b409683e90126 0x4ac0c6819101b2) (w 0x2234270805b1152 0xbbc115405b935a 0x1a2c619832702ca 0x2f54223885d0cfa)) (q (w 0xb41f7807f0102 0x22a416b815b06de 0x1b5402d80f90256 0x25f428d88af0a1e) (w 0x134446402d802a 0x232c3f581370c12 0x1ea43d7818d139e 0x82c1d481110f56))) (q (q (w 0x10a434c89430096 0x257400a897d06f2 0x26b44cb80af005a 0x25f428d88af0a1e) (w 0x554115402d802a 0x11f45a680a10b06 0x4ac0c6819108f2 0x47c0ef85751152)) (q (w 0x41c0a7826a809b 0x17c0fc802080bf 0x8619181830272 0xc8c0d8850f0099) (w 0x544be851b115e 0x1364da86b3123e 0x13840cf86bd1599 0x4dc4eb888d0e32)))))) (q (q (q (q (q (w 0x444435818d0322 0x1a6410580db00d2 0xb4359804d00bf 0x143c4d6895d0852) (w 0x146c45783230362 0x6c4da801512fa 0x12ba016c91f0056 0xb601680150a9a)) (q (w 0x190c14f8607159d 0x40c45440758c8a 0x61c5bc877680ef 0x1d413680ab10d6) (w 0x1374270888d01f2 0x1f941d485550996 0x1f544e587af1032 0x22f41bc82e1032a))) (q (q (w 0x26844a18997015e 0x10a410f801b136a 0x544be89ad12ba 0x1b8203ac46d0d32) (w 0x1f944e789cb16d2 0x139203dcc730fce 0x82a010c1b10042 0x8403ec12b01e2)) (q (w 0x68a010c0f90362 0x160449a815301a2 0x3bc08f85750b4a 0x272c1b9848d08a6) (w 0x2a540cc87e51662 0x3e426586b30852 0x26b403d84e1111a 0x414435834100ff)))) (q (q (q (w 0x22340dd80f90256 0x26b454e807b09c2 0x20e00a897d0d32 0x2a9403c807f10d5) (w 0x20c3bb80f702e2 0x3e4265812b000e 0x1ec270888d0376 0x25f434c89ad153a)) (q (w 0x160203fc8af002a 0x47c2ba80c902d6 0x6ec03f80db01de 0x138444680f90042) (w 0x1d454e807b0996 0x25f44ae89ad0d32 0x6e00d89b5002a 0x13643b6866500f5))) (q (q (w 0x10a4016801b12da 0xac34c891f12ba 0x6e00a897d135a 0x73c25b806d10d5) (w 0x38411382e30fce 0x12ac4b684d90d32 0x6c4032801e805b 0x22a407a806680cb)) (q (w 0x1cbc191850f00ca 0x223436a854d002e 0xac4d6801b005a 0xaf441c4067923e) (w 0x1d143f280950dc6 0x38c3e889cb139e 0x19c5bf89c300db 0x25f41cd8699153a))))) (q (q (q (q (w 0x12ac4b684d9002a 0x19e01589ad0036 0x2a74117806d16fd 0x25f428d84d90d32) (w 0x25b403388af002a 0x26b400d839b0956 0x2d44060401b8056 0x122c46c80b507f6)) (q (w 0x279c09d87ed05c2 0x230441a883d1396 0x29ac4ae894309c2 0x544be89b50a32) (w 0xd8c2c5819a80cf 0x1d743cf82af01ce 0x72c1dd87b70466 0x1b7c2be8c630c22))) (q (q (w 0x1d2c4e787af1096 0x1f643e887d515ce 0x26844a1837905c2 0x25f428c895d0d32) (w 0x1b614d86bf002a 0x265c0948b8909d5 0x1dc435842b00da 0x257426584cf09ba)) (q (w 0x544be8a6b136a 0x4ac454801308da 0x32f4033888d01f2 0x1b60d886330232) (w 0x20d44e582e11015 0x22a4009806d0dc2 0x257434c89430256 0x544be85190362)))) (q (q (q (w 0x223407c89b50d7e 0x18cc08c8cbd00ce 0x3c4265873c80db 0x82c034886b0856) (w 0x6c44ae869900da 0x1afc00a897d0a32 0x32f4033888d136a 0x25b2036c6330232)) (q (w 0x26d403680758186 0x46400a897d197a 0x70c472406d92ba 0x1f942ab842b10d6) (w 0x444cb82e11396 0x65c033872312ba 0x22bc28d863309c2 0x4600a897d00da))) (q (q (w 0x19e573884b1399 0x1c0a98a4f14e5 0xb844cb8129003a 0x22bc28d811900ce) (w 0x25f40dd80f90256 0x27ac1828186800f 0x25f408c80070996 0x4640544007915e)) (q (w 0x4ec05a80c0803b 0x1f9426e837913ce 0x87c56683c51662 0x146c2158199152a) (w 0x1c03a40678d7e 0x26d4033886b00d2 0x22bc008888d003a 0x25f44a1895d00da))))))) (q (q (q (q (q (q (w 0x1e3198699002a 0x4626c82011385 0x29ac28c86bf13f6 0x25b2033ccbd136a) (w 0x29ac35f84ab0022 0x19c457851b136a 0x1a6408c80070736 0x2dfa008c01512fa)) (q (w 0x2bc407087cd0cd6 0x1384255896d08aa 0x146c008801d111a 0x13ac0e78067115e) (w 0x1c1cd806f00ae 0x544be801b0232 0xb340158699123e 0x4ac07c84ae800f))) (q (q (w 0x26cc01287a08023 0x105c20981908037 0x104018833d1216 0x15d408f82030f2e) (w 0x22bc015c1b1087e 0x26d44038997021a 0x26cc4be801b135a 0x257400a854d0212)) (q (w 0x19e105812a8083 0x26cc02080bb0f41 0x544be8007123e 0x14c00b888c8083) (w 0x15344da872f0a32 0x544be89ad0daa 0x1b60ab828480a7 0x12c03487091575)))) (q (q (q (w 0x1384036896d00b6 0x6c434c89a1111a 0xec02983230852 0x25744cb8379135a) (w 0x25f428b85110a1e 0x82c67a404b802a 0x6340258137095e 0x14c19181b10a1e)) (q (w 0x12e4ae854d002a 0x155440186390fcd 0x3e403e405b8852 0x1364270896d111a) (w 0x16a036c1b10996 0x1a644ae89970096 0x544be89ad00da 0x17c02684ae8097))) (q (q (w 0x26b421481b10a1e 0x14c35983230de6 0x25742a680150082 0x50c0c6404d923e) (w 0x4c1b583e90a7a 0x3741ce815312da 0x15d408f87b70b4a 0xb1c244837306ea)) (q (w 0x1af433785e70bd2 0x273c4e586e10dc6 0x15543f387e50f72 0x12c359804d043e) (w 0x26b421480530646 0x1a644ae89a11286 0x424020806d0362 0x43c0858a9d123e))))) (q (q (q (q (w 0x4e00a897d000e 0x20d44f382c10af9 0x26d428c86bf0dc2 0x25f40098119197a) (w 0x1040368699002a 0x1e8448f80070212 0x4e003801512fa 0x1942c383651425)) (q (w 0x179c4578323024a 0x73c41e86e3021a 0x82417189b514f6 0x6ec09580d903fa) (w 0xb44b6888d09b2 0x42400a897d0956 0xb8a016c01900de 0x27ec036812b01b2))) (q (q (w 0x13ac0e787a10362 0xb44d6811900ae 0x4c1cd806f0032 0x42448f801512fa) (w 0x1f92003c2cd000e 0x13442ae877907fa 0x14640ac88d309be 0xc5c10240138852)) (q (w 0x4c0ac84df09a2 0x10a428c82f105f6 0x3c445480668027 0xf1c0df401981f2) (w 0xb9c1158c7104ca 0x44c08280790256 0x1fe2016c1bb00d2 0x4341e9886b0fca)))) (q (q (q (w 0x644578319005a 0x3e40b8816d03be 0x132c009888d0376 0x1c48f89a11286) (w 0x30c4b685190a9a 0x25f44d68807132e 0x4e4ae89b5002a 0x122c30183730061)) (q (w 0x265c061896d0276 0x14644ae89ad100e 0x25f44f387ff115e 0xaa00cc9cb002a) (w 0x1ffc45780190212 0x265c3f289cb13ce 0x2e1c2a6891f100e 0x26d44ae89ad0026))) (q (q (w 0x2b92009c01512fa 0x261c17480f91326 0xd041a3888d115e 0x1cbc17f805100a6) (w 0x26b421480131366 0x25b42a68007123e 0x544be895d0186 0x6140364013936a)) (q (w 0x2cc04d8b330996 0x25b417f888d01f2 0xc142be884b0fda 0x247c08c8051067a) (w 0xdc4d98519000e 0x26d44ae80c30026 0x7ba00cc01512fa 0x21ac0f2899700d2)))))) (q (q (q (q (q (w 0x43454a82c905c2 0x1f4c3f68019115e 0x2134423884b0f22 0x14419e83050afa) (w 0x4c08c80371366 0x29ac4ae891f0536 0x544be89b50a32 0x86c0bf4013859a)) (q (w 0x1da418983050592 0x265c3f886b30f22 0x2cc445e855b06f6 0x6c024803d115e) (w 0x10a44d989a1004a 0x132c4ae89ad059a 0xbec178897d140e 0xa6c54e86b9111a))) (q (q (w 0x1c3798a2517fe 0x247c4d98015087e 0x664d980430026 0x6ec26584e500d9) (w 0x247c00382ff111a 0x1c6410384be8037 0x24010402b8e92 0x270c170896d132e)) (q (w 0x42004c01512fa 0x1f944e580090212 0xac287854518e6 0xa9454e820b0036) (w 0x8ac09c8ba30b26 0x41408380f715fe 0x15344ae8323067a 0xbfc44681bb0026)))) (q (q (q (w 0x5448f80070032 0x1da4046817a8013 0x4cc1e287f114ba 0x4b4016886b0332) (w 0x25b407c816d02e2 0x132c26c84cf09ba 0x15344ae89a11286 0x22bc28d89ad0376)) (q (w 0x15d40fb82c88023 0x165400dc315023e 0xdcc1ba86b30dba 0x123424589970cde) (w 0x273c4e582e1043a 0x1fc43f387e50f22 0xa6c086801118e6 0x257448f8943153a))) (q (q (w 0xbf417986990026 0x1c00c82ff111a 0x26b400488af0a36 0x26166801512fa) (w 0x24008c2cd0039 0x4c00c82ff111a 0xaa004c007123e 0x2bfc115888d0b26)) (q (w 0x44c08380f705fe 0x6c4012833d1366 0xb34009c91f0646 0x14644da851b115e) (w 0x1c287801512fa 0x10fc25580088033 0x5a00ec0151366 0x247c2a6872f059a))))) (q (q (q (q (w 0x7417f888d0daa 0x36431a4021800e 0x8ac217880d0272 0x3dc435845509b2) (w 0x4144fd8a13020e 0x241cd8013030e 0x6400a897d135a 0xbfc44686990362)) (q (w 0x841918007003a 0x2dfa009c2cd123e 0x6454e810d055a 0x25f434c8013115e) (w 0x12ac4b684d9002a 0x4e00e80070012 0x2425580a712d9 0x444da801512fa))) (q (q (w 0x4c00e82ff111a 0x1e165891f000e 0x1c004c4a91315 0x115417f8b6e8023) (w 0x26cc070801512fa 0x1c4c5891f0666 0x6639280228027 0x265c2ca86b30035)) (q (w 0x27c45c581f106e6 0x1e444e5883d0dc6 0x1b0436187c314f6 0x250c04e80f305d6) (w 0xbfc34c829b153a 0x43427380e108aa 0x22bc4ff801512fa 0x25b400989b50032)))) (q (q (q (w 0xccc4d9888d0022 0x26b4003898b123e 0xcdc0b181ec8023 0x4e0b0818b0f2e) (w 0x7c3cb83370391 0x8ec4cb4019807e 0x83c21685ab023e 0xc143cb85e7087a)) (q (w 0x48400c81610026 0x265a009c0f51886 0x5cc08f81e5177a 0x3dc043401989d6) (w 0x44c08381710102 0x424454815b0032 0x120c10580130256 0x544be85630ace))) (q (q (w 0x26d435f8017038a 0x247c19989b31582 0x11544d680071316 0x544be800912da) (w 0x1c4ff8011000e 0x70407b87768027 0x12b40488033154a 0x440048013123e)) (q (w 0x26003898b002a 0x24396811916c5 0xb2c48f80071316 0x1e003898b010a) (w 0x279c5da82bf0cf1 0x2630286ad1512 0x1a008c02f0369 0x7544894007859e)))))))) (q (q (q (w 0x7544c740139246 0x19343bc401592e6 0x5e4158be9189e 0x321a00cc00d12e1) (w 0x3c21b85330196 0x30c487400f8e42 0x5a00dc2d31222 0x33843bf8027033e)) (q (w 0x279c302823f09a6 0x206441787ed104a 0xe200bc429105a 0xc442c0401d800e) (w 0x144a28058803f 0x2092010c00701fe 0xc4466940238012 0x9e169895c804b))) (q (q (w 0x36c27580b1027d 0xae003811d0976 0xb60da806303c1 0xed4014802b8056) (w 0x12ec0108261094e 0xbe00e8007023a 0xaa40a680b10455 0x1c06d84eb0016)) (w 0x63 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,59489890207579535826670932936966340624),(2,1581108),(3,53),(4,1022576860456691853909771870281),(5,1044926384022028328),(6,17114497145),(7,1148550411701772513),(8,9798975495),(9,864760405808562240),(10,1008875593884500054),(11,4203863352142913932321507660737327858121506845),(12,116556689252436),(13,64080448001965785644539991),(14,1753174),(15,129757942677556),(16,213),(17,933445177628144474117034926153),(18,1139543212446482484),(19,13422362689),(20,74357830277391297825636392),(21,8892375605096398077992),(22,8560325168285279633448),(23,16173940776),(24,9445872503999370944552),(26,517249969199447742809438098960687703736349),(29,126451421356105),(34,4237311747681774469810101278292298413587349508),(35,8560325187527941095464),(39,544997683157966889),(42,1013427578130792464),(46,1148548762098712766),(48,42540468473839120193200265634677702801),(52,9731907624),(53,8560307180278673342516),(55,13490004008),(56,4237628892841830226480252541472067797706653756),(57,15385602461157894611029),(66,1843241),(82,132506654711860),(86,67),(106,12544457075194503774260),(109,9195020328),(117,10000425012),(125,10000310324),(128,8892375573758436868136),(142,16175145000),(143,15638257704),(146,15638011944),(152,138552828133500),(154,132503030603816),(162,126456656355462),(163,8925904936),(165,8486403099393105141824),(166,96218475716648),(169,127004801294376),(179,128102298976296),(185,792724804889280552),(186,1085491768163991592),(190,16912449588),(210,1013427578130890780),(218,9798992004),(219,108203214796074094902763593),(230,954848891298914397),(235,10671546500),(236,3992003551328847131581409042232011951603925038),(238,8892375568811239211048),(243,1835104),(255,127007082979368),(263,1067480666646577192),(265,10536517672),(266,7896161332229927927872),(272,102767254695143949529161780),(274,4685909891720541642780),(276,123158187999273),(277,12483674284),(278,77077913330969824174792756),(282,76171182117839139223535656),(284,9298167936027263213632),(293,7748791630851748451635522590867503),(294,7852449877),(301,8855473088856117289024),(304,11007057972),(305,1139528367697559616),(322,2353039319605706712966174352154692),(332,8560212598639050236040),(336,12550823988),(345,11946721332),(348,11007066164),(392,15235055668),(402,140200551743647),(407,124805576818740),(409,16980385985),(410,1139534963693428788),(421,13872514559911377379401),(438,9335070434673411792948),(470,72846562344937013605204020),(473,11007139892),(474,9113736524087724113972),(524,124826276857169123924754470),(531,1139534415145148503),(541,8322211925),(543,139102583947384),(559,6896306499370610955911931900362758),(568,1531274456545656852),(570,309521584181288440345229762577),(605,11073388584),(612,139103322161238),(629,1044931881580167208),(635,123703179010133),(637,1040448075577327656),(666,3837386685927465140231),(694,132504910110884),(695,623994324093648022934819766405),(696,13208377720715449483311),(764,1013427578131185728),(789,1693423287000694869),(804,63140905975324750946952262498361131036),(819,12618036865013211799574),(826,257522661221316976362240917526),(828,14093884498193834369086),(881,1711436585126035516),(930,15385147558010427047996),(983,3481929),(988,3416405),(1032,3579082729299630366751),(1036,3481969),(1186,1572905),(1253,3383639),(1255,3416445),(1267,3383679),(1271,140754468872379),(1272,1540278907021344799),(1278,15100477512),(1279,8053850184),(1289,1148540514217484408),(1300,105558754000960),(1341,3514709),(1348,3383655),(1353,12544348966810663755796),(1358,1753207),(1382,309521886338924839761984585760),(1402,309520072655047512638869700640),(1417,279807093712985204193264795680),(1450,314474553190377023139570262045),(1452,96718234826099057001496593),(1473,272378244514514778272773226518),(1477,287233222348656069942127542292),(1495,124257968619629),(1522,314474553264218049228617269280),(1614,15237582629113283928146),(1621,279807698175895011507852148768),(1650,12986944728738130272273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2595841 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x98401881470369 0x79420c4031800e 0x157c13687e502e6 0x10a426d81a11956) (w 0x22344ae8605061a 0x265c4b689b5135a 0x16ac08f816705a6 0x5f41d984a70062)) (q (w 0x1cc400e84bb0042 0x1c2a6832d005e 0xbe40d08acc8067 0x223434b86bf0852) (w 0xb4c4b689b5135a 0x12ec1d981cd004e 0x129c01980070042 0xeca013c01d005e))) (q (q (w 0x15c40ec4033800e 0x19b436086c31512 0x2bd42af8acd0fca 0xcc44682f90342) (w 0x13644cb803b0d5e 0x12ec0be84fb0d2e 0x25b44ae89ad0852 0xce0038021001a)) (q (w 0x13ac13682211625 0x12ec130802d01b6 0x1c2af87e70f72 0x14e4197836c806f) (w 0x6d438c80fb0a7e 0x9b40b9814d028a 0x98431e86450c06 0x1c36486b50976)))) (q (q (q (w 0xcd42c2822b0bce 0xa8406c847106b6 0x59c15983110572 0x1f9c3dc803b006e) (w 0x6842af87eb1032 0x12ec1d9888d09b6 0x1c214802112da 0x15d408f806a806f)) (q (w 0x26b44ae8033006e 0x842538027001a 0x7401784bb015a 0x9e1968945000e) (w 0x11d406d81dd10b1 0x243c0a58877005a 0x1a94002821304c2 0x47425d83b50052))) (q (q (w 0x1c0be80070042 0x47425d84a7004a 0x140094025800e 0x9400e4013800e) (w 0x3ac008845e804b 0x4600380d901f6 0x19e2012c2d50049 0x245c12580170c92)) (q (w 0x5f411c84fb0d7e 0x273c21489190a9a 0x206441289e7104e 0x24742dc862b105a) (w 0x1c48780211222 0x21dc00b8916805f 0xbc01883b3023e 0x129c48785b90c56))))) (q (q (q (q (w 0x246435280ad0976 0x840028911123a 0x1439882d5000e 0x8400680130a9a) (w 0x1c013801d004a 0x5e002891e8027 0x4e00380270026 0xc3411281a117c9)) (q (w 0x9621d84d90a32 0x15b40808a130459 0x1c25d811d00de 0x2044457854d095e) (w 0x26d421d84d908aa 0x2a74010896d004a 0x251416980130902 0x54c0da4027865a))) (q (q (w 0x83c00f402f83fe 0x18200fc0070976 0xc9414b81af0532 0xb40238115003e) (w 0x13ac0058257005e 0x12ec130812500de 0x204445784af000e 0x26d421d84d908aa)) (q (w 0x1ccc54e896d004a 0xcb40108481087e 0xb4c01389450a9a 0x2162005c013065a) (w 0x327409a87e519ca 0x84c037887709d6 0x8542d584550976 0x6c35f85190902)))) (q (q (q (w 0x244421d800d1246 0xb540038021000a 0x96c0278234803f 0x16ac00d801f123a) (w 0x244413182151246 0x840068481000a 0x5c0058013000e 0x2a4a005c0070016)) (q (w 0x1a5c06c8011036e 0x2444169896c8023 0x4e0038021000a 0x35200bc0070571) (w 0x1c197401b800e 0x9600383ac803f 0x292013c00702f9 0x1c25d402d800e))) (q (q (w 0x160038004805f 0x84a018c00704c1 0x1c0ba4033800e 0xe600384fa806f) (w 0xaa003c0070051 0x47401785890062 0xa400582288053 0xa60148085000a)) (q (w 0x1448e82d31359 0x79a014c0290057 0x187411540318016 0x96010802d004a) (w 0x944cb82d3122d 0xccc39384c913de 0x96013843b0be2 0x1adc0428021000d)))))) (q (q (q (q (w 0xb4c48b80078946 0x7401880050052 0x9e009803109ee 0x2d52003c007132d) (w 0xcc01b81a506b6 0x15d422a86970042 0x2142e0800f136a 0x4c012800712fa)) (q (w 0x9c0188029132e 0xac0028027123e 0x3e2528030800f 0xb4c27b80051451) (w 0x3c018801d13fa 0x96213843e8027 0x25b44b380230695 0x5a011c03b0d56))) (q (q (w 0x243e1802f0036 0x13dc4cb84550076 0x4c41cd80390046 0x840038013004a) (w 0xc40078085003a 0x3e00c896c8013 0x263a009c0151315 0x2eba006c00d09ee)) (q (w 0x44371835b003e 0x2a243dc89cf0e8a 0x4627387990f36 0x2400984a50039) (w 0x2c4ff40138016 0x7a44e78044802b 0x14d433a87d101be 0x43418589f11716)))) (q (q (q (w 0x10ec273837908aa 0x660ce8b58802f 0x1ebc41e80710005 0x1f2453d89cb1512) (w 0xe1bc86b10f86 0xd6c2c2856f03ad 0x6c237801f0256 0xbc02a80690006)) (q (w 0x93421d84550902 0xe6c01c89970076 0x6cc01086330002 0x273c03980348003) (w 0x199c30187d100ba 0xafc160835d1706 0x641428305060e 0x22bc29b8001085a))) (q (q (w 0x139c17c8011002e 0x265c1bc8033034a 0x541cd80390076 0x1c05680050bf2) (w 0x11543588481005e 0x26844c5824d0876 0x3c009800d136a 0x21400480210016)) (w 0x62 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h28 h64 h76 h81 h91 h94 h108 h114 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595841 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,(R u37 Z1974 37),Z2803⟩,⟨⟨Z291,Z3951,Z291,Z291⟩,Z1217,Z2170,(R u121 Z2938 121)⟩,⟨⟨Z502,Z4045,Z502,Z502⟩,Z1520,Z2374,(R Z3235 u64 64)⟩,⟨⟨Z750,Z4132,Z750,Z750⟩,Z1783,(R (R u114 Z2589 114) u122 122),Z3525⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1062 85),Z2019,Z2841⟩,⟨⟨Z346,Z3970,Z346,Z346⟩,(R u121 Z1268 121),(R u108 (R u76 Z2253 76) 108),(R u57 Z3001 57)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4077,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,Z1588,Z2392,Z3298⟩,⟨⟨Z793,(R Z4156 u124 124),Z793,Z793⟩,Z1830,Z2642,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1109 85),Z2052,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 (R u27 Z1347 27) 28),(R u101 Z2311 101),(R u57 Z3111 57)⟩,⟨⟨Z656,Z4096,Z656,Z656⟩,(R (R Z1655 u92 92) u94 94),Z2426,Z3327⟩,⟨Z819,(R u101 Z1891 101),(R u114 Z2674 114),Z3686⟩⟩,⟨⟨⟨Z180,Z3907,Z180,Z180⟩,(R u85 Z1167 85),(R u121 Z2096 121),(R u57 Z2917 57)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,(R u21 Z1456 21),Z2345,(R Z3181 u64 64)⟩,⟨⟨Z698,Z4113,Z698,Z698⟩,(R Z1735 u50 50),(R u108 Z2462 108),Z3447⟩,⟨(R u114 Z927 114),(R u101 Z1934 101),(R u101 (R u85 Z2742 85) 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3820,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,(R u101 Z1987 101),Z2813⟩,⟨⟨(R Z298 u69 69),Z3956,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1222,(R Z2191 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z512,Z4049,Z512,Z512⟩,(R u27 Z1558 27),Z2378,Z3242⟩,⟨⟨Z771,Z4137,Z771,Z771⟩,Z1797,Z2594,Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),Z2028,Z2851⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,Z1288,(R u108 (R u76 Z2262 76) 108),(R u57 Z3011 57)⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4081,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R Z1600 u91 91),Z2402,Z3305⟩,⟨⟨Z805,Z4160,Z805,Z805⟩,(R Z1843 u44 44),Z2646,Z3652⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,(R u21 Z1130 21),Z2058,Z2895⟩,⟨⟨(R u65 Z437 65),Z4009,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1367 27),Z2325,(R u121 Z3132 121)⟩,⟨⟨(R Z669 u69 69),Z4100,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1659,Z2430,Z3337⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z2683,Z3712⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3914,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z486 76),(R Z4031 u124 124),(R u76 Z486 76),(R u76 Z486 76)⟩,(R u85 Z1488 85),Z2356,(R Z3205 u122 122)⟩,⟨⟨(R Z718 u94 94),Z4119,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u114 Z1754 114),Z2475,Z3467⟩,⟨(R u27 Z954 27),(R u101 Z1938 101),Z2767,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3825,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1034,(R u101 Z1997 101),Z2823⟩,⟨⟨(R Z326 u5 5),Z3960,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1227,(R Z2195 u44 44),(R u57 Z2947 57)⟩,⟨⟨(R u76 Z539 76),Z4068,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u27 Z1566 27),Z2383,Z3259⟩,⟨⟨Z775,Z4148,Z775,Z775⟩,Z1809,Z2613,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1082 21),Z2042,Z2856⟩,⟨⟨Z379,Z3979,Z379,Z379⟩,Z1322,Z2276,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z639 u5 5),Z4085,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1620,Z2414,(R Z3315 u124 124)⟩,⟨⟨(R u76 Z809 76),Z4164,(R u76 Z809 76),(R u76 Z809 76)⟩,(R u108 Z1852 108),Z2654,Z3658⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3897,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1141 21),Z2063,Z2906⟩,⟨⟨(R u65 Z446 65),Z4017,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u28 (R u27 Z1399 27) 28),Z2333,(R u121 Z3144 121)⟩,⟨⟨Z677,Z4104,Z677,Z677⟩,(R u37 (R u1 Z1678 1) 37),Z2444,Z3390⟩,⟨(R Z906 u50 50),Z1905,Z2692,Z3718⟩⟩,⟨⟨⟨Z190,Z3941,Z190,Z190⟩,Z1192,(R Z2139 u44 44),(R u57 Z2925 57)⟩,⟨⟨Z492,Z4036,Z492,Z492⟩,Z1506,Z2362,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z723 u94 94),Z4123,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1760,Z2488,Z3500⟩,⟨Z969,Z1958,(R u114 Z2790 114),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1040 u92 92),Z2009,Z2837⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,Z1235,(R u108 Z2202 108),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z547 76),Z4073,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u27 Z1572 27),Z2388,Z3263⟩,⟨⟨Z786,Z4152,Z786,Z786⟩,Z1814,Z2619,Z3614⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2046,Z2865⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2299,(R u28 Z3067 28)⟩,⟨⟨Z647,Z4092,Z647,Z647⟩,Z1642,Z2420,Z3319⟩,⟨(R u76 Z814 76),(R u37 Z1873 37),Z2664,Z3666⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3903,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1157 85),(R u57 Z2074 57),Z2911⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,(R u28 Z1409 28),Z2341,Z3176⟩,⟨⟨Z687,Z4109,Z687,Z687⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2458 u44 44) u64 64),Z3412⟩,⟨Z923,(R u37 Z1911 37),(R u37 (R u21 Z2716 21) 37),Z3724⟩⟩,⟨⟨⟨Z287,Z3947,Z287,Z287⟩,Z1213,(R u108 Z2147 108),(R u57 Z2929 57)⟩,⟨⟨(R u76 Z498 76),Z4040,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1516,Z2369,Z3231⟩,⟨⟨Z734,Z4128,Z734,Z734⟩,Z1773,(R u114 Z2580 114),Z3517⟩,⟨(R (R Z984 u81 81) u91 91),(R u37 Z1969 37),Z2794,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3810,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,Z1983,Z2806⟩,⟨⟨Z293,Z3952,Z293,Z293⟩,Z1219,Z2181,(R u121 Z2939 121)⟩,⟨⟨Z503,Z4046,Z503,Z503⟩,Z1521,Z2375,(R Z3236 u64 64)⟩,⟨⟨Z761,Z4134,Z761,Z761⟩,Z1785,(R (R u114 Z2591 114) u122 122),Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),Z2022,Z2842⟩,⟨⟨(R Z349 u69 69),Z3971,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1271 121),(R u108 Z2254 108),(R u57 Z3002 57)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4078,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1589,Z2394,Z3299⟩,⟨⟨Z797,(R Z4157 u124 124),Z797,Z797⟩,(R Z1839 u44 44),Z2643,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2053,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z411 1),Z3999,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R u27 Z1349 27) 28),(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z657,(R Z4097 u124 124),Z657,Z657⟩,(R Z1656 u94 94),Z2427,Z3328⟩,⟨(R u76 Z820 76),(R u101 Z1892 101),(R u114 Z2676 114),Z3707⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3908,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),(R u121 Z2100 121),(R u57 Z2918 57)⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,(R u21 Z1462 21),Z2346,(R Z3182 u64 64)⟩,⟨⟨Z702,Z4114,Z702,Z702⟩,(R Z1737 u50 50),(R u108 Z2467 108),Z3449⟩,⟨(R u114 Z929 114),(R u101 Z1935 101),(R u101 (R u85 Z2745 85) 101),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u101 Z1988 101),Z2814⟩,⟨⟨Z300,Z3957,Z300,Z300⟩,Z1223,(R Z2192 u44 44),(R u121 Z2943 121)⟩,⟨⟨(R u27 Z528 27),Z4065,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u27 Z1559 27),Z2379,Z3243⟩,⟨⟨Z772,(R Z4138 u124 124),Z772,Z772⟩,Z1799,Z2595,Z3569⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2029,Z2852⟩,⟨⟨Z370,Z3976,Z370,Z370⟩,Z1294,(R u108 (R u76 Z2264 76) 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4082,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R Z1605 u91 91),Z2406,Z3306⟩,⟨⟨Z806,Z4161,Z806,Z806⟩,(R Z1844 u44 44),Z2647,Z3653⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,(R u21 Z1131 21),Z2059,Z2900⟩,⟨⟨(R u65 Z440 65),(R Z4011 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u28 (R u27 Z1395 27) 28),Z2329,(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),Z4101,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u37 (R u1 Z1666 1) 37),Z2432,Z3339⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1898 101),(R u114 Z2685 114),Z3713⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z3915 u124 124),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1180,Z2112,(R u57 Z2922 57)⟩,⟨⟨(R u76 Z488 76),Z4032,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u85 Z1490 85),Z2358,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z719,Z4120,Z719,Z719⟩,(R u114 Z1755 114),Z2476,Z3470⟩,⟨(R u27 Z956 27),(R u101 Z1939 101),Z2768,Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,Z35,Z35⟩,(R Z1036 u92 92),(R u101 Z1998 101),Z2824⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,Z1228,(R u108 Z2197 108),(R u57 Z2949 57)⟩,⟨⟨(R u76 Z542 76),Z4069,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1569,Z2385,Z3260⟩,⟨⟨Z776,Z4149,Z776,Z776⟩,Z1810,Z2615,Z3598⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1083 21),Z2043,Z2859⟩,⟨⟨Z383,Z3980,Z383,Z383⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨⟨(R Z643 u5 5),Z4086,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1630 u64 64),Z2416,(R Z3316 u124 124)⟩,⟨⟨(R u76 Z810 76),(R Z4165 u124 124),(R u76 Z810 76),(R u76 Z810 76)⟩,(R u108 Z1855 108),Z2655,Z3661⟩⟩,⟨⟨⟨Z173,Z3898,Z173,Z173⟩,(R u21 Z1142 21),Z2064,Z2907⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 (R u27 Z1401 27) 28),Z2335,(R u121 Z3150 121)⟩,⟨⟨Z681,Z4105,Z681,Z681⟩,(R u101 (R u65 Z1692 65) 101),Z2450,Z3393⟩,⟨Z920,(R u37 Z1906 37),(R Z2698 u124 124),Z3719⟩⟩,⟨⟨⟨Z261,Z3943,Z261,Z261⟩,Z1201,(R Z2140 u44 44),(R u57 Z2926 57)⟩,⟨⟨Z495,Z4037,Z495,Z495⟩,Z1507,Z2365,Z3211⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,Z1765,(R Z2511 u50 50),Z3505⟩,⟨Z972,(R u37 Z1959 37),(R u114 Z2791 114),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u92 92),Z2011,Z2838⟩,⟨⟨Z335,Z3967,Z335,Z335⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2203 108),(R u57 Z2956 57)⟩,⟨⟨Z551,Z4074,Z551,Z551⟩,Z1582,Z2389,Z3292⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,Z1818,Z2624,Z3615⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),Z2047,Z2871⟩,⟨⟨Z404,Z3990,Z404,Z404⟩,(R u28 (R u27 Z1342 27) 28),(R u101 Z2304 101),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z648,Z4093,Z648,Z648⟩,Z1652,Z2421,Z3321⟩,⟨(R u76 Z815 76),(R u37 (R Z1888 u5 5) 37),Z2665,Z3668⟩⟩,⟨⟨⟨Z177,Z3904,Z177,Z177⟩,(R u85 Z1158 85),(R u57 Z2076 57),(R u57 Z2914 57)⟩,⟨⟨Z466,Z4023,Z466,Z466⟩,Z1447,Z2342,Z3178⟩,⟨⟨Z688,Z4110,Z688,Z688⟩,Z1712,(R Z2459 u64 64),Z3415⟩,⟨(R u114 Z924 114),(R u37 Z1915 37),(R u37 (R u21 Z2719 21) 37),Z3735⟩⟩,⟨⟨⟨Z288,Z3948,Z288,Z288⟩,Z1214,(R u108 Z2154 108),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z499 76),Z4041,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1517,Z2371,(R Z3232 u64 64)⟩,⟨⟨Z746,Z4129,Z746,Z746⟩,Z1774,(R u114 Z2583 114),Z3519⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1970 37),(R u114 Z2796 114),Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1021,(R u101 Z1985 101),Z2811⟩,⟨⟨(R Z295 u69 69),Z3954,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1220,Z2185,(R u121 Z2940 121)⟩,⟨⟨Z504,(R Z4047 u124 124),Z504,Z504⟩,Z1553,Z2376,Z3237⟩,⟨⟨Z762,Z4135,Z762,Z762⟩,Z1788,(R (R u114 Z2592 114) u122 122),Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1066 85),Z2025,Z2849⟩,⟨⟨(R Z350 u69 69),Z3972,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u121 Z1280 121),(R u108 (R u76 Z2256 76) 108),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4079,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,Z1595,Z2399,Z3300⟩,⟨⟨(R Z798 u12 12),Z4158,(R Z798 u12 12),(R Z798 u12 12)⟩,(R Z1840 u44 44),Z2644,Z3645⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1128 u94 94),Z2054,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4003,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u27 Z1353 27),(R u101 Z2320 101),(R u57 Z3117 57)⟩,⟨⟨Z660,(R Z4098 u124 124),Z660,Z660⟩,(R Z1657 u92 92),Z2428,Z3331⟩,⟨(R u76 Z822 76),(R u101 Z1894 101),(R u114 Z2677 114),Z3708⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3911,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u57 Z2919 57)⟩,⟨⟨(R Z480 u12 12),Z4029,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u21 Z1467 21),Z2347,(R Z3184 u64 64)⟩,⟨⟨Z706,Z4115,Z706,Z706⟩,(R u114 Z1750 114),(R u108 Z2472 108),Z3452⟩,⟨Z936,(R u101 Z1936 101),(R u101 (R u85 Z2746 85) 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1028,(R u101 Z1995 101),Z2815⟩,⟨⟨Z308,(R Z3958 u124 124),Z308,Z308⟩,Z1225,(R Z2193 u44 44),(R u121 Z2944 121)⟩,⟨⟨(R u27 Z531 27),Z4066,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u27 Z1560 27),Z2381,Z3247⟩,⟨⟨Z773,Z4139,Z773,Z773⟩,Z1801,Z2600,Z3570⟩⟩,⟨⟨⟨Z87,Z3862,Z87,Z87⟩,(R u21 Z1078 21),Z2030,Z2854⟩,⟨⟨Z376,Z3977,Z376,Z376⟩,(R u28 Z1300 28),(R u108 (R u76 Z2267 76) 108),(R u57 Z3013 57)⟩,⟨⟨Z618,Z4083,Z618,Z618⟩,Z1606,Z2408,Z3310⟩,⟨⟨Z807,(R Z4162 u124 124),Z807,Z807⟩,Z1845,Z2652,Z3654⟩⟩,⟨⟨⟨Z160,Z3886,Z160,Z160⟩,(R u21 Z1133 21),Z2061,Z2902⟩,⟨⟨(R u65 Z441 65),Z4013,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 (R u27 Z1396 27) 28),Z2330,(R u121 Z3138 121)⟩,⟨⟨Z671,Z4102,Z671,Z671⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3341⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1901 101),(R u114 Z2686 114),Z3715⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,Z1182,Z2117,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z489 76),Z4033,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u85 Z1493 85),Z2359,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z720 u94 94),(R Z4121 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,(R u114 Z1757 114),(R u108 Z2478 108),Z3475⟩,⟨Z959,(R u101 Z1940 101),(R Z2776 u50 50),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u92 92),(R u101 Z1999 101),Z2829⟩,⟨⟨Z332,Z3963,Z332,Z332⟩,Z1231,(R u108 Z2198 108),(R u57 Z2950 57)⟩,⟨⟨(R u76 Z543 76),Z4070,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u27 Z1570 27),Z2386,Z3261⟩,⟨⟨Z777,Z4150,Z777,Z777⟩,Z1811,Z2616,Z3604⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),Z2044,Z2860⟩,⟨⟨Z385,Z3981,Z385,Z385⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 Z2290 37),(R u121 Z3037 121)⟩,⟨⟨(R Z644 u5 5),Z4089,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1640,Z2417,Z3317⟩,⟨⟨Z811,(R Z4166 u124 124),Z811,Z811⟩,(R u108 Z1861 108),Z2656,Z3663⟩⟩,⟨⟨⟨Z174,Z3900,Z174,Z174⟩,(R u21 Z1144 21),(R u57 Z2067 57),Z2908⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 (R u27 Z1403 27) 28),Z2336,Z3158⟩,⟨⟨Z683,Z4107,Z683,Z683⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2456 u44 44) u64 64),Z3399⟩,⟨Z921,(R u37 Z1908 37),Z2700,Z3721⟩⟩,⟨⟨⟨Z284,Z3944,Z284,Z284⟩,Z1202,(R Z2141 u44 44),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z496 76),Z4038,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1510,Z2367,Z3225⟩,⟨⟨Z727,Z4126,Z727,Z727⟩,Z1770,(R u121 (R u114 Z2516 114) 121),Z3506⟩,⟨Z981,(R u37 Z1960 37),(R u114 Z2792 114),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2016,Z2839⟩,⟨⟨Z343,Z3968,Z343,Z343⟩,(R u57 Z1245 57),(R u108 Z2205 108),Z2999⟩,⟨⟨Z556,Z4075,Z556,Z556⟩,Z1583,Z2390,Z3293⟩,⟨⟨Z791,Z4154,Z791,Z791⟩,Z1819,Z2640,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),Z2050,(R Z2880 u64 64)⟩,⟨⟨Z405,Z3993,Z405,Z405⟩,(R u28 (R u27 Z1344 27) 28),(R u101 Z2307 101),Z3105⟩,⟨⟨Z650,Z4094,Z650,Z650⟩,(R (R Z1653 u92 92) u94 94),Z2424,Z3322⟩,⟨(R u76 Z816 76),(R u101 Z1889 101),Z2666,Z3670⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3905,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1159 85),(R u57 Z2080 57),(R u57 Z2915 57)⟩,⟨⟨Z469,Z4024,Z469,Z469⟩,(R u21 Z1449 21),Z2343,(R Z3179 u64 64)⟩,⟨⟨Z694,(R Z4111 u124 124),Z694,Z694⟩,Z1723,(R (R Z2460 u44 44) u64 64),Z3420⟩,⟨(R u114 Z925 114),(R u101 Z1932 101),(R u37 (R u21 Z2720 21) 37),Z3737⟩⟩,⟨⟨⟨Z289,Z3949,Z289,Z289⟩,Z1215,(R u108 Z2158 108),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z500 76),Z4043,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1518,Z2372,(R Z3233 u64 64)⟩,⟨⟨Z747,(R Z4130 u124 124),Z747,Z747⟩,Z1775,(R u114 Z2586 114),Z3521⟩,⟨Z989,(R u37 Z1971 37),(R u114 Z2797 114),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3817,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1022,(R u101 Z1986 101),Z2812⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,Z2188,(R u121 Z2941 121)⟩,⟨⟨Z510,Z4048,Z510,Z510⟩,(R u27 Z1554 27),Z2377,Z3239⟩,⟨⟨Z767,Z4136,Z767,Z767⟩,Z1791,(R (R u114 Z2593 114) u122 122),Z3563⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1068 85),Z2026,Z2850⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1282 u81 81) u91 91),(R u108 (R u76 Z2258 76) 108),(R u57 Z3010 57)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4080,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,Z1599,Z2401,Z3304⟩,⟨⟨(R u76 Z804 76),Z4159,(R u76 Z804 76),(R u76 Z804 76)⟩,(R Z1842 u44 44),Z2645,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2056,Z2894⟩,⟨⟨Z429,Z4006,Z429,Z429⟩,(R u27 Z1358 27),(R u101 Z2322 101),(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z4099,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1658 u92 92) u94 94),Z2429,Z3333⟩,⟨Z823,(R u101 Z1895 101),Z2680,Z3710⟩⟩,⟨⟨⟨Z183,Z3913,Z183,Z183⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R u57 Z2920 57)⟩,⟨⟨(R Z481 u12 12),Z4030,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u85 Z1487 85),Z2348,Z3198⟩,⟨⟨Z715,Z4117,Z715,Z715⟩,(R u114 Z1752 114),(R u108 Z2473 108),Z3458⟩,⟨(R u27 Z945 27),(R u101 Z1937 101),Z2753,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1031,(R u101 Z1996 101),Z2816⟩,⟨⟨Z309,Z3959,Z309,Z309⟩,Z1226,(R Z2194 u44 44),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u27 Z532 27),Z4067,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1563,Z2382,Z3258⟩,⟨⟨Z774,Z4140,Z774,Z774⟩,Z1808,Z2606,Z3578⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,(R u21 Z1080 21),Z2031,Z2855⟩,⟨⟨Z378,(R Z3978 u124 124),Z378,Z378⟩,Z1313,(R (R u108 Z2270 108) u124 124),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z619,Z4084,Z619,Z619⟩,(R u28 Z1618 28),Z2411,(R Z3311 u124 124)⟩,⟨⟨(R u76 Z808 76),Z4163,(R u76 Z808 76),(R u76 Z808 76)⟩,(R u108 Z1846 108),Z2653,Z3656⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3896,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1140 21),Z2062,Z2903⟩,⟨⟨(R u65 Z443 65),Z4015,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 (R u27 Z1398 27) 28),Z2332,(R u121 Z3143 121)⟩,⟨⟨Z674,Z4103,Z674,Z674⟩,(R u37 (R u1 Z1677 1) 37),Z2439,Z3352⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R u114 Z2689 114),Z3716⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3940,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1189,(R Z2138 u44 44),(R u57 Z2924 57)⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,(R Z1496 u94 94),Z2361,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z721 u94 94),Z4122,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u114 Z1758 114),Z2485,Z3491⟩,⟨Z968,(R u101 Z1941 101),(R Z2778 u50 50),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1039 u92 92),(R u101 Z2000 101),Z2832⟩,⟨⟨Z333,Z3964,Z333,Z333⟩,Z1232,(R u108 Z2201 108),(R u57 Z2952 57)⟩,⟨⟨(R u76 Z545 76),Z4072,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u27 Z1571 27),Z2387,Z3262⟩,⟨⟨Z781,(R Z4151 u124 124),Z781,Z781⟩,Z1813,Z2618,Z3613⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1086 21),Z2045,Z2862⟩,⟨⟨Z400,Z3983,Z400,Z400⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2296 37),(R u121 Z3039 121)⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,Z1641,Z2418,Z3318⟩,⟨⟨Z813,Z4167,Z813,Z813⟩,Z1867,Z2657,Z3665⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3901,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1156 85),(R u57 Z2070 57),Z2910⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,(R u28 Z1407 28),Z2340,Z3167⟩,⟨⟨Z685,Z4108,Z685,Z685⟩,(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3410⟩,⟨(R u114 Z922 114),(R u37 Z1910 37),(R u37 (R u21 Z2710 21) 37),Z3722⟩⟩,⟨⟨⟨Z285,Z3946,Z285,Z285⟩,Z1203,(R Z2143 u44 44),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z497 76),Z4039,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1513,Z2368,Z3228⟩,⟨⟨Z731,Z4127,Z731,Z731⟩,Z1771,(R u114 Z2574 114),Z3515⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1961 37),Z2793,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3835,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),Z2017,Z2840⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,(R u57 (R u27 Z1251 27) 57),Z2222,(R u57 Z3000 57)⟩,⟨⟨(R Z564 u91 91),(R Z4076 u124 124),(R Z564 u91 91),(R Z564 u91 91)⟩,Z1587,Z2391,Z3294⟩,⟨⟨Z792,Z4155,Z792,Z792⟩,Z1824,Z2641,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),Z2051,(R Z2881 u64 64)⟩,⟨⟨Z406,Z3995,Z406,Z406⟩,(R u28 (R u27 Z1346 27) 28),(R u101 Z2310 101),(R u57 Z3106 57)⟩,⟨⟨Z654,Z4095,Z654,Z654⟩,(R (R Z1654 u92 92) u94 94),Z2425,Z3325⟩,⟨Z817,(R u101 Z1890 101),Z2667,Z3680⟩⟩,⟨⟨⟨Z179,Z3906,Z179,Z179⟩,(R u85 Z1166 85),(R u121 Z2093 121),(R u57 Z2916 57)⟩,⟨⟨Z477,Z4025,Z477,Z477⟩,(R u21 Z1452 21),Z2344,(R Z3180 u64 64)⟩,⟨⟨Z697,Z4112,Z697,Z697⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3446⟩,⟨Z926,(R u101 Z1933 101),(R u101 (R u85 Z2736 85) 101),Z3739⟩⟩,⟨⟨⟨Z290,Z3950,Z290,Z290⟩,Z1216,(R Z2168 u122 122),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z501 76),Z4044,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1519,Z2373,(R Z3234 u64 64)⟩,⟨⟨Z749,Z4131,Z749,Z749⟩,Z1782,(R (R u114 Z2588 114) u122 122),Z3524⟩,⟨Z1012,(R u37 Z1972 37),Z2799,Z3789⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
