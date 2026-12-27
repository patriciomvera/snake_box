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
private def s2595841 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 774704907479523460) (lf 98967321215016) (lf 774704907479523460) (lf 774704907479523460)) (lf 12148170917) (lf 1761481) (lf 2056315)) (node (node (lf 10671546515) (lf 123158724870216) (lf 10671546515) (lf 10671546515)) (lf 140200551866527) (lf 140202833862875) (lf 3416479)) (node (lf 53330676293649) (lf 114912455614661) (lf 66527500755017) (lf 3539285))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 132506252353681) (lf 9445818463007429755056)) (node (node (lf 927837191354310790) (lf 12080144436) (lf 927837191354310790) (lf 927837191354310790)) (lf 991273) (lf 9224371956933029675162) (lf 1711436586065756252)) (node (node (lf 32437673631771) (lf 123159664394326) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 53332690051105) (lf 3227941)) (node (lf 123708011454621) (lf 1695939) (lf 1080992019110232232) (lf 3195235))) (node (node (node (lf 13355901063) (lf 10469965852) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 14430134419) (lf 2056439)) (node (node (lf 82814444134824463330082835) (lf 116561118134336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16980074677) (lf 68725718556701) (lf 115457101795695841518534718)) (node (node (lf 10478164982626875818004) (lf 15436021862) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 14295801989) (lf 13060772241828601151522) (lf 3522869)) (node (lf 12148056197) (lf 14027432077) (lf 16980517101) (lf 3342703))) (node (node (node (lf 13490004101) (lf 138549069316126) (lf 13490004101) (lf 13490004101)) (lf 106114751733905) (lf 47834326425623) (lf 7852433461)) (node (node (lf 12147925139) (lf 15033172035) (lf 12147925139) (lf 12147925139)) (lf 4362592315) (lf 1826911) (lf 141304224686305)) (node (node (lf 7010483411371519295630) (lf 139654889193596) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 127007486173319) (lf 108203214782563847118798918) (lf 3408201)) (node (lf 92919941079177) (lf 14027448519) (lf 110620845065368920025317422) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (lf 7315234829) (lf 123709085573321) (lf 13577312605488510992464)) (node (node (lf 1171471) (lf 109962437656616) (lf 1171471) (lf 1171471)) (lf 417815) (lf 123159665344712) (lf 8523833435)) (node (node (lf 14429642887) (lf 131954818023496) (lf 14429642887) (lf 14429642887)) (lf 1581121) (lf 123710025097375) (lf 3383707)) (node (lf 106113677910173) (lf 14027399365) (lf 66528037642281) (lf 3473751))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 12819243183) (lf 8855446076609906933904) (lf 958547)) (node (node (lf 82209907429036952849072136) (lf 117659824472116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8254873627) (lf 53332555816989) (lf 17249050861)) (node (node (lf 102815008792731) (lf 138552827412566) (lf 102815008792731) (lf 102815008792731)) (lf 1728707) (lf 12986944728738600452128) (lf 3408169)) (node (lf 303139) (lf 1925339) (lf 876643) (lf 3359079))) (node (node (node (lf 40133315338245) (lf 98966650126366) (lf 40133315338245) (lf 40133315338245)) (lf 106114751783081) (lf 12544308438262509879364) (lf 2056419)) (node (node (lf 14161240211) (lf 12885778496) (lf 14161240211) (lf 14161240211)) (lf 16980123829) (lf 139103053766869) (lf 9445881521099734106334)) (node (node (lf 10537361557) (lf 16108052592) (lf 10537361557) (lf 10537361557)) (lf 56630151028807) (lf 15637979301) (lf 3522871)) (node (lf 6912598055) (lf 14832738445) (lf 16980484301) (lf 3457393))) (node (node (node (lf 110512261177481) (lf 12885426211) (lf 110512261177481) (lf 110512261177481)) (lf 8855234388183685070992) (lf 12618104422856248672278) (lf 8121147479)) (node (node (lf 12147990677) (lf 1925187) (lf 12147990677) (lf 12147990677)) (lf 8523358271) (lf 53332690001999) (lf 1157564759124345056)) (node (lf 8191210140627843072142) (lf 8486430125394151096454) (lf 131407277777063) (lf 3162443)) (node (lf 1044931881915957412) (lf 14966972615) (lf 132507192058031) (lf 3391869)))) (node (node (node (node (lf 1089541) (lf 116557896908816) (lf 1089541) (lf 1089541)) (lf 1417381) (lf 132505178595473) (lf 132507192107185)) (node (node (lf 96216999387271) (lf 126455112319016) (lf 96216999387271) (lf 96216999387271)) (lf 4228276247) (lf 8255135771) (lf 17114816731)) (node (node (lf 1319063) (lf 117661971955796) (lf 1319063) (lf 1319063)) (lf 17248559295) (lf 140202699612319) (lf 3522835)) (node (lf 15100813471) (lf 15638012041) (lf 15638257865) (lf 3318163))) (node (node (node (lf 9597689991) (lf 109961632350236) (lf 9597689991) (lf 9597689991)) (lf 11745419407) (lf 6107603027) (lf 974899)) (node (node (lf 6493974569610265067656) (lf 15772057652) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 2056379) (lf 53332555767885) (lf 2089087)) (node (node (lf 120407194820755) (lf 15772418144) (lf 120407194820755) (lf 120407194820755)) (lf 46734143692805) (lf 1585320401323032608) (lf 3244331)) (node (lf 10773096719422698307588) (lf 7315529805) (lf 1925347) (lf 3506535))) (node (node (node (lf 92918464454791) (lf 109961766567966) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607919) (lf 12544308438262509764628) (lf 1859763)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 12148121757) (lf 139103322218653) (lf 9445881518900173848766)) (node (node (lf 14832345229) (lf 16913358972) (lf 14832345229) (lf 14832345229)) (lf 56630687948871) (lf 129757540286628) (lf 3408193)) (node (lf 127005338443943) (lf 5436465223) (lf 1957999) (lf 3391859))) (node (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 3557187603) (lf 16577716439) (lf 1040503)) (node (node (lf 14295670933) (lf 983107) (lf 14295670933) (lf 14295670933)) (lf 4228243487) (lf 53332689936415) (lf 3187075)) (node (lf 35736342749213) (lf 57729796874311) (lf 8781695141208057757862) (lf 3293515)) (node (lf 10994736881380318609442) (lf 16040714383) (lf 140203773452495) (lf 3539325)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15771762704) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906218125) (lf 123709085556881) (lf 9445818464107210014896)) (node (node (lf 96217938911367) (lf 11275272232) (lf 96217938911367) (lf 96217938911367)) (lf 434217) (lf 14832853147) (lf 2072701)) (node (node (lf 1319049) (lf 131955623329876) (lf 1319049) (lf 1319049)) (lf 1153027620231053472) (lf 140202699514015) (lf 3391773)) (node (lf 12953329821) (lf 1695949) (lf 16175145161) (lf 3473761))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 14430150867) (lf 811091)) (node (node (lf 7674638256168252850312) (lf 139650057355316) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953542837) (lf 53332555702301) (lf 14093884496544902529086)) (node (node (lf 981886983818403986) (lf 139653010145376) (lf 981886983818403986) (lf 981886983818403986)) (lf 14295834821) (lf 141302345474257) (lf 3211569)) (node (lf 99517145063557) (lf 7315496973) (lf 68727060930605) (lf 3211631))) (node (node (node (lf 110512261111943) (lf 126454441230366) (lf 110512261111943) (lf 110512261111943)) (lf 132503030833321) (lf 14295802005) (lf 8121131093)) (node (node (lf 10182836931262867980292) (lf 14227767363) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1135012671697354924) (lf 8265136760400524181660) (lf 141304359002305)) (node (node (lf 52231030448159) (lf 138554572243056) (lf 52231030448159) (lf 52231030448159)) (lf 127007486189767) (lf 61029942616135) (lf 3227973)) (node (lf 126455515504774) (lf 5302181903) (lf 69826572574799) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 16107044899) (lf 112710479126669) (lf 112710479126669)) (lf 12148170899) (lf 15101255893) (lf 17114783975)) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (lf 140200686117051) (lf 69825364418639) (lf 3293443)) (node (lf 53330676293663) (lf 12101424440460528091144) (lf 1908841) (lf 3391829)) (node (lf 1532079) (lf 62128917192783) (lf 8855513644349823500462) (lf 3441023))))) (node (node (node (node (node (lf 1106053) (lf 86871082516496) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 918828891648401540) (lf 105564391079976) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148056213) (lf 1843413) (lf 8523849851)) (node (node (lf 14429642899) (lf 126457259802696) (lf 14429642899) (lf 14429642899)) (lf 140200551768223) (lf 123710025195679) (lf 3449251)) (node (lf 10625756950164884652048) (lf 13490512069) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 13221601413) (lf 86871887822876) (lf 13221601413) (lf 13221601413)) (lf 7449468967) (lf 8855446076609906966728) (lf 974965)) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (lf 8120705077) (lf 1810525) (lf 1711436586065690716)) (node (node (lf 50029859676187) (lf 15772336214) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 53332689952801) (lf 3211559)) (node (lf 12953329809) (lf 1794255) (lf 1925227) (lf 3228003))) (node (node (node (lf 13356032135) (lf 138548935098396) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 14698569875) (lf 2023651)) (node (node (lf 10403094675) (lf 117660629778496) (lf 10403094675) (lf 10403094675)) (lf 16980074653) (lf 123709890978005) (lf 141304358985967)) (node (node (lf 10478164982626875768844) (lf 138553901154406) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 7822338331541218279556) (lf 1892579) (lf 3359031)) (node (lf 810742502202318980) (lf 15906480325) (lf 16175177933) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 139648580960286) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 52232641372183) (lf 2023543)) (node (node (lf 14295408787) (lf 15033983072) (lf 14295408787) (lf 14295408787)) (lf 35738356244511) (lf 53332690034775) (lf 141304224686273)) (node (lf 8191075032088930599054) (lf 127008023044231) (lf 108203214782563847118798886) (lf 3424585)) (node (lf 128104984289447) (lf 14966989007) (lf 110621361574202983892762670) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 132505178595529) (lf 13577312605488510992432)) (node (node (lf 25840603766799) (lf 116559507521576) (lf 25840603766799) (lf 25840603766799)) (lf 516135) (lf 1794139) (lf 8523833403)) (node (node (lf 118208171532435) (lf 13422755912) (lf 118208171532435) (lf 118208171532435)) (lf 1441187619047604256) (lf 140202833862815) (lf 3211529)) (node (lf 123705863954589) (lf 13490495625) (lf 62129453998121) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 105563585773596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 8855446076609772716176) (lf 958515)) (node (node (lf 82209907429036952849055752) (lf 123157382692916) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1564859) (lf 68725718605909) (lf 17249050845)) (node (node (lf 120407194837147) (lf 139652339056726) (lf 120407194837147) (lf 120407194837147)) (lf 1859779) (lf 1585320401457348640) (lf 3506473)) (node (lf 319523) (lf 1053962173398220994) (lf 1007723) (lf 3408231))) (node (node (node (lf 40134926016521) (lf 105563719991326) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 12544200348022960848916) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 15772155968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953428125) (lf 121510733455517) (lf 9445881521099734106302)) (node (node (lf 121506572230797) (lf 983147) (lf 121506572230797) (lf 121506572230797)) (lf 56630687899719) (lf 129757943185604) (lf 3227961)) (node (lf 6912532487) (lf 15906480269) (lf 16980484269) (lf 3482023))) (node (node (node (lf 13490266249) (lf 1597475) (lf 13490266249) (lf 13490266249)) (lf 8855301943827497320592) (lf 12618104419007622332438) (lf 991351)) (node (node (lf 14295474325) (lf 1597547) (lf 14295474325) (lf 14295474325)) (lf 69823350956063) (lf 69825498701911) (lf 1157564759124345024)) (node (lf 8191210140077751713934) (lf 1646665) (lf 135805189808295) (lf 3195211)) (node (lf 1044928033423917192) (lf 16040714439) (lf 140203907735759) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 132505178579145) (lf 132507191877809)) (node (node (lf 113809185431687) (lf 11275165736) (lf 113809185431687) (lf 113809185431687)) (lf 4228177943) (lf 14967087323) (lf 17114816699)) (node (node (lf 1237129) (lf 123159530176596) (lf 1237129) (lf 1237129)) (lf 12953460897) (lf 140202699579599) (lf 3178773)) (node (lf 106113677910161) (lf 8560226109437932765320) (lf 15638257833) (lf 3375457))) (node (node (node (lf 10134560903) (lf 116558702215196) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 5704933395) (lf 1007715)) (node (node (lf 7674566190327676371080) (lf 131953475846196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819325083) (lf 68725987057749) (lf 69827243663455)) (node (node (lf 120409073901723) (lf 131956428636256) (lf 120409073901723) (lf 120409073901723)) (lf 11953832472922519257092) (lf 17248821471) (lf 3309867)) (node (lf 99517413531813) (lf 6241755205) (lf 2056427) (lf 3178861))) (node (node (node (lf 110510650499207) (lf 116558836432926) (lf 110510650499207) (lf 110510650499207)) (lf 132503030849681) (lf 14295916741) (lf 1728691)) (node (node (lf 46731190509573) (lf 139650862661696) (lf 46731190509573) (lf 46731190509573)) (lf 16980025517) (lf 139103053717709) (lf 9408965512754617893054)) (node (node (lf 8117288054694580748428) (lf 17046683755) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 47834057990151) (lf 129757942939812) (lf 3522881)) (node (lf 127004935774343) (lf 6376005711) (lf 69826572574823) (lf 3252619))) (node (node (node (lf 42333143965709) (lf 15033172003) (lf 42333143965709) (lf 42333143965709)) (lf 483379) (lf 14967038103) (lf 7986798679)) (node (node (lf 117110136348821) (lf 1597560) (lf 117110136348821) (lf 117110136348821)) (lf 8523341871) (lf 69825498701855) (lf 3195139)) (node (lf 53328528793629) (lf 57729259986953) (lf 9076843046387410583718) (lf 3342667)) (node (lf 1433773) (lf 1712209) (lf 140203773452463) (lf 3359103)))) (node (node (node (node (lf 9463472261) (lf 131951059927056) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 132505178579089) (lf 8892402629997261095088)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (lf 991285) (lf 16846151899) (lf 68727329366109)) (node (node (lf 87970997764232) (lf 14228062292) (lf 87970997764232) (lf 87970997764232)) (lf 1597507) (lf 9371954918371161194702) (lf 3522845)) (node (lf 15100813469) (lf 1679555) (lf 16175145129) (lf 3490145))) (node (node (node (lf 11208351879) (lf 10469859356) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 14698586323) (lf 811059)) (node (node (lf 7674638256168252833928) (lf 12885450816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953542813) (lf 68725987057693) (lf 14093884496544902398014)) (node (node (lf 981886983952621714) (lf 15435915366) (lf 981886983952621714) (lf 981886983952621714)) (lf 13490495621) (lf 17248821457) (lf 3375413)) (node (lf 12148088997) (lf 14027432133) (lf 68726792233005) (lf 3244399))) (node (node (node (lf 9731907717) (lf 15771877406) (lf 9731907717) (lf 9731907717)) (lf 106114751766673) (lf 990909030104334484) (lf 8121131061)) (node (node (lf 10182981046450943836164) (lf 14228676692) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1135012671697289372) (lf 9298167940976811344028) (lf 141304358904033)) (node (node (lf 86441664369572614550798358) (lf 139654083887216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 127008023060679) (lf 61029808365639) (lf 3227975)) (node (lf 1384489) (lf 7449862223) (lf 69826572574767) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 983075) (lf 112711552868493) (lf 112711552868493)) (lf 12550824083) (lf 1761493) (lf 17114783959)) (node (node (lf 5838659603) (lf 17047249022) (lf 5838659603) (lf 5838659603)) (lf 106115691307167) (lf 52232641437727) (lf 3326211)) (node (lf 35736342732817) (lf 12101532526851584983048) (lf 66528037642343) (lf 3424597)) (node (lf 1925295) (lf 53331750395977) (lf 9372026984762365821102) (lf 3473791))))) (node (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 3020201997) (lf 62127843385361) (lf 62129856913489)) (node (node (lf 918828892453732493) (lf 11274838056) (lf 918828892453732493) (lf 918828892453732493)) (lf 99517749035156) (lf 1745097) (lf 8389615707)) (node (node (lf 10671546503) (lf 13422649416) (lf 10671546503) (lf 10671546503)) (lf 864796144299262110) (lf 140202833862871) (lf 3514795)) (node (lf 10805829789) (lf 15638012103) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 11074183301) (lf 10469269532) (lf 11074183301) (lf 11074183301)) (lf 7449600047) (lf 8265082710607389065360) (lf 1007733)) (node (node (lf 26940249612297) (lf 109963242962996) (lf 26940249612297) (lf 26940249612297)) (lf 8120606761) (lf 53332555817045) (lf 14020088513050675347548)) (node (node (lf 10404369013426501148690) (lf 131955757547606) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1614019) (lf 53332555735073) (lf 3227943)) (node (lf 15101075617) (lf 1925327) (lf 893035) (lf 3309923))) (node (node (node (lf 7305658333200028598407) (lf 139648446742556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 1744981) (lf 2023635)) (node (node (lf 10403111059) (lf 123158187999296) (lf 10403111059) (lf 10403111059)) (lf 12953493677) (lf 139103322218715) (lf 141304358985951)) (node (node (lf 88521223397525) (lf 139653412798566) (lf 88521223397525) (lf 88521223397525)) (lf 1630279) (lf 15638225061) (lf 3408183)) (node (lf 1368103) (lf 13758931085) (lf 16175177901) (lf 3408241))) (node (node (node (lf 11342585993) (lf 11274616867) (lf 11342585993) (lf 11342585993)) (lf 132503030800529) (lf 12618104422856248672326) (lf 8523817079)) (node (node (lf 117110136283283) (lf 15435874371) (lf 117110136283283) (lf 117110136283283)) (lf 4362592303) (lf 69825498701915) (lf 141304224555201)) (node (lf 8191210140627843104918) (lf 8486466157489772093634) (lf 108203214755541699262988326) (lf 3457353)) (node (lf 128104447385737) (lf 16040730831) (lf 140203907735783) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 13087408144) (lf 1597587) (lf 1597587)) (lf 1450157) (lf 132506252353743) (lf 13577312605488242360368)) (node (node (lf 43432789811215) (lf 117659019165736) (lf 43432789811215) (lf 43432789811215)) (lf 516119) (lf 6376104027) (lf 17114833147)) (node (node (lf 963857191810515078) (lf 138551887888456) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953575601) (lf 140202699612375) (lf 3408145)) (node (lf 10805829777) (lf 15638077641) (lf 66527500509225) (lf 3539287))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 1728595) (lf 1007735)) (node (node (lf 114908697059469) (lf 126455917625396) (lf 114908697059469) (lf 114908697059469)) (lf 1532083) (lf 51133398294557) (lf 16980484317)) (node (node (lf 102814874558611) (lf 126458870415456) (lf 102814874558611) (lf 102814874558611)) (lf 1613893) (lf 12986944728738600452128) (lf 3162411)) (node (lf 811043) (lf 1679437) (lf 1941739) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 10603749406) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030849705) (lf 12544308438262509879316) (lf 2056371)) (node (node (lf 1220629) (lf 131954281152576) (lf 1220629) (lf 1220629)) (lf 16980123821) (lf 139103053766813) (lf 9445881521099733975230)) (node (node (lf 14832345243) (lf 1925240) (lf 14832345243) (lf 14832345243)) (lf 47833655336967) (lf 129757943185572) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 8707854109071898083468) (lf 15906480301) (lf 3506545))) (node (node (node (lf 7379454313395251101828) (lf 13422362659) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466419) (lf 12618104422856248573974) (lf 8523800679)) (node (node (lf 12147925125) (lf 16107044931) (lf 12147925125) (lf 12147925125)) (lf 4228341791) (lf 53332690001951) (lf 1157563658807279808)) (node (lf 1318945) (lf 44535120453701) (lf 9076870068535266394310) (lf 3244363)) (node (lf 1044931881915957384) (lf 13893165199) (lf 140203907735727) (lf 3441021)))) (node (node (node (node (lf 4630683653) (lf 123154966773776) (lf 4630683653) (lf 4630683653)) (lf 1417357) (lf 114912724066449) (lf 141303419314385)) (node (node (lf 96217938927759) (lf 15771959336) (lf 96217938927759) (lf 96217938927759)) (lf 11437512784544167936022) (lf 14832853203) (lf 16846119099)) (node (node (lf 1319061) (lf 126458065109076) (lf 1319061) (lf 1319061)) (lf 17248559281) (lf 122609976598687) (lf 3326229)) (node (lf 123708011454623) (lf 647245) (lf 132506789404841) (lf 3408225))) (node (node (node (lf 11208302727) (lf 117658213859356) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 6107619411) (lf 1007699)) (node (node (lf 7674638247921714299016) (lf 12080578612) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824091) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 837756402579759250) (lf 15033368672) (lf 837756402579759250) (lf 837756402579759250)) (lf 11953868503918561476612) (lf 15101305041) (lf 3326251)) (node (lf 95119098552453) (lf 7315497029) (lf 1941613) (lf 3309933))) (node (node (node (lf 11342520455) (lf 117658348077086) (lf 11342520455) (lf 11342520455)) (lf 106114751766697) (lf 14295916693) (lf 1126035161941164210)) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (lf 16980025501) (lf 121510330736797) (lf 141304359002353)) (node (node (lf 1302559) (lf 17047576702) (lf 1302559) (lf 1302559)) (lf 56630687883271) (lf 1892455) (lf 3547567)) (node (lf 127005338427527) (lf 6375989319) (lf 62129856897103) (lf 3375481))) (node (node (node (lf 86321394720901) (lf 15435874339) (lf 86321394720901) (lf 86321394720901)) (lf 417811) (lf 14430036119) (lf 974951)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (lf 8523341855) (lf 69825364451415) (lf 3227907)) (node (lf 35736342749201) (lf 57729796874309) (lf 9076870068535266164902) (lf 3359055)) (node (lf 1532077) (lf 53331750412361) (lf 131407143362735) (lf 3383707)))) (node (node (node (node (lf 13221568645) (lf 9664659472) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 113811198828687) (lf 139649252048936) (lf 113811198828687) (lf 113811198828687)) (lf 532521) (lf 14967070875) (lf 14020088513050675347548)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 565315) (lf 8265145767599913156766) (lf 3522847)) (node (lf 106113677893777) (lf 1794253) (lf 15638012073) (lf 3514795))) (node (node (node (lf 13355835527) (lf 15771861020) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 14295916691) (lf 679987)) (node (node (lf 1204243) (lf 13087801408) (lf 1204243) (lf 1204243)) (lf 16980123835) (lf 68725718556749) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 15772467302) (lf 1286173) (lf 1286173)) (lf 14295867589) (lf 9445746397716005126304) (lf 3424565)) (node (lf 11342749829) (lf 14832771277) (lf 13429734148749316948012) (lf 3285391))) (node (node (node (lf 92918464454789) (lf 131951999451166) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607917) (lf 1761367) (lf 8389566549)) (node (node (lf 10182981059645553156114) (lf 14362001475) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1135009372759752860) (lf 9298167940976811278492) (lf 141304358904001)) (node (node (lf 86441664369572614550765582) (lf 16912449656) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 127007083520135) (lf 61029808365607) (lf 3342663)) (node (lf 89464347790445215167578120) (lf 7449731087) (lf 69826438291535) (lf 3473785))) (node (node (node (lf 95118293049477) (lf 16912449571) (lf 95118293049477) (lf 95118293049477)) (lf 1482805) (lf 15101255881) (lf 16577781975)) (node (node (lf 5838725143) (lf 116561655005256) (lf 5838725143) (lf 5838725143)) (lf 140200686117039) (lf 69825364418591) (lf 3350935)) (node (lf 53328528777233) (lf 12101532530700077023240) (lf 62129454243913) (lf 3473749)) (node (lf 1925307) (lf 62128917192781) (lf 1974385) (lf 3506559))))) (node (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 62128917192721) (lf 62129722695761)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 417831) (lf 1843401) (lf 8389615675)) (node (node (lf 14429708439) (lf 15772221512) (lf 14429708439) (lf 14429708439)) (lf 1144019321196232862) (lf 140202833862863) (lf 3547567)) (node (lf 88521357631633) (lf 13490512009) (lf 66528037642313) (lf 3424599))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 11879702695) (lf 8855446076609906966672) (lf 958563)) (node (node (lf 82209907429028706310520840) (lf 116560312827956) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1405189058732654632) (lf 68725987057755) (lf 1711436585663037532)) (node (node (lf 87421711769747) (lf 14362280022) (lf 87421711769747) (lf 87421711769747)) (lf 1630403) (lf 1585320401457348688) (lf 3309863)) (node (lf 123708011454609) (lf 1794243) (lf 909419) (lf 3342691))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 51132995510293) (lf 2023603)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 12953493661) (lf 123709890977949) (lf 141304358953199)) (node (node (lf 10805813403) (lf 16107044971) (lf 10805813403) (lf 10805813403)) (lf 47834058006599) (lf 15906709669) (lf 3506487)) (node (lf 6912548903) (lf 15906611405) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 13490069641) (lf 12080021539) (lf 13490069641) (lf 13490069641)) (lf 132504104607889) (lf 12617996332616565440534) (lf 8121147495)) (node (node (lf 10537312389) (lf 15436636262) (lf 10537312389) (lf 10537312389)) (lf 4362592287) (lf 53332690034719) (lf 141303419248833)) (node (lf 8191210140627843104910) (lf 7896134315035445444742) (lf 108203214782563847118569510) (lf 3490121)) (node (lf 792726454291169416) (lf 14027448463) (lf 132507192058063) (lf 3375485)))) (node (node (node (node (lf 106662426886276) (lf 109960827043856) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 123709085573265) (lf 13577312604388730732592)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 319511) (lf 8255168603) (lf 16980599003)) (node (node (lf 1237141) (lf 139651399532616) (lf 1237141) (lf 1237141)) (lf 12953575585) (lf 122610245099679) (lf 3522833)) (node (lf 12953329823) (lf 14027399305) (lf 16175145191) (lf 3211615))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 5839167571) (lf 974931)) (node (node (lf 97316511015049) (lf 12080472116) (lf 97316511015049) (lf 97316511015049)) (lf 1532059) (lf 68725718605853) (lf 1153060609606910172)) (node (node (lf 102815008776339) (lf 15033262176) (lf 102815008776339) (lf 102815008776339)) (lf 46734412161093) (lf 1585320401457250336) (lf 3195179)) (node (lf 1351717) (lf 6241787981) (lf 1958123) (lf 3457383))) (node (node (node (lf 9731907719) (lf 13087522846) (lf 9731907719) (lf 9731907719)) (lf 106114751783057) (lf 12544308434414017740820) (lf 1859795)) (node (node (lf 46731190509587) (lf 12885884992) (lf 46731190509587) (lf 46731190509587)) (lf 16980123805) (lf 139103322218701) (lf 9445881521099197104318)) (node (node (lf 10805813389) (lf 16912449643) (lf 10805813389) (lf 10805813389)) (lf 56629748359175) (lf 127558517031076) (lf 3375425)) (node (lf 96218610196615) (lf 1695823) (lf 9298240007368015970476) (lf 3359091))) (node (node (node (lf 15944059559941) (lf 14227767331) (lf 15944059559941) (lf 15944059559941)) (lf 434227) (lf 14967038151) (lf 8523800663)) (node (node (lf 14295408773) (lf 16107724912) (lf 14295408773) (lf 14295408773)) (lf 8523341883) (lf 69825498701903) (lf 3162371)) (node (lf 18144022470673) (lf 57729259987013) (lf 9076870068535266394278) (lf 3260747)) (node (lf 1044931881915941000) (lf 16040845519) (lf 132507191861423) (lf 3506557)))) (node (node (node (node (lf 4630814725) (lf 126453501706256) (lf 4630814725) (lf 4630814725)) (lf 1941677) (lf 132506252353741) (lf 9445818464107210014928)) (node (node (lf 113810124972175) (lf 131952670539816) (lf 113810124972175) (lf 113810124972175)) (lf 532533) (lf 16846135515) (lf 9372081034554964132026)) (node (node (lf 1220745) (lf 15772319828) (lf 1220745) (lf 1220745)) (lf 17248559265) (lf 140202699579551) (lf 3277083)) (node (lf 10805813393) (lf 12175328519692063703106) (lf 128108608430249) (lf 3440993))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 5839151123) (lf 1007667)) (node (node (lf 7674638256168252850316) (lf 138550545711156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16845856923) (lf 68725987057741) (lf 14093884496544902529118)) (node (node (lf 981886983952629915) (lf 138553498501216) (lf 981886983952629915) (lf 981886983952629915)) (lf 13758963909) (lf 17248821469) (lf 3178801)) (node (lf 11611218085) (lf 5167947789) (lf 68727060930637) (lf 3342701))) (node (node (node (lf 13490004103) (lf 123155906297886) (lf 13490004103) (lf 13490004103)) (lf 97318390276241) (lf 14832804037) (lf 8389599349)) (node (node (lf 46732801122309) (lf 13423370312) (lf 46732801122309) (lf 46732801122309)) (lf 16979959965) (lf 9298167940976811344076) (lf 141304359002337)) (node (node (lf 52229017165847) (lf 16107110512) (lf 52229017165847) (lf 52229017165847)) (lf 98531217785703672605851654) (lf 61029942616163) (lf 3178821)) (node (lf 95668787273862) (lf 7449731143) (lf 62129856897071) (lf 3408249))) (node (node (node (lf 95118293082253) (lf 1925155) (lf 95118293082253) (lf 95118293082253)) (lf 12550840499) (lf 9076798001593970114710) (lf 974935)) (node (node (lf 7822230220957683957892) (lf 16913031292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115691405471) (lf 52232909938719) (lf 3252619)) (node (lf 53328528793617) (lf 12101532530700077023300) (lf 9076870067985174806694) (lf 3375445)) (node (lf 1925293) (lf 62127843434569) (lf 140203773255855) (lf 3408255)))) (node (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 132505178546321) (lf 9445818464106941382832)) (node (node (lf 927837190414786694) (lf 105565196386356) (lf 927837190414786694) (lf 927837190414786694)) (lf 991297) (lf 14698569883) (lf 1711436586065756268)) (node (node (lf 17044376608787) (lf 139652204838996) (lf 17044376608787) (lf 17044376608787)) (lf 581699) (lf 1843297) (lf 3326241)) (node (lf 123705863938193) (lf 1925325) (lf 132506789159081) (lf 3539297))) (node (node (node (lf 11208417415) (lf 131951865233436) (lf 11208417415) (lf 11208417415)) (lf 62126769446959) (lf 14698602707) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 109964048269376) (lf 1543675923) (lf 1543675923)) (lf 12550840477) (lf 51132995575837) (lf 14093884494345342271550)) (node (node (lf 18143888187405) (lf 131956831289446) (lf 18143888187405) (lf 18143888187405)) (lf 13758931077) (lf 1859683) (lf 3506485)) (node (lf 12148121765) (lf 15906513101) (lf 13429788191944845393964) (lf 3309935))) (node (node (node (lf 11342520453) (lf 10604183582) (lf 11342520453) (lf 11342520453)) (lf 132503030833297) (lf 52232641470535) (lf 8389566517)) (node (node (lf 10537312403) (lf 14362894422) (lf 10537312403) (lf 10537312403)) (lf 1564735) (lf 9298167940976408625308) (lf 141304358772929)) (node (node (lf 87421577519247) (lf 17046683768) (lf 87421577519247) (lf 87421577519247)) (lf 127008023109831) (lf 61029808136231) (lf 3375433)) (node (lf 97318121824421) (lf 100949364644900102929432590) (lf 69826438291503) (lf 3506553))) (node (node (node (lf 112710479093893) (lf 17046683683) (lf 112710479093893) (lf 112710479093893)) (lf 11363716796102272647188) (lf 1843415) (lf 1693419988264583272)) (node (node (lf 5838659591) (lf 117661166649416) (lf 5838659591) (lf 5838659591)) (lf 140200686117023) (lf 105785658228184424664121374) (lf 3375365)) (node (lf 53330676293661) (lf 12101532530700077006856) (lf 62129454243881) (lf 3490133)) (node (lf 128655344124076) (lf 53331750395921) (lf 62129856946281) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11924b1c38d0845 0x1a0c35d49658696 0x25a633882f512cf 0x11224b5c42f08d1) (w 0x7fa4b6c69d0c6a 0x1aea17cc2f905fa 0x119a4b7c62f0c6a 0x20a233c46d0c5e)) (q (w 0x1fd43c1446d878a 0x1d0a4b9c75f12e3 0x13cc4b449758fea 0x25e63f587e892ef) (w 0x25f634e897b8f2a 0x8e404f497f8a56 0x191c328856e9303 0x26162e986b89307))) (q (q (w 0x261e322864b0d91 0x11a24c4c5c10d5d 0x1aba4c5c6310c7a 0x10bc226498d8d1a) (w 0x384076800e931f 0x264e3fa87f29323 0x1a8435d89958fce 0x265e341866f09fa)) (q (w 0x26660808105001d 0x19dc4cdc0fd08d5 0x25e43e2499d885e 0x22da4cfc6090d3a) (w 0x7fa4d0c8b30b82 0x246a4d1c2f705f6 0x242a4d2c90b090a 0x26a649a89a7890e)))) (q (q (q (w 0x1c663ca87eb0e31 0x22944d5c485114d 0x1fcc3fa87d4935b 0x26c63fa8776935f) (w 0x1f943b549b38f06 0x6940c78856936b 0x26e617f8160936f 0x26ee4458483111d)) (q (w 0x1fcc4dec7f50f25 0x18fa4e0c52f137f 0x244a4e1c7090f9e 0x23f24e2c901090a) (w 0x27164e284870906 0x24824e3c57b0c19 0x23fa4e4c9010902 0x27264e4847f090e))) (q (q (w 0x25744af86d9119d 0x1ebc3e587889397 0x1c5c3de876e939b 0x1fac3bc4717872e) (w 0x22fa3dec7950edf 0x23024e7c8830b3a 0x1e0a4e8c8bf090a 0x275623289d3937a)) (q (w 0x4923cdc79d0f35 0x1dea092c4910552 0x18d435b42a98fb6 0x26e24ebc4650923) (w 0x1c143fe49b9831e 0x276e3de852893b3 0x23124eec28d0d75 0x1aea4efc8bf090e))))) (q (q (q (q (w 0x66441149e185d2 0x27960c2816093c7 0x279e41480f11065 0x58a4f4c25503fd) (w 0x121c41b49eb830a 0x3c445249ed9062 0x1fd43e149ef91fa 0x22d4078891a93e3)) (q (w 0x22cc078891893e7 0x1ccc3c8877093eb 0x275a4fbc1f1072e 0x18621ecc3d907ba) (w 0x27e62e089d78bda 0x112e225862908a1 0xc624fdc0c301ed 0x1cd24fec18f05fe))) (q (q (w 0x46a39ac1f10dfa 0x19bc4af49ff81be 0x14b44df89689403 0x3a407588a69407) (w 0x82c0ff49e793ce 0x2816479800e8417 0x281e4858481124d 0x1144504c7bd0a61)) (q (w 0x282e3ce877e88a3 0x283645581a5113d 0x6ec507c26303dd 0x66c0c288569423) (w 0x28563ed87d89427 0x1ea250bc76f0fad 0x1a2435d4a198fea 0x28762e086189437)))) (q (q (q (w 0x1fca399c73303e1 0x74c0f649f193e2 0x19fa510c597143f 0x6cc0f74a23942e) (w 0x98c18c4a2584aa 0x28a64b78468944f 0x1e4c38487830fe6 0x213c00747098a5e)) (q (w 0x41c08481030f07 0x237c4cc8854909f 0x12ec0a14a2b909e 0x236c4cc8852945b) (w 0x1c2627587089333 0x28be2cf826303d9 0x1a82518c7db0fd9 0x5f42964a338976))) (q (q (w 0x28d608381688a5b 0x7e424d86c50d2d 0x18b4350449b83f6 0xeec1df854a946f) (w 0x28ee2e1861a9473 0x5841f4849d0a35 0xce42a74a3d82d2 0x1a5634a8654947f)) (q (w 0x17841cb89b50f71 0x1e1e3ed87868f73 0x290623289b58ff2 0x1e5c521c7db0ec5) (w 0x1b22523c37d148b 0x1f4c37a4a498d1a 0xcd2525c0010e62 0xe5c3b486f10eae)))))) (q (q (q (q (q (w 0x153c10985ce949b 0x84c0f74a4f8a96 0x7fa528c5cf041e 0x1aac22d4a5385a6) (w 0x294a355c2850ca6 0x25f42934a538582 0x1c043f486a092fb 0x295e4bd86a094ab)) (q (w 0x26f43a14a598a62 0xb9c27682950a5e 0x1f4c3b6474382f2 0x296e2758464937b) (w 0x16d42a54a5d8cde 0x1de43f5876094bf 0x298e02e81ee94c3 0x7fa532c5c90a99))) (q (q (w 0x1532161c2c305ae 0x26fc35d42d78376 0x1bee37e86fa94cf 0x75a37ec2790195) (w 0x1e6c2934a698086 0x25dc27987fd14d7 0x29be3ce878a94db 0x19dc23247478e8e)) (q (w 0x1bc43ab833294e3 0x29ce1cb87690667 0x113253ac6830d39 0x29de33084b501aa) (w 0x1a8253cc32d0a9d 0x25ec2984a7b8d06 0x27564ea852a94fb 0x1a7253fc7bd0a55)))) (q (q (q (w 0x11343bd87030fda 0x29c62178a709503 0x185a541ca570a55 0x7fa542c61f041e) (w 0x1e743b34a878d26 0x2a2e2da86189513 0x62418c82cb1345 0x2a3e203852e951b)) (q (w 0x1132548c2a90fd9 0x1dfc549c6a10c6a 0x1cfc38187050fda 0x1bd400047038e7a) (w 0x197438146f58dee 0x11344d98a5a8def 0x592381c42f0cde 0xed434e41298252))) (q (q (w 0x1bc43d985bc8e0b 0x1d222dec3970ed2 0x7440ff473d8e0e 0x10042c5837c8e93) (w 0x1c1e38387408eff 0x1a723a0ca4b03e1 0x291429847b38b6a 0x292e2008896948b)) (q (w 0x7c252dc40106ed 0x1db41cb47318e62 0x2a5615c81fe8edb 0x2a5e16882bf03fd) (w 0x1a8254cc8cb1056 0x1fa42248a9b8c6a 0x1f22380c7010ef2 0x1f263cc87798f96))))) (q (q (q (q (w 0x128254ec5310c1e 0x2a7e34885110256 0x203a550c7cb0ec9 0x1532551c401080e) (w 0x12c42244aa58b96 0x1bc43778000954f 0x2aa609381648de3 0x2aae42184b50899)) (q (w 0xcce00083330ddd 0x1bbe3c589d90d6d 0x2a1a4ecc4b50a55 0x14443694a878b66) (w 0xcb42244aad8d22 0x2ac634686ca955f 0x153a559c42f14b9 0xbd44cb4ab58682))) (q (q (w 0x119c4e9852e956f 0x2aee07c81689573 0x2af644684eb1139 0x1b4a55fc1270195) (w 0x1e42114ac18602 0x2b0e0cb80b10172 0x1c0a562c4011571 0x2b1e06a8661096a)) (q (w 0x108a564c0f90235 0x2b2e05c80b10782 0x29da566c0650171 0x2b3e21784b51412) (w 0xad615b82b50ca9 0x149a15bc5b90d3d 0x274c2934ad187f6 0x2b56023811a95a7)))) (q (q (q (w 0xabc16c4ad781f2 0x2b063498ac085b3 0xc2a56cc231013d 0x1d1c2354adb848a) (w 0x2a523a3c677052a 0x84416d4a95858a 0x2b7e0e0828495bb 0x1aea566c2651599)) (q (w 0x1a82175c4fd05d6 0x13044c78a919522 0x1862570c65f01aa 0x282571c61f077e) (w 0x18cc3604ae58462 0x18e42b04ae78ac2 0x2a52575c46b15d3 0x263a576c319049e))) (q (q (w 0x2740b34aef8982 0x2bce548844c95e3 0x197457ac6830982 0x2be604a80b895ef) (w 0x113257dc5d30d6d 0x48c4fb4afd8982 0x17cc0ff4aff8242 0x8b410682689603)) (q (w 0x29841bf4b038632 0x1a84341895e960b 0x13f44af4b078dbe 0x25ac4d9844c9613) (w 0xb244a88a949617 0xaec16581fe961b 0x2c4628586cc961f 0x2c4e2b389cd08d5))))))) (q (q (q (q (q (q (w 0x177e2ee85df13ed 0x15ba58ac6390ac9 0x1f6c3e34b178a86 0xbcc27a89f69633) (w 0xf4c1d885b905de 0x183430586b90d6e 0x1fd43ed87c30ff2 0x71c2b387a90f5a)) (q (w 0x182e2e9866d0d06 0xd2c4c789b308d5 0x25a23d4c42f0ce6 0x94418c49b389fa) (w 0x1e743d885649637 0x158231dc78b0c76 0x1304350478b8c66 0x11ac31d8746963b))) (q (q (w 0xb144d1463b8ce6 0x1fce4d887f28e8f 0x2bfa3d7c7cb0f5d 0x13f4430408b8116) (w 0x2b724d8c92912c2 0x1d8a56ec2850556 0x10141bf860f1632 0x89c18c47638096)) (q (w 0xb1454a89a3163f 0x93c04a823a9643 0xb1454a8b211346 0x2c8e17e8a949643) (w 0x1f620d3c1a715da 0x28c633f86a11462 0x11aa592c6570d06 0x25c43ea4b27962a)))) (q (q (q (w 0xd2c33f84671653 0x2cb62cc861e9657 0x2cbe33284c11649 0x11a24d7c9af0cfd) (w 0x10bc598c67f1652 0x2cd64da896a9667 0x26be33289af12cd 0x285e33f8a170899)) (q (w 0x10bc4d987f30899 0x249c42f865d0982 0x25744af89f31082 0x14cc0b487f3819a) (w 0xa84502803b08fe 0xb240d2827d0dbe 0x2cde07080ed058e 0x2a5459cc2a11299))) (q (q (w 0x69459b8319044e 0xfc1508a04966f 0x2cde07680e1166e 0x2cee2c685831205) (w 0x2cf632b86591239 0xa5259fc5b50aa1 0x6bc35a828504da 0x1f140ee896b0c1a)) (q (w 0x1fac3a287290f0a 0x2c1c02584050fd2 0x2e4260865d103a 0x14ec48d89270b16) (w 0x120c23f89a90226 0x7140d2851f01f2 0xb1c42082c912ba 0x253454a8231044e))))) (q (q (q (q (w 0x257c33886e712ae 0x2adc42f4b418dbe 0x249c0b484c10cba 0x120c23f85331236) (w 0x2104164895d1682 0x1b7c4af8231058e 0x253454a82270632 0x2cde59b82a1034a)) (q (w 0x2d06117894d1529 0x2d0e48c85d31229 0x2cde59b82a11681 0x249a5a0c2a11235) (w 0x2d042178b458542 0x265a5a3c48308fe 0x21044ae84c10cba 0xa8448d895f10be))) (q (q (w 0x265e16f82f91346 0x26ca105c2290415 0x19dc07e84fd166a 0x3a457e88409367) (w 0x265a5a4c65d019a 0x265e16282c9058e 0x46a5a5cb390906 0x15dc1b380370082)) (q (w 0x1b2c36886490a0e 0x2d36243847f0cf2 0x7742a082870c7d 0x15443c881af0f4a) (w 0x16d400085430df2 0xdf4307832d069a 0x1d843e287cf06fe 0x1f9c3f587f50e52)))) (q (q (q (w 0x1a8406780d30fd2 0x2d344af868315ee 0x1974260858b080a 0x12c4ae884112ae) (w 0xb1c54a8251045a 0x2bb418c881d0592 0x252c2aa8b47034a 0x246c43d88f111e6)) (q (w 0x29a143c6770906 0x12c20280a9027e 0x29e0448095103a 0x3e4306836d08d5) (w 0x29c11d81690ba2 0x1e143e2877b0892 0x1fb43f587db0e1a 0x130457b8b070fd2))) (q (q (w 0xc541638a951082 0x19742c589b310be 0x14cc4ae895712be 0xa1c37286e70dbe) (w 0x120c48d8b47034a 0x2640b440a78cee 0x2a5436f85330fe6 0x69413e83190592)) (q (w 0x264408780e908fe 0x13840b440a991e6 0x1e244ce8a7110be 0x162c1be87650f96) (w 0x255c0258405068a 0x8ac128881d008a 0x26440548a95049e 0x246c053810f022e)))))) (q (q (q (q (q (w 0x69428f88f31352 0x2cdc5a58b390906 0x1f7c33f40a78542 0x29e2054c7670f3a) (w 0x159422481af0a7e 0x1cac3d8877d03ba 0x1d9c3b2879d0f96 0x255c025840506fa)) (q (w 0x1974260881d0b42 0x2574420824f04a2 0x76c16482c7152a 0x257a09fc9410b0a) (w 0x1b7c4ae89570c16 0x23c44a586e50dce 0x4fc18c41dd90f6 0x3f43a3885e827f))) (q (q (w 0x77409f82df0c76 0xd2c2c28675038e 0xa844d4891b1282 0x69428f8b39014e) (w 0x2d145a384870906 0x288c57e40a788fe 0x776594867e827f 0x1964143c6691665)) (q (w 0x1c362a185768c17 0x2a54394c31515f1 0xa1e27e82868e57 0xdfa3b2c6790ae5) (w 0x19441424767880a 0x1e761e580868ef7 0x2bfa37dc6fb0001 0x5bc0a0814300e2)))) (q (q (q (w 0x163c33e85728f97 0xd2c2b347cf8a86 0x25344cb83188fd3 0x1cae089872a8fe7) (w 0x2a54479c09502d1 0x2e2395c72b0622 0x1cac40e4991811e 0x257c4d9824310be)) (q (w 0x14ec299895d12ae 0x1fcc37286e70dbe 0x11fc4a6891b124e 0x29c11e81a50906) (w 0x19bc17540a78542 0x14ee0fc82da85d7 0x4fe32c842f027d 0x1f62395c2110509))) (q (q (w 0xc08647d99632 0x19a409f47f3800a 0x265e2e886d2827f 0xa7453cc2a1119d) (w 0x2cce1a588c69633 0x11a23a9c7550ea5 0x29c58c4b37936a 0x174c1a58b12814f)) (q (w 0x2a1c3654b458cde 0x6544d18318968f 0x1eb63ed87ac832b 0x2a1a3edc65715dd) (w 0xaf40ff4b4b845a 0x195c4d74b4d859a 0x198406a8afc935f 0x7cc0fc82dc969f))))) (q (q (q (q (w 0x2d4e2a1856c96a3 0x1c72585c42f1615 0xa8445a471d8eaa 0x29e0538b558532) (w 0x2a1a500c6691401 0x2d5e36886cd0bda 0x26f61cb89bd0eb1 0x24225acc5b714e5)) (q (w 0x21825adc58d0b12 0x19242a84b5d81fa 0x7fc18086cc96bf 0x19043684b61950e) (w 0xfc44c046418d9e 0x8e011846c8d9f 0x2b62236c03b15c9 0x16cc34b46d18076))) (q (q (w 0x17e62d785f88d2f 0xda21b2c32706c9 0xc9c1b34369864e 0xd0e192834286cf) (w 0x173a2fdc5af0bf5 0x16942df45cf8b5a 0x7360d581cc8b7f 0xd5a19ac31d0669)) (q (w 0x169c2f14357863e 0x17862d385e08bc7 0x6c22a0c5a90a81 0x16451041a98352) (w 0x6c6339896480b3 0x27824b2c66d1309 0x197457e49818ce2 0x28863328b2493c3)))) (q (q (q (w 0x69a528c5ad14a1 0x196414341a78dbe 0xf6627c83d8850f 0x2c4a384c6690e11) (w 0x19745404ad98ce6 0x2b963398b2a9503 0x1d8a573c66d15cd 0x16945ac47638486)) (q (w 0x2c4e2be8b4495fb 0x2c822efc5a70bbd 0x19dc3a14b218326 0x1be637c80008e87) (w 0x62000c6f30001 0x1c4406040198dfe 0x1bce39681f08183 0xe5a0f8c72f03e1))) (q (q (w 0x1dac1cb46ff8ed2 0x1cb63b883968e23 0xf7a1cbc773072d 0x1e8c2a043df8eea) (w 0x1da63d385408e5f 0x15023b5c7a10a81 0x1f4431f45418f4a 0xf7e3fa83de8c7f)) (q (w 0x1c6a31fc7eb0c7d 0x1d54387471b8eaa 0x3063aa80c08e1f 0x1bfa379c7e30de5) (w 0x1f9400046ff8fc6 0x7c63f281f08003 0x1daa388c7e50e21 0x1f4c39047558fca)))))))) (q (q (q (q (q (q (q (w 0x1c963e987248e43 0x1d623a5c7d30e95 0x1f4c3ad47598fa6 0x1cbe3e9872e8eb7) (w 0x1cb237cc7910df1 0x1d3438a472d8f22 0x1c7e3a6871e8e2b 0x3a1d0c3a1001d)) (q (w 0xc9400743298652 0x1d36435800e864b 0x3a3b5c8eb001d 0xc9c007431b8636) (w 0xcae195800e864f 0x3a1cdc39b001d 0x221c00743a7874e 0x1dce46b800e8ee3))) (q (q (w 0x3a3bac8db001d 0x23dc0074791917a 0x1e8e47d800e8f43 0x3a3d2c8ef001d) (w 0x239c00747a791be 0x1f4e471800e8fa3 0x3a3f1c8a3001d 0x20bc00747e5901a)) (q (w 0x3600683aa801f 0xeaa003c0070755 0x6b43b4400b8016 0x15060d685408757) (w 0x1cba3aac1ad0ea9 0x19bc1ec472f835a 0x1da62c08ae487b3 0x2bf23b1c58b0ec5)))) (q (q (q (w 0x3f43a147eb863a 0x2c0068a048e87 0xb6a3fac94d000e 0xa142a682770b8a) (w 0x20362cd81bb0ef6 0x20be2e184170c2d 0x21ae28085070015 0x1934349872b05b5)) (q (w 0x6ec13c8284910f 0x22941a588ac9147 0x16542f28618917b 0x1b3411b830491af) (w 0x1bd2182c68d1492 0x11a42338437069a 0x22cc2e988ac91b7 0x238e334896a91bf))) (q (q (w 0x2340ad808b02b9 0x1f64307408b82ba 0x1f662c384050cfe 0x15bc2e281d1150d) (w 0x19e42f288d70d96 0x2d2a473c59b0a86 0xc62475c641041a 0x145c42f48ef85fa)) (q (w 0x8a411a80b091ef 0x2b96200837e91f7 0x1b32522ca4506fd 0x93c0ff4afd8d1a) (w 0x139450d4b2584b6 0x2cae273852a9437 0x2d16220810b0195 0x2d2e4a68b251039))))) (q (q (q (q (w 0x1ed639687b50b7d 0x2bf25acc4e50a55 0x12945954b638cf6 0x2d9628687f49657) (w 0x1b6428b82ff16c5 0x12a62548b5896c7 0x96e1e2825b010d 0x1afa1e2c1c70ac9)) (q (w 0x1fd25acc2f509e6 0x1e425b3c5150a1e 0x2da6003800b001a 0x2c2029c0531321) (w 0x14c24c8c08f00ee 0x1a7c4a74b6b87fa 0x1a725b6c5a50b56 0x1a1c3504b6f8b56))) (q (q (w 0x87c11086b896e3 0xc8418e84488443 0x2dd636a8a4896e7 0x2dde2d7823314a5) (w 0x234a5b7c5a516dd 0x15825bcc84b0a2e 0xb1c4214b7b87b6 0x179430f4b7d8592)) (q (w 0x253c16488c896ff 0x1b5436c88cc9703 0x234c371895a9707 0x1b744b04b859706) (w 0x2e165c2895911a2 0xdf25c3c35b0ad9 0x3cc22d4b8987ea 0x232c5b44b8b8872)))) (q (q (q (w 0x1eee3dd85e096d3 0x2da345c68b0d71 0x17825c6c0970822 0x2c3d34b8f8f82) (w 0x2e46491800d000e 0x14c25c9c6490da5 0x10c42244a47948e 0x1afc31686bc972b)) (q (w 0x1b7417c8b568d7b 0x94417c8b468d7f 0x17825a3c6dd04ba 0xfcc2944b978f7e) (w 0x218427989609733 0x2e7622084769737 0x1cb25cfc6831505 0x1db25d0c4ef09ca))) (q (q (w 0x1b4a5d1c4ef09ca 0xf8421143eb87d6 0x2bb411b8a94974b 0x14aa590c1931642) (w 0x9440ff4ba78976 0x1934142425d84ba 0xbe42f986409753 0x3a5d5c2c5152a)) (q (w 0x2042079c0f301ea 0x2eb648b88531642 0x3ca1e2c6750789 0x8cc0eb40f381ca) (w 0x19525d7c5730ada 0x1ef42264bb18d8a 0x8dc2fc4bb38a56 0x14ac4df86b6976b)))))) (q (q (q (q (q (w 0x2ee634186b6976f 0x26325ddc5ed0d95 0x259a4c6c5c709a6 0xd245bd4bbd937e) (w 0x2efe5b988d896f7 0xb7c17388f70da5 0x2f061a2837691ef 0x2f0e05c801b016d)) (q (w 0x2f162ca85e50c35 0x1a9a5e3c4f10a5d 0x181c2934bc98b6a 0x2f2e3f687970d4e) (w 0x28c631786351461 0x1e5c3168a150cfd 0x4ea5e6c52b1506 0x100429340c5818a))) (q (q (w 0x137c1ce84da8277 0x137e276884689b7 0x22025e7c79b0fbd 0x6c0434bd18536) (w 0x27625e9c0b70172 0x1a0c4cf4bd582fe 0x8d404f499f8ba6 0xe8c281816502c6)) (q (w 0x285e2178a1697af 0x22625ecc5810cfd 0x2f764408bdb8536 0xa7c44c4bdf8592) (w 0x2f7c5f1c88317c3 0x2f960d28be297bf 0x282c33f87ef146d 0x220a51bc76f0fae)))) (q (q (q (w 0x147c4dd4be7853e 0x209c0748bd097d3 0x33423f888d027e 0x2eaa5f5cbdf1136) (w 0x2cbc4134bab8dbe 0x22045d5889d058e 0x11ac1a588910536 0x138433f87d512e2)) (q (w 0x22343058669085e 0x2fac08d847f01f2 0x22545f4865d1132 0x2f7c44d84871112) (w 0x2eae5f0888317ca 0x225c5d585871131 0x6525d5c4871112 0x211c1628a9504a2))) (q (q (w 0x225414d89b31102 0x171417c4be98dce 0x2d1a5f5c6190632 0x2f725a3c6790bca) (w 0x220c1288bed952a 0x2fb25f7c89517c2 0x22545f7831905fa 0x220c5d586e717ca)) (q (w 0x2fa44464bed97c2 0x11fc4dd889917d3 0x147c5d58bed113a 0x2f844418bdf1136) (w 0x209c1638bd09757 0x2f844418899165e 0x4e25f6cbdf1136 0x11fc4464bf1855e))))) (q (q (q (q (w 0x2fd62e1862097e7 0x161c44b847f17d1 0x121c4448bed1132 0x2f7c44d8be11106) (w 0x2fae2f28bea97d3 0x160444b889117de 0x22542bc88990b0e 0x1b7c5f284871112)) (q (w 0x2f425f6cbe11106 0x225418c82fd152a 0x34c1a6874097ef 0x2dc41be85b9019e) (w 0x10143ec813f0982 0xb1c402821b104e 0x219444a81a7152a 0x1f5c4bc8893110a))) (q (q (w 0x19a433f87df1512 0x2fdc11e8bd10cba 0x2fdc5f788970dbe 0x2eac0238be51132) (w 0x220c36f8bdf1136 0x2fa444e8bed17c2 0x2cfa0d3c4871112 0x69c5f94741865a)) (q (w 0x1f66383827e834f 0x69c4dd4bab835e 0x18d423441a78a3e 0x2f7e4e984689377) (w 0x2f3c2974be58a56 0x29543fb4be98cfe 0x12ec4b3868317db 0x2fce31a8a8297df)))) (q (q (q (w 0x1e543b78661169e 0x22325fbc4b30a56 0x1b6455844df89be 0x2fee2c3867e97f3) (w 0x2fa62c3840117d1 0x25c44c989dd08d1 0x1f9c35049dd8cee 0x12cc34189dd17fb)) (q (w 0x2a725ffc42f0cc2 0x2f92600c245080e 0xd242b04c0381fa 0x174c35e4c058baa) (w 0x18343e48530980f 0x223427688e28f93 0x3f44714c09908e 0x19445e4854c9817))) (q (q (w 0x30225e4cadf0382 0x302607c81050212 0x2242606c66b0cfd 0x2f22607c8890b02) (w 0x40c26f4bc981da 0x29ec44d44df8202 0x1b7444e4c118592 0x2a0c31a8be49827)) (q (w 0x15441e585ce982b 0x70419d877b0056 0x220c16482c500c2 0x27f260bc899053e) (w 0x305c1288c198dba 0xa7c4418895152a 0x2af444684ed108e 0x226424081a7111e))))))) (q (q (q (q (q (q (w 0x306e3bd854e982f 0xcb430585790382 0x11a43c2876f0892 0x305c21786590cd2) (w 0x1214445811b01f2 0x184240888d1132 0x63c605884680c3 0x223444c84851116)) (q (w 0x1e4c4b88be70902 0x69c44788990a56 0x2f9a60bc06102da 0x305c2768847031e) (w 0x22640d3888f00c2 0x209a030c481111a 0x12cc25a889b05aa 0x69c4478061182f))) (q (q (w 0x222a030c4851116 0x69c4478485182e 0x30761f98392982f 0x11242938579065a) (w 0x13b43b787930c16 0x3024423878512e2 0x46c07c81050082 0x3026217865900ae)) (q (w 0x304444b8c131641 0x25e45e58847100a 0x1e143c3817302fa 0x22542348be50c16) (w 0x226c334842f0cb2 0xed41994bcb8592 0x1c0422686a701a6 0x14ac3ca876f12f2)))) (q (q (q (w 0x46c033880502fa 0x21945e580f901fe 0x10bc32c836b110a 0x1a9a5e5c2c91136) (w 0x16d42038a7d94fa 0x5f436e83cd112e 0x20140408641001a 0x19c367809d0262)) (q (w 0x5a40b2838b071e 0x137c17c88470236 0x2f2c2708abd09da 0x2a54413889b09b6) (w 0x2254163872b0592 0x1dc413c80bd0cb2 0x2264240888d1812 0x305c44784851116))) (q (q (w 0x300a030c061034e 0x5b40c7884709da 0x1214445842f00c2 0x2264240888d0cd2) (w 0x2f9c60b81a7111e 0x96c05940619132 0x211c1c9808f0172 0x5f40b983f3100a)) (q (w 0x11942958527068a 0x26454a40b3904e 0x13b442382ff02d2 0x220c05984e1157a) (w 0x1dbc4b8879517c2 0x285c22685790eee 0x3844138771096a 0x43c08b80ed01d2))))) (q (q (q (q (w 0x225403080cd022a 0x10bc32c81a7111e 0x223433484851116 0x2ea030c8990902) (w 0x1845e840b380ee 0x10ec22d40619132 0x19fc5e7852684b7 0x6c226fc66909da)) (q (w 0x2a54440472b962a 0x1afc14d81f3162b 0x2f2e44a867b1132 0x27f414d82511629) (w 0x223427688471132 0x223c44a86dd1796 0x27da58ac4e1034e 0x2dc435385b90b6e))) (q (q (w 0x12ec33f87d712f2 0x226c413821b0cae 0x225416482c7152a 0x2204449888510ca) (w 0x69c44785870536 0x223433b80611112 0x223427484e31132 0x2c5444b81a7111e)) (q (w 0x211c11c8a349797 0x1a040b681730da6 0x209c25986a10a62 0xb1c54a889b05f2) (w 0x19ec44a82c9058a 0x1f5c3ef89790f36 0xa6c335867f1102 0x222c44c86590b0e)))) (q (q (q (w 0x225c2008bcb08f6 0x22240d3888f162a 0x153251ac4e100c2 0x2c5a58ac5c5037e) (w 0x8c411c88910cfa 0x28840b485790b02 0x2a5444d89a30966 0xa6c44082c9058a)) (q (w 0x222c44c818f020e 0x2af4279847b108e 0x22542708a35113a 0x18444481a7111e) (w 0x2af62378168946b 0x20142b689a3012a 0x19f42a185e9108e 0x225c448817302fa))) (q (q (w 0x19642c385811506 0x225423d888b1132 0x222e34185790976 0x1e4c58bc62913b9) (w 0x100c0be85271506 0x2da5e5c6830976 0xe641f18005010e 0x58424e851b0272)) (q (w 0x93c4d1809502d2 0x2f943148a8297a3 0x2f4442380fd02e6 0x222c4468bcb100a) (w 0x225444e86710d06 0x12ec51a80611112 0x222e0d3888f104e 0x22645e5c587112d)))))) (q (q (q (q (q (w 0x2f425f0c6dd17a3 0xbe45f0831904ba 0xfcc05c4bd1912a 0x20142938be1812a) (w 0x5f4128879b108e 0x2a0c44b87ef02e6 0x226432b85871822 0x227444586830226)) (q (w 0x28d4030888917a2 0xae444a8a95058a 0x209c164889b0976 0x222e0d3888f058e) (w 0x226c25d8a211131 0x223c16388270592 0x1b745254bd1834e 0x20143cd8aed0a4e))) (q (q (w 0x2f3433f817d0fbe 0xbe444c866b0cae 0x12ec4458bd1113a 0xb14163889b104e) (w 0x69c44788950592 0x222e51a80611112 0x2f72525c0fd1615 0x354585488b9116)) (q (w 0x226c25d8a6c97a3 0x209c5ed88810592 0x100c0c788470332 0x222444581a3100a) (w 0x211e0d3888f00c2 0x16d42bc89d7112d 0x195c3538bcd17d2 0x19ac44c49d79132)))) (q (q (q (w 0x1e544bc89d697bb 0x2a5444d84bb0a52 0x22745ed88810592 0x209c4028403108e) (w 0x6640d183170626 0x223c44a888b02da 0x28d40308889034e 0x33456a406197ba)) (q (w 0x1860308be2834f 0x20160bc84ed0a5d 0x2c2423c5430a99 0x222e0eb8095044e) (w 0x2b7a4ebc66f12cd 0xfcc30e4a3581ea 0x2f6e1a5846695ab 0x1ada533ca670a55))) (q (q (w 0xf641ef4bdd8bb2 0x264c4b885d9068e 0x27364e6856087b3 0x182257dc66d15f5) (w 0x19bc58549f193e2 0x19041168b0e97c7 0x226a5f3ca8d05fe 0x28645754c038592)) (q (w 0x8b43204aeb92e2 0x30462178b129813 0x129c271843517c9 0x305e2a186549827) (w 0x2dce259865d16e5 0x29ec3f682a90891 0x17b43204c1f8982 0x190411c81689843))))) (q (q (q (q (w 0x2a3e0bb8a8e9847 0x309614d82c91141 0x309e276817317c9 0xa6c4504c2981fa) (w 0xc7c2c38a5a9857 0xc7c4cd4a5b863a 0xa7c45d499b8642 0x17c41ac856c985b)) (q (w 0x179436443598cf2 0x1a344c44c2f8cf2 0xabc16381389863 0x17942b088e49867) (w 0xbfc36e86410ba2 0x23e4476884d09c2 0x296c4cd84650b1a 0x238446e88d514ba))) (q (q (w 0xc7c241847b090a 0x25c433583230642 0x1f7c54487d51432 0x2374564846a986b) (w 0x1f544b8866b063e 0xc7446c844f019a 0x30de19087d70ede 0x12d447a82cf1059)) (q (w 0x11fc61cc8e116e6 0x202c0d18c371877 0x16341bd80470096 0x1f7c544831d063e) (w 0x1dbc61a8bbf11b2 0x121c61c4c378fae 0x23645df8c3711aa 0x30d63eb876f186a)))) (q (q (q (w 0x213427086d917cd 0x119447a88f9105a 0x2dcc52e84b51336 0x121c24088e111ba) (w 0x1dbc19088e9063e 0x2dce3ea89710fae 0xfcc47686e70a79 0x11c1bd83790b0e)) (q (w 0x69407c84e10236 0x2374244846b08ca 0x25c418e8321063e 0x23543ef8a890faa) (w 0x113c0668b731876 0xc7419088d9177e 0xdee3eb876f0cd6 0x1b745b9c26313f9))) (q (q (w 0x266c47c88ed109a 0x237446a8a5d14b6 0x120c23d848511c2 0xc7c61a888506f6) (w 0x1f544b8866b0642 0x19021bdc7df1512 0x6a24cdc5eb0a32 0x19408d41a98e42)) (q (w 0x17442b04721831a 0x26063418980986b 0x2fc261bc2df0631 0x17042a64147828e) (w 0x30e60dd828497e3 0x2ed43664c3b8c8e 0xce42a54bb58d92 0x2efe2518bbe8673))))))))) (q (q (q (q (q (q (q (q (w 0x7b261ec4eb1301 0x161c0544c3f80aa 0x15450840a994b6 0xa6c2bc88851142) (w 0x2846335867f0542 0x22ee14f8c251175 0x1d9252dc76f177d 0x1d961ae854303a6)) (q (w 0x22125dfc26f0c7d 0x98c3104c418542 0x1f5c52d837a9887 0x2faa1bdc8d90cb2) (w 0x1d1c4504a5b91d2 0x23e44d9829b109a 0x1b9c131831914b6 0x1604476888511ca))) (q (q (w 0x23a42bc85870b1a 0x309447a867f034a 0x11fc46e866b06f6 0x236432c848711aa) (w 0x32a1bdcc2d0906 0x40c07082790882 0x21362cd8c408e8f 0x22160f4822f0631)) (q (w 0x173a46ec2290c39 0x150c2a748f98432 0x140434884a094b7 0xf8c1f2864097d7) (w 0x914202860c984b 0x311e10b85ce988b 0x1af21bdc37b11e1 0x102c30f49c19382)))) (q (q (q (w 0x18841f286188817 0x15402f831a9893 0x3136612861c9897 0x6ec47281d303d5) (w 0x1f5c50888ed0af6 0x312c18d84490ede 0x3c407080ed11b2 0x23d432b831d0642)) (q (w 0x312a472c57911e2 0x28460dd81ef1146 0x92441684bb11ca 0x23844748a95058e) (w 0x30b42bc88f506f6 0x20b64788c4111e2 0x2842472cc4111e1 0x100c40588e504ca))) (q (q (w 0x1f7c4268a8906ee 0x2354054867f11da 0xc7418f80f1090a 0xdec47086570cd6) (w 0x288c22440a991e2 0x19ac18e83210966 0x23c41bd88e10cae 0xdec05488d886f7)) (q (w 0x23c461588f5105a 0x228a054c8f11176 0x196433f437b81c2 0x170436a86ae9017) (w 0x3c4142482d8d1a 0x22ee28286c8909b 0x235607080ed0ee9 0x236606f80e70ee9))))) (q (q (q (q (w 0x7b2470c24913d1 0x29fa472c1d1049a 0x23b625a8a7702e6 0xd9a47ac6790ad9) (w 0x27a62b785710cfa 0x284617782f313ed 0x20aa0e1c0290385 0x15f46024a2385aa)) (q (w 0x3016259870094ff 0x39621e80e50df9 0x24fa159c2b30271 0x7fa615c5810b0e) (w 0x1abc10b8c2d8556 0x8400d81e69883 0xace15981628037 0x14ba519c6831465))) (q (q (w 0x1222625c40302ee 0x1542627c11b00ce 0xfc42fc45cd8b9a 0x228c3a64c518472) (w 0x2a0a629c05500be 0x10045234c558976 0x19cc1a5856498af 0x158a62cc1ad0356)) (q (w 0x3b43a64c5b8ba6 0x13845984c5d81c2 0x186a598c6690da6 0x12442344c5f883a) (w 0x318632982848923 0x21a2631c2a110c9 0x319643d829f0592 0x319e2f286791561)))) (q (q (q (w 0x2e1a634c29f10f5 0x27743c94b878a86 0x31b61e1834298d7 0x31be369864b08ed) (w 0x316a638c1a50631 0x1ada0d5c1ad0356 0x314a0d6c68309d6 0x6ec4324c5b822e)) (q (w 0x31d6259898e98e7 0x7ac63bc1d11529 0x21dc2c981bb18a6 0xd8c62e8c6910d2) (w 0x31ee150887a98f3 0x31e643d8c7918c5 0x153c43c85c30685 0x6ec5e484010a9a))) (q (q (w 0x12cc29385930a86 0x21f443d865710de 0x1f5c4bc836b18ca 0x138423d87df0f36) (w 0x2f2263ecc7b10ca 0x1d3443784b30b26 0x11dc084810308f6 0x21f443d865718fa)) (q (w 0x31e463d886518ca 0x21cc3eb89790cfa 0x195c335867f08fe 0x1d36632887d10f6) (w 0x7bc0e98c5d18a5 0x21e413187cf0376 0x21943a685790b0e 0x31a4434887b18f6)))))) (q (q (q (q (q (w 0x1204436474d98f2 0x31ec639474d8e9a 0x1dbc4f080cd050a 0xb1c412880b0fae) (w 0x21ec3358c6910d2 0x31723e7cc6510fa 0x6ec0f4828503a6 0x163443c886504c6)) (q (w 0x21b43e785790b0e 0x10b421c886f0902 0x21a443d874d0ca6 0x31dc0f4443998d2) (w 0x219413181bb0e9b 0x15e42c3858d10f2 0x31a4434887b10ee 0x21dc131874c8f9f))) (q (q (w 0x164c0dd8c6910d2 0x2f2620185308e9b 0x3a443787db1049 0x319443e80cd01e2) (w 0xf0c528486f90f6 0x15342a78c5314a3 0x1534528854e98a7 0x164c0dd8c5294a3)) (q (w 0xa844328c650a86 0x1f5c3b7886f10f6 0x21f432b866b0cfe 0x21ec21c887118ca) (w 0xa84432874d0f9e 0x1d34432443990f6 0x29423a6c87b0542 0x1ac3a685430376)))) (q (q (q (w 0x219421c886d0b2e 0x10e643d8c650542 0x6ec2ce806b03dd 0x31a443482b911c2) (w 0x12ec293474d90ee 0x1b4c43984e10802 0x6ac438887f08fe 0x1f7c50c879b18b2)) (q (w 0x319443e866b0faa 0x10e443a887b0af6 0x191c32688250cfe 0x8cc62e8285058e) (w 0x21a432b866b039e 0x319443e81bb18d2 0x10e443a887b0af6 0x79c117874d10da))) (q (q (w 0xae447081bb18b6 0x2a5443b8c6910d2 0x6ae43b8c6910d2 0x21e42cd8c5b03dd) (w 0x6ec15c88e10356 0x318c634886910ee 0xbe458d41ab90f6 0x7b221cc2c5152a)) (q (w 0x219a3a6c2630b2a 0x18220d5c1ab0536 0x17ac20547cf8ba2 0x20960de81ee8817) (w 0x26220d5c1ab10f5 0x1ac24448658dc2 0x12c45b548678236 0x21b6325845a90d3))))) (q (q (q (q (w 0x2be2437c5ed1699 0xa41a148718496 0x171c20b86208053 0x1506191854090e7) (w 0xeaa397c3230e5d 0xc8c3aa43ab8646 0xf2e1e588f88eab 0x235243ac6d518cd)) (q (w 0x1654472487781e2 0x21ee3388b5890f3 0x28ca43ec68d110d 0x1974380487f8cbe) (w 0x1ed62d287b48e03 0x28da443c669142d 0x18a451848d58cae 0x10e636e843891cb))) (q (q (w 0x221247cc4eb17fd 0x19cc57548858492 0xf6627c83d8942f 0x2f32248c66f0921) (w 0xe642144a318cae 0x190c2ba44298856 0x19bc0d6442b8ae2 0x15c632c8886835b)) (q (w 0xf622bac65f17dd 0x12c41cb43d987ee 0x2cec60743f7894a 0x1bec1d589c28963) (w 0xd341a580fb0522 0x264c232846913ae 0x6ac33880a912e2 0x19741988bfd0757)))) (q (q (q (w 0x2a442244887885e 0x221e217865d110e 0xcca519cb050891 0x1b5c52443338356) (w 0x29461a58560946f 0x2a4633f8bcf0a61 0x13fe388878f09fd 0x1c46339834b08d5)) (q (w 0x1e3e33d843f08ed 0x5a40b581850271 0xe5c255844895d7 0x2be60d586fb0666) (w 0x1dbc25e87050891 0x1c4c06c470592f2 0x2a4206cc1ab0de2 0x8cc0f346f18806))) (q (q (w 0x16bc54a88e1160b 0xac2cd83ca9637 0xb241a08ab50aa2 0x3c402f81b90ef6) (w 0xc9426e845a9677 0x24aa5acc39b074e 0x218a5b5c4f309da 0x2dae5b5885509d6)) (q (w 0x28c25e6c4ed17d1 0x195c3b44a318976 0x2534491893d16d6 0x238458686cb120e) (w 0x15dc1248315061a 0x41401f804103ce 0x19343298b1b16b2 0x6ec142877b0c8e))))))) (q (q (q (q (q (q (w 0x3c407c811306f6 0xb2423d84851676 0x25325e7c2c70572 0x2a54586883d1462) (w 0x7bc5b581cf0af2 0xc4c18b86cb03ce 0x2c6c0b6818f061e 0x194c5ac80550236)) (q (w 0x6ec14286470c9a 0x11ec59d80f106f6 0x2f3c16382b90592 0x2d662f9842a9637) (w 0x1b0e36386c30ca9 0x1b4a363c17d1039 0x19dc4934bcf8be6 0x12ec4204bef8cd6))) (q (q (w 0x13f417a8a2897fb 0xbd44d74a2981fa 0x73c0f34bff89fa 0x314e0dd81e6981f) (w 0x15462cc37b0fa5 0x314c0e78c5898b7 0x238454a8b3b18b6 0x2c6e58d89310572)) (q (w 0x208a59dc1010fa5 0x2002401c80302fa 0x200e401817302ee 0x19e42bb85af1601) (w 0x241c592880e9603 0x182629c401080e 0x100c4844c598542 0x343f24c5b880e)))) (q (q (q (w 0x317640c800b000e 0x12cc29389d312d5 0x3ec07f80d893a7 0x874111860c98c7) (w 0x18d43178bdc843b 0x2f7617f8b108447 0x182430682030f69 0x2bc61818af08f6b)) (q (w 0x54c11a82151859 0x1ada616c16513d6 0xd5a344c68909ea 0x13e44fb475d8eba) (w 0x116a632c1ab09ea 0xebc2954c678c9e 0x6ac57f43af8a5e 0x1f2e0d587ca95ff))) (q (q (w 0x22efc1ab0bbd 0x6ac37d40018356 0x1bd60d586f48df7 0x1cca37cc1ab0df1) (w 0x6ac04547338356 0x1cd60d587348117 0x1bca398c1ab0e61 0x6ac0f846f38356)) (q (w 0x236e0d588da83e3 0x28424fbc1ab13ed 0xfd44fb41ab8356 0x31a623d89269423) (w 0x31ce06f80e71409 0x1cca5c3c591170d 0x100c40f4c778df2 0x10044ab4c79921a))))) (q (q (q (q (w 0x31ee2ce859b1216 0x2eca63ec4010c19 0x1f4a252c4e3094a 0x24c400680070016) (w 0x171c209861698ff 0x320e37d83969903 0x29ca5d3c17f174d 0x166c30c4c858802)) (q (w 0x21be4378bf8990f 0x1aba644c651167d 0x1d242154c8b8c9a 0x32424f8138991b) (w 0x13e41a384648193 0xd8c2b9449f8cca 0x362647c67d03a6 0x138c3b640d9817e))) (q (q (w 0xcbc6414c9189d2 0x112406980cf1927 0xd1c21786570fb6 0x3d422d47db869a) (w 0x25241318894992b 0x32661528894992f 0xe7c2a580290a99 0x2532014c5b10b5a)) (q (w 0x161c64b4c999932 0xa6c4a64c9b8b1a 0x16b42c88338993b 0x99c4a443398b62) (w 0xdc1b348199032 0x77c1c1842a993f 0x16b42d7854d0a96 0xcb45e043838b62)))) (q (q (q (w 0x32862c7856e9783 0x15b2651cb391129 0x16bc652c56f0086 0x78c6514ca78b62) (w 0x1db43ad835683c7 0x1d6e397876c86af 0xd9a654c0fd0c15 0x13ac4434385870a)) (q (w 0xa6c4584cab8d06 0x15ec2c18c96995b 0x32be1318c98992f 0x2612658c4071521) (w 0xb2445849858d06 0x32ce32b865b12a2 0x307265ac5b913ed 0x7ec5864c1d868a))) (q (q (w 0x9c0788342996f 0xa142a685510b3a 0x16c42d6839f0376 0x25343658647195a) (w 0x32b265cc5b30b5e 0x3ac08d4cbb9636 0x328c18a8cb8997b 0x32dc6564cb9861a)) (q (w 0xd2c1bb4cbf929a 0x101c24389309983 0x19fc3ee8779138e 0x253432b85d30cda) (w 0x32e44aa894d192e 0x98462e82631292 0x328c1cf83a9074a 0x2fea64bccbf047a)))))) (q (q (q (q (q (w 0x10144e387c7142a 0x253432b8c97120e 0xe941308c5d047a 0x174c336839f0752) (w 0x328c1318949197e 0x245a3e3ccb912aa 0x19e436543398672 0xce65598338992f)) (q (w 0x1d7265cc6470509 0x100c40c475d8df6 0x206648381fd18a6 0x314e2d885ad0a95) (w 0xe0e3e383831279 0x32b2659ccb30cfd 0x16c42d6854d0376 0x19a465985791946))) (q (q (w 0x19ac4a64cbf929a 0x326c5c389069987 0x2e4433e85af1966 0x24f41cf83a50752) (w 0x330c65f894d0f8e 0x15340e1854a970f 0x241c1c188949967 0x32fe4a68c9b0b12)) (q (w 0xd1421581df0a99 0xe0c483840506ee 0x16b42d78c53065a 0x2a243e3893d0b62) (w 0x98462e8b870fbe 0x32fc1cf83a9074a 0xe0e64c8caf1292 0x46a629c4370c7d)))) (q (q (q (w 0x3ec2344c5d81ce 0x2fe633c8bf8995f 0x24f41c185931931 0x1b7c28e43838f8e) (w 0x255433c86cb0da6 0x16bc2d981551452 0x326622e83a9074a 0xd9c5388485122d)) (q (w 0x23d465384e1068a 0x16bc2d986790da6 0x32fe22e85b1074a 0x10bc2708abb08d5) (w 0x1214368891714e2 0xd141b381d704c2 0x7ec2b7856d194e 0x326442d818f08ba))) (q (q (w 0xe942d8894d0cd6 0x1f544b889930b5e 0xc343e3893d170e 0x10401e8aea9577) (w 0x121c1b34ca78012 0xea41d281fd194e 0xfc01d8aea9987 0x3846194aeb8012)) (q (w 0x77c3688cb902ce 0x7ec57581d704c2 0xc341d483a503fa 0x77e0c783831162) (w 0x330c1b3833918fd 0x77c2158345194e 0x326442d845d03fa 0xe941d4894d0cd6))))) (q (q (q (q (w 0x25544c985af073e 0x2e1c3ea8971197e 0x2aec18687c7127a 0xce6053806083bf) (w 0x248c243851b03bd 0x15bc4f486790cfa 0x16c41d483a50b5e 0x248a0efc7c7127a)) (q (w 0x77c2b5835b1576 0x2af21cfc7c7127a 0x41c0eb8261013e 0x7ec0ef839f06ce) (w 0x75e0c7830d074a 0x46c07480e10271 0x5940b4809f015e 0xea41d281fd03f6))) (q (q (w 0x41c237818f061a 0x2be1d281d7070a 0x2be05783831161 0x25c44c986771931) (w 0xc344918b870faa 0x2bc42d87c7127a 0x46a0ebc47f015f 0xc9c0d1810301c2)) (q (w 0x15442c981c104d2 0x11c19680290b1e 0x24c440c837d06ee 0x7ec0fb844503ae) (w 0x22c41a285b10b5a 0x2e1c3ef8a890706 0xd6c483894d1936 0xa63e3893d015e)))) (q (q (q (w 0x2bc014847b122d 0x1384653885a8053 0x1f544b88a71133a 0xc341d481fd170e) (w 0xa41b18923068a 0x216a057c7c7127a 0x19dc08d8c99031e 0x1f5407889711326)) (q (w 0xc341c18b871162 0xd8c4918041006e 0x245c3e3893d0052 0x78c2b64029815e) (w 0x16c42d780378aee 0x2be01487c7127a 0x1a8425d84831261 0x2c3441e86830cae))) (q (q (w 0x19e41638955129a 0x22c43eb8979015e 0x24f40fd8383170e 0x1a0c58e40af8f8e) (w 0x20f432c81d7961a 0x19e41638955129a 0x1f5c4bc803703f6 0x16bc1c18b871162)) (q (w 0xa43e3893d0b62 0x2532014c0af122e 0x16b416b4037853e 0x41c08d40af8b62) (w 0x16cc33d88ba83bf 0xd2c39541e38b5e 0xd5407f8b2683ef 0x9a601b88ca83fb)))))))) (q (q (q (q (q (q (q (w 0xa7c46540298052 0x1a14255869c85af 0x25c450c81f686b7 0xe0e2eb89f683ef) (w 0x1ec21c2c6830d3d 0x13ac293439f94d6 0x2bea1d4c401074b 0x2942237c66d1482)) (q (w 0x11bc3fc86390f5a 0xd2c2e9866d15f6 0x1cae01e83688ad7 0x1ada3d6c0af1129) (w 0x2e522eec4ef0bba 0x88c23247c78956 0x6ec2a8481987a2 0x183410186089177))) (q (q (w 0x22ee19688ba927b 0x75e16381d71079 0x27a62e9878b12c9 0x732382c42f0e09) (w 0x75c48b47238e46 0x19fc3eb89790906 0x253432b866503f6 0x25346568269196e)) (q (w 0x4fc4a641d79262 0x2534270860a9483 0x1b22535c483122e 0x29040668a6b1876) (w 0x16cc24189170672 0x216c07e8cb70b5e 0x1b7c163883d13fa 0xfcc51945b38052)))) (q (q (q (w 0x24c42d98268907b 0x253465681d712aa 0x78c36f82d68b67 0x75c4aa85b31246) (w 0x1eb20ebc931129a 0x78e2bc894d0b1a 0xa42d685af18bd 0xb5e0eb85791262)) (q (w 0xb5c4a485890f59 0x15e44a681e3120e 0x327445841d783ae 0x219a0ebc1d705af) (w 0x18cc2b145b381d2 0x3a407c88668f5b 0x17c62e485b8c16 0x24c603380b89163))) (q (q (w 0x7bc0f3859503b1 0x290607f86f49467 0xd0a0fec1cb03f9 0x22ec6024a6b803a) (w 0x196433f87d7161a 0x19ac6518b1b122e 0x25342d885ad03f6 0x7ee13481d70a3e)) (q (w 0x32b2134c17d13b1 0x1bd20fdc94d03f6 0xf5c57c45b181ae 0x6b405f8015005e) (w 0x264c224844d14ba 0x1e4c3b7870512e2 0x13ac29389d30f2a 0x25444aa86830966))))) (q (q (q (q (w 0x18641f986e30dba 0x16242c689490c36 0x23a42d685a30b5e 0x19640fd85790052) (w 0x10bc4a6866903ae 0x7ec2bc80ae8053 0x232c4918029112a 0x32b2014c2d7006e)) (q (w 0xa4240890703c6 0x232a014c94d03f6 0x75c28f80371976 0xa448b8b39112a) (w 0xf4c3064029929a 0x3fc37d403787b6 0x2fe1648a22815f 0x1b4a0ebc1c50ae5))) (q (q (w 0x91430741e38f9e 0xb5e1658b5683f7 0x13e43418705072d 0xd1c64145a389ea) (w 0x12fc64145ad8662 0x277a2d7c0d3095a 0x231429e83f306fe 0x22562a18b008f9f)) (q (w 0x23d245dc32f072d 0x232e2c785e50a86 0x1d6e1a3834b0eb5 0x1db2474c5411385) (w 0x1542483c4bd0956 0x22ec22449178d5a 0x248e34287da9177 0x252645582c9126d)))) (q (q (q (w 0x23324a6cb81115d 0x16b24a8c8d11862 0x1b4a2d6c32f069a 0x208a4aac16907e2) (w 0x1b9449c4a238322 0x1b6436b88c49577 0x2af455d88d2957b 0x2af607d846a9577)) (q (w 0x19e42a185e51941 0x1acc2e988e895d7 0x23a6324854a8d67 0x28da2d7c0cf0b5d) (w 0x2be652986790be6 0x231a58ec58f0a95 0x2be601482c915f2 0x22e44568aeb1165))) (q (q (w 0x2c762a18b1c964f 0x2ce645689a11166 0x7fa17cc02905f1 0xa44d141ff8052) (w 0x2a360148a8c9347 0x2a5a161c0290585 0xa45274a978052 0x2a560148a94949f)) (q (w 0x82a587c029161d 0xa40ca420b8052 0x2d360148b4c832b 0x2d82529c02914a5) (w 0xa45764b578052 0x1e014800695db 0x2a592c0291649 0xa4006400b8052)))))) (q (q (q (q (q (w 0x21ae014886a801b 0x2c8a35fc0290d7d 0xa45904b238052 0x976014825c9643) (w 0x2d1a21cc0290871 0xa45f34b478052 0x2e060148c4096c3 0x30b2470c02911c1)) (q (w 0xa46464b878052 0x1d260148748972b 0x270a014c02910dd 0x5f4298427384e6) (w 0x2f9e5b7894e90df 0x2a52616c9b70235 0x1b7c0d28319045a 0x9ce34382729863))) (q (q (w 0x31060cc81a5106d 0x30c65918c310c81 0x46c4ef80f90e21 0x11c1be89de98bb) (w 0x1c3f14c5f8236 0x25264a488c4991b 0x2a5264cc00d0f41 0x1b744994c9b8bda)) (q (w 0x47c0604c9d8dbe 0x21245b988b28183 0x98c1628194823f 0x2c8c18c4b738dce) (w 0x328e1248a949943 0xa6c4594ca19942 0x32b62da88d6994f 0xc7454888691909)))) (q (q (q (w 0x196433f87df0f36 0x543f586a690d3 0xa1464486a6990b 0x166c60d4c898376) (w 0xb1c41b4cb78376 0x11241968c889973 0x19fc3eb876f12f2 0xb1432386be9977)) (q (w 0x32d265fc1bb050a 0x1a9c10d8687076a 0x3232661cb0f0d42 0x1532646c00d0016) (w 0x166c662c1b70b8a 0x41402f87a4998f 0x13b443381e710ba 0x1b7c64e83170466))) (q (q (w 0x193417c86cd0da6 0xa141628a950c8e 0xdec15c81bb11c2 0x78a664c4e108ba) (w 0xc44323864d0b6a 0x6ec3bd82850aa2 0x21a40b685231942 0x1de4224832d002a)) (q (w 0x19fc3eb87dd0ede 0x196421784e909c6 0x78e06684e10cd2 0x24da434c6df1861) (w 0x196421781e31976 0x138406688690cd2 0x78c65f8cc883c7 0x78e06684e1088a))))) (q (q (q (q (w 0x30c6276829b023d 0x32ee50680d51881 0x7a446b805503b1 0xbe40db85c503de) (w 0xbf413186dd0b36 0x98c6188cbb0632 0x31640f18ca70dba 0x32ee1b584889863)) (q (w 0xa6c22288b7190a 0x1f5c3b789790892 0x147c27484e30cfe 0x19a432c842f08ba) (w 0x32166188c5903c6 0x13fc4fe823d006d 0x22ac36f80a91092 0x330c3ed8828806f))) (q (q (w 0x123c01b84fb133a 0x25c43bc86a1065e 0x1f743b789790e02 0x19fc45287d70faa) (w 0x196445b88ab090e 0x321414d80a90cd2 0xde62c81e31862 0x166c0db85c50aa5)) (q (w 0x1f6e14d88b883c7 0x30c60dd88851529 0x2a5447082fb0631 0x32243ed4c858572) (w 0x1dbc4bc8449065a 0xdc4b0867f0fae 0x19a432c842f019a 0x11c41e403798b2)))) (q (q (q (w 0x78c0f78621065a 0xde01b8570907b 0x273c2c98711118d 0xa6c44f49cf9106) (w 0x13fa644cc89197f 0x123e319848f16f6 0x2dee1a1805f03dd 0x1dbc224832d1911)) (q (w 0x19fc3eb8979085e 0x220c46880cd0cd2 0x15c401b86590542 0x27f415e88e0806f) (w 0xc62644c6d91092 0x332617c8cc391c2 0x332e36c82cd057a 0x63c4f14ccd941a))) (q (q (w 0x15c2667cccb13c7 0xb246448ccf01aa 0x334601b84ed18b2 0x3164164829b1999) (w 0x1f6a668c03719a2 0x334601b8cd10592 0x3082669ccb11709 0x335e5298cd58606)) (q (w 0x334c66b8cb11199 0x1a640b6818d1012 0x2ddc0f34cb191a6 0x191c1818b31045a) (w 0x17c0dc828514a6 0x3e408081050f22 0x19a422e8cb110ce 0x2cc628f88d30d1a))))))) (q (q (q (q (q (q (w 0x32fa658c1bd03d5 0x10bc22280cd1662 0x15c415088830cb2 0xc0c0ff4b319096) (w 0x13842768b3099a7 0xc12598ccd1006e 0x30e661c864704ee 0x30e41818c3b15f9)) (q (w 0x220c2708c3994a6 0x30ee65f80cd0542 0x41404d82b302d1 0x234c61d85708567) (w 0x334459880371576 0x167460d4037853e 0x296e2c98a5a9577 0x2cc6003800b1931))) (q (q (w 0x306e2cd85c10aa5 0x2bf261dc34d08d5 0x31440b44c998606 0x7fc33c83010c82) (w 0xc0c6114cd196ae 0x1dec35485509847 0x2f3a66bc1bb1872 0x33425e7c6790606)) (q (w 0x3fc61d4cd19846 0x284c51188369877 0x288e14f88d09427 0x2fa66cc843058e) (w 0x12cc66cccd9053e 0x328266dc037096a 0x243266ec6df0342 0x336266fc937090e)))) (q (q (q (w 0xdc24684ff097a 0x317a670ccdb0152 0x25c4544846b01f2 0xb1c33f87d50fbe) (w 0x19a432c842f01d2 0x1b7c6504c5f9426 0x209c41b882b19c7 0xa7c50982a118be)) (q (w 0x336c67083d307aa 0x209e14f894887a7 0x6940c8829f1095 0x284e60188829293) (w 0x776334865903b9 0x294a434c86911a1 0xb2436b884b1846 0x77423580f910d2))) (q (q (w 0x252414f8669085e 0x12fc27f83d5104e 0x123427083d30982 0x7760548cdb006e) (w 0x32e41e9c29f1189 0x12342608826891b 0x20aa246ccdb006e 0x6940cd84ff853e)) (q (w 0x273c5ac48278982 0xafc1688a990e92 0x21a6334846b068a 0xcb44a4c1bb14b5) (w 0x1c4443488c6939f 0x10bc33f87d512e2 0x22fc15086690cb2 0xa7c26082c7090e))))) (q (q (q (q (w 0x7742468c5901fa 0x338c27f4869806e 0x130462c882710d2 0x309227fc48d006e) (w 0xa7c50948278452 0x1b5c61c48698542 0x2da441381e69427 0x234408a8a12904f)) (q (w 0x21a4270829f034a 0x2fac0e7882696b3 0x45c32281350f22 0xc1407080ed0506) (w 0xefc1608a531426 0x1a3436b86af0a7a 0x4f414f8ce311a2 0x13fc4348b5919b2))) (q (q (w 0x13840ee8155091a 0x33220eec0370946 0x1b7c1dfc2bb0596 0x13fe14f889e891b) (w 0x66c1508881091a 0x12cc45584c11052 0x13fa413c1dd006e 0xa8444084ed1912)) (q (w 0x7744558827116e 0x284e04a80b090d3 0x147c14f8ccd113d 0x220441388b710d2) (w 0x212a0eec1dd0542 0x772413c9e3030a 0xb1c3ed41dd8536 0xdc260884511a6)))) (q (q (q (w 0x234a01bc29f03ba 0x258414f88698592 0x7743ed81dd006e 0x14ac0b68866806f) (w 0x15c43ef80cd0f36 0x196422e84450cfe 0x182c07c851f0cd2 0x2d6614d88b683bb)) (q (w 0x333c4f188430b66 0x111430580f901fa 0x12d4259851f08ba 0x2fae01b8c5903ba) (w 0x209e41588270b65 0x3204310822d14a5 0x2da2209c5c70826 0x772601c5110a32))) (q (q (w 0x32fa62fcc59006e 0x12d425988d1017e 0x16ca5f5cbeb18be 0x2640224c5f830a) (w 0x2c0074c81839e 0x2faa65cc007001a 0xdc3054beb853e 0x333e07c860a9993)) (q (w 0x15c40668ce310cd 0x33664db845d088a 0x2cce23289cf1665 0x1f543b789710892) (w 0x19a432c842f0fae 0x33644ef867f19b7 0x196430580f901fa 0x6946714cd98cd2)))))) (q (q (q (q (q (w 0x310442d883699c3 0xb2467089370982 0x1e4242dc45d088a 0x2e1c0088055024e) (w 0x3344158c630236 0x273c468844f0982 0x11941a588c715f2 0x1f5c3ea876f12e2)) (q (w 0x2a43348659085e 0x64428580f90946 0x2e1a57cc0fd1096 0x2be433f4c41824e) (w 0x216c4628cc913be 0x3164334865919b2 0x229242dc03717d6 0x121c35084651246))) (q (q (w 0x1f5c3ea897912e2 0x1964217867f11aa 0x20a426080a90cd2 0x22ac666848d116e) (w 0x316442d8a0d113e 0x2aea42dcbeb006e 0xdec3f249238376 0x1f9602a806500be)) (q (w 0x15455dc1270fc5 0x2be608d8b8700be 0x1dec4a185930a9d 0xcb448681bb0696) (w 0x2fae02a8c80970f 0x30242dc29f10b5 0xa6c42d40c184e2 0x318e2e48c8a90b7)))) (q (q (q (w 0x212645c32d03c5 0x21601585c90b96 0x1d245e786491601 0x96430c4cc983fe) (w 0x772666c5950bca 0xb244b04cd98966 0x227401b893919b2 0x216c45c88d30542)) (q (w 0x1541bd87a299b3 0x2112616cc2d00be 0x30b406680e9027e 0x258430580f901fa) (w 0x22e466c851f10d2 0x234c150889d006e 0xde14f829b10b6 0xd5a42dc0c302c9))) (q (q (w 0xa442d689c30ab6 0xc7401783d701f6 0x264c22784650d6e 0x12f4255876f12e2) (w 0x15c430587d70faa 0x10bc34189af0cfe 0xa4601b86690cb2 0x9ca143c0fd050d)) (q (w 0x31944c282738a82 0x2dcc41f85b90356 0x1a7c10d8823106e 0x10bc1638a95165e) (w 0x1cb43ea899312f2 0x19a433f87d70e0a 0x13e427a86590d06 0xdc27584fd0152))))) (q (q (q (w 0x16bc37d88ba8a83 0x1dbc4b88c3b0ab7 0x33c33f87d70faa 0xb245be8cdf01a6) (w 0x19a432c842f0a82 0x13ac27c84f50152 0x2af437d45af806e 0x113c61d8331170e)) (q (w 0x12fc3b78971072e 0x19fc2b887d70faa 0x2df449b8cdf090e 0x19a432c842f0592) (w 0x13ac27c84f50152 0x208e2a085af006e 0xae42ce88e103dd 0x15424488698376))) (w 0x117422287d31177 0x38401b84eb185b 0x66cc82301da 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(12,124521868339641412000743429),(13,792726454290980997),(17,108313439240333),(20,9408979023553701093566),(27,4649124500410815144021),(41,62871559003799854343397511),(44,1040442026653720711),(48,1376296),(66,5132036472545910283324878448820357),(69,3189150858733424164177580376726053472253952017),(83,1843241),(84,67),(87,15089828501747421822980),(89,62870636653085369849487496),(95,139100368142364),(96,1072080858955935917306779172883),(98,981886983952621719),(100,116010960257179),(108,19949194611138482535448580),(114,959366236768223379),(121,959366236432547868),(143,633902376256369086659301900318),(146,1270082716897075218),(148,67102393593621030745907350),(157,12987016787982040137801),(159,37783396443445195127889940),(163,119857573224594),(202,9445746381770133438623),(211,87970996723721),(212,1787953244006555652),(213,314468809833471633322033012780),(214,14093884498193632993367),(216,12618036868861838114889),(225,887308094182588581),(230,10847144907794660253702),(235,9076843046387410583591),(238,418460307121861543627101757525),(239,968361891486400648),(241,132504305901737),(248,1769972931565568044),(251,1022574139598789428403421913126),(253,111225344855152482161532945),(254,108211478959937666016796679),(255,12483674284),(261,105015844151461),(270,13577312602188096593959),(272,14093884496544902029359),(273,14093884491595489370191),(301,990912328840544404),(302,132504104681649),(308,12986944728738130272273),(313,1022660578569722691575259742267),(323,4686017987457581752351),(328,309521583738566580927873064980),(340,3449173),(345,549711271537550549223010877575),(346,1108009767241474203),(347,14020088513050675388461),(353,16979968157),(363,633902378211998707192279056541),(364,1135012671294636187),(373,14093884496542821785631),(380,140200686117036),(386,633902378470275642222282490014),(397,80273342496835),(402,108311694327940),(403,109411205955716),(404,116008275722372),(405,124804368744580),(409,22972247214609227875139588),(410,1459212463857246212),(412,1843368),(417,954875284611965060),(427,2150187984958800258232302042628102),(428,9408884439714182586569),(429,14020088509751603454037),(434,1035945575865450695),(435,963883583378350214),(436,1035941177416278150),(445,12148088979),(449,18777597050402363529304283675741339692),(450,1711437685778710636),(459,15053020595190753755202),(461,112709740839044),(463,1616845598848942160),(464,113809252466820),(466,12987079838376689066064),(467,120406322233476),(468,106390158108042179981795401),(469,68623971457937832039714207002343841796),(471,1585320401457225760),(479,9445881489758484693149),(482,13208337187768711561257),(485,138554573168781),(489,123158188204128),(492,15237582624165011775561),(495,124825649582289029129879566),(501,77078245480477032680317118),(507,123314344747336099095494722),(517,77380661380308926490812592),(521,77380587593332631518388405),(532,1080987069898621072),(533,1071984270166769830),(540,1148550409084117152),(549,1531274456545656852),(552,287231408959917638049996210196),(563,1540282755446259734),(566,113260906135695),(567,314473646385412919117069566022),(582,9408852893622244475037),(583,32702504249664993012297857064014129280337540825118),(584,115465033918161135642271766),(589,1157563659545469103),(591,103367843595028905834700873),(594,287231408923033159851550441492),(596,12987079838376621506589),(600,1035937876733272169),(621,1135030266232471708),(623,299616552193190517850470219807),(639,105565196853300),(662,106389051217826614903808017),(669,1135012670959091868),(672,32071296932910873061062074438553100373),(685,254428802095496240345979802685469670828473060685824004),(693,314473646385417427664969064521),(696,4464580490782332067860),(698,314474553264218049226603929629),(721,69294284817881582947115519375483510850),(726,2150158273491421285300415744196626),(727,32071296932909663581831125450497892373),(728,119989023840511190087385094),(729,554661822953434477520529629334),(734,277331515939624790701357154348),(735,1639378441399271468),(742,1017926228882333860),(743,1135039063399170220),(750,115457101795695841048797263),(751,314470321470415540720478142508),(752,13503521126143398363182),(753,13503584176538181550126),(764,1080995317645164718),(765,1144046262788145326),(773,4464580491881843695638),(797,257522661221316976362240917526),(799,126035018231867610875183154),(800,1153061708313116862),(836,14093884494345342246999),(837,14093884494345342009403),(842,9076816018191502762162),(843,1144052860663316666),(853,77682818922115706425475220),(857,68629589690348594783829128449303920690),(862,1720444884026638398),(863,9408947495606255362220),(865,9482775003198496850098),(867,648584323548848157),(871,131401304367238),(872,113260906021007),(887,12655038458795557503070),(888,2454463750953809599533817541165073),(889,1751958533056086060),(890,1787965337157812228),(891,1391681010508931092),(892,1823994134176776196),(893,1842008532686258180),(894,7748447747163028619411),(895,14352044320389790793794),(896,1878069770264944708),(897,314471832406338143370275766292),(898,126035128930346450903801933),(899,3547445),(900,314473343563590139808772784150),(902,1108016365720617126),(903,3547409),(904,12618036865013211799574),(906,3350805),(907,10441334576763365851202),(908,2892061),(909,3547421),(910,3547423),(911,3350817),(912,761195758267564177),(913,14462706746241732370438),(914,3252519),(916,636364051456536852373513052296),(917,1035941177416278159),(918,14942340130748496445506),(919,26643054691),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(926,3547447),(928,124255820685381),(929,29319661219447290621902879),(931,118209647952019),(932,1040433780048076967),(933,3252537),(934,8892371081156141301896),(937,3547457),(938,26374619235),(940,3252549),(941,262473212563341868572330221634),(942,252563344724350999821138575364),(945,4169450589554852831249),(946,9408884439712504553607),(947,99136086640974748669059080),(948,36574286151890077655572502),(949,80273342496875),(950,14610298737421724516418),(951,3416405),(952,756685010740740136),(953,900800198816596040),(954,954843394345042004),(956,3481969),(957,124806717800596),(959,99136086609449551411879944),(961,711649014467035166),(963,3449175),(965,108203399286036679835312198),(967,9408839397120100843670),(968,864771401797632064),(973,3514721),(974,1067447680156934276),(976,1134987379439861884),(977,1143994578694602878),(978,1080944183911415920),(979,963850593599782998),(980,287233222348656069942127542292),(982,108203399286036679835312166),(983,3481959),(985,14020592917858611003484),(986,61147003104704681136571173945312116802),(988,2271904730338006202848682145497134),(989,14610325770565971460142),(990,2892117),(995,12544348983853698424900),(996,279807698175895011507852148768),(997,386578382959305069783817477890380000296977),(999,446493005199376065034179576246584075616264),(1000,1035908187637710950),(1001,1008886589873487968),(1004,15975402814529660551188),(1005,139650057355385),(1009,810728206269186100),(1010,99517144834064),(1012,886400735498763035596462563366),(1013,309519165997544756919897989124),(1017,117658348609669),(1018,119860593524856),(1025,711654512695975969),(1026,12986944724889504325663),(1029,1693419988264484949),(1030,76171218831155811610493076),(1036,7748727257969558015380193521836111),(1041,32071296932917824384524858556307660885),(1042,1044931881915711621),(1043,37222724842577437673602606644790018076),(1046,140204713058524),(1047,9445818464106941522125),(1054,191583959108452148729640165594774664816410254172110921),(1059,129757943226532),(1062,117110136520868),(1063,118207634505758),(1069,67102393472023290447044755),(1074,1139548160853287132),(1075,67707742059738821945376916),(1076,905329640121639048),(1077,1148541615004549255),(1078,1130524467044843668),(1079,12986944727638283100177),(1080,62870599741582824055120008),(1081,77380587593332632860598448),(1082,1148557009375518910),(1083,99515802632276),(1084,1085494515534733448),(1085,1720444884026662943),(1086,9408969986663605567636),(1087,14020097521897922011165),(1090,77379812613877415105822880),(1091,314474553411778489919564587081),(1093,415998331756530938785947517062),(1098,9408879917969928716454),(1105,99517144924307),(1112,761196308493156485),(1117,67707742059752017494352007),(1118,8486403092793753395252),(1125,140203907670214),(1130,1535796200531099740),(1131,77380661380311127124476073),(1132,954849442665644116),(1133,8052963399303364416785811996065796),(1134,77380144857966262831538351),(1135,8855473082259450224692),(1136,106115355779241),(1137,12618117933655130808342),(1138,563016480854868051),(1139,77380661380308375593943209),(1140,138004548878532),(1141,9445881521647878914225),(1142,29319919496391666742583325),(1143,9445881489758954578080),(1145,67102393539577835217404049),(1146,9408911461862038323398),(1147,631424986976139913703939645503),(1148,4686035998007800537141),(1149,7047444454062500708488),(1155,119688268305299409180672066),(1163,1139534965371338916),(1169,905331289389080724),(1176,7674750854956036792462),(1182,13577312605488242360365),(1188,127006747828393),(1190,68176902094900),(1192,77380661285711338512711744),(1194,5172633493307947841262007134445718),(1201,8855486617253091852492),(1202,14093884496544566927422),(1203,14093884498194169839678),(1204,1720444885033271327),(1205,12618104422856248696854),(1206,940937193163764747767149928516),(1207,1720444882952806462),(1208,3383639),(1209,2810185),(1210,3383607),(1211,1720444885033295903),(1212,3416445),(1213,3121505),(1214,309521886338974382107604516944),(1215,309521886338974382107604516896),(1216,1720444885033271361),(1217,1071984270166614182),(1218,115457101809206640602046526),(1219,1153061708313116883),(1220,1153060609606951132),(1221,1540282755446104086),(1222,9445881522748665798861),(1223,12544308438262644121620),(1224,435807185773826451725500874887),(1225,3383679),(1226,3137917),(1227,9408965512753543889007),(1228,954846142989500446),(1229,9445881516149314142367),(1230,1540278907021344799),(1231,2576175539736601708340871393149008),(1232,1067452076055724084),(1233,106115691282591),(1234,8053751880),(1235,15100477512),(1236,8053850184),(1237,110512998875188),(1238,98961684234292),(1239,4686036011203080994878),(1240,9372081014208897974367),(1241,572025877991956511),(1242,3137879),(1243,106113677393950),(1244,9408708759741464232078),(1245,12618126954048994861078),(1246,11990861078954968186946),(1247,3137889),(1248,38387453493361538668937248),(1249,124826092412252981700476978),(1250,6443139144),(1251,111225640025578959729721392),(1252,6443155528),(1253,1157494381789249600),(1254,103669742959008987713650758),(1255,127005741097029),(1256,105558754000960),(1257,309520676712115436784521445398),(1258,292183169190877664491053039648),(1259,14093884498192559169598),(1260,12986944728738130296861),(1261,12581116359116990316576),(1262,15237582629113283928146),(1263,105559559307328),(1264,12544348966810663755796),(1265,106113676853276),(1266,7010478906672380297358),(1267,81919253839900),(1268,7748766872050815147554488925601854),(1269,8191070527389791600782),(1270,85768350007324),(1271,900801844728102964),(1272,14130714927699797540944),(1273,81921670021172),(1274,1080945831702069300),(1275,262470492037476332793191841836),(1276,77380661434357071499100335),(1277,7822230220958086635652),(1278,1153061705292841119),(1279,720662262109593736),(1280,17046626391),(1281,314474552489441286233616810015),(1282,80273342496888),(1283,8053768264),(1284,1535780805421957152),(1285,3514709),(1286,810736450055700532),(1287,8892375584755768656008),(1288,17614238560735380151456110419145769004),(1289,53199193144132843315757192),(1290,3449209),(1291,124825649627337670324174870),(1292,3383655),(1293,14093884494344469831742),(1294,9445872508952140120240),(1295,8560329678483520290951),(1296,572025880273813596),(1297,138551351017593),(1298,8560158544446727987336),(1299,9445818439365110866080),(1300,14094852773213566066719),(1301,83021986971678),(1302,85838345315523856779345932),(1303,8892235973167320187016),(1304,37783396443450693290033181),(1305,72844274669414608440197254),(1306,117110136520837),(1307,9408979023553500029150),(1308,127558517137613),(1309,8892402627796627202224),(1310,5152286701149998147341654684778638),(1311,1044959372659728548),(1312,14647106643978392584196),(1313,3449161),(1314,257520848017045989605989679112),(1315,257520848017045989606123896840),(1316,9445881522749001547998),(1317,292188911588520833979833901076),(1318,262470492258846274375257702404),(1319,9298240004618700030148),(1320,886400735498763035597200875593),(1321,16980025518),(1322,1878069772278464604),(1323,1589839396126752860),(1324,37783433390982036103757856),(1325,127006747730084),(1326,12618144956902162448454),(1327,127558517031021),(1328,2793801),(1329,8560081976655388745861),(1330,1139538264241840292),(1331,314473646569853338256736239648),(1332,109413085282471),(1333,954875284611965065),(1334,4686035998008136040479),(1335,3514711),(1336,1540282755446382662),(1337,262470492037476336092465086468),(1338,14020097521899197530204),(1339,12544222866021097578525),(1340,12885426217),(1341,1711437685778710620),(1342,37783211994024354570174496),(1343,108203214796074095909396553),(1344,37783433354950489835978772),(1345,37783433390982036238073888),(1346,9445818464106941382829),(1347,140204578291884),(1348,3514697),(1349,9445818464106941120621),(1350,1153027619291390109),(1351,12987016787982039638033),(1352,299617157098853710880593018912),(1353,114860497212373625362620436),(1354,12953493678),(1355,12148129949),(1356,864790645934915612),(1357,1711436585662906451),(1358,279807093712985204193264795680),(1359,9408830389920510238877),(1360,3481929),(1361,900799097895395409),(1362,1139538264241578148),(1363,102762974748764479068676164),(1364,67102393472023290916814995),(1365,6896643234174050055772321172045844),(1366,9408947493956786569375),(1367,12544673243026936209490),(1368,9445881522749001547966),(1369,12618144956902162473030),(1370,1044959372659425413),(1371,4686036008453496561695),(1372,29319919505397767626555414),(1373,54407528654424115141181492),(1374,12618104419007622332435),(1375,63475173286816934754680979),(1376,9408947493956987871391),(1377,4868332964281059952613237246247048),(1378,279803768798001336046537932822),(1379,38386973832974677473402909),(1380,87970863448087),(1381,4868332964281059952614886513688712),(1382,8892267485169968095374),(1383,29319661241973535297241117),(1384,12986944728738600427593),(1385,1544788004811014224),(1386,9445818464107209556049),(1387,87970862522377),(1388,272378244514514778272773226518),(1389,11806425149670294814737),(1390,76169411045732989051043988),(1391,99517748904069),(1392,4612235505416387600413),(1393,9445818464106941358256),(1394,99136086640987943144554504),(1395,7748766872050519959116362566647870),(1396,108203214782563847118676038),(1397,140203907670182),(1398,9445602264933125587089),(1399,102763306875727298473205780),(1400,77077212287142677800280218),(1401,37783433390979286854942740),(1402,38388006981247195207147540),(1403,4686035991410394767380),(1404,36890539458853716002863793613917290548),(1405,14093884496544566927454),(1406,9445881522749001416894),(1407,2150128559605231334346751075393563),(1408,77077544414117043620905126),(1409,633897844481704544924962390160),(1410,8818336396986193051784),(1411,940912111642703345472720765020),(1412,1143980282425827359),(1413,292188911588520833979833827348),(1414,106115020210300),(1415,12953436317),(1416,77380661420849020926410911),(1417,314470925933311840535187865622),(1418,1085495068713197741),(1419,15237582629114827489367),(1420,1572905),(1421,1008923427472842921),(1422,132506990731460),(1423,9445602264932722991264),(1424,1153027619626934417),(1425,140200686117045),(1426,106115355779217),(1427,6641575533350331662388),(1428,3088727),(1429,12986944727088862855199),(1430,9445818464105330712752),(1431,4686036011203080921117),(1432,1135026966690889852),(1433,465538183091277253659857017979144535318592),(1434,14130737436900431929366),(1435,14130737436900431904790),(1436,7231934393004308873268),(1437,8264857500384752599136),(1438,138552693170293),(1439,124257968619629),(1440,14227767337),(1441,8855473099851636269140),(1442,7932901679850289528979),(1443,1148550411634352305),(1444,102765373059703234716409938),(1445,869296994543140880),(1446,16980123822),(1447,12544348966810663952413),(1448,138550546129052),(1449,1108016365787996358),(1450,1474601),(1451,77380661402821424854696095),(1452,138550545711225),(1453,1080973869852729385),(1454,1134993975838171159),(1455,138004548583588),(1456,9445881505703013900445),(1457,1148557007630377119),(1458,9408843898520101027960),(1459,1004420928095117432),(1460,981897982156210240),(1461,1144031963700273247),(1462,208924121661547),(1463,1711436585663029340),(1464,1711436585662906427),(1465,8892344059559182409887),(1466,9408979023553701462238),(1467,139104261415079),(1468,8228216236355917185054),(1469,574468258824028433212132106404),(1470,106115019800604),(1471,77380661380308928101482672),(1472,9445872513898734149806),(1473,1157565308946219072),(1474,1157494381789184064),(1475,5111662450846064102604471368474693),(1476,99135754568059523376398344),(1477,8117535783463230546077),(1478,72845418376549429549342860),(1479,15053047628335000698926),(1480,981902380337037398),(1481,9408947493957323702462),(1482,71939646596761015184359593),(1483,14905473675745324285998),(1484,12987449133546267705376),(1485,9372080983420290474079),(1486,9076798001593164415123),(1487,38388006981253793082736672),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1490,8855446076609772716231),(1491,12987070831177568362525),(1492,138000857333908),(1493,15975623525546219421716),(1494,77379074744117759553290256),(1495,74357498236005667501834374),(1496,77682892857727284460273842),(1497,287231409033736142291944603668),(1498,633902378359595187678180262094),(1499,314473646569911886701293961248),(1500,14093884498194169970782),(1501,77380661420849022000152751),(1502,13023973341919015845950),(1503,126035018231867610875183157),(1504,12101960436988187902025),(1505,7674638256168252850309),(1506,77077913394052657503928489),(1507,12986944721041146249247),(1508,12986944727637813362705),(1509,8855193826645483528232),(1510,2454463750954141640924395534024735),(1511,9408965504507206557855),(1512,2393611563733162671962800794083350),(1513,515044718053547161499015979150),(1514,12986944728738130567197),(1515,557139212270719285252192338054),(1516,13872496543863466156105),(1517,12618036868861838041110),(1518,77380661420849020926435487),(1519,13023932792477858807830),(1520,53199193144132843315724369),(1521,314471832295657678928018063380),(1522,292183169190877664491052728342),(1523,1711506404651393116),(1524,299617157098894243277373513760),(1525,7305698876043176362119),(1526,1724947384947867740),(1527,1753207),(1528,1139543212446990500),(1529,37783211944483109401681952),(1530,9445818460806795862192),(1531,37782510954692559136620573),(1532,9408979019154983493822),(1533,13872496543863466238025),(1534,702630269400391773),(1535,4686036011203080937503),(1536,279807093712985204192258031633),(1537,9408843892471847182400),(1538,15385147571205372026948),(1539,14093884491596093440062),(1540,9445881505702812721327),(1541,12618117933655130808351),(1542,206716307144808),(1543,6494042136800291520647),(1544,314470925933311842184455307286),(1545,37783285731457754636484630),(1546,2535593389368158013301776669999126),(1547,1126035162276708530),(1548,1148550409084076191),(1549,1139543210030604452),(1550,8560194581487600410695),(1551,38388006981247195207467037),(1552,9445881516150320775343),(1553,77380661294709194334920854),(1554,1153061706366836926),(1555,292183169117068167445876023318),(1556,35666890761360860283920413),(1557,1080990362527146057),(1558,4543737650783267326407299140608085),(1559,9445881521099398504670),(1560,9445777906967860551840),(1561,981890833786822802),(1562,108207678930658481849253958),(1563,1153027619291398207),(1564,633902378470167539337812844692),(1565,12618104419007622356999),(1566,14093884498192760496193),(1567,1044931881915957383),(1568,549711874266461908909358743699),(1569,77380144848956864553558185),(1570,111225344864159680946511889),(1571,138554573168844),(1572,9445818463007429746864),(1573,12986944728737324982289),(1574,633902378027517763353822347440),(1575,67707742059733873471946897),(1576,131957436235919),(1577,1032478869355459468289835941907),(1578,37783433390982036237582365),(1579,279805884528888644087987830792),(1580,1376377),(1581,1080973868241920017),(1582,56828391438634602531984890539430002752),(1583,554661822953434477520462520470),(1584,116010624778388),(1585,1153060607593390259),(1586,2576128491667288936085707345477676),(1587,1022438075987951764),(1588,14295171158),(1589,13023973340268137734226),(1590,1067469673342738564),(1591,631423777755100336306609701014),(1592,1153045212618539184),(1593,86321663099000),(1594,102763306875732796166021140),(1595,262463237744553761983627837444),(1596,9298059812248247607377),(1597,1049431629963731025),(1598,111225344864159682557190192),(1599,1008926177124515936),(1600,59848285192545700758487175),(1601,262470492037476332790507159556),(1602,9445602259984517955743),(1603,9445818464107209556137),(1604,77078355922227602391466014),(1605,132502762364997),(1606,981897982156111924),(1607,8560329705974398263431),(1608,119687567288493311217205314),(1609,17614096571487847391846150224063021060),(1610,8117526774614708363397),(1611,9445881521099197178046),(1612,77380661434359819607072927),(1613,1148550412171223221),(1614,1157565304919687264),(1615,963883583378350217),(1616,9445881489759290073248),(1617,106115020234921),(1618,9076870068535266394247),(1619,131953475919984),(1620,4464580491881843695647),(1621,38388006895682650913808457),(1622,77380661380308374654361709),(1623,12618104422856248672275),(1624,1044928033423687813),(1625,8707908162161353261224),(1626,20771479616327491572077834781940203566),(1627,1085475274483900564),(1628,981897982155915292),(1629,123159665344585),(1630,959354692097458312),(1631,105565196853312),(1632,99135754595085519656919108),(1633,9445602264933461205152),(1634,1085495068713132201),(1635,132506319167657),(1636,631419243692872868752778403999),(1637,1148557006153785504),(1638,77380661380311127124451497),(1639,5571461702996110008405),(1640,633902377990552182424838856854),(1641,1148522920823586975),(1642,9445881516150320652447),(1643,631425892784871745313123410068),(1644,37222298835216525015474301682655617109),(1645,513177714460208639451423850251311687213120),(1646,9408852893623049855133),(1647,138546787385416),(1649,9408852893623049855136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595841,get4 s2595841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac359836d0f69 0xcc437d80fb04ea 0x1de43968397089e 0x12fc486876f12e2) (w 0x121c3eb87d50fba 0xb44ac867f0ae2 0x26c442187a116e6 0x1964217845d0592)) (q (w 0x13d405486b10cd2 0x15042d7803709f2 0x208c07680e101d2 0x9ca2a0cc5919b2) (w 0x16e40238c6518ba 0x1ac437588cd0f9e 0x13f4425819109c2 0x25c434c84eb118a))) (q (q (w 0x2a427c84f50e5a 0x154082811a84e7 0x1ace0808c408b5f 0x231c4e7887904e5) (w 0x1acc3c8805f18ba 0x2a64251821b0b5e 0x2cbc510869f1056 0x212c0c884e1085e)) (q (w 0x1f5c3828979118a 0x2a243ea89710d06 0x19a432c867f0fbe 0x9ce01b84eb09fa) (w 0x334074813f1055 0x33c2ad427384e6 0x17c62e455b81a6 0x273c1bd88c70f22)))) (q (q (q (w 0x25c461d855b089e 0x10bc3eb87d50ede 0x22fc05486690cb2 0x19fc375c8c5090e) (w 0x19a432c85af017e 0x212c0c884f909ea 0xdc27588c509fa 0x1c42139c27311a2)) (q (w 0x273c37d88c701f6 0x25c41cb844f0662 0x1f5c3ea84bf0ede 0x1964217867f0ae2) (w 0xdc27c84f50cd2 0x20ac3c8802d13be 0x33407480e101da 0x2a462c854104e6))) (q (q (w 0x18fa139c03709d6 0x1bec13a85418eb6 0x40423587e30022 0x16bc054865901f2) (w 0x1f3e21786691876 0x34c2518af91051 0x1bd4198844f0892 0x46c02f87e3017a)) (q (w 0x19642178c3b0f9e 0x1dbc2d780a90cd2 0x168c38289710eda 0x1a0c33f87d70faa) (w 0x138405486690cb2 0x13f442484f909ea 0x31644558487114a 0x9cc01b84eb141a))))) (q (q (q (q (w 0xaf447081948f9f 0x11aa411c6e5059a 0x1bec07d82750a82 0xb424388a50662) (w 0x113c07380df0fc6 0x168c38289711052 0x1f5c3ea813f0ede 0x1a0c3e7867f019a)) (q (w 0x227c4248823116e 0x13f427a82731156 0x19a432c842f09d6 0x4fe0548c59006e) (w 0x1f544f189711815 0x19640ee867f096a 0x32a44db42738cd2 0x9ce09f8c5904e6))) (q (q (w 0x38407688bb001d 0x12d407c85b310ce 0x111428f81dd0c16 0x1d9c5cb427588ba) (w 0x111c1a585418e5a 0x28844f688010956 0xf5c11282c7165e 0x11945dc804700ca)) (q (w 0x25c44c98a890236 0x1f543ef80f90e0a 0xa4433f860b0fae 0x19642178683135e) (w 0x9d405480370cd2 0x168e62c813f04e6 0x256440f8b870ecd 0x2dcc3908465008e)))) (q (q (q (w 0x2d744b88a890236 0x182c3ea87df01f2 0x19a432c842f0cfe 0xdec3d045b3890e) (w 0x337a3e7c05500be 0x168c16489370b66 0x316409f827304ea 0x9d613a8c2c8b47)) (q (w 0x121c48680fb0b59 0x11940548843095a 0x1f543b78971089e 0x19fc30585710fae) (w 0xb243348659085e 0x1540f3427584ea 0xa4413a4571839e 0x33407480e101da))) (q (q (w 0x4fc62c82730b46 0x3e407e882684e7 0x23140ee860b096a 0x212a13ac45d088a) (w 0x168e13a81911952 0x31620eec4b503b9 0x168e139813f0b46 0xdfc40484050bc1)) (q (w 0x1941a582250f7e 0x127c5dc872d008e 0x12ac223811b08ca 0x1c144b889931512) (w 0x1f543ef8cdb01f2 0xa4433f860b0fae 0x19642178683135e 0x121c45f80a90cd2)))))) (q (q (q (q (q (w 0x316401b813f04ea 0x1baa2d9c2730b46 0x25c425685af093e 0x32a43ea8cdb1096) (w 0x19a432c842f0cfe 0x16cc46880bf006e 0x147c2d18487117e 0x316409f827304ea)) (q (w 0x277c599844e8b47 0x1f5c3ea876f12e2 0x19a432c842f0cfe 0x9d428f85a3019a) (w 0x9ce09f8c5904e6 0x28340cc81dd1051 0x333c4334275913e 0x21222d1c45d088a))) (q (q (w 0x16ce45b882301fa 0x89425584470a81 0xa445dc8a210e0a 0x1f5c0548683135e) (w 0x127c3ef8a891326 0x25c4232834b006e 0x19a432c867f0faa 0x201c2d9813f085e)) (q (w 0x3e408d804700ca 0x121c452889f0c16 0x316409f82750b46 0x166c0f6427584e6) (w 0x22cc4d08c86888f 0x20a224fcb4d046e 0x227c45581dd059e 0x33414888b718b2)))) (q (q (q (w 0x776139813f04ea 0x77441182871091 0x9d40668291116e 0x316409f8273113e) (w 0xcc46494037806e 0x77618e8a72827f 0x9ce529822903cd 0x74c13ac59303d5)) (q (w 0xde14f8036850f 0xa46370840d0a79 0x14f637382631519 0x23a22a0c12d0195) (w 0x168e4c4859b0b82 0x14ba2d9c0550ee5 0xa6c01b45e187e6 0x23241648b6c806f))) (q (q (w 0x25e44c986b905d2 0x19a433f87d70faa 0xdc32c85a70b56 0x24ba305c037115e) (w 0x1304259883b19ba 0x25342d585a50d3a 0x1f5c4bc829f1192 0x224c33486590cfe)) (q (w 0x182c4a988af0542 0x2efc3eb460b806e 0x10bc2d586690cfe 0xdc30585a90cb2) (w 0x16ae1e5802a806f 0x5cc42f460b8aa6 0x9ce14182728dd7 0x2b72413c4e1132d))))) (q (q (q (q (w 0x31440b3483b94a6 0x23a60db8aa49177 0x253608081051409 0x265e4b58a550f09) (w 0x1a0c27589b18966 0x277e2f4856e939f 0x278e20784190fe9 0x25aa4f6c1811791)) (q (w 0x2f9254cc0fd09da 0x3f456ec4ed02f2 0x1b7464d8640965f 0x2e404a8a949667) (w 0xfcc203881d04c2 0x2b3404a8a5296bb 0x106404344218842 0x74405c80b10036))) (q (q (w 0x294c16980950496 0xa4628482908037 0x1dbc61d855b089d 0x1d3c3a8897107b2) (w 0x914174830b085e 0x303c5024509895a 0x46c07080ed0506 0x2dce0988bd696db)) (q (w 0xa143fa81e510e5 0x281413c80e116e6 0x9345b6805f00aa 0x2574370819114a6) (w 0x10840c8895d0522 0x2812148c19112ba 0x384076842180aa 0x1fd2370c86716da)))) (q (q (q (w 0x2cd417548738a22 0xf7457f42eb89fa 0x5740ad86bd0482 0x1d4c38e87fd0616) (w 0x13f44b5878d14de 0x9345bd415b82e2 0x32dc54b854d0786 0x6ec24380e90ef6)) (q (w 0x1d1414a415d8b36 0x1c443ad81cd0c7e 0x1cba1eecc3b08d6 0x29bc31f87fd130a) (w 0x1a0c39283dd0f0a 0x25ac4da898087bb 0xba41ee890709f2 0xf7625584bd085e))) (q (q (w 0x17c119822d03cd 0x16bc1818a050da6 0x25040e88b008e4b 0x10bc4ce8711068a) (w 0x1f9412581e68e5f 0x2b6a3a2c1bb103a 0xa540e2874502ea 0x1e343a9873d05ce)) (q (w 0x1c92397c72f0fcb 0x257c397885f0a16 0x193410d83dd0e5f 0xafc168864704da) (w 0x242c142877b152e 0xdec0cd848701d2 0x130442081bb03b6 0x1304420815d12ae))))))) (q (q (q (q (q (q (w 0x11745f780a9088a 0x269a1eec037126a 0xa1c23589410696 0x28143bb805512e2) (w 0x57440680ed1692 0x1a640dd842f088a 0x1d54391415d86f6 0x270c14a8c3b0e22)) (q (w 0x1fc43f3873d12e2 0x1cbc34182e914f6 0x86c323826d0c9a 0xb4448582850ef6) (w 0x121c0748a97057e 0x6ec0ed842f0336 0xc240ae895706f6 0x1cbe27a855a8e47))) (q (q (w 0xf641d582a91876 0x1f9c3f689a712e2 0x1a0c57a8a7b01a6 0x164c0ec43ab885e) (w 0x17c10681e703de 0x9dc502872505b6 0xa1443e85af0c8e 0xa1a3aac37b0376)) (q (w 0x1ea4502894100aa 0x142c3aa80cd01da 0xdec0dd8191134e 0x1c043c287108eab) (w 0x164c196890b1282 0x85c2a685510b3a 0xa143bd827705b6 0x21f634c81bb085e)))) (q (q (q (w 0x90411f83b915fd 0xc2c0a181410d4e 0x13ec3a9871b0fde 0x2d2458587811416) (w 0xb9c0b8887d019a 0xeac4af875510be 0x2a421787231082 0xc240ae89570d32)) (q (w 0x24d41ee845d17de 0x17c502415d806e 0xdda0b8c5af0236 0xf6c247813f0762) (w 0x1a9c319868514a2 0xd2c232834b0d42 0x2a843f782871282 0x2bd402a89711432))) (q (q (w 0x1ddc3be8a0b0982 0x3b45a48841140a 0xdec0b880cd01d2 0x3fc42f8191134e) (w 0x57407c80fd01f6 0x2fbc054842f126a 0x57601b81bb08ba 0x12243fa83371245)) (q (w 0x61439285190a22 0x19343238a9706f6 0x9060dd80e9050a 0x7bc172823d0615) (w 0xee41048c7b13ee 0x28b42988b710d4e 0x1d4c38d87950fde 0x1e043b78a0b00aa))))) (q (q (q (q (w 0x3340768b49140a 0x304c5f284e910fa 0xdec120884102fe 0xc240dd845d088a) (w 0x12cc56e885f0a3e 0x9064e7895f085e 0x15443ca832d0e01 0xb6c20382170a62)) (q (w 0x1c844ab8277103a 0x6ec40682850ef6 0x1c5a172c4b30d32 0x1a9c1dc812509d2) (w 0x28b40a08ba70d42 0x282c38d87950fde 0x2d2425287810ede 0x21040bf82e5019a))) (q (q (w 0x3f407d885f18be 0x147c259824101f2 0x10bc222830902ba 0xdc22e8bef0152) (w 0xaa461d855a824b 0x2bdc3f387ed12e2 0x13042178c85160e 0x130444384f909ea)) (q (w 0x217c4d382c71082 0x338c4af86831366 0x2d744e9415d834a 0x255c4a684e100be) (w 0x63c21c88670e4a 0x193449a845d088a 0x25340768adf0c8e 0x217c0c78a950dc2)))) (q (q (q (w 0x257c1638841184e 0x57449a84b3139e 0x10bc22e844506f6 0x57615c88e10376) (w 0x572120c0511321 0x233c22e8bef0152 0x257a0aec037024a 0x338c4ab85670ba6)) (q (w 0x12240e2859b0696 0x79c0f789411216 0x1541438a1910d2 0x3b45a48a050eee) (w 0x217c0c7837b02e2 0x23840ae80f901fa 0x111409288cf0572 0x6ec22e8bef085e))) (q (q (w 0x30444a04125806e 0x20743a2801b038a 0x6e4d3819114a6 0x142419680850aa1) (w 0x17c00d80a302f6 0x6444d38171129a 0x1dec1bd82d51082 0xa14326886512ae)) (q (w 0x21601b84a30376 0x255c042815b10bd 0x294c326821b10ca 0x12fc25182e9050a) (w 0xdc0dd82d51082 0x1ebc3fe89e8810b 0xa443c48a6f12ae 0x269c4a687110696)))))) (q (q (q (q (q (w 0xcb460d895682b7 0x1dbc3fe844f180e 0x13f44b5878514de 0xa1c4a0815b10be) (w 0x3340768a0500aa 0x6ec21784a3010a 0xba401b837b12ba 0x17042cd854c810b)) (q (w 0x30ec397844c82b7 0x25c41ec876f12d6 0x914185874f0ea2 0x253402f801b02f6) (w 0x10bc0c889a702e2 0xba41bd82d51082 0x6ec3bd815b12ae 0x13f43f2896a82bb))) (q (q (w 0x56c4ab815d10be 0xa143bd8a5304da 0x1c444a0415d8376 0x1544b88287134e) (w 0x3b42268a050eee 0x10bc042815d019a 0xdc1bd895d0376 0x1fd42678c62810b)) (q (w 0xa1461c85070a02 0x30220aec6d70376 0x73c43581e704e6 0x6ec3578a530b92) (w 0x26a2148c6d70d1a 0x250414884a30f52 0x3b45028055050e 0x2144af815d019a)))) (q (q (q (w 0x11745f780a90612 0xdec28f895d0376 0xb244674085806e 0xdc4ae808505cb) (w 0x112463d8a08810b 0x335c354832d0a9a 0x210425a877b1872 0x294a1d5c1bb05aa)) (q (w 0x25c423583451902 0x28144a6877700aa 0x10bc06680ed089a 0xeac4af43b986f6) (w 0x5fc5f284e109d6 0x217c1dc82c9119e 0xb5442084b5184e 0x24d422e8bef085e))) (q (q (w 0x21601b895d010a 0x9cc1b283e902d1 0x294c0e780991902 0x3b45028055050e) (w 0xdec243819102e2 0x1dbc55742738376 0x14c42da87950aa2 0x20744ab84071802)) (q (w 0x12d43bd872102b6 0x6ec16a884102fe 0x7ac0e78a52850f 0x1543ca853118f6) (w 0x3b42268a050ede 0x10bc0bf8287019a 0x9cc49a84b506f6 0xb54420845d01f2))))) (q (q (q (q (w 0x217c17280370376 0x4944ae808501fa 0x9d44a04085806e 0x25c414a8711038a) (w 0x914185874f12ea 0x56c4ab801b02f6 0x2534076805f0ef6 0x10bc22e827301f2)) (q (w 0xba40dd82d51082 0xbaa00dc2c9119e 0x233c00d885f01fa 0x2534139401b8592) (w 0x245c3218304824b 0xd0c43581250582 0x281402a8291099e 0x257c36b815d01da))) (q (q (w 0x2fbc222890b0036 0xb241bd81bb08ba 0x7bc1138a528037 0x1ac2ce812583d6) (w 0x6c244415d8376 0x6e22e844502ba 0xa1452986471931 0x1894315801a84e7)) (q (w 0x21401b865d12ba 0x2162598caa8037 0x9d602f80550f41 0x1532143c3c30b9d) (w 0x9cc182429198da 0xa1432382c10592 0xb9633b8c2884e7 0x31b2092c1bb0249)))) (q (q (q (w 0xbae2a7854d004e 0xc163218647050a 0xeae1aa81cb0c75 0x158a120c2570481) (w 0x32d21dcc5d70392 0x4043f143db8b6e 0x123e108819487bb 0x6e01b801b1169)) (q (w 0x129641482cf113d 0xd0a25fc5f70da5 0x15419544fb837a 0x166c092815b00be) (w 0x28da284c1bb06f6 0x154a2adc5f10cf2 0x56a315c5c3066e 0x1464439415b8a86))) (q (q (w 0x1c5e28489568dc3 0x1c8e0ff874913bd 0x1c9626284cf1919 0xd9a397c0550f49) (w 0x314436947458be2 0xcec2a9475582d2 0x1aca3f2c59d037a 0x62c0b885370a66)) (q (w 0x1f920c5c0cd02e3 0x21960de833b0b56 0x1e8a435c2970035 0x22c2439c1050202) (w 0x89c0ec487d830a 0xadc0d586b8910f 0x13d43f387050ffa 0x285c3c28a6f09f2)))))))) (q (q (q (q (q (q (q (w 0x174c388856b0696 0x1c163418661085e 0x2c3c0e881bd03cd 0x21043828941062a) (w 0x255c054801b15c2 0x17c07c86830dce 0x257c4d9885f129a 0x24d44d480370dbe)) (q (w 0xa4c35c4907806e 0x1ddc50c89930ace 0x13d407d813f089e 0x15ac1a5870509f2) (w 0x1a0c330842f0ba6 0xc542c98c3e8acf 0xb42b3894103a6 0x62c0b880df140a))) (q (q (w 0x242c57088411162 0x26cc42f8907090e 0x6944ab895f0d06 0x233c5f786e70dbe) (w 0xdc00d845d126a 0x21920b8c86b0152 0x5c44ae418b80c6 0x13ac4cb4171806e)) (q (w 0x12cc330866f0d06 0x111465d456792ba 0x2192382c51f08ba 0xdc485806b021e) (w 0xe4c1f687f490cb 0x29cc2ce80790916 0x2e422480bb065a 0x35c40e876f04c2)))) (q (q (q (w 0xfcc1fe83f90f0a 0x2c2c420816d02ee 0xb945f289d312d6 0x21944a6885f09da) (w 0x10bc382890b00d6 0x257425988f10cc2 0x159c4af86dd12ae 0x5c443588cf01f2)) (q (w 0x11745f780370036 0x1f9401d832490cb 0x6bc2da81eb0aa6 0x1f962ce827f0d4e) (w 0x30c382890b00d6 0x1c1c3f7816902ca 0x2c2c3c08a0b09c2 0x63c43380cd089a))) (q (q (w 0x10bc22e844505fe 0x12cc01b851f0cc2 0x219a458c01b04de 0x2f94585816d019a) (w 0x257c458885f09da 0x10bc22e84450ace 0x233c28f801b0cc2 0x21940b8895d0966)) (q (w 0x2bca2b3c03710d6 0x11742228867019a 0x2102458c683085e 0x22c40b6819917ee) (w 0x147c330895f09d6 0x1f92458c95d0966 0x3340b481650186 0x149c19b8c1c8fcb))))) (q (q (q (q (w 0x1f9427086e108ca 0x1c14485806b0b3a 0x25c43ca87ef04de 0x1ddc3b78a0b0e0e) (w 0x219c066844d0f02 0x117422282ff031e 0x12cc28f8661085e 0x5c443288b112ba)) (q (w 0xdc43588cf0036 0x1f9607e885e82e3 0x2fbc01b856702e2 0x2b4c0d8417188ba) (w 0x180454045678802 0x12cc2178683035a 0x1dbc4c987950a4e 0x12cc217844d0eee))) (q (q (w 0x6c431989cc90cb 0x13ac458c56b0696 0x13ac43249078ba6 0x4a6180812890cb) (w 0x6c491c297119d 0x265461e4975806e 0x26cc42f498194f6 0x2b844208a8d1323)) (q (w 0x166c41e49958d06 0x123c42082170982 0x98c330853d032a 0x187c2068c9e891f) (w 0x25042ca8879172a 0x1ff414a86c10aba 0x1e14537873d0c7e 0x7cc11b896b0f1a)))) (q (q (q (w 0x13f4183826f01fa 0x257c341848f10be 0xdc217845d1402 0xb7c155836b0cc2) (w 0x2502183c2630632 0x3542608ccd0f52 0x217c420821701fa 0xc1c4fe848d05f2)) (q (w 0xdc33081a50632 0x100c4ed430784c6 0x68c420881d14ee 0x2102247c16d0332) (w 0x2fbc58780fd17a2 0x13b4247831905fa 0x2144af89fd10be 0x117418389350966))) (q (q (w 0x98c01b8661085e 0xa540cc8c36860f 0x1e3406a873d1082 0x9bc07e896b1616) (w 0x27f442f84ed17de 0x26a425988f912be 0x242c0358a2f038a 0x198422e8263060e)) (q (w 0xaec4204307806e 0x1a0c4ca8ae111c2 0xabc33c88ba8a7b 0x9544708b570c82) (w 0x6944fe82ff0a16 0xc3454386cc8abb 0x1d9c40e430d84aa 0x7140f3804700ca)))))) (q (q (q (q (q (w 0xc3418c82df052a 0x138427b86790b5a 0x1ea40608b0b1282 0x157442f80fd133a) (w 0x25c4550827f035e 0x1ddc3be873d0e0e 0x3545a784c10f02 0x257c246884116a2)) (q (w 0x6945f7826f0a7a 0x198413e842f08ba 0x25d4183895711e2 0xdc00d817112ba) (w 0x11343de8526861b 0xdac1868488891b 0x257a186c45d088a 0x5f456744f791f2))) (q (q (w 0xaec40e8841080e 0x14f64fe88e104c2 0x2e458782350631 0x101c0b6881d04c2) (w 0x274c5f2884107e6 0x217c27680fd05ca 0x12cc27b8bef0a7a 0xc34485806b1352)) (q (w 0x10bc22e830712ae 0xdc4ae81710036 0x6641df417192ea 0xd541a88c82860f) (w 0xd563728922861b 0x122400d803702e2 0x272a1dfc45d088a 0x21c45a644f7852e)))) (q (q (q (w 0x149c0be83f3103a 0x217c3ca818f0a56 0x29dc25a88ed0ede 0x13ac49182cf1082) (w 0x6c2178355126a 0xd56035803702e2 0x13da29ec59d0ec9 0x6c0b8869906aa)) (q (w 0x7fa1aac3bf006e 0x24d212bc2570496 0x233c4e586e509d6 0x2c2442f43bf8d32) (w 0x233c0d288231996 0x15761b3857689ef 0x29dc2d6c2cf1081 0x28044b587850ede))) (q (q (w 0x268c6614765885e 0x1ef60c782cd057a 0x2b9a41ec0d51081 0x296c4a085d3061a) (w 0x255c13f81af002e 0xecc256832d0b46 0x3540608be3089e 0x198421782cf1082)) (q (w 0xbd400d826f11e2 0x1dbc3c6870712be 0x1ff43c487af0f0a 0xd5407e896b14de) (w 0x332c500882310be 0x21ac27b88cf034a 0x5e01b8171126a 0x128c268883d17c5))))) (q (q (q (q (w 0x217c4af80fd002e 0x13dc0d288231996 0x198449a886b119e 0x5e01b81710036) (w 0x30642f80fd0ec9 0x217c186c4ed1495 0x210406a84b50f7a 0x21ac4678bef059e)) (q (w 0x6c330845d002e 0x5e1aa803702e2 0x5c608081050f21 0xd5633785d31161) (w 0x19dc07e8b3710f5 0xf41b344ad89d6 0x168e025876689a3 0x1b343d7c2cd05f1))) (q (q (w 0x20f6025877e9047 0x21ae18c816d0a51 0x1a3436583ef15f9 0x4fe18e813e87df) (w 0xbe45fc85f31699 0xb340e14871859a 0x17042c7854b0a9a 0x12d442041c38a86)) (q (w 0x2262247c48f0332 0xdc458c0170532 0x23e616488b49177 0x46a45dc0371176) (w 0xfe4293492380ae 0x1814344835692eb 0x181629383fd1032 0xa6444c87bd0181)))) (q (q (q (w 0x1812060c4eb0d62 0xbc4b889930f2a 0x2b1c58587770ede 0x198421780d514ee) (w 0x46a302c4eb0cde 0x12d4302438b8716 0x1b8c4ab85ad0c0b 0x26a405488bb0182)) (q (w 0x1a26438895e8183 0x1e32060c9410182 0x25ac06a88851756 0xb3c07e8841169a) (w 0x70c3de84f710be 0x9f4330857904de 0x6bc52d4819834a 0x354227832d04fe))) (q (q (w 0x1c1c3b782cf1082 0x9bc4b5878d0f0a 0x1ef427b885f01fa 0x20644ab858b1132) (w 0x19842178705126a 0x1b94244444f8cde 0xdac22e8445089e 0x250445d80c10d12)) (q (w 0xcec0e0854e8183 0x30606088f8889f 0x17a450e44f78536 0xa940304689969a) (w 0x1c165ad8888854b 0x1a2240cc8e103d9 0x17cc2b7488584ba 0x22cc2c488809113))))))) (q (q (q (q (q (q (w 0x9742f4861891f3 0xb2444288f8932b 0x30445d8579057a 0x6ec0ad488589ee) (w 0x23843a481e882b7 0x150c15c81bb11d2 0x2294035881891d3 0xb3415e82c90e92)) (q (w 0x13dc45d8579110a 0x221416488ac910b 0xb240e144f789ee 0x1a220e1c4b1112e) (w 0xb2465384b184c6 0x265e14d88ac910b 0x161c0e182c9110a 0x15e427b836b0b1a))) (q (q (w 0x225a0e1c0c11176 0x1842c486e30542 0x22442c4893e89ef 0x30427b88ba9123) (w 0x1d2440c44f78386 0x1ac4348996927f 0x181441849b59206 0x2424480890f114a)) (q (w 0xb243a481ed00d6 0xb3418a82bd059e 0x15e405484f7136a 0x1b9437180c11176) (w 0x329a27bc1c30db2 0x30ac44b86e311d2 0x1b8c27b858d0b0e 0x22ec2bc80c10386)))) (q (q (q (w 0x70e035893e8183 0x251c2e086e31329 0x2d340e188930b12 0x24ec48282cd057a) (w 0x3044a580370af2 0x251c37188848387 0x70c2c685871126 0x252c49d80370af2)) (q (w 0x252c45840c18182 0x21aa0e1c2c9116a 0x1dbc11b83f30f2a 0x12d453b86190c42) (w 0x9744d485c109d6 0x15e4217857f12ae 0x3f43b2893489ef 0x13f41178319034a))) (q (q (w 0x2384035885f1032 0x1ac427b88990f7a 0x27e227bc5791216 0x15e42bf895704ba) (w 0x24d425a830c8c0b 0x1ef4665885f034a 0x13dc4af86051132 0xaf406086730386)) (q (w 0xb3c42080d5169a 0x70e16488b50cc2 0x2074293806717c1 0x2ecc3b7817d0f2a) (w 0x23b425a8a7710be 0xefc18a8317126a 0x35433081c30dca 0x242c42088b5169a))))) (q (q (q (q (w 0x70e16482cf085e 0xc3640c82330c31 0x1f2a1dfc29b0385 0xc32039c14300e6) (w 0x26840358b4d11c2 0xefc45288811166 0x15e416482bd0d32 0x70c01b857b0b06)) (q (w 0x1b8c653430d8182 0x70c01b857b061a 0x123a0e1c0c10592 0x63c49a885f09da) (w 0x2872186c42f034a 0x15f418c8957046e 0x226400b88e10af2 0x2d3445a830d16aa))) (q (q (w 0x70c06082bd0592 0x15f4483430d9296 0x1b944e58957126a 0x1a64217830d0dc6) (w 0xc360e180c10ce6 0x70c1868581006d 0x2c3b940c18182 0x233a0e1c00d000e)) (q (w 0x2222186c0c1197e 0xefe33c81ff0e92 0x22fc247c15d1105 0x29e2302c58709ef) (w 0x13dc18647658182 0x231a27bc0c10eca 0xdc27b858102b6 0x1d94441830d119e)))) (q (q (q (w 0x1814466415b8182 0xdc186876502b6 0x1862060c0c1119e 0x334a0adc233044e) (w 0x163c42343018602 0xfbc2fc8ab0861b 0xe0e2ea838287df 0x27404c82390ab9)) (q (w 0x13de07588d8813b 0x18aa2aec50d0f1d 0x146457845f98b32 0x18ae36f8bdc8c0b) (w 0x29d23b2c6651771 0xc74199478f8cae 0xcce32b8bfa863b 0x3623e5c66d1309))) (q (q (w 0x1a6459c40d98152 0x1d7618f875c908f 0x177215bc65f056d 0x19d41dc45dd8cda) (w 0x168e2c585a28773 0x3012435c4f3151d 0x19bc51448858cba 0x7de33981f69113)) (q (w 0xd5a0fec67703f9 0xc8c3ad4357863e 0xace00482b28647 0xeaa1edc5a507b5) (w 0x164c47443ab81fe 0xe0e2d383828eb7 0xb5a04ec2310139 0x15f42b542d785fe)))))) (q (q (q (q (q (w 0xd562be83548ad7 0x22a449c677165d 0x61457c408b82de 0x61e0c382409163) (w 0xaca120c5a90645 0x37c35942b38746 0xb5e36e82d68647 0x2eca2d4c4b50a61)) (q (w 0xa5c45a46b3885e 0x174c3ae48bb8182 0x2c6444c475d8bb2 0x4945328a6a91b3) (w 0x23a62a181bb1292 0x2366060830911b1 0x236445d815d1215 0x15f4474894082bb))) (q (q (w 0x57438b836b0af2 0x111445d88d9002e 0x4ac0b240179296 0x1c5e0a489e482bb) (w 0x12fe28c8303097d 0x21d643a822f15d5 0x136411484930c81 0x17042cc84130c32)) (q (w 0x294c2f682d51312 0x3232209c6d50d1a 0x160c49648bb8a32 0x160c44b48d9911e) (w 0x162449948e98af6 0x2f2c38248ed911e 0xeec1a1470596b6 0x17b430b43818702)))) (q (q (q (w 0x1b54209841d14a6 0xa7c06044138b82 0x327c5ca40c1802e 0x10760fc85e910f2) (w 0x185e459857b1159 0x24221eec10507b9 0x15ec481487980d6 0x25c0b449059212)) (q (w 0x150c2c88a3e920f 0x5a41f180b89277 0xcf42a8493f812e 0x134c3fa49478b92) (w 0x8a40ff49858992 0x150c0de8ab4932b 0x270e2c38608936b 0xcf4005800d0649))) (q (q (w 0xf5c3dd49cd8682 0x19bc233849111b6 0x17863c985e08f77 0x1244234822512dd) (w 0x25c44c9866f0f76 0x236e27684688f77 0x273e1cc839d0a39 0x134e26484d31919)) (q (w 0x274e27a843508d1 0x10824edc437195d 0x1cd45c7442180be 0xc641178b4c93cb) (w 0x1ab456a852893d3 0x313428e49f98946 0x132632084c90d5a 0x28ba356c5ed105a))))) (q (q (q (q (w 0x974356482d80d6 0x7da356cb4d05f2 0xaf435641c7838e 0x1ab622e851f059a) (w 0x147c1508b1b1139 0xa84441489d9172 0x17b422e84c9049a 0x25c45ed88be8993)) (q (w 0x27e430c87930b32 0x25442e084c90452 0x5cc276851f0d32 0x212c07e82d51056) (w 0x233444f8a530bda 0x8a443a88c68453 0x8a644f88cd14a6 0x32340ff851119a9))) (q (q (w 0x266c16482cd057a 0x22ca264c98d05fe 0xa2264c4c90592 0x30ba014c2cd05f2) (w 0xa8444745018a02 0x7541b0857690eb 0x30ac48248838bea 0x1440488044911f)) (q (w 0x1160ff83a7039e 0x156a1dfc593077d 0x9445a6455b8a0e 0x132626486ac920b) (w 0x12e61fd84b90a61 0x2f4a264c5fd0991 0x7fa356c0b7042a 0xc84232425384a6)))) (q (q (q (w 0x2fc252431f863e 0x15ac31a8354817f 0x1296078845a86ab 0x2ba2b5c04f0235) (w 0x2292057c31f13b6 0xbc1ab431f890a 0x16821abc46508d2 0x25462a885530a86)) (q (w 0x227637184c91139 0x2636422817310c5 0x234a4cdc0ef0fc5 0x1b8c62142298452) (w 0x7b40e88b4c93f3 0x20fc16a88b29413 0x17044fc89d0943b 0x22744594a298b36))) (q (q (w 0x22245c282291636 0x18a433f87d51326 0x1a640aa80fd08d2 0xa6c62c851f0cd2) (w 0x1b8c3de4229853e 0x227658d88491166 0x227c4b885e113f1 0x166c2e085090452)) (q (w 0xa7c14d8c590bfa 0x18a45ef852e8453 0x17863348be90802 0x17844668b1b1165) (w 0x316428f80fd0452 0x227a114c29f0536 0x28b62fe8509113a 0x18943148c6b0a5d))))))))) (q (q (q (q (q (q (q (q (w 0x32245f484011172 0x147c3348b1b113a 0x234a51bc29b18b2 0x7dc4ee88c7077e) (w 0x18a4297828f0f26 0x1dec0f981f90c4a 0x294c5f484010bc2 0x227c46681bb01e2)) (q (w 0xa7c1148a2d146e 0x316428f86690536 0xa3e0b980be8453 0x28221dfc89d1199) (w 0x17862c9806504c2 0x1784403817d017d 0x322445c8355115a 0xa3c51683bf113e))) (q (q (w 0x245c64a43bf8a3e 0x16bc32987910682 0xdec42582850ef6 0xefc58d81bb01e2) (w 0x147c14d829f051e 0x8a6114816d18b2 0x3044e88b1b1359 0xa6c1148c590a3e)) (q (w 0x2c6c45f4229853e 0x3ec52043bf914a 0x2c6c64488b8913b 0xddc0098334922f) (w 0x5c45f54a0986fa 0x12fc1a0832506ca 0x294c32386ab179e 0xdec346828504e6)))) (q (q (q (w 0x234c42581bb01e2 0xa6c48b829f113e 0x138462c851f08ba 0xdac11484ed09d6) (w 0x421b8abc82e3 0xdf4009804d0e16 0x2a41a581fd06ee 0x245c247889e8003)) (q (w 0x76c28f829b077e 0x8a427684eb18b2 0x8ea026c29f02e2 0x117c2b041718bee) (w 0xa6c26441fd8c72 0x1342bd8b83194e 0x1c241f98a288453 0x316406082f501fa))) (q (q (w 0x28ba21bc04d0b02 0x17045a6806b02b6 0x31643de843710a2 0x1b8c02685810af2) (w 0x329a0adc2290fb6 0x56c4e842298af6 0x1342c080c10452 0x1b8c2bc84b082b7)) (q (w 0x329c62c804d132e 0xa6c1df415b82b6 0x316428f84850453 0x56e0ad804d0b0e) (w 0x22fa1dfc587121d 0x32fa21bc587090a 0x31620adc29f02b6 0x123e0ad845f8a12))))) (q (q (q (q (w 0x13262bd82c91199 0x231a21bc4371199 0x2332264c4c90592 0x1d6c45f45618eb6) (w 0x6ec49d85610b0e 0x56c0268c590992 0x1cbc092415b891e 0x16cc092448f86f6)) (q (w 0x15e4247858706f6 0x56e14f815a891f 0x316428f85810451 0x117c4cb8485009a) (w 0x32fc37184b08453 0x316402685090af2 0x223a114c29f0452 0x8a4026845f890a))) (q (q (w 0xefe1df895a8963 0x203a264c5e11035 0x5f426485870bc2 0x20c42c3883e8993) (w 0x121421b84c9059e 0x56c0268c590962 0x161c18f44378452 0x121424782a3143a)) (q (w 0x117c0bf8579136a 0x134114815b086e 0x160445f404d98b2 0x1604487415b918e) (w 0x16044524229928a 0x15ec46342a3915a 0x13443a431f919a 0x10ec54f44378672)))) (q (q (q (w 0x22ac58d83d288bf 0x120c02684370536 0x10de02a87d2809b 0x123e0e083410aa1) (w 0x1cda258c6e3119d 0x60440044c98de6 0x179c5a9450982fe 0x15bc534856c8ac3)) (q (w 0x65415c825c8b67 0x2a2c35245e1858a 0x5c4c8895c8bcf 0x1a962858b60802f) (w 0x230a355c22f163d 0x22a2379c8c1009a 0x1dd2384c8a70182 0x202a385c04d0182))) (q (q (w 0xa6c3f1472f8cca 0x1d6e12481e68e6f 0x196e32c865b114d 0x1a8e35186250d4d) (w 0x1af627785d90d79 0x330222fc4cb08bd 0xf9447a47db8afa 0x20061dd8423174a)) (q (w 0x203e2f8835f11e9 0x22bc454801b13cd 0x214616689a29063 0x21d6465804315d5) (w 0x245e0e0877b1569 0x12ec3ba8b8b001d 0x230a49dc4a30966 0x1edc2df4991806e)))))) (q (q (q (q (q (w 0x13ac1aa45bf8e6a 0x18c631887d88f6f 0xf6a3ecc06d0235 0x2dc435089978d0a) (w 0x265a514c4bb143b 0x17c21b49978d0e 0x28b665181e6886f 0x1c26454804d0e11)) (q (w 0xc3251bc34b1589 0xa7c3c84a3f8b82 0xa4e14987688f23 0x31ba2e4c5c90aa1) (w 0x5a433d83ed07e2 0x34606885b087e3 0x192c2f5836908ed 0x16c633d86cd0c82))) (q (q (w 0x149a520c8e50899 0x11ec3ba4a4b89e2 0x1326264824694a3 0xf6a345c2ef0d15) (w 0x16dc4b64a5b85e6 0xf1c2a84a69865e 0x290632c8a4094e7 0x11da53ac5b50d3d)) (q (w 0x12ac3504a798a2e 0xe8414f87f48957 0x1a72540c3a70736 0x12f45344a8b8b6e) (w 0x1e841678cb8897b 0x1e6c29384b3096a 0x161c200880b0fbe 0x28143ba87730cca)))) (q (q (q (w 0x11fc23d848118fe 0xe9c1d08a8116d2 0x28aa534c4e10736 0xfda547c45d05ea) (w 0x2bec293863314fe 0x69c1bf4aaf8802 0x2e841fb832f0896 0x1ccc39a8aaf09de)) (q (w 0x63c63e86090406 0x264c544879b0ef2 0x1f743c1876f1432 0x174c3eb87d50fbe) (w 0x100417782f505e6 0x1dcc44787d11016 0x19f463f8a050eea 0x11fc23d84810cc6))) (q (q (w 0x17f45478a6908ee 0xca4193831b0ed6 0xe9c1d08a8116d2 0x8cc2fd43f78736) (w 0x32e22fdc5730ada 0x17f45274663858e 0x28823c1c3250656 0x1f4433e85fb0af2)) (q (w 0x1a843f389930f96 0xe84193832b0bfa 0x195c34183f70d62 0x11e43ba43f7940a) (w 0xfdc49d84c118fe 0xb2416387a1001e 0xe845408b69064a 0x2942007c39b074e))))) (q (q (q (q (w 0x1cda1fbc67f0cb2 0x149a007ca05001e 0x24ec3d044798966 0x1dcc20082c90a4e) (w 0x13845408b690902 0x141463f829b0fc6 0xe841cd800f0f46 0x70a2fdc3a7064a)) (q (w 0x28541fb85870902 0xe8433585fb0f2e 0xe843fa83a70736 0x198a1fbc39b074e) (w 0x1e842598a9102e6 0x196414d87e30592 0x1dd433584010b0e 0x28ac5028c7f0ee6))) (q (q (w 0x11dc23f848108f6 0x1174194832707ee 0xe9c1d08a8116d2 0x3c3d1867b0736) (w 0x12ec079845a801f 0x1c2c3c140f38946 0xe9c502800f1722 0x70c2ce839b0742)) (q (w 0xfde1d3839b0742 0xe841d384850385 0x2e4401b87750736 0xe9c1cd83a1001e) (w 0xe6c1d083a70fea 0x70c2c487f48387 0xe841d383f70ee2 0x120c63f41c38736)))) (q (q (q (w 0x1004271852687ef 0x198e32b86a08bf7 0x1e8419987d712f2 0x3c5c886690e16) (w 0x28141d3839b0742 0x13dc22d47718386 0x1dc425184bb1972 0xdc3ba8329064a)) (q (w 0x2e4438587a10b0e 0xe9c1cd83a1001e 0x1dd41fb81c3140a 0x3c5c88587006e) (w 0x28141d3839b0742 0x164c3e844f78386 0x1d64504834b054a 0x1a8c2db8c91149e))) (q (q (w 0xc6c3b5832b0bfa 0x25e42c38037064a 0x10042938a890fae 0x1e8419987df0f36) (w 0x2e4450286690e16 0xe9c1cd83a1001e 0xdc3ba83f70386 0x2e4450281c30b0e)) (q (w 0xe9c1cd83a1001e 0x265c10d8a96854b 0x100429384e90d46 0x116c2418c7f09ba) (w 0xc6c15287e301e2 0xdc3ba8329064a 0x1e6c3eb89790b0e 0x70c33483330fbe))))))) (q (q (q (q (q (q (w 0x281438587a109ee 0xe6c1d0800f1722 0x129439b42a5874e 0xdc3ba82a50946) (w 0x2e440e18a050b0e 0xe841cd8329001e 0x11aa007c3a7064a 0x25720e1c62d0c6a)) (q (w 0x255a152c0c10cba 0x29843ed431b8b16 0xb6a192c42f0892 0xe6e15581f305fa) (w 0x1e9a1c9c4150725 0x2bca1d0c05500be 0x1bdc13f86370c7a 0x14450f43a78cba))) (q (q (w 0xd7e1af856087ef 0x13de05d83e70161 0x13b451b419d833a 0x13a41fa8ab88ac3) (w 0x1bde2dc86a28c7b 0x1c2e32b84bb0de1 0x54a191c1850645 0x5cc29542d985b2)) (q (w 0x5f438547378976 0x28fc27d8b1c8e17 0x1dae13181e889f7 0x2dfa3b8c2c9188d) (w 0x166c31047838db6 0xe8c26e47a78b86 0x13ac5cf493b8732 0xf8c1de8c8c943f)))) (q (q (q (w 0x2c0c36544938926 0x42408187e29457 0x294611b81fe947f 0x3232530c4111919) (w 0x2942534c40d082e 0xaac310861f042e 0x298e1308a6294a3 0x2a0629384b3114d)) (q (w 0x1ace259865d0d65 0x149a547c6811505 0x19742598a5794ae 0x86c50e86a6955f) (w 0x23bc58746a7961e 0x106c64648ef8332 0x20c6418811a943b 0xd7a558c27b0195))) (q (q (w 0x170c58e435f8cfa 0x2b1651088b6957b 0x2b1e45285871165 0x120c4548037114d) (w 0x2d544404acf88fe 0x227a56ac06515a7 0x5340b14add8302 0xf9c0b68493020e)) (q (w 0x28542c3880a829b 0x149c20887971166 0x21240bb84f3100e 0xfcc45384d9029a) (w 0xe8c45583bd0946 0x11ec24088a50cca 0x13662408708829b 0x15e4151867d16a5))))) (q (q (q (q (w 0x1c245b184fe95cf 0x2bac0a688b895d7 0x2b9c25183f31522 0xf9428f83e109b2) (w 0x11fc455414d8e12 0x536384866b029a 0x19fc31282f50d75 0x1e4c3cb8993142a)) (q (w 0x128c1f984f30a4e 0x22ac1f084d915ce 0x1aee38483e50a6a 0x2a44575c47b0cb5) (w 0x292436c889f02f2 0xfcc35d88b90cf6 0xf8426c8ae70946 0x1c241f285351156))) (q (q (w 0x53235dc66b0926 0x1c2435d884915d6 0x58c04a8b4c829b 0x2124403889f020e) (w 0x5b40b9817d02fe 0x128c1f9866b1522 0x196c24c87090926 0xef464684cd1052)) (q (w 0x53439288ab09a6 0x170427d8880899b 0x108c27dc2a30b1a 0xef426684d9114a) (w 0x5360a6872509a6 0x362266c4fb1149 0x11944b58015005e 0x1dbc4b8844d0892)))) (q (q (q (w 0x13ac29387950f26 0x9ec0ff40d9885e 0x1f8c0f180df0196 0x23c440887d0686) (w 0x229421284230b1a 0x12640b28163046a 0x36445481070926 0x61432b813d0cd6)) (q (w 0x22dc1f98a6d1092 0xe8c24a88ab0946 0x136c45383bd09ae 0x3644548481029a) (w 0x22dc32b84a307e6 0x136c335813d1156 0x13fa06fc8a7029a 0x108c1518c2f0dba))) (q (q (w 0xe8c24b84930902 0x22e40a683bd09ae 0x21d41b3449581be 0x108c15184d39196) (w 0x2d54183888089f7 0x1aee14f889f0dba 0x9840f681d1161d 0x23e430b84ff00d2)) (q (w 0x125427d86bb084e 0x136c1d180df1172 0x15e40a683bd09ae 0x102456340df8a6a) (w 0xef42618c8d14d2 0xbdc0b3442781be 0x227c42481270312 0x74c14f8a6d0fc6)))))) (q (q (q (q (q (w 0x232c2158b951172 0x13741f283e107ce 0x124c25183f3191a 0x22ac0a688b7077a) (w 0x161c4598cc5084e 0x163444089b50a86 0x15e415180df114a 0x1a0c2758a5685ef)) (q (w 0xbdc1d184fb1172 0x195c1de84a307e6 0x109c455814d116e 0x121406f847b1152) (w 0x11144d540df81be 0x109e24088a885ef 0x37c17b88a7006e 0x13ee23d88a8892b))) (q (q (w 0xf740b147258cd2 0x52e0cb80750296 0x192410584570aa1 0x1bb42da86c9184a) (w 0x2c411e8b250c1e 0x22e433c8ac10296 0xfcc26f83a91092 0xf9445588a50946)) (q (w 0x10a40cb8ad507ce 0x1de43ef879b1276 0x135c392867f0fba 0x125429a84230746) (w 0x22cc06f8493077a 0x13ec0a688b70cae 0x14d421183a309ae 0x52e24a814d077a)))) (q (q (q (w 0x2882105c6dd185d 0x53425188b701be 0x2c9c0f1888a8753 0xd8c0568377065a) (w 0x15740b181ff068a 0x21240838ac1179e 0x2a443ef81791512 0x17f42aa86570cfe)) (q (w 0x2b5445284990cfa 0x22dc06f88ab032e 0xe8c21283f30946 0x82c44f85e509b6) (w 0x135c24b83a91172 0x52c0a683bd0a6a 0x11ec240866b0926 0x82c0bf889e815b))) (q (q (w 0xea626584971052 0x104416b8add100d 0x19e41d48c8d09ba 0x1e6c29384eb1172) (w 0x19fc54888490fbe 0xdc33484df114e 0x128c1f980ad1152 0x37c32b83bd0926)) (q (w 0x22dc29a88ab0296 0x13cc50140ad829a 0x59411a8b0e8297 0x124c424810713d6) (w 0x23ba16bc49902da 0x13cc45c83a98dba 0xef42088c8d05ae 0x11ec26d42d784ce))))) (q (q (q (q (w 0x13fa22bc51f029a 0x1e6c293845705ae 0x199c548867f0fbe 0x195c06f80ad115a) (w 0x128c1f9814d116e 0xe8c23d84d685af 0x147c16b842508af 0xb5e240814d077a)) (q (w 0xb5e16b85351155 0xb5c29a84570845 0xb5e0a683bd0902 0x132c64683cf0d4d) (w 0x229c1de84a31142 0x25e416b88a9006e 0x195c06f867f0fae 0x22b4333814d116e))) (q (q (w 0x1c4222bc89f015a 0xbfc42480fd11ca 0x32342048c25114a 0xef425185390986) (w 0xb5c4548037114e 0x37c33f87d512e2 0x199c0a688b70cae 0x102644f80ad115a)) (q (w 0x102449d84850845 0xdc45383bd08ae 0x17f406f82d71152 0x2982204c29f029a) (w 0x2124403882908be 0x2a4426f818102fe 0x195c1de84a307e6 0x229c05688ad0cce)))) (q (q (q (w 0x37c16b88a9006e 0x53445b84091166 0x12562618a6888af 0x1b7432086130631) (w 0x5b4424889f05fe 0x22ac54884df08ae 0xfcc20488b3092a 0x22dc32b84930946)) (q (w 0x2b44568667029a 0xb5c4548037114e 0x288445c40ad81be 0x53445b80df015a) (w 0x22d2056c8b50946 0x235452040df853e 0xb5e203852c829b 0x102628785151919))) (q (q (w 0x1ab20eec01503b9 0x115e1278193012a 0x208a249c4d91169 0x32a24ac6d90cf6) (w 0x25c64644978ca2 0x144c33d8b748987 0xcbc55344d78bd6 0xd7e2c7835e89b3)) (q (w 0x149a26ec11108ed 0x2b3a26fc4ef07ea 0x22d445584870546 0x85404344ef83a6) (w 0x2e405883c109f7 0x22dc385880704c2 0x20a407b847b0e12 0x73c0018009161e)))))))) (q (q (q (q (q (w 0x46c277866b0076 0xa8c452803f00aa 0x228ac8b503a6 0x25c450c8a8907e6) (w 0x1f543ef82610172 0x195c385867f100e 0x22a438482a3116e 0x111423d8485135a)) (q (w 0x240ed813d01ee 0x74c456803b0006 0x46c27788b50cd6 0x20a2296c03f00aa) (w 0x2bac33f4535961e 0x124c1518797142a 0x17ae23d88a68a73 0x100c29c8531096a))) (q (q (w 0x5cc45a8493114a 0x2294151870a8a73 0x14e445b84810c27 0x74c29681a3100e) (w 0x14b627788b50cd6 0x195c25d8bf3184d 0x1c2427680fd116e 0x19ac0b9852d1152)) (q (w 0x3da277c4ef116a 0x63c2d78515090a 0x212228ac0030012 0x14d409e851509de) (w 0x13cc4d744ef839e 0x15e416f8849116e 0x206418c8a8d059e 0x2c3c45c81f90492)))) (q (q (q (w 0x13bc02a88b5060e 0x5c456145158332 0x17ac45440918122 0x312c54884ed0966) (w 0x1e6c048880702ee 0xccc37487df05fa 0x22d428f86990cae 0x24645988a50802)) (q (w 0xc2404880bf116d 0x22d445686671052 0xbec04c87168123 0x24442483dd0b5e) (w 0x206422385790b3a 0x15400181f90492 0x20a428a819909de 0x362048c829161e))) (q (q (w 0x22e433588a9080e 0x22cc64784b3100e 0x22dc13085430a7a 0x124c02c8a2f0b22) (w 0x1964048805509de 0x164c6474059916a 0x36645480bf8a86 0x22d445785870036)) (q (w 0x1d344598059114a 0x16602a84ef0122 0x22dc32b81771799 0x201c45487090cd2) (w 0x22d40f68261017e 0x154277874d1166 0x16bc45288490b26 0x24402c89e71356))))) (q (q (q (q (w 0x229202cc8290332 0x1d344598587090e 0x1644558acf09de 0x185a048c8b500aa) (w 0x15e40f6809104c6 0x22d402c88ab159e 0x212202cc4ef00aa 0x16bc2e888ab095a)) (q (w 0x10ac45c842f090e 0xd7429e88a701ee 0x2fc45288a9090a 0x98c45986170b0e) (w 0x2445a857903da 0x4f427780550006 0x1c2c4d6409180b2 0x1c24334801b116e))) (q (q (w 0x98405f88071152 0x15445a88af03da 0x22da05fc05909de 0x22a438486690e16) (w 0x2442c980be82e3 0x22cc2008000817f 0x201c13081ed0b36 0x13bc02a81db02e2)) (q (w 0x1f5450c897100b2 0x195c33f87df1512 0x2fc45686670122 0x22d44548709116e) (w 0x22bc454801b135a 0x11ec07b40bf8122 0xc00481090236 0x2fc56788aa81ef)))) (q (q (q (w 0x15445a809101ee 0x22ca048c059027a 0x12ec5178a91080e 0x5c445b88a50cae) (w 0x22d422e86690e12 0x161c29e88a4817f 0x7b413188b30c2e 0x17fc45940f78af2)) (q (w 0x1a0c131897f176e 0x22dc0f686570976 0x117405f87090af2 0x22d20b8c8b50cca) (w 0x12d437844478cd6 0x1204453865b114a 0x22d405f88a908f6 0x15407b88b4817f))) (q (q (w 0x5c406c40f789de 0x22e413184f30c2e 0x2fc2bc80f703da 0x63c4038849088e) (w 0x2440b68a0d0346 0xc2402a84ef00b2 0x19ec35f4059916a 0x2fe0318cb08123)) (q (w 0x27da06cc1a309fd 0x99c05d40f789ce 0x1af43da41718346 0x22cc46f84010f96) (w 0x199450d88ad1142 0x88f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,487341180580526220116010055510389334278160),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,80273342496881),(11,711638568166678613),(12,124521868339641412000743429),(13,6235476935654773530676),(17,108313439240333),(20,1148557009711145153),(27,66527433515093),(34,4442337983676669886665730991202436),(38,139102516093015),(41,62871559003799854343397511),(44,869293695471509556),(48,1376296),(57,386578382959305066760764996040463898279953),(66,4686035998007800537161),(69,389300641935232441916208542080267184160785),(72,9408924967162288283820),(78,609136323133382041685091147919),(83,1843241),(84,67),(86,121510062096436),(87,123625283160018689361895428),(89,62870636653085369849487496),(95,1044945625811304581),(96,16979255381),(98,981886983952621719),(100,116010960257179),(104,14647097636781151133702),(108,810736453344501812),(111,12080128052),(114,959366236768223379),(121,527425932573040667241065750621),(123,17614238573113873849913672600012554271),(143,633902376256369086659301900318),(146,1139538261221646472),(148,77077212197062438848536726),(157,12987016787982040137801),(159,262470492295739760873408970758),(163,119857573224594),(165,38388006895682650443612191),(166,4612231011163079090196),(173,8486403099393105141824),(174,67103463518288104782012566),(184,8892267498363100954760),(195,6383334645262242160775),(197,9298239987572444135557),(202,9445746381770133438623),(206,62569032400989367489888392),(211,87970996723721),(212,1787953244006555652),(213,314468809833471633322033012780),(214,14093884498193632993367),(216,12618036868861838114889),(225,1540298698364862486),(227,124825428261900238379884585),(230,10847144907794660253702),(235,9076843046387410583591),(238,32039854985043498058162197),(239,968361891486400648),(241,132504305901737),(248,1769972931565568044),(251,124825428261900238379884582),(253,111225344855152482161532945),(254,886400735498763035596999549011),(255,12483674284),(261,9408965510005369061569),(270,13577312602188096593959),(272,14093884496544902029359),(273,14093884491595489370191),(276,9371981927318366920809),(288,3652860698394811244615),(297,1085469776657350801),(299,102266461036689),(301,990912328840544404),(302,132504104681649),(308,12986944728738130272273),(313,77380661434346622715986068),(314,1135000024628928636),(323,1135039063399112876),(327,9334489385648750075935),(328,70126036420842894237401220),(329,299616552156283516154450272295),(337,8486403092796035375156),(338,65978550116437),(340,3449173),(345,8191286701821508419719),(346,1108009767241474203),(347,14020088513050473570349),(353,16979968157),(363,106389641527148872808505361),(364,5111711971772587458231506138464396),(370,3579082729299630088221),(373,8560307180278673342613),(379,117111478714420),(380,140200686117036),(384,140200551743647),(386,9113736524087724253348),(387,1153061705292783773),(390,132506990731428),(397,1080929888313614377),(398,2804229396311381688324),(399,8855473088856117289024),(401,999920074226901139),(402,2353039319605706712966174352154692),(403,109411205955716),(404,116008275722372),(405,124804368744580),(409,13872514559911377379401),(410,1459212463857246212),(412,1843368),(417,954875284611965060),(426,4685981958111276752969),(427,465525886210969631695190643370592223985736),(428,9408884439714182586569),(429,14020088509751603454037),(431,132506655056079),(434,1035945575865450695),(435,963883583378350214),(436,1035941177416278150),(445,12148088979),(448,954878033323925636),(449,279808000370424893023302664236),(450,1711437685778710636),(453,905331837735452820),(457,70125261608051102956265608),(459,15053020595190753755202),(461,1148556456263803036),(463,1616845598848942160),(464,963863238788849750),(466,12987079838376689066064),(467,4612100396325907234836),(468,1148550409084076189),(469,3837386685927465140231),(471,1585320401457225760),(476,13208377720715449483311),(479,9372026963314640625769),(482,13208337187768711561257),(485,138554573168781),(489,123158188204128),(492,15237582624165011775561),(493,309519165997544756919495245870),(494,810735354235617332),(495,124825649582289029129879566),(501,77078245480477032680317118),(503,633902378470275652120437309614),(504,631416523351564853400065794198),(507,8560329678483520364679),(516,8228216242956611608628),(517,77380661380308926490812592),(521,77078356138428974694473909),(526,4888635188481643205678709427503273),(528,92918531563640),(531,110512998891572),(532,1080987069898621072),(533,1071984270166769830),(539,1008899235062554720),(540,1148550409084117152),(547,34897455255101128006898961210571597881426959646772),(549,1531274456545656852),(551,1044959371854258309),(552,287231408959917638049996210196),(555,62871669760833736603304081),(559,1148538315798208669),(563,1540282755446259734),(566,113260906135695),(567,314473646385412919117069566022),(572,12987070831177568526416),(582,287231409033736142291944996884),(583,1062973771169046661),(584,115465033918161135642271766),(585,139101711269940),(586,9408979025751449460929),(587,8375767650058347118739),(589,1157563659545469103),(591,42540427792649619819203062224611311668),(594,990909030104334517),(596,12987079838376621506589),(597,14020088513050675208277),(600,1157564208629350464),(604,12986944719391476154397),(606,940937193163764750515459170377),(607,9408965512752537133215),(609,65893984251314717351600180),(612,262462633281657466569179332624),(614,5132046380903403782527465351356468),(616,963883583378350223),(617,9408924972110023606472),(619,1148557009375387855),(620,102762974748764479068676169),(621,1135030266232471708),(622,9076798001593970114721),(623,12987079838376689000521),(635,7637744768020833730696),(637,112160656171140),(639,105565196853300),(640,77380661420846272550281435),(644,702640713217089569),(669,1135012670959091868),(672,63475505413778654446649491),(685,1148557008704381135),(686,1148538315932745878),(688,279805582297411222430007156758),(691,279805582297442758076450619465),(693,720658413684662407),(696,792729753027379335),(698,314474553264218049226603929629),(721,12101573059248096878609),(724,12986944723789992427549),(725,623994324093648022934819766405),(726,139101173907484),(727,761196308627357831),(728,42540468476322859470383818767812706438),(729,74357719601440902301991080),(734,277331515939624790701357154348),(735,37480722275684918933962796),(740,1139534964297597092),(742,1017926228882333860),(743,1135039063399170220),(750,14093884496543895789647),(751,314470321470415540720478142508),(752,9445818456957498335391),(753,13503584176538181550126),(755,63143522693401077372461681260232605788),(764,132504910110884),(765,106389641527147773230243913),(770,9408771818932743168154),(773,623994323909180582197724250245),(777,38219361806433259219312642482256453649),(779,8855473082259047522356),(789,9408965512753745240223),(792,15975416359963360264212),(797,257522661221316976362240917526),(798,29319661214948090383171606),(799,126035018231867610875183154),(800,1153061708313116862),(813,116560313131125),(817,1711436586065797212),(836,77380587593332633263153328),(837,1720444884563640379),(842,9076816018191502762162),(843,1144052860663316666),(849,208915598770268),(850,9445881507352281342109),(853,1153027619224346784),(857,37782510954693660795731988),(861,9408924944068651196468),(865,9482775003198496850098),(867,648584323548848157),(871,131401304367238),(872,113260906021007),(880,1148540514217484408),(885,711634718332035101),(887,12655038458795557503070),(889,9335016377178527531072),(890,1787965337157812228),(891,1711436585461579821),(892,1823994134176776196),(893,1842008532686258180),(894,7748447747163028619411),(895,14352044320389790793794),(896,1878069770264944708),(897,314471832406338143370275766292),(898,1080973873006977129),(899,3547445),(900,1139528365549494324),(901,309521584181288440345229762577),(902,1108016365720617126),(903,3547409),(904,12618036865013211799574),(906,3350805),(908,2892061),(909,3547421),(910,3547423),(911,3350817),(912,761195758267564177),(913,609139345669368582630597296297),(916,636364051456536852373513052296),(917,1035941177416278159),(918,14942340130748496445506),(919,1693423287000694869),(920,1783483730447679532),(921,1819512527466643500),(922,1842030525603495980),(923,12987070831177568083997),(926,3547447),(928,124255820685381),(929,29319661219447290621902879),(930,77077839584549018143350918),(931,118209647952019),(932,1040433780048076967),(933,3252537),(934,8892371081156141301896),(937,3547457),(938,42374213577184149730500987348122329238),(940,3252549),(941,7121231435306550722696),(942,314470926228392185669124931588),(945,4169450589554852831249),(946,14093884498194371297374),(947,99136086640974748669059080),(948,36574286151890077655572502),(949,8892375584755768672420),(950,14610298737421724516418),(951,3416405),(952,1080994216388599989),(953,900800198816596040),(954,954843394345042004),(956,3481969),(957,124806717800596),(959,99136086609449551411879944),(961,77077913376038260135559344),(963,3449175),(965,108203399286036679835312198),(967,14020097521899533074524),(968,864771401797632121),(973,3514721),(974,1067447680156934276),(976,1134987379439861884),(977,1143994578694602878),(978,1080944183911415920),(979,9445818447612454764713),(980,287233222348656069942127542292),(982,108203399286036679835312166),(983,140204712665279),(985,14020592917858611003484),(986,61147003104704681136571173945312116802),(987,4685981958111478079561),(988,2271904730338006202848682145497134),(989,68623971425745345577507974570825662468),(990,1153060605781155999),(995,12544348983853698424900),(996,279807698175895011507852148768),(997,14093884498193834369086),(999,1135006623242199164),(1000,1035908187637710950),(1001,1008886589873487968),(1004,495226796502209649289674670212),(1005,99136086636478846428848196),(1009,810728206269186100),(1010,86869472370711),(1012,886400735498763035596462563366),(1013,309519165997544756919897989124),(1017,117658348609669),(1018,119860593524856),(1024,5172608730276253891985721718800581),(1025,711654512695975969),(1026,12986944724889504325663),(1029,1693419988264484949),(1030,76171218831155811610493076),(1031,9408884439714182652111),(1042,1044931881915711621),(1043,9408965512751395758175),(1046,1085478024068276390),(1047,9445818464106941522125),(1048,4340881364678619720060063023792156),(1053,58035486812987758201766036),(1054,99136086609449551411879953),(1059,9334935305787561263156),(1062,117110136520868),(1063,118207634505758),(1064,139101174489247),(1069,67102393472023290447044755),(1074,314474553190503132176749076500),(1075,67707742059738821945376916),(1076,905329640121639048),(1077,12987079847173117173777),(1078,1130524467044843668),(1079,12986944727638283100177),(1080,140204712976577),(1081,1144001726661034110),(1082,140203907670151),(1083,99515802632276),(1084,1080956828496298056),(1085,1720444884026662943),(1087,14020097521897922011165),(1089,9076838540037728886919),(1090,1878069770600489028),(1091,126455716831366),(1092,1720563082667417631),(1095,1080990367828877417),(1096,8855473075661977755750),(1097,3579082729299630366751),(1098,9408879917969928716454),(1102,1787976885251268612),(1105,99517144924307),(1112,4503239680035853999751134572609588),(1117,77077249230186365381238836),(1118,8486403092793753395252),(1125,140203907670214),(1131,77380661380311127124476073),(1132,8486511172590022500448),(1133,103367511445549188005486614),(1134,77380144857966262831538351),(1135,8855473082259450224692),(1136,106115355779241),(1137,12618117933655130808342),(1139,77380661380308375593943209),(1140,1080956277666685031),(1141,9445881521647878914225),(1142,8855446054064213532768),(1143,1153061705292841117),(1145,67102393539577835217404049),(1146,9408911461862038323398),(1147,631424986976139913703939645503),(1149,7047444454062500708488),(1154,139104395731121),(1155,67103020796430335752716433),(1163,1044952223686230149),(1169,905311496099233927),(1176,7674750854956036792462),(1181,1135030266232430748),(1182,13577312605488242360365),(1183,512564606734553706001419346056),(1187,1139534964834541732),(1188,127006747828393),(1190,87421308928120),(1192,8855500114856961704100),(1194,5172633493307947841262007134445718),(1201,8855486617253091852492),(1202,14093884496544566927422),(1203,14093884498194169839678),(1204,1720444885033271327),(1205,12618104422856248696854),(1206,940937193163764747767149928516),(1207,1720444882952806462),(1208,3383639),(1209,2810185),(1210,12987016787982040137807),(1211,1720444885033295903),(1212,3416445),(1213,3121505),(1214,309521886338974382107604516944),(1215,309521886338974382107604516896),(1216,38388006981253792948478017),(1217,1071984270166614182),(1218,1139532216055480440),(1219,1153061708313116883),(1220,1153060609606951132),(1221,1540282755446104086),(1222,9371657643955940237345),(1223,12544308438262644121620),(1224,7896071221203576725568),(1225,3383679),(1226,105015844151468),(1227,37783470270965980770877486),(1228,954846142989500446),(1229,7859123705256610938932),(1230,1540278907021344799),(1231,2576175539736601708340871393149008),(1232,1067452076055724084),(1233,106115691282591),(1234,8053751880),(1235,15100477512),(1236,8053850184),(1237,110512998875188),(1238,98961684234292),(1239,4686036011203080994878),(1240,2535603293493636195937989807480854),(1241,572025877991956511),(1242,1044962121438535813),(1243,106113677393950),(1244,9408708759741464232078),(1245,12618126954048994861078),(1246,11990861078954968186946),(1247,3137889),(1248,38387453493361538668937248),(1249,111225640025578960065265737),(1250,6443139144),(1251,111225640025578959729721392),(1252,6443155528),(1253,1157494381789249600),(1254,119861063303365),(1255,1008928926440464542),(1256,105558754000960),(1257,12618144968447303016470),(1258,292183169190877664491053039648),(1259,14093884498192559169598),(1260,12986944728738130296861),(1261,1540295950055694355),(1262,15237582629113283928146),(1263,74357830281905344559308966),(1264,12544348966810663755796),(1265,1013429776952729720),(1266,277332120402588641210264829996),(1267,81919253839900),(1268,9445872482559699771552),(1269,8191070527389791600782),(1270,12986944727637813633041),(1271,900801844728102964),(1272,14130714927699797540944),(1273,81921670021172),(1274,1080945831702069300),(1275,262470492037476332793191841836),(1276,76473450484245892672528553),(1277,7822230220958086635652),(1278,1153061705292841119),(1279,720662262109593736),(1280,17046626391),(1282,80273342496888),(1283,8053768264),(1284,812186592599899358982828531782),(1285,3514709),(1287,8892375584755768656008),(1288,17614238560735380151456110419145769004),(1289,53199193144132843315757192),(1290,3449209),(1291,124825649627337670324174870),(1292,3383655),(1293,14093884494344469831742),(1294,72845824353563129039429684),(1295,38388006981253792948477984),(1296,572025880273813596),(1297,138551351017593),(1298,8560158544446727987336),(1299,9445818439365110866080),(1300,63140865388220205712173265938429624349),(1301,42540468498610616544782824195403022480),(1302,7121258456904314945672),(1304,37783396443450693290033181),(1305,72844274669414608440197254),(1306,117110136520837),(1307,279805582297442755326731616278),(1308,127558517137613),(1309,8892402627796627202224),(1310,5152286701149998147341654684778638),(1311,968372886065676340),(1313,3449161),(1314,257520848017045989605989679112),(1315,257520848017045989606123896840),(1316,9445881522749001547998),(1317,12986944727638283509791),(1318,262470492258846274375257702404),(1319,9298240004618700030148),(1320,9445818460806795747504),(1321,16980025518),(1322,1878069772278464604),(1323,37783433390982036238073936),(1324,37783433390982036103757856),(1325,2576175538829759688598220408610874),(1326,12618144956902162448454),(1327,127558517031021),(1329,8560158537849054044293),(1330,1139538264241840292),(1331,314473646569853338256736239648),(1333,954875284611965065),(1334,4686035998008136040479),(1335,3514711),(1336,1540282755446382662),(1337,1017935025579524260),(1338,1711498158918287476),(1339,12544222866021097578525),(1340,77078097766906256881344662),(1341,1711437685778710620),(1342,37783211994024354570174496),(1343,108203214796074095909396553),(1344,871573867366738158696725610548),(1345,37783433390982036238073888),(1346,9445818464106941382829),(1347,140204578291884),(1348,3514697),(1349,114852565098911132782657613),(1350,1153027619291390109),(1351,75864707389307297498628128),(1352,299617157098853710880593018912),(1353,114860497212373625362620436),(1354,12953493678),(1355,12148129949),(1356,12618104424505516138527),(1357,1711436585662906451),(1358,279807093712985204193264795680),(1359,9408830389920510238877),(1360,3481929),(1361,900799097895395409),(1362,1139538264241578148),(1364,67102393472023290916814995),(1365,6896643234174050055772321172045844),(1366,9408947493956786569375),(1367,4612235510914549981264),(1368,7748474768760792842387),(1369,12618144956902162473030),(1370,1044959372659425413),(1371,4686036008453496561695),(1372,29319919505397767626555414),(1373,54407528654424115141181492),(1374,132506654974148),(1375,63475173286816934754680979),(1377,4868332964281059952613237246247048),(1378,76168968035611853554679860),(1379,8855337974270226407476),(1380,87970863448087),(1381,4868332964281059952614886513688712),(1382,8892267485169968095374),(1384,12986944728738600427593),(1385,12080971828),(1387,87970862522377),(1388,272378244514514778272773226518),(1389,11806425149670294814737),(1391,99517748904069),(1392,4612235505416387600413),(1393,9445818464106941358256),(1394,99136086640987943144554504),(1396,108203214782563847118676038),(1398,9445602264933125587089),(1399,102763306875727298473205780),(1403,4686035991410394767380),(1405,14093884496544566927454),(1406,9445881522749001416894),(1408,77077544414117043620905126),(1410,8818336396986193051784),(1413,292188911588520833979833827348),(1414,106115020210300),(1415,12953436317),(1416,77380661420849020926410911),(1417,314470925933311840535187865622),(1418,1085495068713197741),(1419,15237582629114827489367),(1420,1572905),(1421,1008923427472842921),(1422,132506990731460),(1424,1153027619626934417),(1425,140200686117045),(1426,106115355779217),(1428,3088727),(1429,12986944727088862855199),(1430,9445818464105330712752),(1432,1135026966690889852),(1433,9408924967160811864245),(1437,8264857500384752599136),(1438,138552693170293),(1439,124257968619629),(1440,14227767337),(1441,8855473099851636269140),(1442,7932901679850289528979),(1443,1148550411634352305),(1444,102765373059703234716409938),(1445,869296994543140880),(1446,16980123822),(1448,138550546129052),(1452,138550545711225),(1455,138004548583588),(1457,1148557007630377119),(1458,9408843898520101027960),(1459,1004420928095117432),(1460,981897982156210240),(1461,1144031963700273247),(1463,1711436585663029340),(1464,1711436585662906427),(1467,139104261415079),(1468,8228216236355917185054),(1469,574468258824028433212132106404),(1470,106115019800604),(1471,77380661380308928101482672),(1472,9445872513898734149806),(1474,1157494381789184064),(1476,99135754568059523376398344),(1478,72845418376549429549342860),(1481,9408947493957323702462),(1482,71939646596761015184359593),(1484,12987449133546267705376),(1485,9372080983420290474079),(1486,9076798001593164415123),(1488,122408425186410819356295234),(1489,119688342092277903713206338),(1492,138000857333908),(1494,77379074744117759553290256),(1495,74357498236005667501834374),(1496,77682892857727284460273842),(1498,633902378359595187678180262094),(1500,14093884498194169970782),(1501,77380661420849022000152751),(1502,13023973341919015845950),(1504,12101960436988187902025),(1505,7674638256168252850309),(1506,77077913394052657503928489),(1507,12986944721041146249247),(1511,9408965504507206557855),(1513,515044718053547161499015979150),(1514,12986944728738130567197),(1516,13872496543863466156105),(1517,12618036868861838041110),(1522,292183169190877664491052728342),(1523,1711506404651393116),(1524,299617157098894243277373513760),(1526,1724947384947867740),(1527,1753207),(1528,1139543212446990500),(1530,9445818460806795862192),(1534,702630269400391773),(1535,4686036011203080937503),(1537,9408843892471847182400),(1541,12618117933655130808351),(1542,206716307144808),(1546,2535593389368158013301776669999126),(1547,1126035162276708530),(1548,1148550409084076191),(1551,38388006981247195207467037),(1552,9445881516150320775343),(1553,77380661294709194334920854),(1554,1153061706366836926),(1555,292183169117068167445876023318),(1559,9445881521099398504670),(1560,9445777906967860551840),(1561,981890833786822802),(1562,108207678930658481849253958),(1566,14093884498192760496193),(1570,111225344864159680946511889),(1571,138554573168844),(1572,9445818463007429746864),(1573,12986944728737324982289),(1575,67707742059733873471946897),(1576,131957436235919),(1577,1032478869355459468289835941907),(1578,37783433390982036237582365),(1579,279805884528888644087987830792),(1580,1376377),(1581,1080973868241920017),(1584,116010624778388),(1587,1022438075987951764),(1588,14295171158),(1589,13023973340268137734226),(1592,1153045212618539184),(1593,86321663099000),(1594,102763306875732796166021140),(1595,262463237744553761983627837444),(1596,9298059812248247607377),(1598,111225344864159682557190192),(1605,132502762364997),(1606,981897982156111924),(1608,119687567288493311217205314),(1611,9445881521099197178046),(1614,1157565304919687264),(1615,963883583378350217),(1616,9445881489759290073248),(1618,9076870068535266394247),(1622,77380661380308374654361709),(1625,8707908162161353261224),(1630,959354692097458312),(1631,105565196853312),(1635,132506319167657),(1636,631419243692872868752778403999),(1637,1148557006153785504),(1640,633902377990552182424838856854),(1649,9408852893623049855136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595841 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3a1c2c6570709 0x1a445da44ad849e 0x10a621483cc89df 0x1b345c082371491) (w 0xfd45e342378d1a 0x31e06386c28a2b 0x2d405c8197010d 0x14b60c78866816b)) (q (w 0x14d6155820d1329 0x315229cc1c50e19 0xfa41f5453d82fe 0x110c34a43eb86ce) (w 0x17ae00787a48887 0x704003833f0b91 0x70419f85508b93 0x17360df85cc8bff))) (q (q (w 0x242a332c9cd0a95 0xc6e38288990636 0x229c45a80371151 0x246c06089268d2b) (w 0xe641ce851a8d4f 0x15bc0e88a96873b 0x6ec1758305101a 0x15aa28dc5950a86)) (q (w 0x129c508456b820a 0xebe1d7852b0a5e 0x1a043198c350da5 0x1af622087e28d5b) (w 0x8964eb82251771 0x2242152c6590549 0x164c4da46bf91d2 0x16be0c785ae8de3)))) (q (q (q (w 0x245a382c67713b5 0x19c434540f581ea 0xd6e32e835a8d17 0xfc20fec62f03f9) (w 0x16942df43f18a32 0x16fe29a8a508b4b 0x104a317c5a713c9 0x19dc05744138b32)) (q (w 0x166637385e0815f 0x10722f0c3470c79 0x5bc039441d83e6 0x6339800080e7) (w 0x18f648685811285 0xbac2f48a971019 0x32fa386c5430a36 0x1c344664717853e))) (q (q (w 0x22fc2c08587118e 0x1c5c24381bb0af2 0xce40608037088a 0x2dec0f1470d853e) (w 0xa6c1514717836e 0x105c38b81ff083a 0xc642df82ab081a 0x15e40d286e704c6)) (q (w 0xa6c56345bf8672 0x74444745bf8b7e 0x238454a86e703d2 0x16fc0dd82b91862) (w 0x121c19c8579034a 0xdc222845d0e1a 0x226c2c489588b7f 0x1c9603588688e1b))))) (q (q (q (q (w 0x6ec15c87490ed5 0x59a3b5c543162a 0x2dbc0ee47a5855e 0x2af20eec449089a) (w 0x89c2d94819866e 0x1402411c61b0ade 0x15ba280c6db0d22 0x19e43248a87044e)) (q (w 0x24342c3895890fb 0x222e00385ea9103 0x150c4a481bb0521 0x7430881ee8523) (w 0x6ec148851b0a9a 0x763b585431292 0xaa28dc1f30a75 0xef41dd82d90422))) (q (q (w 0x23042df88c28a77 0xcec2a74611919e 0xe0441145918b22 0x19f42b681c10376) (w 0x163c58e830d0a86 0x19042f98a948703 0xece1d98a8a9047 0x1444448c18502b9)) (q (w 0x239619e854e91ab 0x4ae09584c70941 0x6ec15c88e103d1 0x288a474c59b098f) (w 0xfac58048f9834a 0x1ac4348b5887d7 0xdc3868881122f 0x1c364ae8a2312ba)))) (q (q (q (w 0x226a4cac29f12b9 0x250c31e8583122e 0x226a48bc95d006e 0xa6c15088b70ed6) (w 0x257401b8579122e 0x1c36386899511a2 0x235c47385c505f1 0xe4a46bc2630dba)) (q (w 0x3a45554393866e 0xf411d48e7819a 0x245e2c781d50856 0x2cc244dc2a11135) (w 0x5a405c85110782 0x2dfa4dac93f0162 0x40c3d049db8dba 0x120c49b49e58212))) (q (q (w 0x28362c785b29407 0x26544688b1b1135 0x226e4ae8a030a3e 0x15e4440801d0c79) (w 0x6342b5401d9136 0x220647c89368c7b 0x247438684811251 0x19ac5f448f99136)) (q (w 0xc245be8b8502e6 0x138428289371446 0x23e448686cb0da6 0x24a433d86b10cb2) (w 0x265644d891d0e1a 0x226c48e86591819 0x218408387209407 0x2a440be8173103e)))))) (q (q (q (q (q (w 0x2e1425a84010cd6 0x288c1848ca116fa 0x1964386892912c2 0x247447c890d003a) (w 0x5cc4ec4a119136 0x2e6c5118b7d145f 0x1f3c08d810710c2 0x1ac439787df0f36)) (q (w 0x247438689291422 0x1f3e47c801d1136 0x2df40c78b9b13b1 0x27660b6889b123a) (w 0x61463c85a91085 0x26522d4c16d0e42 0xc3c18989d9160a 0x16a44308a23161a))) (q (q (w 0x2ea444d891d11f2 0x285450145a98f9e 0x44408c85a90f2e 0x24a423f89370f9e) (w 0x247447c801d0e1a 0x4464ae81bb1136 0x199c19689491285 0x10042d4ca9108a2)) (q (w 0x1f3e486865912b2 0x288a2d4c6590b51 0x3342d48c790346 0x23e40b6895d003a) (w 0x210c44d891d096a 0x2574440811101d2 0x23c17f89b48b53 0x5cc40f886104c2)))) (q (q (q (w 0x288c21c87cf02fa 0x210c25a87a1019a 0x7423f893701d2 0x3b44f285a912ba) (w 0x24a408880e104ea 0x23e444d891d0e1a 0x10c4219813e84eb 0x239c22584df0b53)) (q (w 0x1f5c3ef876f0f36 0x7413a89610e5e 0x24dc4ae84b50cb2 0x210c3d0802d08fe) (w 0x33407480ed01c2 0x253c47c890d0222 0x226c48e870d1252 0x112c2d4844c803b))) (q (q (w 0x257400e8c588223 0x188c2758468803b 0x129c51042758c52 0x265c27889748b53) (w 0x25e43cd86a10d46 0x14c23d0c7d70fbe 0x207e20387cf82ee 0x1e6c29388270c19)) (q (w 0x209e3ee87790fbe 0x94a430c3471711 0x18d452a425384be 0x198e341866284bf) (w 0x1bb2440c5f30475 0x199c5ec489b8d1a 0xfd429748e78cb2 0x2436645844a91f3))))) (q (q (q (q (w 0x199c5ec8b290e21 0x149c1d8869c8ccf 0x27fc3f143b1896e 0x99c20f8052926f) (w 0x2096031882480a7 0x152c2a881bd0b41 0x201c2798c4a9287 0x25260c781a31092)) (q (w 0x69e22581a715c9 0xd6c34e863503b9 0x28241a585e2929f 0x324439687590f7e) (w 0xf723dfc4e909c6 0x22cc2968263104a 0x11341d28607019a 0x1f9c3bb87930f1e))) (q (q (w 0x10bc22e84b30cae 0x26cc42480370af2 0x2b4c17b88a7113e 0x22ac24988b7053e) (w 0x10bc27589dd116a 0x22ac17b88a70d06 0xbde2138493116e 0x150c2b68bc10a95)) (q (w 0x124e2e888df0cfa 0x1ed435c863509b1 0x196c45388a10926 0x22d43358a1b08f6) (w 0x91a249c8b30802 0xcbc39c8ae5014a 0x270c10185a503e2 0x14c429386b518fa)))) (q (q (q (w 0x224416e41f18802 0x5946468717055e 0x2ee45d084e1075a 0x2284457862f0e66) (w 0x98c17b88ab0cd6 0x63c51386e3116e 0x22d414f889f15a6 0x106c2e88a3a848f)) (q (w 0x27c27084090eca 0x7e4157816102ca 0x137c12382010e46 0x1f9c3f789930f36) (w 0x1b8c45b86830d42 0x289c33e835f0a86 0x161c151858104c6 0x22944558579158e))) (q (q (w 0x16423d865b05ee 0xbcc17782df15a6 0xbd4424818f020e 0x80645a829f113e) (w 0x22d451386e31589 0x13941ed424795a6 0x10040f885270f1e 0x1de426f82471166)) (q (w 0x1f744bc8a890f36 0x80433f87d70fbe 0xbd41798849031e 0x228445782df05de) (w 0x22ac56981db0cd6 0x196c45382f7114a 0x22d414f889f08f6 0x124c35487bc83e3))))))) (q (q (q (q (q (q (w 0x111c2c98a21116e 0x212408381a7065e 0x22cc200852709e6 0x1f5c3b788a715a6) (w 0x264c3ee87791512 0x252426f81f10faa 0x19ac33f87df0f36 0xbdc452847b0cb6)) (q (w 0x22ac45a829f113e 0x22dc371849e834f 0xa7c44f82630bfa 0xdfa100cad3116a) (w 0x11c40384031916 0x2434066811b0e42 0x25dc42481071346 0x25240d382470402))) (q (q (w 0x1dbc4c98a890f36 0x19fc3eb87d50fbe 0x22944558ad30cd6 0x11ec32d88a705ee) (w 0x69e45a829f113e 0x1c5c1dd83110f4d 0x2b320f1c26303c6 0x299c201880702da)) (q (w 0x13cc53680a107e6 0x268c391884903f2 0x22ac45a866b03c6 0x2b4c02c82f7114a) (w 0x22120f1c6830a86 0x25dc53687f706ea 0x7bc01289fa8403 0x7440328721161e)))) (q (q (q (w 0x5a40b2856f0da2 0x259c35c84e10ba2 0x63c35087e71326 0x78c1008849020e) (w 0x2294455866b0d06 0x7c423d865b114e 0xa7c44f82630af2 0x2b1c1af867d15a6)) (q (w 0xbdc0d382a30a86 0xeec4fc41e3916a 0x22dc4d084cd108e 0x2b1c2c3858103c6) (w 0xa7c44f81a70af2 0xbdc4528ad3116a 0x104450e41a788f6 0xb3c06f889e83c7))) (q (q (w 0x12cc45b84b51052 0x69c23d88a71156 0xf641ed8384834f 0x16a417782f312f2) (w 0xccc4d787d70faa 0x19ac45088b3158e 0x7c645a84eb114a 0x20c20fbc29303ed)) (q (w 0x14bc1d2816d0976 0x2b4c5448861008e 0x1ee41a3846701f2 0x16a40f885fd03ee) (w 0x1e6c3eb89790762 0x264c0d686830fbe 0x22bc45089af05e6 0x1f544b882f7114a))))) (q (q (q (q (w 0x22dc32b866b0cfe 0x69c45484eb0e12 0x1ee41fa88b51156 0x1e6c1d881ad03ee) (w 0x16a417989791326 0x26bc3eb87d50fbe 0x19ac45088af0cfe 0x1a0c32b84eb114a)) (q (w 0x1c2445b81f10bfa 0xbdc0d388a9116a 0xa3423341f79156 0x129c3d942018f0e) (w 0x6b42e887b90c36 0xbcc10087ed0ff2 0x17f4341865709d6 0x46c3cd8948848f))) (q (q (w 0x119c3f180f901c6 0x1ff43c383f700ca 0x201c12389d70ff2 0x100c1fd83f506e2) (w 0x13ac45088af07e6 0xa7c44f81f104c6 0x229c37885810af2 0x22a438488b7010a)) (q (w 0x2b4c45288ab034e 0xbdc45a81f70546 0xde456b8466848f 0xa24230863e8527) (w 0x191c2a081fe8513 0x1d342b9821b0226 0x262c14a81c5039a 0x90439687270512)))) (q (q (q (w 0xa4c1a28347069a 0x10f422d8829065a 0x128c25384bb01c6 0x1641d883a50fc6) (w 0x1e1c521879b1292 0x1fe43fe873d12f2 0x22bc4eb87ff0fee 0x13ac0ed866b1142)) (q (w 0xa7c44f86830cae 0x331c37885810af2 0x7dc56982a30a86 0x7c44528085114e) (w 0x22a445a8709116e 0x91c45582f7034e 0x1bec06e8018839b 0x12ec10382090e26))) (q (q (w 0x1a7c0d586ff072e 0x25e43cd83b10d42 0x22bc3fb87fd1326 0x1a0c45a86571142) (w 0x12dc2dd897c8033 0x640d687b90c5e 0x195c27588a1115e 0xbcc1778683116a)) (q (w 0x10d463585268033 0x1f8c05e8019094e 0x17f434184eb00b2 0x1bc42c0829f113e) (w 0x2144538ad30546 0x22d438488b703e2 0xd1c0e682471156 0xdbc0d388a9069a)))))) (q (q (q (q (q (w 0xbdc45281f706e6 0xf3c20e8b0e8033 0x129c25d87b91052 0x1fe41d283b1035a) (w 0x6410087ed0f2e 0x160412381cd05e6 0x17f40fb85790546 0x1a0c14f889f03e2)) (q (w 0x1c2427588b70cae 0xbdc45281a71152 0x22d445588a1115e 0x1b74513401995a6) (w 0xfe42428a8081bb 0x19fc3c988b3158e 0x22ac3ea86570cd6 0x1cdc41441a7916a))) (q (q (w 0x98c36e811f11de 0xa7c44f81a70bfa 0x6445c8ad30f26 0x22d422e8709116e) (w 0x22b20d3c8ab09d2 0xd4431a897d195a 0x119c23484bb07a2 0x47c47780fd1052)) (q (w 0x19ac2fe82630dba 0x22dc32b80191172 0x13a445a845d0e12 0x2b4c0d389711156) (w 0xd4c00a831c839b 0x10bc538844d0892 0xccc5638485114e 0x1e5c3b78a150cfe)))) (q (q (q (w 0x195c33585270f2a 0xe5422e8709116e 0x22d40d389710e0a 0x22ac45983f909d2) (w 0x46c023886083e3 0x119c3ef80f91512 0x229456383470666 0x20a44f38199090a)) (q (w 0x7c425984bb114e 0x22dc33581cd1166 0x13a445a845d0e12 0x13fc0d389711156) (w 0x1e426141a7916a 0x99403280bb0172 0x1b7418341cd830a 0x6435d88b883e3))) (q (q (w 0x22dc45584bb1052 0x7de45a845d0e12 0x28241a28cc91179 0x2a2442482cb0576) (w 0x2fa43ef84e109da 0x229456383330802 0x22cc14f889f1356 0x22e4569866b03ee)) (q (w 0x12ec41486570032 0x12dc37f87570966 0x22ac25388af1142 0x22d422e8709116e) (w 0x9ec3a441f7834e 0x15cc36187e3036e 0x164183854d0ada 0xa7c44f85930a86))))) (q (q (q (q (w 0x11a431a842d14ea 0x20a432b8ad30cd6 0x19e43eb89790976 0x1bec00880191172) (w 0x14843ea89710e0a 0x129c25b839703ee 0x117438488b71156 0x22840d388af116a)) (q (w 0x74424b83ea8403 0xaec24d843d024e 0x22c43f182cb161e 0x227c02c830705fe) (w 0x20a445384a315a6 0x22ac25984bb13ce 0x22d422e8709116e 0x3e400c88b90cf2))) (q (q (w 0x22ea104c0fd1092 0x90616c8cd100f2 0x1dc0c38abb02a5 0x60437688070482) (w 0x212422f82090612 0x22e456980f901fa 0x20a445384a30032 0x22ac25984bb13ce)) (q (w 0x22d422e8709116e 0x4410081f702da 0xd1445e834d0df6 0x228425384b7072e) (w 0x1c141b588af034e 0x22dc19987d512e2 0x22cc335845d0e12 0x22ac0fb8521116a)))) (q (q (q (w 0xdf400980ae8403 0x2a24100846706ee 0x161c3ea87df12e2 0x12dc1cb866b0666) (w 0x117438488b7094e 0x69c45088af116a 0x22ac0fb85250a42 0x12cc4d640139166)) (q (w 0x117438488b71156 0x78c0e640af916a 0x2124403845f039b 0x7c444f81790302) (w 0x20a40fb80af0026 0x22ac25984bb114e 0x22dc00c88b915a6 0x4e45a845d0e12))) (q (q (w 0x18d44568cad12fd 0x13b461381730ed2 0x7c408f882901fa 0x2b4c33582630dba) (w 0x22dc32b80191172 0x22ac45a845d0e12 0x22d427f85fd0026 0x227c36e811e815f)) (q (w 0x6445c8ad301be 0x10bc4d541e38bfa 0x19ac0f88829184e 0x22d400c88b915a6) (w 0x3f405788a50026 0x22d427f88ab03c6 0x46c071899a815f 0x149c231837d008e)))))))) (q (q (q (q (q (q (q (w 0x229456384010d2a 0x2a2445988b508ba 0x263a0f1c0f90f36 0x121408d88a7019a) (w 0x63c0f1806b03ef 0x22ac07c80fd1092 0x117438488b70cae 0x1640578013116a)) (q (w 0x1f7c56980df113e 0x7da0f1c7d70ede 0x117438488b70cae 0x2b4c0358013116a) (w 0x1134066818a83ef 0x195c56988a7085e 0x22d422e8709116e 0xf7424280af0026))) (q (q (w 0x37c44f818f03ee 0xf7455487e283ef 0x175c1d987be8403 0x22f450b87db0386) (w 0x20a410086f1115a 0x16445088af02fa 0x1a540f1836b15a6 0x195c548816d006e)) (q (w 0x25c43eb89790b0e 0xbfc2708a890faa 0x1e6c29384ed1092 0x22dc33583330fbe) (w 0x1004009845d0e12 0x22ac45a80af1166 0x37c44f80191172 0x87410f82948387)))) (q (q (q (w 0x18dc3408997104e 0x22b433c86a10d46 0x212417f81c30002 0x1e6c3bc852709da) (w 0x25e44b88a191512 0x1f7c3ee81e30e7a 0x161c3f087d70faa 0x19ac45084010666)) (q (w 0x22dc32b80191172 0x22ac45a845d0e12 0x2bc4598013034e 0x2b4c0ed80df113e) (w 0x1f8c42d811a8387 0x43c0b441db87ba 0x62c05f8a630da2 0x150c1ac81db037a))) (q (q (w 0x13b4424818f05fe 0x1c2400c88b909c2 0x2bc45588b508ba 0x1ac06f889f00b2) (w 0x2b4c0e188a50b2e 0x76e30386a2817f 0x1f5c3f785270cfe 0x7dc3b78a0b0f2a)) (q (w 0x1c2445b86570cd6 0x4c45588b508ba 0x70c45280af1166 0xff4303894e83c7) (w 0x1dbc4bc87930a4e 0x229c605878512e2 0x1c2445b8657090a 0x69c45588b508ba))))) (q (q (q (q (w 0x229405788b30026 0x2fc0f188490386 0x2fe24286948027 0x70c452845d0026) (w 0x4c30b80be8027 0x117405781c3114a 0x2be2138013916a 0x2b1c15188d709fd)) (q (w 0x6445c8ad3116a 0x7c441440bf815e 0x14ac20081731166 0x332c45b84b30a4e) (w 0x2b4c62588070346 0x229445380191172 0x19fc3ef879b015e 0x196c33588ab017e))) (q (q (w 0x22d400988a908f6 0x22ca0d3c0df113e 0x22dc06e84b30276 0x21245b1818f05fe) (w 0x1e6c06f889f034e 0x19ac05f867f0fbe 0x6445c8ad31156 0x22a423d865b114e)) (q (w 0x2bc45288b50026 0x2b1c2008a90817f 0x12cc06ec0af114a 0x6644598ccb116e) (w 0x2b4c455866b03e2 0x196c45380191172 0x22d400988a908f6 0x24c35e8476834f)))) (q (q (q (w 0x6445c867b07da 0x22a451f80bf09c2 0x69c27f41c38026 0x1e720d3c8b51052) (w 0x1cac2ae41e38432 0x6445c8c8d0902 0x13fa0fbc0131152 0x2f140fb807b0122)) (q (w 0x22e445a81c303c6 0x4f405f84e10032 0x2b3400988a9034e 0x2b4c03282650176) (w 0x1ec00f811a80f7 0x2b4c13280650176 0x276a00fc8b501b2 0x22da03dc2630b2a))) (q (q (w 0x1ec30985b10f5e 0x1384335801f100e 0x22a40d388b5017e 0x2b4c02c88ab0026) (w 0x22e406f889f0dba 0xa8a00fc0af0032 0x7c1f98a9111ae 0x22e4569866b015e)) (q (w 0x12d445a865b0032 0x22a423d88a7034e 0x37c44f88ab0026 0x17c0da8a32803f) (w 0x2440f9801f147e 0x37c44f805904c6 0x22a400c88b915a6 0x7e05f84e10026)))))) (q (q (q (q (q (w 0x22a445a8481158d 0x374459407b8026 0x19ac0d384b5003e 0x11ec32d88a71156) (w 0x7e45a80131152 0x108c3f180e70a75 0x2c405683e70646 0x334403b81870176)) (q (w 0x95c03280af0dda 0x4c45481070252 0x5fc41480bf09c2 0x22e40b681791092) (w 0x227c0c088070032 0x366569801f1156 0x19456180950585 0x5b4270812904ae))) (q (q (w 0x60440380191172 0x2fc057810715a6 0x22a40bc884901b2 0x227c0bf88290026) (w 0xc0206cc8ab003e 0x25c1f880b100ee 0x41c094825701b2 0x201c414884900ca)) (q (w 0x227c0c0817f02f2 0x6445c8ad31156 0x2fc27080131152 0xfc203bc01f02da) (w 0x24da04bc10705fe 0x9840ce8075147e 0x207c0b988071052 0x6445c80971092)))) (q (q (q (w 0x1e6c459852102da 0x7c03d867f0fbe 0x196c33588ab017e 0x22d400988a908f6) (w 0x25e569807700b2 0x2b0c050821b0f41 0x5cc403882904c2 0x14844508849103e)) (q (w 0x19fc3ef879b1166 0x19ac45580bf00f6 0x4c454847b0cb6 0x22dc02c80af116a) (w 0x7c0b680771996 0x25c56980191172 0x46c066814c812f 0x229c45a8097020e))) (q (q (w 0x148400988a908f6 0x22dc03d80bf1156 0x7c0b680771996 0x25e56980191172) (w 0x1f8c050c3451739 0x11c02f837d147e 0x229403b8059012e 0x19fc3ef8a89015e)) (q (w 0x19ec569866b00f6 0x196c27080191172 0x22d400988a908f6 0x22ac05f801f0a46) (w 0x20a40b9811e80b3 0x2b4c45581f10dba 0x17f400f80191172 0x2b4059407780b2))))) (q (q (q (q (w 0x10fc46a8a9f0602 0x19413281cd020e 0x5e440388291092 0x1dc44f818102fe) (w 0x22a400f816d00b2 0x2b4c00c88b90026 0x16fc45440139156 0x22d4241847f114e)) (q (w 0xe8c27740138026 0x183410184c88033 0x33c63b401f8c12 0x1de1f6872a80b3) (w 0x1ee42a8b6b145d 0x2a5204bc2a11119 0xfcc03380ad8e52 0x204c24488551642))) (q (q (w 0x230c0b6817d02e6 0x1e6c5ea852b0a4e 0x248441a84b5088a 0x19c0568b20815f) (w 0x842a940b3831e 0x1dc404a80b1010e 0x63c54a82c5062a 0x10541c680671642)) (q (w 0x4f4059841f0712 0x19c163883480cf 0x108c1f182b280cf 0x13c05c80b10782) (w 0xf04043404f811e 0x7cc12788fb0172 0x2fe1d081ee8167 0x98c1bd81bb0b36)))) (q (q (q (w 0x37621c801281b3 0x19e42f285431419 0x47e54a801281bf 0x4a094c2b90025) (w 0xbec54a413d8592 0x150c2c78b148303 0x67625a891c830f 0x69e58784ad1425)) (q (w 0x6d64fb823f0b79 0x2c3a0e1c4df0221 0x88c0d541cd85f6 0x144c5b241e392de) (w 0x7de334867e83e3 0x197453b863514b1 0x12cc29887950ede 0x82608085ea8403))) (q (q (w 0x866494870d1239 0x113210fc50d0031 0x8bc0ec42238966 0x90627586b2847f) (w 0x255a095c5030255 0x16bc10442478536 0x21e443442098a5a 0x4c48482a1112e)) (q (w 0xda123c957048e 0x9c4629424f8d7e 0x24ac2df891e84e3 0x20d42df88328513) (w 0xa8e25d8a208527 0xace25984bb1065 0xd0c2a681c11965 0xd9c1cc8a4f0b9e))))))) (q (q (q (q (q (q (w 0x15bc2b681f303aa 0x320f9c5430b66 0xf9421142b98886 0x576288815c8577) (w 0xaea164c33f000d 0x27c40d642bb8782 0x25ac017875c85b3 0x13ac3378ab3035a)) (q (w 0x6b632e8864805f 0x304386865d18e9 0x129c3428a5685df 0x112400a802e85e7) (w 0x25c44c982a90e0a 0x12cc32e87e70fda 0x21427581ad085e 0x4941bd83a0805f))) (q (q (w 0x12cc32e8980824b 0xc1e14e88c485ef 0x13cc17a817314cd 0x2c8c576431d8ce2) (w 0xd0e33b8a98867f 0xca21a6c1d51601 0xafc1a64353800e 0x222a168ca9705a2)) (q (w 0x230a1a6c00d0016 0x206a1b7c8c10182 0x2c1a9437398b6 0x1a7452d86b886a7) (w 0x19c405487ef0ffa 0x264c505868b0d06 0x9ec15c43798eee 0xae62ec81aa84f7)))) (q (q (q (w 0x168c30783b50669 0x10142c58aa10ef2 0x12cc22443358486 0x2bbc3864389885e) (w 0x94c5e143958182 0xb1e163801284a7 0x28221d0c5df0d81 0x13a429343a38b6e)) (q (w 0x100c3e743ad87f2 0xd261a483de8763 0xbfc28b810b1551 0x3cc009410b8312) (w 0x62628c895481e7 0x28821d9c519120d 0x241418c43bb8966 0x17b446e86ca8783))) (q (q (w 0x3a6074801287a3 0x5160b5814502d1 0x183213cc2790025 0x2a4a110c5db0442) (w 0xf7632e87810fe2 0x4a0d9c1b30025 0xb140094285850a 0x3c60788012858b)) (q (w 0x4a070c0e10025 0x6e400940ed81da 0xb7613e82dc8373 0x4a140c2810025) (w 0xafc009427784ee 0xb061608012857f 0x4a0ddc1bb0025 0x70400941bf837e))))) (q (q (q (q (w 0xa0e14180128383 0x4a169c2d30025 0x2a5c00943df944a 0xf9e529801287cb) (w 0x4a1f5cb490025 0x2bb400943f195be 0x10263bd801287ef 0x4a13ec27d16a1)) (q (w 0x2034009441d9146 0x109e5bb8012883f 0x4a21acbad0025 0x30cc00944399642) (w 0x110e3a38012887f 0x4a223c8770025 0x1bf40094461909a 0x396072801288c7))) (q (q (w 0x4a1bdc37b0025 0x2ccc00944939636 0x126e41d8012892f 0x4a24fcce30025) (w 0xc1400944ad9942 0x9ce1398012860b 0x4a16ac2d50025 0x104c009444f889e)) (q (w 0x123e24780128827 0x4a07ac0f50025 0x166400944c3945a 0x129625280128993) (w 0x4a266cc310025 0x1dac00944d98ee2 0x13fe2ff801289df 0x4a281c5cd0025)))) (q (q (q (w 0xa4400945218b92 0x148e58a80128523 0x4a292ca350025 0x131c00943818702) (w 0x14ee4118012898f 0x4a00ec01d0025 0x318400945419752 0x2be05780128abb)) (q (w 0x4a06cc0d90025 0x2b4009406780ce 0x6060c08012815b 0x4a2c5c7250025) (w 0x23a40094187830e 0x49609280128b33 0x4a19fc33f0025 0x5c4af401385a2))) (q (q (w 0x12b419c4017924e 0x169614482d18dbe 0x16422d4c29b0279 0x130414945918a86) (w 0x23fc2c382c71442 0x3641448925090e 0x244419c829b093e 0xa260d285a90432)) (q (w 0xd320a6c4c10299 0x19022d4c4cb09aa 0x16c633c86d31136 0x16ce34982770ca9) (w 0x2c6222bc457023d 0x123c27d85bb858e 0xf2c44c85a10a86 0x2d227dc4850d32)))))) (q (q (q (q (q (w 0x11412b8a050072 0xd94156848f0106 0xa142048421042a 0xf2c27d837b0b26) (w 0x1fd423d84850d32 0x197c204854c808b 0x2d608f8b188107 0x1384276885f179e)) (q (w 0x25c452e846512be 0x18a431183770ebe 0xd408d42578cbe 0x29142bb816d007e) (w 0x1d8c306869b0ba2 0xd9620082430096 0x18f442f80fd11b5 0x25c43e68365103a))) (q (q (w 0x18a4311875f1512 0x2d2c05d43658a86 0x201429788cf02da 0x13b423489710f26) (w 0x11c31e885f01fa 0xd942d1837f103a 0x28141968257068a 0xab4623848f0aa2)) (q (w 0xa142a0864704f2 0x1a643148623008a 0x255c49a840118d2 0x15e424284830846) (w 0x150c32e891b134a 0x1162c988990cbe 0x1d64055806f0669 0x1e7c3cc876d0e1e)))) (q (q (q (w 0x315c29885b7068e 0x90c025817d153a 0x394502863d103a 0x2104172885f129a) (w 0x96c25185a90932 0x226402281c10a92 0x18a4478894b0b26 0x120c49a840118d2)) (q (w 0x1fd42bc848b12ae 0x197c32e891b134a 0x6c44b987da808b 0x642a884e1065a) (w 0x10243768c470c8e 0x6ec249895f050a 0x1144a085a10f6e 0x121432f86990c52))) (q (q (w 0x24d44d2840118d2 0x255c32e891b0906 0x311c04140198fea 0x11632f86990376) (w 0x3e408d818d10bd 0x1c44023881d09da 0x29bc1be883d0362 0x189c1e287b11512)) (q (w 0xd2c2be84010c52 0x11420488e48097 0x197448d865f0376 0x1be204854e808b) (w 0x25e41f28bfd0d45 0x18244af87c50be6 0xca465285d105b2 0xf1c22d8645087a))))) (q (q (q (q (w 0xcf407a854b0b6a 0x11ac0368ac88157 0xc5c163897117a6 0xddc32085b10ebe) (w 0xd14117823107d2 0x15b4652856f139a 0x305c2f9869110fa 0x20c0df828103fe)) (q (w 0x3d43148623188e 0x2ac5278801065a 0x197448d84010636 0x19e432f85b30d32) (w 0x226402589410a86 0x293c2298957126a 0x100432f86990156 0x25042a184850636))) (q (q (w 0x120c49a88990096 0x19744d2891b18d2 0x220c05a408392ae 0x15241428279140a) (w 0x2ae33c85430682 0x47c376849b192d 0xd844418013150e 0x24ea009c5f10cf2)) (q (w 0x281421e845b0b76 0x15440df82810026 0x150c34c8c47091e 0x250432f80190156) (w 0x31a424189350096 0x255c32e89a51236 0xa04539845a8027 0x14ea00cc33d0ca6)))) (q (q (q (w 0xb6c1cd84e1062e 0x188c25185a913aa 0x2ae0b681f90c52 0xb6c1cd83130475) (w 0x65c21440e583f2 0x46c05580e5029e 0xd1464f8041007a 0x7e42f981d51602)) (q (w 0x1b140b4403d8732 0x217c4a6818f13fa 0x16a442082db05ca 0x8c422d8c1701e6) (w 0x15dc21e8227045e 0x17cc01e8367140a 0x151c05a852503f2 0xcf42818019050a))) (q (q (w 0x164c44c80130732 0x11ec24286990c52 0x246c241893518d2 0x19e432f85430cba) (w 0x4c02280828027 0x63c5c687d88027 0x21c16d87f504a2 0xabc093813103fe)) (q (w 0xf6502894d08c6 0x245c0e0833d08a6 0x25042e8830d163a 0x1a8c0d886b70b6a) (w 0x1e4c4bc89711326 0x257c27583a50f2a 0xb1408f80dd04a2 0x188c2498181031e))))))))) (q (q (q (q (q (q (q (q (w 0x147c34c86290c4a 0x197c4f989a518d2 0x10632e891b090a 0x11606f8c3d12bd) (w 0x25041a585850789 0x107c3138899008a 0x14c43c98a191326 0x104467851b02fe)) (q (w 0x31a434c88410976 0x197c4f989a51236 0x18b43d640418cba 0x21e32e86a0808b) (w 0x2ae31486350a79 0x18205ac2471199 0x68c06e40df8b16 0x1a4428686c881cb))) (q (q (w 0x30438640f38cf6 0x6063238284829f 0x13ba0cbc2931081 0x8a41df80610536) (w 0x26cc01b85790b1a 0x12220d8c36b029e 0xdac00b81b10512 0x41c06241b182aa)) (q (w 0xf02062c2b508ee 0x120c24941bf8dc6 0x22341508c6883f3 0x28820fcc8c303f2) (w 0x100c40942298b1a 0x8be0b681a30a62 0x8c637188510781 0x21ea11dc1bb0ae1)))) (q (q (q (w 0x249a12bc527137e 0x15e40f7425b8536 0xab614d811e8527 0x249a16cc92705fa) (w 0xa6c2c542ad855a 0x124c244430d924e 0x1b7c186825b066b 0xb6415682490632)) (q (w 0x25e49380971256 0x96e2a081811455 0x7e6493829f03f1 0x1222156c29f124d) (w 0x24443cd807b00ce 0x1ac449382891242 0x1ba42664067906a 0x15e4446812501b2))) (q (q (w 0x2fbc03dc67f0542 0x7e414489110cb2 0x68c04b86b1124e 0x19a06cc2ad1186) (w 0x25c06c87df058e 0x7e415688c30346 0x4f453d892880cf 0x249c32c8835096a)) (q (w 0xb1c3eb89791242 0x249c0fc82891222 0x1ec15688c3012e 0x19645f780970d62) (w 0xab446182891222 0x223203dc92703f2 0x6c447f82a10b16 0x249c0fc89110d62))))) (q (q (q (q (w 0x230c03d818f10aa 0x238405f4097855a 0x223409481bb06f6 0x2fbc33f82a10af2) (w 0xab446189110cb2 0x77205fc92703f2 0x249420989291536 0x207c27888ff07fe)) (q (w 0x2bc11785311656 0x1f7c3b789790f36 0x25c49580bf0fae 0x63c41a8855096a) (w 0x204c03d816d0332 0x230c144892100ce 0x7e44888659055a 0x10ec1a94067924e))) (q (q (w 0x190c5c9407b887a 0x2be36e8bba812f 0x2fe4b889930921 0x1e2a06cc6291829) (w 0x49635186a10c02 0x25c450c8ae908c9 0x6c627485d506a2 0x12420eec7190281)) (q (w 0x7e64c9897109d6 0x21a0d4c1a91745 0x100423c40878982 0x88410e8044845f) (w 0x264c50c85d30cda 0x8763ee87790faa 0x442110c02d0221 0x53a068c66101a2)))) (q (q (q (w 0x2f6c493428985ee 0x11fc35342ad9216 0xb6609e84830536 0x30416c829f0de5) (w 0x13e0c6804e85ef 0x53a186c1a31261 0x1144b24085810a 0x1162e98a191326)) (q (w 0x3da19ec6850955 0x131a07bc3af0a2a 0xd4e2c981290e92 0xd962c9836187be) (w 0x676159819d1085 0xd9e2b787450ae5 0x21ba1bfc17d0401 0x25e44b64399880e))) (q (q (w 0xd544d4439b8ede 0xebe0dd8060874b 0x230a0fdc40503f5 0x249c16c83bf853e) (w 0xf1e23d80668783 0x24d21efc1ef00c1 0xffe03083e98542 0x46a209c64d07e1)) (q (w 0x1b2c369831708e6 0x9240f385410466 0xbe41ff81b900be 0x19ec07682c5023e) (w 0x17c12481ee883f 0x288403085790382 0x47c41b84c10452 0x24e409e801d058e)))))) (q (q (q (q (q (w 0x244c4e48935083e 0x19c23f83c700ce 0x1f442778060883f 0x17ac2bc85810b1a) (w 0x38420e8c588847 0x19c20f847f0fa6 0x107e033847f126a 0x1b2a214c05518b1)) (q (w 0x8ec03044538a82 0x24d408f83130542 0x225449c423b883e 0x7441b84c10452) (w 0x4f416382c50252 0x8a60308901126a 0x10a649a84290235 0x75411480550eb5))) (q (q (w 0xd8c214811f0506 0x75608484811226 0x1be45b886f70e65 0x1f5c06980cf12f2) (w 0x3744998333029a 0x86c2608a211272 0xb1c08f801d106e 0x196449780a9027a)) (q (w 0x19ac0ea892d0b02 0x24d42408901005a 0xf1c033823b1226 0x756033847f083e) (w 0x243c410870b1089 0x38413c82848453 0xf1e2da89508477 0x77a1b9caa306e5)))) (q (q (q (w 0xeec48741df831e 0x217418e895a883f 0x2c143694429907e 0x1504239811f062a) (w 0xb140dc805f05f2 0x19ec08181090bd6 0x17dc1b44463895a 0x19ec36984770be6)) (q (w 0x17c20e85ea88f3 0x122e231811b00aa 0x47c14183150ae1 0x122c07680e10bd6) (w 0xd4c447448b895a 0xdcc33582c51522 0x68c2c5816d0cae 0x7416382b30916))) (q (q (w 0xdce28f8493027a 0x14ac270830f092d 0x19fc0b687df0f36 0x15e4159866b01ba) (w 0x195c0dd8a0f058e 0x19c1b9813d003a 0x75428f8c590926 0xc3c08c80dc861f)) (q (w 0x19c62c81d506e6 0x31642cd8a0e8233 0xeea187cc590376 0x1e8c3ba87730846) (w 0x154249858b06f6 0x46462c830f00be 0xc3e00e81d50a3e 0xc3a1b9c41f11f9))))) (q (q (q (q (w 0xb1c0ce430f827a 0x147c249813d0777 0x218c4c680f6883f 0x16dc2dc843906e6) (w 0x1a8c4ad82290d0e 0x1e6c5f38a210d42 0x19fc3eb87df12f2 0x223c32b851f0dd2)) (q (w 0xb1408f83530436 0x107c24980a9058e 0x19ac09e801d0a3e 0x316408c830f0b16) (w 0x1aac08f40f783aa 0x130c18e885f031e 0x1ba421088410d06 0xdec0dd82c712be))) (q (q (w 0x75407b851f0d32 0x46409e801c8233 0x12d416a88408233 0xeec28f84931236) (w 0x147c24980f70232 0x12d418e411983aa 0x166c21081ee8453 0x98c187c37b0376)) (q (w 0x246a08cc0f70232 0x242c35084850cba 0x52c3fb840312f2 0x68c42f881d12ee) (w 0xdce341816d031e 0x19542e885450c35 0x11c420d85c31772 0x1ba40b4803d09c2)))) (q (q (q (w 0x1b421c8095164a 0x4c4142811b0d2e 0x38413c84410886 0x4a44af8671140a) (w 0x120409e801d023e 0x4e213cc2c51346 0x2640b481610a1e 0x268c4c982790012)) (q (w 0x1a8442f884f0fce 0x11ec48d865d0452 0x47c09482c50a3e 0x210425d83730d06) (w 0x257c09e801d058e 0x100c32e8a588453 0x11ec40e891b02fa 0x16e25d81df00b6))) (q (q (w 0x12ec02d831d10bd 0x8a450380ed0d06 0x4f4163801d1082 0x257c08c81d500ce) (w 0x424502411981ee 0x16c37541038206 0x16e20084bb14b2 0xb2426e8463078d)) (q (w 0x4d40b984a114fa 0x194c23c810710be 0x17dc1b483f10382 0x16c34086d30be6) (w 0x19ec002800301da 0x100432e88410976 0x286453f400392ae 0x29f43198793132e))))))) (q (q (q (q (q (q (w 0x5cc02dca590a62 0x25043aa867510be 0x1b3436983170be6 0x255c20084bb0436) (w 0x217c479881c826b 0x29640b6817302fa 0xc08181350d02 0x2a404889570802)) (q (w 0xbe408f81290cf6 0x120442084bb058a 0x197428f82c709b6 0x4f400e847b1236) (w 0x197425d8a8e8007 0x1bd2114c17309c2 0x12343988331019e 0x18d434385b9110a))) (q (q (w 0x8bc5418a7d0f2a 0x8a405789570802 0x86c4a580a9005a 0x5cc270865d0976) (w 0xfc432884fe819f 0x19742008a7d0b6a 0x255c20980ae8453 0x33c50280ed0452)) (q (w 0x217c09b81730886 0xc28b850d03e2 0x12ec23d8a071236 0x47c00e884105f2) (w 0x4f416382c50252 0x19c08c867b03aa 0x1bdc1c1400381ee 0x282c3f786a2815f)))) (q (q (q (w 0x47a067c00305de 0x2dc406783db0436 0x23c41778a0b0fde 0xc27484e30cba) (w 0x1bdc5b88058819f 0x33c24640598cba 0x10bc32e84b3019a 0xdb448540f78006)) (q (w 0xaa41868a5d0712 0x1f9c3f683f312e2 0x197421786a1155e 0x5a208cc68309d6) (w 0x115c129839d129a 0x4a4163800308ba 0xfdc374811f012a 0xf209bc13d031e))) (q (q (w 0x106c30a807b01ea 0x12142b581370822 0xc3c08c891b13e6 0x2d2c1fb80950dd2) (w 0x63c4af851f103a 0x47c09489a30006 0x257416388410976 0x10450f403d827a)) (q (w 0x5f425d890b0806 0xc48d84851082 0x10609e895d058e 0x1a8207ac65d143d) (w 0x1e543c98979162e 0x3d4020895705ae 0x1a0c00184eb02fa 0xb1c42084bb12be))))) (q (q (q (q (w 0xb1401e813d12ba 0x1060828922807b 0x210442f84b305c9 0x3d6217814f126a) (w 0x46648984ed10a5 0x10a209bc4851215 0x24cc41f86830976 0x5c48d41d592b6)) (q (w 0x94e150890a8453 0x217c42084bb0639 0x24d44af82798d06 0x2dac0ce8a668593) (w 0x124c489419d8d06 0x215c1f489b300c2 0x3162186c0031272 0x16fc00b430f8926))) (q (q (w 0x161c5ff401788ba 0x246c429891f1232 0x1a2a18ec01711fa 0xe141a983db1686) (w 0x25e44c983d9095e 0x161c3eb87d51442 0x246c48f89190666 0x25021b4ca0111fa)) (q (w 0x255c00d857d06a6 0xda42df894b134e 0x47c10d8483032e 0x117405486df0dce) (w 0x7416282c70006 0xda619c8487027a 0x65435585990639 0xc241811f11c2)))) (q (q (q (w 0x4f400e8129058a 0xce41b48487034a 0x6560d28339093e 0x12221b4c4230ee5) (w 0x1114001845d032a 0x17cc43e8c9686db 0x15fc07a894113fa 0xb1c00185790b12)) (q (w 0xdce16282f9023e 0x29644cb83d713a9 0x13841bdca9d0f92 0x8b4203817d0c82) (w 0x10e44fe881d047a 0x24d442080f50566 0x162c0308373006e 0x2d408f82f90436))) (q (q (w 0xb1416380a90612 0x7432e842f088a 0x11745f7836b027a 0xfcc59643738006) (w 0xd0c4b887930a52 0x27f40b684e110be 0x97406e85ed1842 0x24d4159811f05f2)) (q (w 0x4a416282c70006 0xdcc222813d003a 0x23641598a7c870b 0x16d41f98691192e) (w 0x186430f851d0b16 0xb1c08f85ed1842 0xc22e813d003a 0x5b42bc840b13fa)))))) (q (q (q (q (q (w 0x97416282f90632 0xdb41b98385006e 0x4a400184450cba 0xdce0ca813d003a) (w 0x162c2428b4100c1 0x2b8c30f8c25084a 0x47c17c80e50bda 0x9741b98195058a)) (q (w 0xe3421243858252 0x114a1c4c9cf184a 0xe2430e85470302 0xbe407285ed1842) (w 0xb14001845d023e 0x9744fe8385032a 0x195c60a40e58252 0xacc33b80fd1236))) (q (q (w 0xc489811910a6 0x46609e801d058e 0xbe418c816d061e 0x6541b989fd058a) (w 0xab42f085e284bb 0xc6c48587c10f92 0x22c17684850e6a 0x25c435186f70b6e)) (q (w 0x1e543c9871d12f2 0x101c12182d70f3e 0x255c25d84ed01fa 0x252c420885f103a) (w 0x124c030825d126a 0xc640b681a30232 0xc22e80a913fa 0x65409e801d058e)))) (q (q (q (w 0x39416282f90d62 0x22e1b9811f0436 0x3f406cc0d905c9 0x210442f88030976) (w 0x4f400e82c7126a 0x466001845d17de 0x215c41b816f1029 0xa8408c416f9006)) (q (w 0x23845928061032a 0x8b432084e10252 0xb1417c811f0116 0x1a8c1d68a288233) (w 0x4c514425d8976 0x71c41e83d71282 0x121418d890b0f92 0x1e5c4bc8a430d46))) (q (q (w 0x5f416b87950f26 0x20744ab84bb080e 0x2a415089351082 0x4f400e82c70006) (w 0x18411e821b032a 0x4a44708b2501ca 0x22c116864109c2 0x4e16282f9023e)) (q (w 0x1b419b838f0799 0x46c0b0843f0012 0x16d40e080811332 0xb5c3ca89790d46) (w 0x136c40889190566 0xd3400989131066 0x4640aa85110a32 0x8ac12d864109c2))))) (q (q (q (q (w 0xc4c4708b25045a 0x47c17c80e50116 0x4a416282c706e6 0x260ca813d003a) (w 0x25e435086571235 0x1a0c27582d70f2a 0x20cc48f88110566 0x195c2c48a908027)) (q (w 0xf40a5885e80db 0x101c0be806d12be 0x12ec001845d17de 0x2072036c13d003a) (w 0x2102036c06d0542 0x124c030806d0542 0x7416380030026 0x124c1ff4013827a))) (q (q (w 0x4e009891300db 0x24d4040c589006d 0x268c18c88e100c2 0x130455b8857136e) (w 0xb1c0018939106e 0x4c32e8129058a 0x4f400e81950012 0x1a0c01786a08117)) (q (w 0x2f92017c4b30cba 0x5439884e9113a 0x265c33b85b905de 0x29f43b788850d0e) (w 0x101c0be879514b2 0x254c42288210732 0x197404584b3005e 0xc0548013085e)))) (q (q (q (w 0x65409e801d058e 0x4e08f821b0012 0x5642282e510c5 0x543418bed13ad) (w 0x10bc22e84b316d6 0x130455b40158cba 0x5449c883710ae 0x26bc13c40158cba)) (q (w 0x2634518895e805f 0x121418d802f108a 0x7416380611682 0x68c1fb82df027a) (w 0x11742fe843916d6 0x19dc0ce408b8006 0x20cc48f843502e6 0xc34045849301cb))) (q (q (w 0x10e41fb82df002a 0x117400980a30346 0x4f400e82c70006 0xcd2009c009032a) (w 0x22e001845d105a 0x9e2072c45d01c9 0xbe129802f0b1a 0x121401782a112bd)) (q (w 0x2dac045806101ca 0x1aac0ea830d05be 0x117408f843907ee 0x4f400e82c70006) (w 0x28c0098009032a 0xb7c00a402f8346 0xb1c0ea82670632 0x240ca813d003a)))))))) (q (q (q (q (q (w 0xc01781a30026 0xf449a40158872 0xdac18d82a3005f 0x256c4998247107e) (w 0x268c18c88e104a2 0xb14163818f023e 0x65409e801d0252 0xaca009c0130012)) (q (w 0x195c1638a1f061e 0xf6001813d003a 0x218c25d80fd1829 0x11745b5803d108a) (w 0x7432b82c70006 0x4f400e830d027a 0x54009816f0012 0x11745f782c7032a))) (q (q (w 0x7416382c90006 0x4c0048195027a 0x74358830c8013 0x1b2009c195027a) (w 0xd4c4964015832a 0x244c01b857b11da 0x1b7464e8935002a 0xb1400180131272)) (q (w 0x432009c009032a 0x219c0dd841d0ae2 0x654001845d0926 0x2408f8317062a) (w 0x5cc06c401598b2 0x210427680fd0976 0x11745f7801510be 0x4f400e82c70006)))) (q (q (q (w 0x2e5448a40138026 0x119c2e883450ab2 0x1f9c4b881f911c6 0x3e451086a10af2) (w 0x1174249852d0566 0x65409482c5058e 0x195c27586830026 0x3164001813d003a)) (q (w 0xf60dc81ee802b 0x6543588015005d 0x62c24440158026 0x124c009813d0412) (w 0x22e0ca800308ba 0x6c02f81b90525 0x1b744a9891f10e6 0x1174249852d0116))) (q (q (w 0x2418a81950006 0xa84017401b8026 0xe1c08d408b80c2 0x28e5d7844f129a) (w 0x15fc4a086790a86 0xdac02080b50b12 0x15e404586dd0636 0x2418b81950612)) (q (w 0x5400d80610026 0x329405181f28083 0x22e33c85f30a86 0x5f41c58a5f14f9) (w 0x313c40e8489080e 0x1534143806e8147 0x74051894d0382 0x90c1bd40a392ae))))) (q (q (w 0x2074270840702fa 0xfc44a68c4f0eaa 0x28c32186490ca2 0x18400e80a90116) (w 0x86c4ab845d17de 0x122420a89628117 0x29f2051c0951786 0x13a42038a59132e)) (w 0x28c40e817d17ca 0x7040c08541097e 0x117405480f9129a 0x51c21b12ae)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,59489890207579535826670932936966340624),(1,12952715316),(3,119860593524869),(4,140750441578548),(5,119860593524871),(6,119860593524883),(7,80273342496881),(9,106113476493364),(10,869276100466581556),(11,1144038011014144085),(12,8338887700749302792244),(13,869287646748196916),(14,16912449588),(15,500914421684389411279827512961182669799440),(17,108313439240333),(20,1148557009711145153),(23,9371954901874526584884),(27,66527433515093),(30,8560081976653509599284),(32,869276098990186548),(34,124826276857169123924754470),(37,3002093762315125365822824471142441),(38,139102516093015),(39,594278926082371301625245606023),(41,72845197092181738700021895),(44,4237311747681774469810101278292298413587349508),(45,1393957207461448735512197839193567858237227040),(48,1376296),(51,14362001460),(54,1008923427472146484),(55,1044942876696543284),(57,47189744013587044282319945255830585361),(59,126457260597391),(61,117112150016204),(64,544997683157966889),(65,631421964144766754259915964533),(66,572010484829167689),(67,1711436586065502237),(69,3870627611718696897939829567728624336033044556237630933761929973403027906805396570141),(72,9408924967162288283820),(75,1148548762098712766),(78,609136323133382041685091147919),(80,9076798001589943164999),(81,472486008063262630230840855672076652900396620303689454868433856258086536628043805),(83,1843241),(84,67),(85,4612122919273859915805),(86,636364051456469297828407083060),(87,63140865380791960792167736689537073210),(89,3914977999496187675971710406951044),(90,131948912115776),(95,15237582622516214161430),(96,16979255381),(98,609134811828551593456142172315),(99,77682892826202086195781779),(100,116010960257179),(103,32070160996651317054598960833142095892),(104,65969835572562788519445135619644628998),(110,1148550409083945012),(111,110513871028264),(112,10000425012),(116,10537312308),(118,10000310324),(120,14295408692),(121,1153061708313092311),(122,8264852999532964405333),(123,3914873997419839025638681350897716),(129,118207634505848),(133,9408807857625299656851),(136,6896306499370610955911931900362758),(143,12953436212),(146,517288683208231228818390202816414526087238),(148,12953542708),(149,9224385467181551575197),(154,12806820219830673872390663264611183317249069451429781233483805),(155,14295171144),(157,12987016787982040137801),(158,16980123700),(159,262470492295739760873408970758),(162,67102393467518591308046478),(163,119857573224594),(166,4612231011162608869396),(167,8322211925),(173,8486403099393105141824),(174,77077101530108795473338518),(184,8892267498363100954760),(192,135800693096500),(195,132506654711860),(196,631424986976000288374280937622),(202,15101075508),(203,1013427578130890780),(211,58336574470668106882711688),(212,21103644608692608973194857235114926084),(213,314468809833471633322033012780),(214,38388006967742993730805780),(216,1022574139930835330278294741071),(217,95119098552372),(218,18112881600840249774432616872984059948),(221,11342749748),(223,1139543209829449888),(225,479174067390655469274019513644941710622726),(230,106115691176093),(235,9076843046387410583591),(237,14020088508102134693969),(238,13023815664798793941012),(239,968380033428258952),(241,63473212944555885574409613688323981356),(248,1148540514956050552),(251,1693419988130267223),(252,15237582622516415488022),(253,111225344855152481691770897),(254,108202919607636519708975187),(255,12483674284),(256,37782510914157413711216669),(261,9408965510005369061569),(268,138552828133500),(270,113945944480637461352546351),(271,77380661402831324217827543),(272,6896353544114934889762060889563156),(273,102763306875732796031778836),(274,115457101809206639326847023),(276,1144031967324651640),(279,106390084321065885277790281),(280,1139543209829204127),(283,9445881522749001416924),(285,11007057972),(287,126456656355462),(288,38388006895679902000087060),(291,131954348261448),(295,8855473075661977608277),(299,38387453493361539474391071),(302,63145469517484062190435015422015553565),(303,1878069771875614803),(308,12986944728738130272273),(312,1032478869355459468289835966483),(313,77380661434346621575004212),(314,12618144967897949855766),(315,12550823988),(316,5829873758661466062945),(317,9076816011044274528403),(318,138550210428981),(320,12013838388),(321,11074183220),(322,97867541938228),(324,572010484829167681),(327,9334489385648750075935),(328,70126220888283629453606964),(338,7852449877),(340,3449173),(342,103371053684300245210218518),(345,954848891298914397),(346,1108009767241474203),(347,14020088513050473570349),(348,2576145827664243249198766473338924),(349,8855513638850856026253),(351,12550643764),(352,16980074548),(353,16979968157),(354,12953428020),(355,12953296948),(360,1148541612990922804),(361,16979959860),(362,16979828788),(364,16980385985),(366,1135009372222750773),(370,3579082729299630088221),(373,8560307180278673342613),(375,1531277205459083284),(377,4612208489316785807440),(379,1139534415145148503),(380,140200686117036),(384,140200551743647),(386,9113736524087724113972),(387,123158187999273),(397,131954818482281),(398,628946083808139763651305250903),(399,8855473088856117289024),(401,999920074226901139),(402,2353039319605706712966174352154692),(403,109411205955716),(404,116008275722372),(405,124804368744580),(409,13872514559911377379401),(412,1843368),(414,1711436585662898261),(415,9445881489757880590388),(417,1540284404713824287),(420,1022571721710216170903888797710),(422,131956026753228),(426,4685981958111276752969),(427,465525886210969631695190643370592223985736),(428,9408884439714182586569),(429,1711436585126027349),(431,132506655056079),(432,8560329687829369126964),(434,1040437628137177140),(435,5172623585556725316543522345894022),(436,495234351772001340266474446900),(438,109964115484724),(439,1139528367697559616),(444,6916616149398410117705336598773838),(447,37782510914157413711192081),(448,72846562344937013605204020),(449,279808000370424893023302664236),(457,8560212598639050236040),(458,12544308435513730375700),(459,15053020595190753755202),(460,12987016787981905403921),(461,126035128903320455428612164),(463,1616845598848942160),(464,4259615216634865371870020713575019373090258988),(465,54504919637412299927881258994663759942),(466,38387822500305555774226519),(467,4612100396325907234836),(468,1148550409084076189),(469,3837386685927465140231),(470,12987016787981905879119),(471,11073388584),(472,12986944727637813354513),(473,77076658808251026444042385),(476,13208377720715449483311),(479,117660630065238),(480,139103322161238),(482,13208337187768711561257),(485,138554573168781),(488,633902378359595188228338614447),(489,123158188204128),(493,309519165997544756919495245870),(494,1945623764675502100),(495,1044931881580167208),(498,11678228532),(499,16979968052),(501,102764192359993375120310324),(503,633902378470275652120437309614),(504,97866468073524),(516,124805576818740),(529,477888985900894673508411973684),(531,139104261300276),(533,1071984270166769830),(539,1008899235062554720),(547,81922609545268),(549,1531274456545656852),(552,287231408959917638049996210196),(559,1148538315798208669),(560,117109935079476),(563,1540282755446259734),(566,113260906135695),(567,314473646385412919117069566022),(586,9408979025751449460929),(594,990909030104334388),(596,12987079838376621506589),(600,1157564208629350464),(604,12986944719391476154397),(606,940937193163764750515459170377),(607,9408965512752537133215),(612,1085491218207727668),(616,963883583378350223),(617,9408924972110023606472),(619,1148557009375387855),(620,1080994216388599860),(623,12987079838376689000521),(635,7637744768020833730696),(640,1148550411634614491),(644,702640713217089569),(656,9335070434673411792948),(657,1085495068713132084),(662,554661822953488520715990909076),(666,1564849),(668,1108016365720616999),(672,137999716352052),(685,1148557008704381135),(686,116009483796532),(688,279805582297411222430007156758),(691,279805582297442758076450619465),(698,314474553264218049226603929629),(709,110513871986740),(712,127007083233413),(722,557137703032059276315772002356),(725,623994324093648022934819766405),(726,139101173907484),(727,869287647486574727),(735,123703179010133),(743,1135039063399170220),(750,14093884496543895789647),(752,3579060206902842753046),(755,63143522693401077372461681260232605788),(757,131951194325124),(764,132504910110884),(765,106389641527147773230243913),(770,9408771818932743168154),(773,623994323909180582197724250245),(776,1013427578131185728),(789,9408965512753745240223),(792,15975416359963360264212),(797,257522661221316976362240917526),(800,1153061708313116862),(817,1711437685778751580),(818,8707908162163903733966),(819,36574286151886229029330966),(836,77380587593332633263153328),(837,210015244632123),(849,208915598770268),(850,9445881507352281342109),(851,139102583947384),(854,59488125434957518210115935308151054406),(867,648584323548848157),(871,131401304367238),(880,1148540514217484408),(885,711634718332035101),(887,12655038458795557503070),(896,1878069770264944708),(897,314471832406338143370275766292),(899,3547445),(901,309521584181288440345229762577),(904,12618036865013211799574),(906,3350805),(909,3547421),(911,3350817),(918,14942340130748496445506),(919,1693423287000694869),(921,1819512527466643500),(926,3547447),(928,124255820685381),(929,29319661219447290621902879),(933,3252537),(937,3547457),(938,42374213577184149730500987348122329238),(940,3252549),(947,99136086640974748669059080),(948,36574286151890077655572502),(950,14610298737421724516418),(951,3416405),(956,3481969),(959,99136086609449551411879944),(961,77077913376038260135559344),(968,864771401797632121),(973,3514721),(977,1143994578694602878),(978,8191210155471317229710),(980,287233222348656069942127542292),(983,140204712665279),(987,4685981958111478079561),(988,2271904730338006202848682145497134),(989,68623971425745345577507974570825662468),(995,12544348983853698424900),(996,279807698175895011507852148768),(997,14093884498193834369086),(1005,99136086636478846428848196),(1010,86869472370711),(1012,886400735498763035596462563366),(1013,309519165997544756919897989124),(1017,117658348609669),(1018,119860593524856),(1029,1693419988264484949),(1031,9408884439714182652111),(1036,132506654974153),(1039,12987016787981905420305),(1046,1085478024068276390),(1047,9445818464106941522125),(1077,12987079847173117173777),(1078,1130524467044843668),(1080,140204712976577),(1082,140203907670151),(1086,77078282337941882249027756),(1087,14020097521897922011165),(1088,77077544251975361669415054),(1090,1878069770600489028),(1091,126455716831366),(1092,1720563082667417631),(1095,1080990367828877417),(1097,3579082729299630366751),(1102,1787976885251268612),(1125,140203907670214),(1139,1693419987257696329),(1141,9445881521647878914225),(1143,1153061705292841117),(1146,9408911461862038323398),(1147,631424986976139913703939645503),(1148,12986944728737727979552),(1149,7047444454062500708488),(1154,139104395731121),(1181,1135030266232430748),(1182,13577312605488242360365),(1183,512564606734553706001419346056),(1185,72544257076032713923264645),(1187,1139534964834541732),(1190,87421308928120),(1202,14093884496544566927422),(1203,14093884498194169839678),(1204,1720444885033271327),(1205,12618104422856248696854),(1207,1720444882952806462),(1208,3383639),(1211,1720444885033295903),(1212,3416445),(1213,3121505),(1217,1071984270166614182),(1218,1139532216055480440),(1219,1153061708313116883),(1220,1153060609606951132),(1221,1540282755446104086),(1224,7896071221203576725568),(1225,3383679),(1230,1540278907021344799),(1231,2576175539736601708340871393149008),(1233,106115691282591),(1234,8053751880),(1235,15100477512),(1236,8053850184),(1240,2535603293493636195937989807480854),(1241,572025877991956511),(1244,9408708759741464232078),(1245,12618126954048994861078),(1246,11990861078954968186946),(1247,3137889),(1248,38387453493361538668937248),(1250,6443139144),(1251,111225640025578959729721392),(1253,1157494381789249600),(1254,119861063303365),(1255,1008928926440464542),(1256,105558754000960),(1257,12618144968447303016470),(1258,292183169190877664491053039648),(1259,14093884498192559169598),(1261,77077913376038258994585776),(1262,15237582629113283928146),(1263,74357830281905344559308966),(1264,12544348966810663755796),(1265,1013429776952729720),(1268,9445872482559699771552),(1269,8191070527389791600782),(1270,12986944727637813633041),(1271,900801844728102964),(1273,81921670021172),(1274,1080945831702069300),(1278,1153061705292841119),(1280,17046626391),(1282,80273342496888),(1284,812186592599899358982828531782),(1285,3514709),(1287,8892375584755768656008),(1291,124825649627337670324174870),(1292,3383655),(1307,279805582297442755326731616278),(1308,127558517137613),(1310,5152286701149998147341654684778638),(1313,3449161),(1315,257520848017045989606123896840),(1317,12986944727638283509791),(1318,262470492258846274375257702404),(1323,37783433390982036238073936),(1324,37783433390982036103757856),(1330,1139538264241840292),(1333,954875284611965065),(1334,4686035998008136040479),(1335,3514711),(1338,1711498158918287476),(1339,12544222866021097578525),(1340,77078097766906256881344662),(1342,37783211994024354570174496),(1343,108203214796074095909396553),(1345,37783433390982036238073888),(1346,9445818464106941382829),(1348,3514697),(1350,1153027619291390109),(1352,299617157098853710880593018912),(1357,1711436585662906451),(1360,3481929),(1362,1139538264241578148),(1366,9408947493956786569375),(1367,4612235510914549981264),(1368,7748474768760792842387),(1370,1044959372659425413),(1372,29319919505397767626555414),(1375,63475173286816934754680979),(1377,4868332964281059952613237246247048),(1381,4868332964281059952614886513688712),(1384,12986944728738600427593),(1388,272378244514514778272773226518),(1389,11806425149670294814737),(1392,4612235505416387600413),(1393,9445818464106941358256),(1403,4686035991410394767380),(1405,14093884496544566927454),(1406,9445881522749001416894),(1408,77077544414117043620905126),(1413,292188911588520833979833827348),(1415,12953436317),(1416,77380661420849020926410911),(1417,314470925933311840535187865622),(1420,1572905),(1437,8264857500384752599136),(1438,138552693170293),(1439,124257968619629),(1440,14227767337),(1442,7932901679850289528979),(1443,1148550411634352305),(1446,16980123822),(1455,138004548583588),(1457,1148557007630377119),(1459,1004420928095117432),(1460,981897982156210240),(1464,1711436585662906427),(1468,8228216236355917185054),(1484,12987449133546267705376),(1488,122408425186410819356295234),(1496,77682892857727284460273842),(1500,14093884498194169970782),(1502,13023973341919015845950),(1511,9408965504507206557855),(1527,1753207),(1528,1139543212446990500),(1530,9445818460806795862192),(1537,9408843892471847182400),(1548,1148550409084076191),(1551,38388006981247195207467037),(1553,77380661294709194334920854),(1559,9445881521099398504670),(1570,111225344864159680946511889),(1571,138554573168844),(1572,9445818463007429746864),(1573,12986944728737324982289),(1576,131957436235919),(1580,1376377),(1587,1022438075987951764),(1588,14295171158),(1592,1153045212618539184),(1593,86321663099000),(1598,111225344864159682557190192),(1630,959354692097458312),(1640,633902377990552182424838856854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595841 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c08d83910911 0x210436e811f0116 0x19740208037005e 0xc540ca82c5085e) (w 0x4c00483170622 0x11745f780150036 0x4f400e82b30006 0x6c0308b41058e)) (q (w 0x6c62c4041802a 0x13841cf408b802a 0x20c1a58135078a 0xfc42a28941129a) (w 0x269418d84010a86 0x194429f8409090a 0xc05486430c92 0x5400d80610622))) (q (q (w 0x12ec020811f088a 0x4f400e82c71082 0x4c01786dd12ae 0x20e0458009032a) (w 0x5840b480c91761 0x972051c679013a 0x1d8455089790f32 0x2504025834b0efe)) (q (w 0x253408d80470146 0x2a424283f11216 0xa04420821b08ba 0x2f3c2d0404b80c2) (w 0x6426c86e10a9a 0x12c2a08461090a 0x4a416380030106 0xc5c188813d003a)))) (q (q (q (w 0x10408f80150036 0x4c01786dd12ae 0x560458009032a 0xf200cc19500da) (w 0xc540028c59086e 0x2cec29640058af2 0xdc0028c590b5e 0x5449a80191226)) (q (w 0x11740ca80090026 0x199c4f740058006 0x1f2c0fe828d090e 0x16fc50c899315f6) (w 0x174c2bd86830cae 0x243ea81f68013 0xb6400e86570af6 0x2712004c0050006))) (q (q (w 0x214c07e84fd0ed2 0x147c00489f50992 0x16fc16c801d0cae 0x169400280f10006) (w 0xc00280f108ba 0x6941684009834a 0x5a009c00912be 0xc4f989570992)) (q (w 0x4c3588009000a 0x13d427c8378802b 0x174c28f83a507d6 0x65c260865d085e) (w 0x1a9c00e89f301d2 0x117400280f10012 0x2600980150006 0x27ca009c03701e9))))) (q (q (q (q (w 0x93c48f40158542 0x2b419f401992be 0x3dc1f98407103a 0xdc0098935031e) (w 0x15fc00480e90006 0x3b4070800f00ae 0x3e0028015000a 0x3c00e82a10d4d)) (q (w 0x14078800308ba 0x54002400f80c2 0xdc0d689348027 0x64009801b829e) (w 0x3342fe857f001e 0xc2aa800501e2 0x902007c0610012 0x20744af801382fa))) (q (q (w 0x217c0c7805301ba 0x1ddc4b883430033 0x24d44208a0505de 0x38407480ed019a) (w 0xdac18480b5000a 0xbe001814f0012 0xc0178583006d 0x18400a800f00c2)) (q (w 0x1222007c58b000a 0xc004802f88ba 0x26002800f01e2 0x53c32e82b30e05) (w 0x1540dd8a0e801f 0xf4148888e807b 0xdac2c6842300c2 0x1407080f101da)))) (q (q (q (w 0x1541b0403d8af2 0x106001808100c2 0x184020858b111d 0x3b42f582470102) (w 0xc2bc800501c2 0x4c4a24041807a 0x63c02980dd102e 0x240c15982e510b2)) (q (w 0x3a4066892d1072 0x53c004800501e2 0x4e00185bf085e 0x4c62c81d31059) (w 0x182009c03d0082 0x4c244403d80aa 0x16fc00280f108ba 0xa0c0f740138006))) (q (q (w 0xa84030826300d6 0x3b4020801306d2 0x4e2bc800501c2 0x210426081db01ed) (w 0x1fbc009814f01d2 0x33400182ef1416 0xb9400c4041800a 0x3341848041016a)) (q (w 0x3840768a05085e 0x3a400988410982 0xc1b5814f000a 0x66009836b1352) (w 0x1062bc82910635 0x69426480dd002d 0x250400c80410006 0x3b407880130012)))))) (q (q (q (q (q (w 0xdc4293404b800a 0x217a007c00f09d6 0x2d1c36e89fd0686 0x12c49a800f12be) (w 0x1dbc4b887950082 0x6448583950eee 0x4c42089410982 0x3c407480ed019a)) (q (w 0x53c32e8009000a 0x121c1b6400f8006 0xfe419e83568027 0x33c4b887ef07fa) (w 0xbbc3bb8a0b01ee 0x10bc0668013126a 0x2104260894b0cba 0x245f7814f01d2))) (q (q (w 0x1174002800f006e 0x4e1b6836b0006 0xc2400988750169 0x3b4502836d06d6) (w 0xdc4a0800501c2 0x4e0048003001e 0x5b40be80531039 0x121c49a824104f2)) (q (w 0x3a4420814f019a 0x1407080ed140a 0xdc009895f06da 0x6a00cc003001e) (w 0x257c00c8957090e 0x3c01b836d0026 0x3e00280cd0006 0x4e06f8005002a)))) (q (q (q (w 0xbc19c805506c9 0x2448a80030026 0x14078800f088e 0x160f580608007) (w 0x134c5a383e10c3d 0x163c36e88cb0bca 0x203c324820a8013 0x70c485400f8a26)) (q (w 0xbbc01689270902 0x21043b7879b18e6 0x25dc2ba87f70ffa 0x13cc4a582f50ce2) (w 0x12cc0018661019a 0x15f42c389408027 0x20742df8810802b 0x10bc57b40199026))) (q (q (w 0xbe2cf80608037 0xde33d810714f1 0x1f1a020c67b043d 0x197419e404b8cba) (w 0x156570814e80a7 0x1a9202bc9b3029d 0x1a3424a406d8dbe 0x22e33782248107)) (q (w 0x1ee2051c65d0445 0x8d405940ad8b4e 0x2d633981b08167 0xe6a064c67906cd) (w 0xfac4f940cf8cba 0x37632e84bc81b3 0x69a06fc62d0d59 0x80c0da40e58326))))) (q (q (q (q (w 0x3de19081e281eb 0x10bc0a7865d0899 0x46612a8060821b 0x18208fc25900c1) (w 0x92403041298366 0x4f61308060826b 0x1820a5c26300c1 0x164c03041558b36)) (q (w 0x62e2ce806082df 0x1820c9c59500c1 0x99403041958b2e 0x69e1268060833b) (w 0x1820d8c24b00c1 0x1a4030406580ca 0x1ae035806080d3 0x18202fc05f00c1))) (q (q (w 0x144030405d80ba 0x6ce0e7806080a3 0x1820dac1d100c1 0x6dc03041b983a6) (w 0x6ee0de8060836f 0x182031c06300c1 0x78403041bd83ca 0x70e0f480608383)) (q (w 0x1820e3c1e700c1 0xebc2a7406183da 0x281414d83ae839f 0xa6c001879083a3) (w 0x7560aa81ce83a7 0x15b20e9c1d31409 0xcac2f585e5064e 0x19e42f581930f46)))) (q (q (q (w 0x69c0ff41db8f46 0x1dc06241e1823e 0x5a40b286490c96 0x19ec28b815d0eaa) (w 0x182a062c185020e 0x18820aec1bb0676 0x170c0a586e702aa 0xc405b4185882e)) (q (w 0x5bc2b940318176 0x2574241831c816f 0x1b9c36f86e5124e 0x79614d800283c7) (w 0x4040e941e383c6 0xc1e941e7820a 0x4b455841e98536 0xd740dc842a825b))) (q (q (w 0x7b60ce83de83d7 0x5bc2a181bb1569 0xf7c443800483df 0x47e08f83de83e7) (w 0x11a20fbc1e91269 0x74a0fec46b07aa 0xf402f81bd0476 0xa633d8028837b)) (q (w 0x1abc1f383bd07a1 0x3ca101c68d0b8e 0x80c1f38b690bda 0xa6c01484d70cf6) (w 0xbc2f281ea8407 0x7fc09483de83d7 0x1a2201ac1b3006a 0x277a104c9050b1e))))))) (q (q (q (q (q (q (w 0x74a105c193036a 0x1e003800b001a 0x154a005c4cf098a 0x20ba006c155075e) (w 0x2a1443e421f8b1e 0x70a111c5e50f06 0x10340034035806a 0x64c0a589db15c6)) (q (w 0x2c2112c5e50a02 0x271c11e80b90576 0x20aa115c5d118a2 0x153211ac4b50586) (w 0x74a120c5cb036e 0x91e01e824380be 0x83e107821307bd 0x2c627b846d0161))) (q (q (w 0xd22109c9911181 0xc0c11a42498baa 0x2a4425a882b018a 0x22fc4668401111e) (w 0x150436442359096 0x12d416a882a8497 0x9341478a90849b 0x92a126c4010cb2)) (q (w 0x20ac032822b01d2 0x5b40b98809075e 0x8bc548881f09c2 0x934376801d0966) (w 0x23342008659118e 0x1de43ef879b0cf6 0x223c45f880b0fba 0x1d5416983008457)))) (q (q (q (w 0x1964346823502da 0x41c3588b790cf6 0xda11ac22b1096 0x58c6288077130e) (w 0xf9411d81f50272 0x5b41d78cd11846 0x7402084b31522 0x2de408382350dda)) (q (w 0x1964200822b1096 0x230445f88cd0426 0x19ac44786b1053e 0x2212020c1e90536) (w 0xebc0378163865a 0x90c1ef406f82aa 0xf9415f81a7006a 0x7a61d7823b02aa))) (q (q (w 0x84c02086d50405 0xa7c45f88c70b02 0x80e1fa8a4a83eb 0x1bc41580cd0299) (w 0x1604020829b03d2 0x230446388e70fae 0xa7c0fa88d1117e 0x24c1a6404187a6)) (q (w 0xc601880b900f2 0xc420c840f0699 0x24e31c8a7e80df 0x10414f847f0c21) (w 0x2e653f83da8083 0x8da0a6c29f1181 0x192c01b400b8016 0x31201bc75500ee))))) (q (q (q (q (w 0x79402041f585fe 0x5760c5815c8083 0x47a115c50d0699 0x1204020411f8252) (w 0x4a414f82128253 0x25e454d80a2846b 0x5aa11bc4b30ede 0xc0401d81e1055e)) (q (w 0x47c00283df007e 0x212c03581f31806 0x7a4415842f05ca 0xc7c25983af0bf2) (w 0xdbc46188c511a2 0x15e414d8041053e 0x184201fc129046a 0x4a401f8041853e))) (q (q (w 0x10c0f9403f829a 0x1a41ef4043800a 0x79401f4069827a 0x4a609a8b0e807f) (w 0x6860d0814d8632 0x84a034c18b00d1 0x79645f88cd0b0e 0x1a11ac1bb0b21)) (q (w 0x179436e80f3001e 0xebc354854c801f 0xf0c62340f38a86 0xebc2a682438a9e) (w 0xa12125c54302de 0x82c17581ff04ee 0x64c2a18187075e 0x29941158272849b)))) (q (q (q (w 0xebc079880f05d6 0x120400e854302de 0x33a079c29b007e 0x15340e785b5065a) (w 0x1f5c2a1816f075e 0x22fa067c4b30666 0xa7c46680cf0902 0x3cc335829b007e)) (q (w 0x120412640cf87a6 0xfc067829b0cf2 0x69c0da8060819f 0x53c1df40f38326) (w 0xa7c0f241cf819e 0x173c035820e83cb 0xebc2a6854f0786 0x7940ca820f8a86))) (q (q (w 0xa6c01f81cf0d32 0x19e412640cf819e 0x76a0cac03f0536 0x82c1ac81ff04f6) (w 0x61c1d788190b22 0x64c33c86b10a86 0xfc0ca81cf83d6 0x1362067c0cf0536)) (q (w 0xebc2a6854f0786 0x3a0cac54302de 0x1b742f2819315c6 0xc067400f8296) (w 0x156c00540cf8536 0x92c28286790dae 0x10401f829b019e 0x73c126400b819e)))))) (q (q (q (q (q (w 0xa6c01f800b0cf2 0x1b7c11281948017 0xfc14d80cf0016 0x18ac47589fc8017) (w 0x1b7c33c850b05fe 0xa7c00188c0807f 0x2e150800b0536 0x1dbc025874106b5)) (q (w 0x19ec01b404192f2 0x1a01bc10702d2 0x12e1d98cd10a22 0x1b6c280821f000d) (w 0x11ec00540cf8bca 0x14402e85ea832b 0xe40198aca80a3 0xe60aa8bf48067))) (q (q (w 0x1a0edc18f0461 0x186432485ef1472 0x5409b41e58c42 0x7ae0b7854c826f) (w 0x74a062c3030189 0x67c27b806f00ea 0x1e4003406f80a2 0x67c4f1806f0176)) (q (w 0x12cc468405180a2 0x792037c8c1118a 0x55434789890b82 0x12c45a6814b1312) (w 0x2ee415c896680f3 0x1e4c4bc8993056e 0x67e33886830f2a 0x17603a805d01c9)))) (q (q (q (w 0x1174072cc691235 0x79425a85ac83cb 0x257414b88cf126a 0x233c167895c843f) (w 0x87c25980e4844b 0x39623f845d126a 0x5542e08c491309 0xc24258814b00f2)) (q (w 0x1354265800680f3 0x18e031815c800f 0x5762a98a6b07bd 0x50c10281a901ed) (w 0x1134218826f04fe 0x1c1c38d876f1326 0xcbc3cf87950f26 0x100422885310662))) (q (q (w 0x8fa07bc0d50cc2 0x24fc56541a982de 0x41c5a682fb012a 0x207442f8065027a) (w 0x3dc0b6817d02e6 0x2104478894b01ca 0x256485893512ae 0x2074226809300e5)) (q (w 0x68c38d876f1432 0xc643cf87950f26 0x4d40b985290cea 0x217c27089410436) (w 0x20c3d7887107de 0x257c4e5867b16c6 0x23c44a580e5012a 0x198434c89570802))))) (q (q (q (q (w 0x24d40f2884101aa 0x1ce14c88cf1216 0xc62041c45d18d1 0x5b435886e90352) (w 0x6bc0e383df0402 0x19406a80e5074e 0x10041bf881d027a 0x25649a895d12ae)) (q (w 0x30c1578aad0271 0xbfc01b81650ad2 0x138404a895f0cf6 0x71c0ef804f020e) (w 0x4f442f822f07be 0x5cc3ca81af00ca 0x8dc1d3881d02da 0x246c06a837f0402))) (q (q (w 0x100446780e50106 0x2574420865f1216 0xa644ab893500e6 0xde23f82970902) (w 0xedc03886350741 0x112c53b81230242 0x1dbc4c981410286 0x1e7c3ca87930e36)) (q (w 0x5cc06a84030a52 0x94059404f89e6 0x6fc08d81c7169a 0x52c0d1806513d2) (w 0x2d3401088fa804b 0x27a40df8103038e 0x52c0d18065004a 0x84027881c8043)))) (q (q (q (w 0x12c40ed885f05ea 0x233c01b88f101ca 0x8649a88410cea 0xdd4032837f1039) (w 0xd3c0aa856507be 0x29dc08886390396 0x6bc15484df0896 0xe9c3f687950f56)) (q (w 0x844ae887f046e 0xdc4a580e50296 0x3543308675119e 0x79414c89351082) (w 0x762010c9411216 0x960e183df007a 0x7c43cd8b990071 0x9fc048873f09c2))) (q (q (w 0x55401281af036e 0x52c36e826f01ca 0x217c0b9802904fa 0xdc36e814b13fa) (w 0x210406a8661119e 0x257c041891b0532 0x822010c9350042 0x9646780370962)) (q (w 0x4bc4d18b6702d5 0x17142e1809f03fe 0xb40da8065048e 0x70c1ef835f0aa6) (w 0x10cc218832d027e 0x28c22584df035e 0x20c48d80d5074e 0x1e6c4bb885f020e)))))))) (q (q (q (q (q (q (q (w 0x1fb43f789930552 0x944ae887f0fce 0x52c007819312be 0xdc420894b01ca) (w 0x8414c8935119e 0x120414b847f1216 0x11dc03b89ea8043 0x960838441024e)) (q (w 0x91a014c2cf0041 0x191408381df157e 0x13cc12b40378c8e 0x13e0948a8c8073) (w 0x217c01480718dd2 0x242c20080e50072 0x255c4af85d3126a 0xa6446780211282))) (q (q (w 0x8846394029852e 0xdf2039c94b019a 0x46c02382470142 0x3941e7851300e6) (w 0x11ec48d867b0042 0x1e5c52187950ede 0x13c4046824880ef 0x14c09f40838802)) (q (w 0x1d9c1be80bd069e 0x1cc08d8047048e 0x1dbc4bc8a430106 0x207c3ca87930f2e) (w 0x197c200857d1296 0x1a7417c80de8107 0x71c1ed855f036e 0x2dc40e281c9003e)))) (q (q (q (w 0x28643bc87ef052a 0x1ddc3be8a0b0e7a 0x139c0ab80730f02 0x8bc298820309c2) (w 0x10042be894b11e2 0x4f433a826f0cbe 0x20c40e80650236 0x922046c8cf0332)) (q (w 0x2b0c039808909e2 0x1e543c980770ede 0x10042be802101ca 0x246c485893512ae) (w 0x1de032811b08f6 0x8bc29881590119 0x20c40e813d00ee 0x19ec485840101ca))) (q (q (w 0x197c4ab89350332 0x246c01088cf044a 0x8cc0e3407788f6 0x1b343698315161e) (w 0xf2c03e8b5f05f2 0x19ec3ca81630056 0x71a03ec1bb0d32 0x207409e80750162)) (q (w 0x11cc0dd807d103e 0x1dc08781130206 0x664072847b1236 0x84112885f119e) (w 0x7d414c8957126a 0xa44a08021119e 0x26fc26f4029852e 0x100c55740778bba))))) (q (q (q (q (w 0x194012881d09c2 0x1cc0ef8037048e 0x197c35087ed0552 0x1a0c03b847b1236) (w 0x242c01082cf12ba 0x40a012c0e51282 0x19405d811b00ea 0x29b41f98403103a)) (q (w 0x246c012885f0026 0x66448580e508f6 0x84167895d0296 0x4c1d4895e8027) (w 0xa6446780210296 0x120449a8029052e 0xb3c467401388fe 0x8446780710042))) (q (q (w 0x153c0e0856e804b 0x1124196854302de 0x264c039896f0236 0x1e4c2e885d90ede) (w 0x149c17a80390f2a 0x394012885f09e6 0x255c20080130cfa 0x198401088cf0332)) (q (w 0x24d44af847b1236 0x1cf429c8294804b 0x19c429385d10f3e 0x13cc13782f50072) (w 0x3e4083847510be 0x19f4072895f004a 0x24d44ab84010026 0x91c0a481de804b)))) (q (q (q (w 0x145c17f810b02ca 0x2da014c0210332 0x19f41b181b90a86 0x7fc10b8552806f) (w 0xe60b781b50382 0x15bc038c5f3161d 0x58c0b785430072 0x4b440e83b10f2a)) (q (w 0x46c12380650882 0xa442f803718e6 0x664009867d01ca 0x89423d891b119e) (w 0x24d4010890b004a 0x5bc03888f48053 0x9401484750a86 0x242c0098021119e))) (q (q (w 0x6e40304025852e 0x2c3a014c11718e6 0x49c5a286510416 0x20742018a6d10be) (w 0x39408d824700ca 0xb3c4ae81990cfa 0x52c014800f12be 0x840098193119e)) (q (w 0xa60798b0e801f 0x84467800f0226 0x242c49a82970026 0x2ef4117400f804a) (w 0x11fc14c800e8027 0x4d418c400f8902 0x861668b4d1346 0x1a9a012c1cd0341)))))) (q (q (q (q (q (w 0xde007895d090a 0xe61a884f908dd 0x7aa038c13d00c1 0x14440e40738a86) (w 0x1464ab823d048a 0x2d3203ac6510139 0x1b644fe807d826a 0x22643889408107)) (q (w 0x2a940da82bd03fd 0x2360b785430856 0x70408d4091835e 0x7bc046842b129a) (w 0x33404ac18f02de 0x222442f809104fe 0x2fc4c582750ba2 0x1e4c38389711326))) (q (q (w 0x2ae429783450f3e 0x257c3db84eb1282 0x249c4ab84010d4e 0x222048c90b001e) (w 0x244041885f0ac2 0x242c007892712ba 0x226467829912ae 0x13b44af808310bd)) (q (w 0x1bac420409189d6 0x74204fc2cf0106 0x25421580e30372 0x2360f7816f011a) (w 0x9fc31286ef04e9 0x84354854d035e 0x2342e881f90e76 0x244353816f0a86)))) (q (q (q (w 0x249c3db894112ba 0x2102010c957001e 0x20740b0817d024e 0x91c01e80650d9e) (w 0x2534120811b1346 0x5bc0f78543011a 0x3340b6800f0d4e 0x28f41f684d08123)) (q (w 0x2540488020812b 0x150c4a682411346 0x5b428f816f03de 0x257c3db89411402) (w 0x249c4ae86a7013e 0x9bc4858957001e 0x16b2010c8cf0112 0x233c010885f02e6))) (q (q (w 0x121414c808912ba 0x86007895d0d4e 0x3c3538079119d 0x864ae80210532) (w 0x1e60c7819904f1 0x12ec43f897b0275 0x7140b780708113 0x1cf44358295103a)) (q (w 0xbd425b87ff033e 0x253442f8a6d12d2 0x19bc4a588f10236 0x25040f7865f05e6) (w 0x22442080eb0f6e 0x10043418aaf1236 0x1e413784eb1216 0x312a038c00f124e))))) (q (q (q (q (w 0x19440e8969137e 0x249c275890b00e2 0x2104027885f001e 0x1ac427586e90112) (w 0x147c00789270d32 0xb72038c9571216 0x13c62881190f4a 0xbfc0c7864113fa)) (q (w 0x1fd424c816680f3 0x25c49d83c918a2 0xac1e5894318ce 0x147c07781bb0682) (w 0x7741cc40918d32 0x17ac047881d02fa 0x5a406680e3023a 0x2444a6811b02ca))) (q (q (w 0x23e4ab88410976 0xf2c4a1815118cd 0x25340dd83410056 0x1a6404780eb0236) (w 0x249c276885f09c2 0x974420402b801e 0x285c3cc81270bae 0x1d7c550816512f2)) (q (w 0x91c1be81010ec2 0x100432f88f1008e 0x242c00789270696 0x255c4a081370056) (w 0x249c276885f09c2 0x6dc0ff402b801e 0x116415a809d0a9e 0x46c0b2816908aa)))) (q (q (q (w 0x5bc0f78543129a 0x4d40da88808123 0x27617f815f161e 0xbfc0c784e10121) (w 0x3c49384ed10be 0x2464af8679119e 0x12ec0be868114b1 0x49c36788410da6)) (q (w 0x40440e816502d2 0x197c123803d00ca 0xac33c8091013f 0x13844ab890b0802) (w 0x13b442f82ff031e 0x1c44af800f124e 0x1222015c8cf0042 0xae015800f0a3e))) (q (q (w 0x18341d185d51379 0x1744a640a18c1e 0x1b4c2fb803280bb 0x116c322843d0652) (w 0xf8c018403390da 0x10ec21e832900f6 0x2c3c01989cf08b6 0x3ac08d805d001e)) (q (w 0x207402e83110fe6 0x28411e80a511de 0x12ec42080eb0236 0xcb402384a3096e) (w 0x1e4c3ed837d0a4e 0x1e244b88aa10ef2 0x28dc1a582ad02da 0x252c4788941026e))))))) (q (q (q (q (q (q (w 0x147c179807112be 0x249c4ab890b0802 0xc6222865f001e 0x25e44b889bb0d41) (w 0xce09d87950f26 0x2c3c03f86050fe9 0x63c04e894d02a6 0x26e403a80ca80f7)) (q (w 0x91c21e8127161e 0x63c22f807b0236 0x1d60758679001e 0x23d40dc80c703a1) (w 0x5bc2a185730a9a 0x11a431a842d14ea 0x2ae44bc8971068a 0x312c0bb87950f26))) (q (q (w 0x1ee4ab86790802 0x2c3c0da816f00c1 0x1ec0a64061827a 0x3ac08d8061103a) (w 0xcc25d88410332 0x249c32f895717de 0xbf45874061801e 0x3ac08d87f300c2)) (q (w 0xcc25d88410332 0x249c32f895717de 0x1532030c85f001e 0x5bc2a180c90382) (w 0x25c4234863514ea 0x312c3ca879312f2 0x18401e8065103a 0x12ec420807510be)))) (q (q (q (w 0xc45f780330946 0x249c48589570cbe 0xc6038895f001e 0x12cc557862d0065) (w 0x100401580311236 0x8432f88cf1216 0xae007892712ae 0x6bc1cc80691039)) (q (w 0x35411b83a70f2a 0x121448d84b30cbe 0x46c0a481648063 0x18a019c18f00d6) (w 0x1384019894d01ce 0x147c02786e905fe 0xac01888410d32 0x186467802112ae))) (q (q (w 0x14c35183ad0fd5 0x25c44bc87010f26 0x25ac029c0d70f0a 0x197c5f780611616) (w 0x12cc007892706d6 0x255c01584851236 0x14c58540618042 0x12cc32f8bef0686)) (q (w 0x217c007892709da 0xdac242891b00c2 0xae01089570056 0x22c1eb8ad10159) (w 0x1e6c156846713a6 0x1fbc4b8899303f2 0x23c425d887f0fce 0x257c2758a011216))))) (q (q (q (q (w 0x9c2029c00f124e 0x9fc06d8a090aae 0x1db410387150eb2 0x2ee42ee81ab072e) (w 0x2a843fe869f13ae 0x1e24537870712f2 0xd2c156878d0f0a 0x242c32f894b11e2)) (q (w 0x1a0c007892709d6 0xa44a0406184de 0x207420180610053 0x242c25384b700ba) (w 0x3c4938a0112be 0x46c4a68011088a 0x3064029884101d6 0x1760c785fd0296))) (q (q (w 0x1f9c4b882ad0f75 0x2534008805d0d42 0x242c32f88f10236 0x3c49384eb031e) (w 0x2104075895f0d06 0x17f40a58c1900a6 0x54c165802280bb 0x8e093843d08b6)) (q (w 0x100c01184a314ad 0x1741238065103a 0x63c485865f01d6 0x1a0c007892709d6) (w 0x3064029884112be 0x246a02ec5fd0296 0x30644af805d010a 0x242c0a5800f124e)))) (q (q (q (w 0xc6410a82f880bb 0x100c40e81a302e2 0x25c43c9852907e6 0x52c0048941055a) (w 0x179a004c6dd1216 0x250431a81930bca 0x25e44b882ad08d2 0x100c29487950f26)) (q (w 0x24032881d17de 0x12ec0b980530dba 0x242c0a585fd0cbe 0x249c02e885f09da) (w 0x1ff44bb4009801e 0xab4014405394de 0x249c42f84ed00a6 0x14e0a583a88053))) (q (q (w 0x264c0fc808b0159 0x2ae43c984b70696 0x312c1798a590bc2 0x1a0c276840302ee) (w 0x2074032802880c3 0x2104029895f00c2 0x242c02e885f0012 0x197c007892711e2)) (q (w 0x26c44d240098bfa 0x257c50084eb0d06 0x26c448d40299832 0x257c5008683090a) (w 0xdac014885f09da 0x249c32f814b0012 0x18c4585405d801e 0x10bc53b80d50f02)))))) (q (q (q (q (q (w 0x210425d84851236 0x217c276805d00a6 0xbc1ef81af0052 0x52c004836b00d6) (w 0x233c00789270056 0x2614c80210cbe 0x864ae80830fc9 0x1992014c07d0631)) (q (w 0x17d40b48161093a 0x150c5a686a90472 0x268c04a808d0052 0x1a9c2a1816f0482) (w 0x250407e885f031e 0x844ab895f0f6e 0x147c07c895d124e 0x1f92010c90b001e))) (q (q (w 0x233c4ae802103b6 0x8600789270012 0x13ac044804f1081 0x1a6428f895f0dd2) (w 0xa6007892712ae 0x291a015c13f0649 0x11e02380650d8e 0x12ec015891b011e)) (q (w 0x63c32f894b1082 0x5401482ff0802 0x242c4a0834b12ae 0x249c27484e309c2) (w 0x91c65e402b801e 0x59401581270912 0xa417f818f09c2 0xae485851f001e)))) (q (q (q (w 0x149c2b3825f0f29 0x19401140538802 0x2104075811b048e 0x128c25984bb1236) (w 0xac0294023831e 0x8c32f890b1282 0xae007892712ae 0x138404f80910911)) (q (w 0x1ac44ab8401031e 0x84014867905fe 0x233c485851f001e 0x1444098816480a7) (w 0x246c00886650bd6 0x15cc068889d0372 0xd1c2a1816f0eda 0x16dc0c48465068a))) (q (q (w 0x1a8c34086350b6a 0x1dbc4bc89710d42 0xbcc29387950f26 0xbfc015867900a6) (w 0x23c44ab84010052 0x63c32f890b1296 0x233c07c80210046 0x2407f80fb17de)) (q (w 0x275a008c00f124e 0x1a843f38993051a 0x30644af84eb0d06 0x3c49380110296) (w 0x3e401080230cbe 0x249c3f288cf0012 0x1b82008c009001e 0x62c0198553066e))))) (q (q (q (q (w 0x3f42da885f05fe 0x282c0d787ef0d46 0x6b417783a712be 0x12cc0cc811b019a) (w 0x1214018891b1082 0x1ac07c800f124e 0x3341d34021806e 0x63c4d280230236)) (q (w 0xbc1ef81af0fca 0xdc01089570296 0x249c008836b00d6 0x2407c88cf001e) (w 0x75c14a40098532 0x46178816f0a86 0x2752004c2970011 0x860bf84bb0156))) (q (q (w 0x24011c4831269 0x3c00d89268053 0x233c16c895d01aa 0x1e2015c009126a) (w 0xbe36f803f0a16 0x25041ed86790021 0x26743d481fd068a 0x1cf44b887ef0d46)) (q (w 0x1a1434387771416 0x23c402a810d07ba 0x10bc32f826f17de 0x249c07e84c101aa) (w 0xbc42f89a9001e 0xa448d802b12be 0x233c16c895d1082 0x464ab8009126a)))) (q (q (q (w 0x2c3a014c1cd0289 0x31cc08780290132 0x71458989408053 0xc541ef81c702de) (w 0x46c07c894d0376 0x14dc19182470052 0x69400789270a66 0x233c036895f004a)) (q (w 0x10bc4ab8009126a 0x3c49380231236 0x244d480110012 0x68408c82f8804b) (w 0x8a4014c1e311de 0x5a015c8cf090e 0x9401540178052 0x24d400780110046))) (q (q (w 0x5540ae40118012 0x85c2438023030a 0x31c415582dd0422 0x44373814b05b2) (w 0x964678009126a 0x8c02780171235 0x443738487004a 0x24d40078927119e)) (q (w 0xe0a007c2970012 0x311456d85b905c6 0x3a008c17503f6 0x260048935014e) (w 0x233446387b7117d 0x5e16c88cc801f 0x264c3f4828b0f95 0x962e986731432))))))))) (q (q (q (q (q (q (q (w 0x22014c02d03a5 0x129c2fd40098536 0x234c0ca88c28057 0x24840ca8938805b) (w 0x2e8447c872c805f 0x1fa2018c4b90952 0xed435140338ba2 0xde1fd84b706ee)) (q (w 0x30ba01fc00b123d 0x33c20685070446 0x21445f404f8db6 0xc2029c29f1182) (w 0x10245f8403182fa 0x15600483af02aa 0x11ec00e804d00cd 0x6d44c1404d8012))) (q (q (w 0x27044a085d102de 0x100427587b705d2 0x15340de81c680bb 0x1b4c3548427045a) (w 0xebc18086e115fa 0x18600483e705a6 0x7141a28b011281 0x13b43a18ab9146e)) (q (w 0x257c030885f01fa 0x9b40bf840100ba 0x21041f382d304ee 0x255c011800905aa) (w 0x10242a08947134a 0xebc02a82850302 0xa7400480f1088a 0x11ec02688cf124e)))) (q (q (q (w 0x8e0048003003a 0x24f43998031003d 0x264c2e9821d0d16 0x1de43ef879b0faa) (w 0xb0200fc4010fba 0x3c46240318012 0x1360048066801f 0x5540f4852305b5)) (q (w 0x90c03940558012 0xebc011869902de 0x1edc4a0405d8012 0x3c14f890b12ae) (w 0x7dc13b805500ba 0x120c204828500ce 0x121458c83af08f6 0x8c34c80f10006))) (q (q (w 0x943ea400f8012 0x273400384a480c3 0x1245264007897e 0x1f6c000803706fa) (w 0x25c4054834b016a 0x1e6c01584011432 0x1f543ef89791512 0x1c1f2402b8fae)) (q (w 0x15042ae818108be 0x19fa003c00901e2 0x232446688c70056 0x195c14f888f13a2) (w 0x1582015c0090006 0xca01bc0fd02f2 0x1e4c0e286c91432 0x83429881c709c2))))) (q (q (q (q (w 0x5fc25d80470042 0x217c003884105b6 0x54200834b006e 0x233c4af89571282) (w 0x1bb402e802b1216 0x2fbc0fb827700aa 0xa142a081810812 0xebc23d848300ce)) (q (w 0x3c400184851632 0x3c0118699088a 0x4cc3fa40078012 0x3e0b481650136) (w 0x74a010c1a70069 0x9c0d3803501c2 0x3420483e70582 0x5541d785c117e2))) (q (q (w 0xa7c485400d8012 0x2a0c59e82788047 0x11dc08a84e102c2 0x14d415782eb0c9e) (w 0xec2848277050a 0x14021819d03c2 0xacc01e810907be 0x5541d78305049a)) (q (w 0x1a0c00381e90902 0x17c0f940278012 0xa7c4af402b83a6 0xc14126802b004e) (w 0xebc003823b0902 0x3400e800902aa 0x8da013c009009a 0x27b41428795019a)))) (q (q (q (w 0x6740f0881d04ee 0x934015803d07be 0x12cc11d84811216 0x2c33d891b0cba) (w 0x554006801d004e 0x2402683af000e 0x140d983e6804f 0xd60048033807a)) (q (w 0x17c00281b507cd 0x8ec01a81d30056 0x71402240358012 0x14c411e8793038e) (w 0x100425a817f0f92 0x210448585d305d2 0x250448d895f12ae 0x15e40b781bd053e))) (q (q (w 0x7416a8481006a 0x9c02683af000e 0x5fc52c40378012 0x210432e86830802) (w 0xa7c48d895f12ae 0x6cc1f282b30046 0x8ec015803d000a 0x1c34c824b075e)) (q (w 0x3d463e40238012 0x13944bc877916e2 0x259400987f70ff6 0x267c2db80770ba6) (w 0xba433886830802 0x242c4a0865d0966 0x246c4a5895f12ae 0x92c0118579053e)))))) (q (q (q (q (q (w 0x2a400380370d32 0x2402680270902 0x217c0bc805a8027 0x10041f2821b018a) (w 0x244a0890b12ae 0x28641dc80b88047 0x1e4c31986850d0e 0x5fc53e853114b2)) (q (w 0x5433a80231082 0x92c32e84b31282 0x242c4ab8401003a 0x24003800b1236) (w 0x8ec019802a8047 0x1482019c009075e 0x3b4289850d0812 0x6cc11f81d30da6))) (q (q (w 0x183c2e8823d038e 0x19ec1d7823b0c12 0x148201bc0090d1a 0x1b4c29f85130a1a) (w 0x8cc11f856303a6 0x180c0e381c50366 0x1a3433d83af047a 0x174447b40458012)) (q (w 0xdc02287c90616 0x1a3433d823b07ce 0x1e4c50c879f0ea6 0x19d429887990ef2) (w 0x5fc01981bd1282 0xebc16a8841096a 0x5400480071236 0x5bc01a40338802)))) (q (q (q (w 0x255c48580230066 0x1c24080130016 0x13401383af0152 0x4e1848b190012) (w 0x1c2c01e81ed1011 0x22fc0ad882b0056 0x19ac00181e90476 0x5541d78305049a)) (q (w 0x2400e8009000e 0xb04010802a8047 0x934011823b07ce 0xebc0038481060a) (w 0xb2010c00902aa 0x132011c0090006 0xa408840218042 0x2406680ed01c2))) (q (q (w 0x861508020804f 0x147c00e806f0cc5 0x161c39787d712f2 0x22fc00388c1119a) (w 0x7c46340298012 0xd416a816f1056 0x22fc2c3872f0052 0x232405483af0902)) (q (w 0x1c00188c1119a 0x8401182a10012 0x233a00fc013009a 0x4c00f80218006) (w 0x4cc0a340138012 0x78401d800f02d6 0x1437081050602 0x17e4015811f07be))))) (q (q (q (q (w 0x8ec0aa81cf00d6 0x147c2448009075e 0x12cc217889310be 0x246c144895f029e) (w 0xa7c009845d000e 0x74a007c3091632 0xf7a00fc2350372 0x8e00483af041a)) (q (w 0x9ac0c683930095 0x10c08280230602 0x14113801f0056 0x8ec0c5806b07be) (w 0x217c2448009075e 0x53c259842f1126 0x1bb448d828912be 0xc24003845d0d4e))) (q (q (w 0xa7c0078b190a3e 0x2022002c0130612 0x27740ce879304d2 0x7a4035882b07be) (w 0x84c2bc842f075e 0x14c34184eb08ba 0x23040a7800b11a6 0xa8400480070006)) (q (w 0xc7c040820e801f 0x15e4029800f119a 0x23041b7821311a6 0x1c005845d0006) (w 0x8400280130012 0x2782002c009000a 0x197406680270126 0x230414f891a801f)))) (q (q (q (w 0x4e00480070006 0xa1200fc009054d 0x2413b40218012 0x9e00480d88047) (w 0xf92014c0090811 0x24182402d8012 0xd600483808067 0x157201bc0090a81)) (q (w 0x2400e403b8012 0x10e0048186803b 0x602022c00901d1 0x241d740478012) (w 0xe00480028093 0x7a2025c0090475 0x240ea40538012 0x16e004824a80ab))) (q (q (w 0x5a004c0090499 0x344998957053e 0x2c62006c01d000a 0x1ea2006c00d0006) (w 0xcc4858b110fca 0x6c4af86db090e 0x1340cb85bf0982 0xac406681f708fe)) (q (w 0x78401180210556 0x12c015803d07be 0x1554002800700a6 0x4c0aa80490cba) (w 0x14183400d801a 0x340538003001a 0x233414f8956801b 0x3600680178006))))))) (q (q (q (q (q (w 0x7fa00dc00503ed 0x1c02180350bd2 0x250414f88c68043 0xb641e080310042) (w 0x7600e814f0b82 0x19f405380070011 0xa7c463800988fa 0x13400d8003001a)) (q (w 0x86009801b0b7e 0x307a004c0091281 0x14c02a8197065a 0x150c217865d000e) (w 0x29c2c7804f12be 0x4c00e8009124e 0x8400d800d1282 0x11fc00d4009802e))) (q (q (w 0x16fc00189d0801b 0x6c02689a7053e 0xbdc3534013801a 0x24540308332802f) (w 0x7600a86711236 0x60c09580510615 0x311401d8037032e 0x12c01382e9010e)) (q (w 0x15c0248005003e 0x1d3c2e986b10452 0x1c7c3b6874b0f86 0x1f9c3bb80dd072e) (w 0xd5427a8015004a 0x1a0c21780390152 0x742df894b1282 0x5c10c85fd00b6)))) (q (q (q (w 0x13400380090026 0x3600d800d014e 0x24d2009c03f1235 0x16fc49c4017805e) (w 0xa459f400b8016 0x1c0400786a3065a 0x1d4450c876f12f2 0x132007c4c10e9e)) (q (w 0x14006801708fe 0x7600289a8802f 0x6403281b1038d 0x1043bc80dd0022) (w 0x7143a9876f12f2 0x18ec3c687850f12 0x2a407e82e7133a 0x1174308814f085e))) (q (q (w 0xd2c00a8003126a 0x242fe805b1282 0xa401680c1003a 0x4c00b800b008a) (w 0x1240038005001a 0x79c02f81c68023 0x1b4c3aa8233045a 0x4442f850b0606)) (q (w 0x66c0168037008e 0x257c49a8049008a 0x304002800b00b6 0x17f40068013002e) (w 0x162008c0070012 0x1e1406981c912f2 0x26743d483ab0c76 0xd2c21780fd05ce))))) (q (q (q (w 0x2b6a00fc14f0982 0x494000402182f6 0x25c450c8aa10fde 0x19dc3bb877d1416) (w 0x16ac0f340018696 0xa408d832d0aa2 0x19400080270892 0x10bc22e80490032)) (q (w 0x250400a82a5029e 0x1c2fe80c100b6 0x10405740018322 0x17443c2809712f2) (w 0xa341978ad90e22 0xc9416f82e10516 0x142c00084050042 0x1304007801f10be))) (q (q (w 0x25041a58011032e 0x184400e805b002a 0x242fe80a90006 0x10bc33b845d0092) (w 0x24d415280c1029e 0x5c005895f1296 0x3400380050026 0x1b014e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595841 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,Z2028,Z2862⟩,⟨⟨(R Z294 u69 69),Z4017,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u94 Z1319 94),(R u108 (R u76 Z2258 76) 108),Z3105⟩,⟨⟨(R u76 Z539 76),Z4105,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1595,Z2411,Z3331⟩,⟨Z797,Z1845,Z2655,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),Z2057,Z2911⟩,⟨⟨(R Z352 u69 69),Z4036,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 (R u27 Z1403 27) 28),Z2325,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,(R u37 (R u1 Z1677 1) 37),Z2439,Z3491⟩,⟨Z819,(R u101 Z1894 101),(R Z2698 u124 124),Z3767⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3958 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨Z429,Z4068,Z429,Z429⟩,(R u94 Z1533 94),Z2348,Z3237⟩,⟨⟨(R Z694 u30 30),(R Z4151 u124 124),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u114 Z1758 114),(R Z2511 u50 50),Z3570⟩,⟨(R u114 Z929 114),(R u101 Z1935 101),(R u114 Z2790 114),Z3825⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3979,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1225,Z2185,(R u57 Z2956 57)⟩,⟨⟨(R u76 Z488 76),Z4085,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u27 Z1554 27),Z2382,Z3304⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,Z1810,Z2615,Z3653⟩,⟨Z1018,(R u101 Z1985 101),Z2829,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3903,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1086 21),Z2042,(R Z2880 u64 64)⟩,⟨⟨Z300,Z4022,Z300,Z300⟩,(R u28 (R u27 Z1344 27) 28),(R (R u108 Z2270 108) u124 124),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z547 76),Z4110,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1606,Z2417,Z3341⟩,⟨Z806,(R u108 Z1855 108),Z2665,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1157 85),Z2062,(R u57 Z2917 57)⟩,⟨⟨Z378,Z4040,Z378,Z378⟩,(R u21 Z1467 21),Z2333,(R u94 Z3199 94)⟩,⟨⟨Z647,Z4131,Z647,Z647⟩,(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z3784⟩⟩,⟨⟨⟨Z154,Z3964,Z154,Z154⟩,Z1213,(R Z2138 u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4073,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 Z1539 94),Z2361,Z3258⟩,⟨⟨(R u94 Z703 94),Z4155,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1771,(R u114 Z2583 114),Z3579⟩,⟨(R u27 Z954 27),(R u101 Z1940 101),(R u114 Z2796 114),Z3829⟩⟩,⟨⟨⟨Z186,Z3987,Z186,Z186⟩,Z1231,(R Z2193 u44 44),(R u57 Z3002 57)⟩,⟨⟨(R u76 Z497 76),Z4092,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u27 Z1560 27),Z2387,(R Z3311 u124 124)⟩,⟨Z775,Z1814,Z2627,Z3661⟩,⟨(R Z1037 u92 92),(R u101 Z1995 101),Z2839,Z3874⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,(R u94 (R u85 Z1107 85) 94),Z2047,Z2889⟩,⟨⟨Z332,Z4027,Z332,Z332⟩,(R u27 Z1353 27),(R u37 Z2296 37),(R u121 Z3143 121)⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4114,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,(R u94 Z1636 94),Z2424,Z3410⟩,⟨(R u76 Z810 76),(R u108 Z1864 108),(R u114 Z2676 114),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3949,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1167 85),(R u57 Z2070 57),(R u57 Z2922 57)⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,(R u94 (R u85 Z1482 85) 94),Z2340,Z3211⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3521⟩,⟨(R Z906 u50 50),(R u37 Z1908 37),(R u101 (R u85 Z2745 85) 101),Z3791⟩⟩,⟨⟨⟨Z173,Z3969,Z173,Z173⟩,Z1217,(R Z2143 u44 44),(R u121 Z2943 121)⟩,⟨⟨Z469,Z4077,Z469,Z469⟩,(R u94 Z1543 94),Z2371,Z3262⟩,⟨⟨(R u94 Z717 94),Z4159,(R u94 Z717 94),(R u94 Z717 94)⟩,Z1782,(R (R u114 Z2592 114) u122 122),Z3615⟩,⟨Z969,(R u37 Z1959 37),Z2806,Z3835⟩⟩,⟨⟨⟨Z261,Z3997,Z261,Z261⟩,(R u57 Z1245 57),(R u108 Z2202 108),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u76 Z501 76),(R Z4097 u124 124),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u27 Z1570 27),Z2391,Z3318⟩,⟨Z780,Z1824,Z2643,Z3668⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),Z2849,Z3879⟩⟩⟩,⟨⟨⟨⟨Z61,Z3913,Z61,Z61⟩,(R u85 Z1112 85),Z2052,Z2907⟩,⟨⟨Z343,(R Z4031 u124 124),Z343,Z343⟩,(R u28 (R u27 Z1396 27) 28),(R u101 Z2311 101),Z3158⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4120,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,(R Z1657 u92 92),Z2428,Z3452⟩,⟨(R u76 Z815 76),(R u101 Z1889 101),(R u114 Z2685 114),Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3954,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨Z404,Z4049,Z404,Z404⟩,(R u94 Z1527 94),Z2344,(R Z3233 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4140,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u114 Z1752 114),Z2475,Z3546⟩,⟨Z923,(R u37 Z1915 37),Z2768,Z3820⟩⟩,⟨⟨⟨Z177,Z3974,Z177,Z177⟩,Z1221,(R u108 Z2158 108),(R u57 Z2949 57)⟩,⟨⟨(R Z480 u12 12),Z4081,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u94 Z1548 94),Z2377,Z3294⟩,⟨⟨Z734,Z4163,Z734,Z734⟩,Z1797,Z2600,Z3635⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1971 37),Z2814,Z3860⟩⟩,⟨⟨⟨Z288,Z4009,Z288,Z288⟩,(R u121 Z1271 121),(R u108 Z2250 108),(R u121 Z3036 121)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,Z1583,Z2399,Z3325⟩,⟨Z787,(R Z1840 u44 44),Z2647,Z3708⟩,⟨(R u85 Z1066 85),Z2019,Z2855,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2029,Z2863⟩,⟨⟨(R Z296 u69 69),Z4019,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u94 Z1331 94),(R u108 (R u76 Z2262 76) 108),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z542 76),Z4107,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1599,Z2412,Z3333⟩,⟨(R Z799 u12 12),(R u108 Z1846 108),Z2656,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3940,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1142 21),Z2058,(R u57 Z2914 57)⟩,⟨⟨Z353,Z4037,Z353,Z353⟩,(R u28 Z1407 28),Z2329,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,(R u37 (R u1 Z1678 1) 37),Z2444,Z3500⟩,⟨(R u76 Z820 76),(R u101 Z1895 101),Z2700,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3959,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z437 65),Z4069,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1536 94),Z2356,Z3239⟩,⟨⟨(R Z697 u30 30),Z4152,(R Z697 u30 30),(R Z697 u30 30)⟩,Z1760,(R u121 (R u114 Z2516 114) 121),Z3572⟩,⟨(R Z930 u81 81),(R u101 Z1937 101),(R u114 Z2791 114),Z3826⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z1226,Z2188,Z2999⟩,⟨⟨(R u76 Z489 76),Z4086,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1556,Z2383,Z3305⟩,⟨Z772,Z1811,Z2616,Z3654⟩,⟨Z1022,(R u101 Z1986 101),Z2832,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),Z2043,(R Z2881 u64 64)⟩,⟨⟨Z308,Z4023,Z308,Z308⟩,(R u28 (R u27 Z1346 27) 28),Z2276,(R u57 Z3118 57)⟩,⟨⟨Z551,(R Z4111 u124 124),Z551,Z551⟩,(R (R Z1630 u30 30) u64 64),Z2418,Z3352⟩,⟨Z807,(R u108 Z1859 108),Z2666,Z3722⟩⟩,⟨⟨⟨Z87,Z3946,Z87,Z87⟩,(R u85 Z1158 85),Z2063,(R u57 Z2918 57)⟩,⟨⟨Z379,Z4041,Z379,Z379⟩,(R u94 (R u85 Z1475 85) 94),Z2335,(R u94 Z3200 94)⟩,⟨⟨Z648,Z4132,Z648,Z648⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2458 u44 44) u64 64),Z3514⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z3786⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,Z1214,(R Z2139 u44 44),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4074,Z455,Z455⟩,(R u94 Z1540 94),Z2362,Z3259⟩,⟨⟨Z706,(R Z4156 u124 124),Z706,Z706⟩,Z1773,(R (R u114 Z2588 114) u122 122),Z3583⟩,⟨(R u27 Z956 27),(R u101 Z1941 101),(R u114 Z2797 114),Z3830⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3990,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1232,(R Z2194 u44 44),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u76 Z498 76),Z4093,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1563,Z2388,(R Z3312 u124 124)⟩,⟨Z776,Z1818,Z2640,Z3663⟩,⟨(R Z1039 u92 92),(R u101 Z1996 101),Z2840,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),Z2049,Z2895⟩,⟨⟨Z333,Z4028,Z333,Z333⟩,(R u27 Z1358 27),(R u101 Z2304 101),(R u121 Z3144 121)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4115,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,(R u94 Z1646 94),Z2425,Z3412⟩,⟨Z811,Z1867,(R u114 Z2677 114),Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3950,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R u85 Z1487 85),Z2341,Z3225⟩,⟨⟨Z660,Z4137,Z660,Z660⟩,(R Z1735 u50 50),(R u108 Z2467 108),Z3524⟩,⟨Z920,(R u37 Z1910 37),(R u101 (R u85 Z2746 85) 101),Z3810⟩⟩,⟨⟨⟨Z174,Z3970,Z174,Z174⟩,Z1218,(R u108 Z2145 108),(R u121 Z2944 121)⟩,⟨⟨Z477,Z4078,Z477,Z477⟩,(R u94 Z1544 94),Z2372,Z3263⟩,⟨⟨Z719,Z4160,Z719,Z719⟩,Z1783,(R (R u114 Z2593 114) u122 122),Z3619⟩,⟨Z972,(R u37 Z1960 37),Z2811,Z3854⟩⟩,⟨⟨⟨Z262,Z3999,Z262,Z262⟩,(R u57 (R u27 Z1248 27) 57),(R u108 Z2203 108),(R u57 Z3013 57)⟩,⟨⟨Z504,(R Z4098 u124 124),Z504,Z504⟩,(R u27 Z1571 27),Z2392,Z3319⟩,⟨Z781,Z1828,Z2644,Z3670⟩,⟨(R u85 Z1060 85),Z2011,Z2850,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,Z2053,Z2908⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,(R u28 (R u27 Z1398 27) 28),(R u101 Z2316 101),Z3175⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z4121 u124 124),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,Z1659,Z2429,Z3458⟩,⟨(R u76 Z816 76),(R u101 Z1890 101),(R u114 Z2686 114),Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3955,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨Z405,Z4065,Z405,Z405⟩,(R u94 Z1529 94),Z2345,(R Z3234 u64 64)⟩,⟨⟨(R Z670 u69 69),Z4148,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u114 Z1754 114),(R u108 Z2478 108),Z3563⟩,⟨(R u114 Z924 114),(R u101 Z1932 101),Z2773,Z3821⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3976,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1222,(R Z2168 u122 122),(R u57 Z2950 57)⟩,⟨⟨(R Z481 u12 12),Z4082,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u94 Z1550 94),Z2378,Z3298⟩,⟨⟨Z747,Z4164,Z747,Z747⟩,Z1799,Z2606,Z3645⟩,⟨Z989,(R u37 Z1972 37),Z2815,Z3861⟩⟩,⟨⟨⟨Z289,(R Z4011 u124 124),Z289,Z289⟩,(R u121 Z1280 121),(R u108 (R u76 Z2253 76) 108),(R u121 Z3037 121)⟩,⟨⟨(R u27 Z528 27),Z4102,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1587,Z2400,Z3327⟩,⟨Z791,(R Z1842 u44 44),Z2652,Z3710⟩,⟨(R u85 Z1068 85),Z2022,Z2856,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1082 21),Z2030,Z2865⟩,⟨⟨(R Z297 u69 69),Z4020,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1338 u92 92) u122 122),(R u108 (R u76 Z2264 76) 108),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z543 76),Z4108,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1600 u91 91),Z2414,Z3337⟩,⟨(R u76 Z804 76),(R u108 Z1852 108),Z2657,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1144 21),Z2059,(R u57 Z2915 57)⟩,⟨⟨Z370,Z4038,Z370,Z370⟩,(R u28 Z1409 28),Z2330,(R Z3183 u30 30)⟩,⟨⟨(R Z644 u5 5),Z4129,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u65 Z1692 65) 101),Z2450,Z3501⟩,⟨(R u76 Z822 76),(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3773⟩⟩,⟨⟨⟨Z139,Z3960,Z139,Z139⟩,Z1202,Z2117,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z4070,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u94 Z1537 94),Z2358,Z3240⟩,⟨⟨Z698,Z4153,Z698,Z698⟩,Z1765,(R u114 Z2571 114),Z3574⟩,⟨Z936,(R u101 Z1938 101),(R u114 Z2792 114),Z3827⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3981,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1227,(R Z2191 u44 44),(R u57 Z3000 57)⟩,⟨⟨Z495,Z4089,Z495,Z495⟩,(R u27 Z1558 27),Z2385,Z3306⟩,⟨Z773,Z1812,Z2618,Z3656⟩,⟨Z1031,(R u101 Z1987 101),Z2837,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3905,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u85 Z1104 85) 94),Z2045,(R Z2884 u64 64)⟩,⟨⟨Z309,Z4024,Z309,Z309⟩,(R u28 (R u27 Z1347 27) 28),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R Z564 u91 91),Z4112,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u94 Z1634 94),Z2420,Z3393⟩,⟨(R u76 Z808 76),(R u108 Z1861 108),Z2667,Z3724⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,(R u85 Z1159 85),Z2064,(R u57 Z2919 57)⟩,⟨⟨Z383,Z4043,Z383,Z383⟩,(R u94 (R u85 Z1478 85) 94),Z2336,(R u94 Z3204 94)⟩,⟨⟨Z650,Z4134,Z650,Z650⟩,Z1712,(R Z2459 u64 64),Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u101 (R u85 Z2736 85) 101),Z3787⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3967,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1215,(R Z2140 u44 44),(R u121 Z2941 121)⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,(R u94 Z1541 94),Z2365,Z3260⟩,⟨⟨(R u94 Z707 94),(R Z4157 u124 124),(R u94 Z707 94),(R u94 Z707 94)⟩,Z1774,(R (R u114 Z2589 114) u122 122),Z3613⟩,⟨Z959,Z1957,(R u114 Z2798 114),Z3831⟩⟩,⟨⟨⟨Z190,Z3993,Z190,Z190⟩,Z1235,(R Z2195 u44 44),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z499 76),Z4095,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u27 Z1565 27),Z2389,(R Z3316 u124 124)⟩,⟨Z777,Z1819,Z2641,Z3665⟩,⟨(R Z1040 u92 92),(R u101 Z1997 101),Z2841,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 (R u85 Z1110 85) 94),Z2050,Z2902⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u27 Z1367 27),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4117,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,(R u94 Z1647 94),Z2426,Z3420⟩,⟨Z813,(R u37 Z1873 37),Z2680,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3951,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z402,(R Z4047 u124 124),Z402,Z402⟩,(R u85 Z1490 85),Z2342,Z3231⟩,⟨⟨(R Z665 u69 69),(R Z4138 u124 124),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1737 u50 50),(R u108 Z2472 108),Z3525⟩,⟨Z921,(R u37 Z1911 37),Z2753,Z3816⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3971,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1219,(R u108 Z2147 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z478,Z4079,Z478,Z478⟩,(R u94 Z1545 94),Z2373,Z3292⟩,⟨⟨Z724,Z4161,Z724,Z724⟩,Z1785,Z2594,Z3620⟩,⟨Z981,(R u37 Z1969 37),Z2812,Z3858⟩⟩,⟨⟨⟨Z284,Z4003,Z284,Z284⟩,(R u57 (R u27 Z1251 27) 57),(R u108 Z2205 108),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z505,Z4099,Z505,Z505⟩,(R u27 Z1572 27),Z2394,Z3321⟩,⟨Z785,Z1830,Z2645,Z3680⟩,⟨(R u85 Z1062 85),Z2016,Z2851,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3915 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),Z2054,Z2909⟩,⟨⟨Z346,Z4033,Z346,Z346⟩,(R u28 (R u27 Z1399 27) 28),(R u101 Z2317 101),(R Z3179 u64 64)⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,(R u37 (R u1 Z1666 1) 37),Z2430,Z3467⟩,⟨Z817,(R u101 Z1891 101),(R u114 Z2689 114),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3956,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨Z406,Z4066,Z406,Z406⟩,(R u94 Z1530 94),Z2346,(R Z3235 u64 64)⟩,⟨⟨Z671,Z4149,Z671,Z671⟩,(R u114 Z1755 114),Z2485,Z3566⟩,⟨(R u114 Z925 114),(R u101 Z1933 101),(R Z2776 u50 50),Z3823⟩⟩,⟨⟨⟨Z179,Z3977,Z179,Z179⟩,Z1223,Z2170,(R u57 Z2952 57)⟩,⟨⟨(R Z482 u12 12),Z4083,(R Z482 u12 12),(R Z482 u12 12)⟩,(R u94 Z1551 94),Z2379,Z3299⟩,⟨⟨Z749,(R Z4165 u124 124),Z749,Z749⟩,Z1801,Z2607,Z3651⟩,⟨Z1012,(R u37 Z1974 37),Z2823,Z3862⟩⟩,⟨⟨⟨Z290,Z4013,Z290,Z290⟩,Z1288,(R u108 Z2254 108),(R u121 Z3039 121)⟩,⟨⟨(R u27 Z531 27),Z4103,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1588,Z2401,Z3328⟩,⟨Z792,(R Z1843 u44 44),Z2653,Z3712⟩,⟨(R u85 Z1073 85),Z2025,Z2859,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z2031,Z2871⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 (R u27 Z1343 27) 28),(R u108 (R u76 Z2267 76) 108),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z545 76),Z4109,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1605 u91 91),Z2416,Z3339⟩,⟨Z805,(R u108 Z1853 108),Z2664,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1156 85),Z2061,(R u57 Z2916 57)⟩,⟨⟨Z376,Z4039,Z376,Z376⟩,(R u28 (R Z1420 u12 12) 28),Z2332,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z645,(R Z4130 u124 124),Z645,Z645⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2456 u44 44) u64 64),Z3505⟩,⟨Z823,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3774⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z1203,Z2135,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z446 65),Z4072,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 Z1538 94),Z2359,Z3242⟩,⟨⟨(R u94 Z700 94),Z4154,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1770,(R u114 Z2580 114),Z3578⟩,⟨(R u27 Z945 27),(R u101 Z1939 101),Z2793,Z3828⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3983,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1228,(R Z2192 u44 44),(R u57 Z3001 57)⟩,⟨⟨(R u76 Z496 76),Z4090,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u27 Z1559 27),Z2386,Z3310⟩,⟨Z774,Z1813,Z2619,Z3658⟩,⟨(R Z1036 u92 92),(R u101 Z1988 101),Z2838,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3906,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),Z2046,(R Z2885 u64 64)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,(R u28 (R u27 Z1349 27) 28),(R u37 Z2290 37),(R u121 Z3137 121)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4113,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,(R u94 Z1635 94),Z2421,Z3399⟩,⟨(R u76 Z809 76),(R u108 Z1862 108),(R u114 Z2674 114),Z3752⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R u57 Z2921 57)⟩,⟨⟨Z385,Z4044,Z385,Z385⟩,(R u94 (R u85 Z1481 85) 94),Z2339,(R Z3205 u122 122)⟩,⟨⟨Z656,Z4135,Z656,Z656⟩,Z1723,(R (R Z2460 u44 44) u64 64),Z3519⟩,⟨Z883,(R u37 Z1907 37),(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3968,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1216,(R Z2141 u44 44),(R u121 Z2942 121)⟩,⟨⟨Z466,(R Z4076 u124 124),Z466,Z466⟩,(R u94 Z1542 94),Z2369,Z3261⟩,⟨⟨(R u94 Z711 94),Z4158,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1775,(R (R u114 Z2591 114) u122 122),Z3614⟩,⟨Z968,Z1958,Z2803,Z3833⟩⟩,⟨⟨⟨Z258,Z3995,Z258,Z258⟩,(R u57 (R u27 Z1239 27) 57),(R u108 Z2201 108),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z500 76),Z4096,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u27 Z1566 27),Z2390,Z3317⟩,⟨Z779,Z1821,Z2642,Z3666⟩,⟨(R Z1041 u92 92),(R u101 Z1998 101),Z2842,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3911,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 (R u85 Z1111 85) 94),Z2051,Z2906⟩,⟨⟨Z335,Z4030,Z335,Z335⟩,(R u28 (R u27 Z1395 27) 28),(R u101 Z2310 101),Z3155⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4119,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,(R u94 Z1648 94),Z2427,Z3446⟩,⟨(R u76 Z814 76),(R u37 (R Z1888 u5 5) 37),Z2683,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨Z403,Z4048,Z403,Z403⟩,(R u85 Z1493 85),Z2343,(R Z3232 u64 64)⟩,⟨⟨(R Z668 u69 69),Z4139,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u114 Z1750 114),(R u108 Z2473 108),Z3545⟩,⟨(R u114 Z922 114),(R u37 Z1912 37),Z2767,Z3817⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3972,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1220,(R u108 Z2154 108),(R u57 Z2947 57)⟩,⟨⟨Z479,Z4080,Z479,Z479⟩,(R u94 Z1546 94),Z2376,Z3293⟩,⟨⟨Z731,(R Z4162 u124 124),Z731,Z731⟩,Z1788,Z2595,Z3632⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1970 37),Z2813,Z3859⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u121 Z1268 121),Z2222,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z510,Z4100,Z510,Z510⟩,Z1582,Z2395,Z3322⟩,⟨Z786,(R Z1839 u44 44),Z2646,Z3707⟩,⟨(R u85 Z1064 85),Z2017,Z2852,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),Z2056,Z2910⟩,⟨⟨(R Z349 u69 69),Z4035,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 (R u27 Z1401 27) 28),(R u101 Z2320 101),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z619,Z4123,Z619,Z619⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3475⟩,⟨Z818,(R u101 Z1892 101),Z2692,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3957,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1191,(R u121 Z2102 121),(R u57 Z2929 57)⟩,⟨⟨(R u1 Z408 1),Z4067,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u94 Z1532 94),Z2347,(R Z3236 u64 64)⟩,⟨⟨Z682,Z4150,Z682,Z682⟩,(R u114 Z1757 114),Z2488,Z3569⟩,⟨(R u114 Z927 114),(R u101 Z1934 101),(R Z2778 u50 50),Z3824⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z3978 u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,Z1224,Z2181,(R u57 Z2953 57)⟩,⟨⟨(R u76 Z486 76),Z4084,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1553,Z2381,Z3300⟩,⟨⟨Z761,(R Z4166 u124 124),Z761,Z761⟩,Z1808,Z2613,Z3652⟩,⟨Z1016,Z1983,Z2824,Z3863⟩⟩,⟨⟨⟨Z291,Z4015,Z291,Z291⟩,(R Z1313 u30 30),(R u108 (R u76 Z2256 76) 108),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4104,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1589,Z2406,Z3329⟩,⟨Z793,(R Z1844 u44 44),Z2654,Z3713⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2026,Z2860,Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
