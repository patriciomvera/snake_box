import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2703023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549069316126) (lf 57349) (lf 57349)) (lf 7315365933) (lf 62128917192781) (lf 14020088513050138345532)) (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1482916) (lf 1810525) (lf 3244331)) (node (node (lf 1677910037) (lf 138553498501216) (lf 1677910037) (lf 1677910037)) (lf 35738356260897) (lf 1585320401457348640) (lf 3342685)) (node (lf 87045020344130017658339344) (lf 119310502109321) (lf 68727060930605) (lf 109960827043856))) (node (node (node (lf 1409359877) (lf 1335382) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 132506252353741) (lf 141304224686273)) (node (node (lf 113810124972175) (lf 15033172035) (lf 113810124972175) (lf 113810124972175)) (lf 68723839311931) (lf 68725718491165) (lf 3178813)) (node (node (lf 102814874558611) (lf 16913358972) (lf 102814874558611) (lf 102814874558611)) (lf 680003) (lf 59930162520133) (lf 3408231)) (node (lf 99517145063557) (lf 1794253) (lf 69826572574823) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 12080971828) (lf 2617434119) (lf 2617434119)) (lf 35737416605713) (lf 1531274456545771588) (lf 3350935)) (node (node (lf 3422740499) (lf 116561655005256) (lf 3422740499) (lf 3422740499)) (lf 139100906021045) (lf 139103053717661) (lf 3227975)) (node (lf 120958896808076) (lf 125907840344261) (lf 61029808365639) (lf 3359091)) (node (lf 92919941079177) (lf 14832771277) (lf 13577312605488510992464) (lf 11275567132))) (node (node (node (lf 40133852209157) (lf 12080144436) (lf 40133852209157) (lf 40133852209157)) (lf 132503030800529) (lf 123709622493385) (lf 3326231)) (node (node (lf 47830836387863) (lf 131955623329876) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956091) (lf 52232909938719) (lf 3424597)) (node (lf 18144022470681) (lf 56630687948871) (lf 132506789388489) (lf 3441021)) (node (lf 483363) (lf 7449731087) (lf 1007699) (lf 10603487262)))) (node (node (node (node (lf 548871) (lf 12080021539) (lf 548871) (lf 548871)) (lf 15906250925) (lf 62128917192721) (lf 140754468831452)) (node (node (lf 42333143965709) (lf 12885737536) (lf 42333143965709) (lf 42333143965709)) (lf 434201) (lf 68725718605909) (lf 3211569)) (node (node (lf 10268885128) (lf 15772450916) (lf 10268885128) (lf 10268885128)) (lf 106115691421873) (lf 123709890961617) (lf 3408225)) (node (lf 417827) (lf 8560262142083443769540) (lf 110016824881924623630434348) (lf 9664512016))) (node (node (node (lf 4630814725) (lf 15302156388) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 123709085524113) (lf 141304157569216)) (node (node (lf 927837191354310790) (lf 835651) (lf 927837191354310790) (lf 927837191354310790)) (lf 35738221912093) (lf 123709890978005) (lf 3244351)) (node (node (lf 981886983952629915) (lf 16107159664) (lf 981886983952629915) (lf 981886983952629915)) (lf 1613893) (lf 13134568226422340206628) (lf 3309933)) (node (lf 125906229436549) (lf 1925327) (lf 69826572574767) (lf 10201251864))) (node (node (node (lf 10134560903) (lf 13423149128) (lf 10134560903) (lf 10134560903)) (lf 106114751783081) (lf 120960776315076) (lf 3482023)) (node (node (lf 46732801122323) (lf 13422608456) (lf 46732801122323) (lf 46732801122323)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3162443)) (node (lf 34636696870935) (lf 125907571875973) (lf 13208364209916567142438) (lf 3375481)) (node (lf 128104447402121) (lf 13758931085) (lf 141303419363561) (lf 13087506460))) (node (node (node (lf 110511187370119) (lf 12080300084) (lf 110511187370119) (lf 110511187370119)) (lf 3959840787) (lf 123159866671304) (lf 3522847)) (node (node (lf 10256524826167014998022) (lf 15301640278) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 69823216607263) (lf 69825364418591) (lf 3359063)) (node (lf 53328528793625) (lf 113263053914246) (lf 1925227) (lf 3441023)) (node (lf 1417379) (lf 16040730831) (lf 1666398938913718322) (lf 105563719991326)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (lf 12684992653) (lf 132505178595529) (lf 1153060608667254972)) (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 4228358203) (lf 68725987057749) (lf 3375413)) (node (node (lf 118757524684936) (lf 876646) (lf 118757524684936) (lf 118757524684936)) (lf 106115624304816) (lf 1013431976714764496) (lf 3514795)) (node (lf 1351717) (lf 8560262142083443769480) (lf 132507057823917) (lf 9664708624))) (node (node (node (lf 13221568645) (lf 1335403) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 8265082710607389065360) (lf 3187075)) (node (node (lf 792713258540826760) (lf 1597547) (lf 792713258540826760) (lf 792713258540826760)) (lf 68723570810909) (lf 123709890928845) (lf 3522881)) (node (lf 33537319477275) (lf 46734143692805) (lf 128108474179749) (lf 3285391)) (node (lf 1368103) (lf 1679437) (lf 110621361578709332567638062) (lf 10201423896))) (node (node (node (lf 11208351879) (lf 15302197348) (lf 11208351879) (lf 11208351879)) (lf 132504104607919) (lf 120960776315076) (lf 3211529)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 103915996946589) (lf 69825498701915) (lf 3293515)) (node (lf 86441664369572614550765582) (lf 8412634141899923931268) (lf 57731273498697) (lf 3473785)) (node (lf 792726454291169416) (lf 1695823) (lf 141303419314385) (lf 123155772080156))) (node (node (node (lf 92919001325701) (lf 12080472116) (lf 92919001325701) (lf 92919001325701)) (lf 33538661834773) (lf 1794139) (lf 3162407)) (node (node (lf 10671562903) (lf 16107044950) (lf 10671562903) (lf 10671562903)) (lf 12953575599) (lf 123710025097375) (lf 3490135)) (node (lf 53328528777241) (lf 57729796874311) (lf 1007723) (lf 85771570872336)) (node (lf 1925307) (lf 13893165199) (lf 8389615675) (lf 116558836432926)))) (node (node (node (node (lf 1335443) (lf 13423108168) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 132505178595473) (lf 1720444884832075838)) (node (node (lf 25840603766799) (lf 14227767363) (lf 25840603766799) (lf 25840603766799)) (lf 12685107355) (lf 68725987057693) (lf 3178809)) (node (node (lf 50029859676187) (lf 1032294) (lf 50029859676187) (lf 50029859676187)) (lf 140750441906352) (lf 1153045214430691536) (lf 3391845)) (node (lf 10773132750418740527108) (lf 745551) (lf 8855504637150434525356) (lf 10939990040))) (node (node (node (lf 882795696314450053) (lf 16912449571) (lf 882795696314450053) (lf 882795696314450053)) (lf 16040452239) (lf 6107619411) (lf 3260675)) (node (node (lf 936845489248239752) (lf 16912449603) (lf 936845489248239752) (lf 936845489248239752)) (lf 106115557187765) (lf 123709890863261) (lf 3260741)) (node (lf 85837127663781805736230924) (lf 97926090784102505085681668) (lf 1062977070777794724) (lf 3408241)) (node (lf 11342766215) (lf 6241755205) (lf 62129856946257) (lf 10201579544))) (node (node (node (lf 40133315338247) (lf 16107503728) (lf 40133315338247) (lf 40133315338247)) (lf 106114751766673) (lf 1540282755446358086) (lf 3211543)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (lf 7084401006900703232156) (lf 53332690001951) (lf 3293521)) (node (lf 999886538786652302) (lf 47834058006599) (lf 7584161893) (lf 3219847)) (node (lf 1044931881915957384) (lf 6375989319) (lf 9445818464107209818288) (lf 15771861020))) (node (node (node (lf 110511187435657) (lf 12080627764) (lf 110511187435657) (lf 110511187435657)) (lf 11363464594523139899412) (lf 104576584825608357357961242) (lf 3309863)) (node (node (lf 711652314142883974) (lf 15033221216) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819226783) (lf 53332690051153) (lf 3440987)) (node (lf 35736342700049) (lf 12101532530700077023240) (lf 68727060930661) (lf 11275468816)) (node (lf 4094042157) (lf 62127843434569) (lf 68727732019293) (lf 10604036126))))) (node (node (node (node (node (lf 286725) (lf 10604232734) (lf 286725) (lf 286725)) (lf 11879686309) (lf 62128917192777) (lf 1711436585126035516)) (node (node (lf 7379454317793297612932) (lf 12885606464) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12819161239) (lf 53332555817045) (lf 3309867)) (node (node (lf 18143619768329) (lf 15033417824) (lf 18143619768329) (lf 18143619768329)) (lf 4362592305) (lf 1585320401457250336) (lf 3211615)) (node (lf 1335331) (lf 128107668971721) (lf 68726792429645) (lf 116557896908816))) (node (node (node (lf 4630585349) (lf 15033172003) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 123709085556881) (lf 141304224555201)) (node (node (lf 113811198828687) (lf 15033983072) (lf 113811198828687) (lf 113811198828687)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 3277117)) (node (node (lf 120409073885339) (lf 1032299) (lf 120409073885339) (lf 120409073885339)) (lf 811075) (lf 59930430971973) (lf 3424615)) (node (lf 125906229469349) (lf 1925325) (lf 62129856897103) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 12886278208) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 1531274456545771540) (lf 3391749)) (node (node (lf 10335994003) (lf 13422477384) (lf 10335994003) (lf 10335994003)) (lf 139100906021021) (lf 139103053652125) (lf 3342663)) (node (lf 1302559) (lf 112713432342661) (lf 13208364209916567371846) (lf 3391859)) (node (lf 128104447402149) (lf 15906513101) (lf 13577312605488510992432) (lf 98966515908636))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607889) (lf 123709622493337) (lf 3522841)) (node (node (lf 47830433718279) (lf 138552693194836) (lf 47830433718279) (lf 47830433718279)) (lf 69823350956079) (lf 69825364451359) (lf 3473749)) (node (lf 18144022470673) (lf 56630687883271) (lf 132506789388457) (lf 3359103)) (node (lf 876603) (lf 100949364644900102929432590) (lf 1007667) (lf 10940039198)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 101553310987325458780586000) (lf 140754468831420)) (node (node (lf 86321394720901) (lf 12885778496) (lf 86321394720901) (lf 86321394720901)) (lf 532505) (lf 51133398294557) (lf 3195187)) (node (node (lf 118757524684936) (lf 131956697071716) (lf 118757524684936) (lf 118757524684936)) (lf 141300197744829) (lf 141302345474265) (lf 3440993)) (node (lf 811043) (lf 7969930299079227113608) (lf 110016824868412175078228012) (lf 15771762704))) (node (node (node (lf 78582687194285503361908741) (lf 835619) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11879702671) (lf 132505178546321) (lf 141304157438144)) (node (node (lf 1187857) (lf 1597542) (lf 1187857) (lf 1187857)) (lf 68723839311917) (lf 139103322218715) (lf 3277119)) (node (node (lf 981886983818403986) (lf 16912466044) (lf 981886983818403986) (lf 981886983818403986)) (lf 46734412161093) (lf 13134550210374361710628) (lf 3211631)) (node (lf 6641602578041397330052) (lf 1794243) (lf 69826438291535) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 14228455508) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 14765719765) (lf 3514795)) (node (node (lf 15944596496389) (lf 13422649416) (lf 15944596496389) (lf 15944596496389)) (lf 106115557073053) (lf 9298167940976408625308) (lf 3195211)) (node (lf 86441664234464075638292494) (lf 125908377247941) (lf 1908841) (lf 3408249)) (node (lf 97318121808009) (lf 15906611405) (lf 141303419347177) (lf 109961632350236))) (node (node (node (lf 110512261111943) (lf 123157382692916) (lf 110512261111943) (lf 110512261111943)) (lf 11289668610479358230546) (lf 123159866671256) (lf 3326241)) (node (node (lf 87421443301523) (lf 835670) (lf 87421443301523) (lf 87421443301523)) (lf 11732417495893935505438) (lf 69825364353055) (lf 3408215)) (node (lf 35736342749201) (lf 1646665) (lf 893035) (lf 3473791)) (node (lf 1925293) (lf 14027448463) (lf 3080296) (lf 10603749406)))) (node (node (node (node (lf 1597573) (lf 1335363) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 114912858284177) (lf 69827243663455)) (node (node (lf 918828891648401540) (lf 12885934144) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341811) (lf 53332555767837) (lf 3424565)) (node (node (lf 14496768136) (lf 1925222) (lf 14496768136) (lf 14496768136)) (lf 1153027620231151792) (lf 1153045214564942040) (lf 3228003)) (node (lf 55528894341157) (lf 8560262142083443753096) (lf 139104396091597) (lf 85772107743256))) (node (node (node (lf 11074117765) (lf 1925283) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 8855378520966094717072) (lf 3195139)) (node (node (lf 936828446616682632) (lf 1925315) (lf 936828446616682632) (lf 936828446616682632)) (lf 68723570745373) (lf 139103322218709) (lf 3547567)) (node (lf 51129237069845) (lf 55530236715013) (lf 130307497435301) (lf 3309935)) (node (lf 56628003266567) (lf 5436448837) (lf 132507191861423) (lf 15771828248))) (node (node (node (lf 11208417415) (lf 1376358) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 52232641470535) (lf 3293449)) (node (node (lf 29139004465157) (lf 13422805064) (lf 29139004465157) (lf 29139004465157)) (lf 139100905971885) (lf 53332690034719) (lf 3342667)) (node (lf 105014032031895) (lf 8412670170696942895236) (lf 7584161895) (lf 3506553)) (node (lf 1044931881915957412) (lf 5436465223) (lf 9445818464107210014928) (lf 125354795368476))) (node (node (node (lf 110511187370117) (lf 15772057652) (lf 110511187370117) (lf 110511187370117)) (lf 4094074917) (lf 6376104027) (lf 3211559)) (node (node (lf 10268893319) (lf 16912449622) (lf 10268893319) (lf 10268893319)) (lf 12953575583) (lf 123160269373646) (lf 3539287)) (node (lf 35736342732817) (lf 44535120453641) (lf 1941739) (lf 86871082516496)) (node (lf 1053944579064430754) (lf 14966972559) (lf 8523833435) (lf 10603905054)))) (node (node (node (node (lf 1597587) (lf 14227767331) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 123709085556937) (lf 1720444884831944766)) (node (node (lf 43432789811215) (lf 14228676692) (lf 43432789811215) (lf 43432789811215)) (lf 12819325083) (lf 68725718556749) (lf 3211577)) (node (node (lf 87421711769747) (lf 16107044971) (lf 87421711769747) (lf 87421711769747)) (lf 1597507) (lf 6913040483) (lf 3424613)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 9298240007368015970476) (lf 11275534360))) (node (node (node (lf 1105927) (lf 16912769148) (lf 1105927) (lf 1105927)) (lf 8781505959783715618958) (lf 5839151123) (lf 3293443)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 106115557187741) (lf 139103322218653) (lf 3293509)) (node (lf 103364630364300) (lf 97926681079912863791333380) (lf 127558718357668) (lf 3441009)) (node (lf 11745419399) (lf 7315497029) (lf 62129856913489) (lf 86871887822876))) (node (node (node (lf 40133852209159) (lf 16912810108) (lf 40133852209159) (lf 40133852209159)) (lf 132504104607917) (lf 1540282755446358038) (lf 3227927)) (node (node (lf 83417800140907063963435012) (lf 14227914836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 9298023808194401632412) (lf 69825498701903) (lf 3342673)) (node (lf 999903581552459926) (lf 56630151028807) (lf 62129454227529) (lf 3375485)) (node (lf 1044931881915941000) (lf 7449731143) (lf 9445818464106941382832) (lf 131951865233436))) (node (node (node (lf 110512261177481) (lf 12885450816) (lf 110512261177481) (lf 110512261177481)) (lf 12617949348) (lf 14967087323) (lf 3326247)) (node (node (lf 1253401) (lf 15033262176) (lf 1253401) (lf 1253401)) (lf 864796144299262110) (lf 53332690051105) (lf 3178845)) (node (lf 53328528744465) (lf 12101532530700077006856) (lf 62129722662989) (lf 98965710602256)) (node (lf 7315267629) (lf 62128917192783) (lf 1711436586065690716) (lf 10604077086))))) (node (node (node (node (node (lf 548869) (lf 1376291) (lf 548869) (lf 548869)) (lf 12685025453) (lf 53331750363153) (lf 141304224653533)) (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 12752044182) (lf 68725987057755) (lf 3326251)) (node (node (lf 10330320810210796666888) (lf 15301656676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362575921) (lf 1585320401323032608) (lf 3318163)) (node (lf 303139) (lf 119311039013001) (lf 68726792429613) (lf 9664380944))) (node (node (node (lf 2483200005) (lf 15033720928) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 132505178579089) (lf 141303419248833)) (node (node (lf 927828394321764486) (lf 15301640259) (lf 927828394321764486) (lf 927828394321764486)) (lf 68723570860061) (lf 105181121531399715726917660) (lf 3309885)) (node (node (lf 102815008776339) (lf 1925246) (lf 102815008776339) (lf 102815008776339)) (lf 1614019) (lf 59930162274341) (lf 3457383)) (node (lf 125905424130181) (lf 1695939) (lf 62129856897071) (lf 109961363914776))) (node (node (node (lf 4765048839) (lf 1376323) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 46730922074131) (lf 123158724870216) (lf 46730922074131) (lf 46730922074131)) (lf 106115557138605) (lf 9298167940976811344076) (lf 3424585)) (node (lf 34636831121435) (lf 125908377215173) (lf 13208364209916567371814) (lf 3506547)) (node (lf 97318121824393) (lf 14832738501) (lf 13577312605488242360368) (lf 105563585773596))) (node (node (node (lf 9739988966106397196292) (lf 109963242962996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8855234388183685070992) (lf 119311307448473) (lf 3522845)) (node (node (lf 47830836371475) (lf 14228111444) (lf 47830836371475) (lf 47830836371475)) (lf 69823350956063) (lf 69825364418639) (lf 3490133)) (node (lf 35736342749213) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3383707)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 811091) (lf 11275583518)))) (node (node (node (node (lf 1106053) (lf 12885426211) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 101553901283135817486237712) (lf 140754468700348)) (node (node (lf 95118293082253) (lf 15772155968) (lf 95118293082253) (lf 95118293082253)) (lf 171528109326360) (lf 68725718605853) (lf 3277107)) (node (node (lf 14496768150) (lf 138553766936676) (lf 14496768150) (lf 14496768150)) (lf 141300197744817) (lf 141302345441489) (lf 3473761)) (node (lf 1351843) (lf 8560226109437932765320) (lf 139104396091621) (lf 131951059927056))) (node (node (node (lf 9463472261) (lf 1335398) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 132506252353681) (lf 141303352131776)) (node (node (lf 97316511015049) (lf 876611) (lf 97316511015049) (lf 97316511015049)) (lf 68723839311901) (lf 139103053766869) (lf 3309887)) (node (lf 981886983952621714) (lf 55530505183301) (lf 13134568226422339960868) (lf 3244399)) (node (lf 8412490009117514285188) (lf 1925339) (lf 69826438291503) (lf 125354526933016))) (node (node (node (lf 13355786375) (lf 1376342) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 14497259716) (lf 3547567)) (node (node (lf 46731190542357) (lf 15772221512) (lf 46731190542357) (lf 46731190542357)) (lf 139101174472877) (lf 1826911) (lf 3244363)) (node (lf 86441664369572614550798358) (lf 125908377182341) (lf 62129454243941) (lf 3424633)) (node (lf 128104984289445) (lf 14832738445) (lf 141303419347153) (lf 116558702215196))) (node (node (node (lf 84122371432581) (lf 125356405981236) (lf 84122371432581) (lf 84122371432581)) (lf 1482805) (lf 119311240331416) (lf 3227941)) (node (node (lf 10268893331) (lf 876630) (lf 10268893331) (lf 10268893331)) (lf 12953575611) (lf 105785658228184424664121374) (lf 3424599)) (node (lf 53328528793617) (lf 44535120453701) (lf 909419) (lf 3539327)) (node (lf 1532079) (lf 14966972615) (lf 8523849851) (lf 13087522846)))) (node (node (node (node (lf 1335431) (lf 1597603) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 132506252353743) (lf 69827243663423)) (node (node (lf 918828892453707908) (lf 13422362691) (lf 918828892453707908) (lf 918828892453707908)) (lf 8254906427) (lf 68725987057741) (lf 3506485)) (node (node (lf 1269787) (lf 16107044966) (lf 1269787) (lf 1269787)) (lf 140750441922748) (lf 1153045214564942032) (lf 3309923)) (node (lf 55528357404677) (lf 647245) (lf 139104396091565) (lf 86871619387416))) (node (node (node (lf 13221601413) (lf 16107044899) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 5839167571) (lf 3227907)) (node (node (lf 936845489248256140) (lf 16107044931) (lf 936845489248256140) (lf 936845489248256140)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 3178821)) (node (lf 51129505521685) (lf 55531042086981) (lf 129757943210180) (lf 3342703)) (node (lf 1324083581831888902) (lf 6241787981) (lf 131407344681134) (lf 131951596797976))) (node (node (node (lf 13355901063) (lf 1376363) (lf 13355901063) (lf 13355901063)) (lf 106114751766697) (lf 47834326425623) (lf 3178773)) (node (node (lf 46731190509573) (lf 14227783764) (lf 46731190509573) (lf 46731190509573)) (lf 139100905971869) (lf 53332690001999) (lf 3359055)) (node (lf 105014031999119) (lf 8412670172895966150788) (lf 62129454243913) (lf 3539321)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 9445818464107210014896) (lf 10469818396))) (node (node (node (lf 110512261111941) (lf 131953475846196) (lf 110512261111941) (lf 110512261111941)) (lf 4094074901) (lf 8255152219) (lf 3227943)) (node (node (lf 10671546515) (lf 1032278) (lf 10671546515) (lf 10671546515)) (lf 106115691307167) (lf 122610177917086) (lf 3359067)) (node (lf 53328528777233) (lf 12101532530700077023300) (lf 1958123) (lf 9663963152)) (node (lf 1417261) (lf 1712209) (lf 8523833403) (lf 123155906297886)))) (node (node (node (node (lf 873787397950718084) (lf 14228414548) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 132505178579145) (lf 1720444884026638398)) (node (node (lf 87420906365063) (lf 704579) (lf 87420906365063) (lf 87420906365063)) (lf 104466222637210) (lf 51132995575837) (lf 3309881)) (node (node (lf 102815008792731) (lf 16108052592) (lf 102815008792731) (lf 102815008792731)) (lf 565315) (lf 106993846205060452603936802) (lf 3457381)) (node (lf 95119098552453) (lf 1695949) (lf 9298226494919463764140) (lf 98966247473176))) (node (node (node (lf 1543577607) (lf 1032227) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 1744981) (lf 3318163)) (node (node (lf 1543675923) (lf 1032259) (lf 1543675923) (lf 1543675923)) (lf 139101174472891) (lf 139103053717709) (lf 3342661)) (node (lf 120956816408716) (lf 97926681115943859833552900) (lf 129757741613220) (lf 3457393)) (node (lf 783718705347707014) (lf 7315628109) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 13745036271621) (lf 1376382) (lf 13745036271621) (lf 13745036271621)) (lf 106114751733905) (lf 1540278906820018198) (lf 3277079)) (node (node (lf 1237015) (lf 14227955796) (lf 1237015) (lf 1237015)) (lf 9298010295745849426076) (lf 69825498701855) (lf 3375445)) (node (lf 999903581552459918) (lf 56630687899719) (lf 7047258185) (lf 3391869)) (node (lf 368675) (lf 5302181903) (lf 9445818463007429755056) (lf 138548935098396))) (node (node (node (lf 110512261243017) (lf 13087801408) (lf 110512261243017) (lf 110512261243017)) (lf 12617949348) (lf 14832853147) (lf 3162411)) (node (node (lf 18143619768341) (lf 15772418144) (lf 18143619768341) (lf 18143619768341)) (lf 1581121) (lf 53332689952801) (lf 3195229)) (node (lf 53330676293657) (lf 110514274869385) (lf 62129722662957) (lf 105562780467216)) (node (lf 4094009381) (lf 53331750395977) (lf 1711436586065690684) (lf 15771877406))))) (node (node (node (node (node (lf 155655) (lf 1376419) (lf 155655) (lf 155655)) (lf 11879686285) (lf 62127843385361) (lf 141304224522429)) (node (node (lf 24740957921293) (lf 125357211287616) (lf 24740957921293) (lf 24740957921293)) (lf 532533) (lf 53332555816989) (lf 3178801)) (node (node (lf 119307280507017) (lf 15301697636) (lf 119307280507017) (lf 119307280507017)) (lf 11806208975238779502624) (lf 141302345490649) (lf 3375457)) (node (lf 319523) (lf 128107668906121) (lf 110016382146554406048989228) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 15301640227) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 132506252353737) (lf 141304157569248)) (node (node (lf 927837190414786694) (lf 15302418532) (lf 927837190414786694) (lf 927837190414786694)) (lf 68723839311925) (lf 105181121517887267174711324) (lf 3211583)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 1630403) (lf 13134568226422340206660) (lf 3178861)) (node (lf 125906229502117) (lf 1794255) (lf 69826572574799) (lf 116558433779736))) (node (node (node (lf 9597689991) (lf 1597608) (lf 9597689991) (lf 9597689991)) (lf 11215908654132681342992) (lf 1531274456545656852) (lf 3449251)) (node (node (lf 46731190509587) (lf 125357748158536) (lf 46731190509587) (lf 46731190509587)) (lf 106115557138589) (lf 9298167940976811344028) (lf 3490121)) (node (lf 34636831121431) (lf 117111478853765) (lf 13208337187768711561254) (lf 3252619)) (node (lf 128104984289447) (lf 15906480325) (lf 13577312604388730732592) (lf 10469531676))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 3557187603) (lf 123709622395033) (lf 3440927)) (node (node (lf 47830836371463) (lf 15033172054) (lf 47830836371463) (lf 47830836371463)) (lf 69823216705567) (lf 52232641437727) (lf 3539285)) (node (lf 53328528793629) (lf 98531217785703672605851654) (lf 132506789159081) (lf 3408255)) (node (lf 1433773) (lf 14966989007) (lf 679987) (lf 98966650126366)))) (node (node (node (node (lf 1204357) (lf 12886237248) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 123709085573321) (lf 139104060407996)) (node (node (lf 112710479126669) (lf 131954281152576) (lf 112710479126669) (lf 112710479126669)) (lf 1531963) (lf 53332555767885) (lf 3309875)) (node (node (lf 118757524684936) (lf 15301853284) (lf 118757524684936) (lf 118757524684936)) (lf 141300197728433) (lf 9445746397716005191888) (lf 3490145)) (node (lf 1368227) (lf 8560262138234951729288) (lf 132507057823949) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 1925155) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 8855446076609906966728) (lf 3162371)) (node (node (lf 97316510998665) (lf 1925187) (lf 97316510998665) (lf 97316510998665)) (lf 68723570810925) (lf 121510733455517) (lf 3350935)) (node (lf 1286173) (lf 55531042054213) (lf 130307766132933) (lf 3260783)) (node (lf 8412526040113556504708) (lf 1053962173398220994) (lf 110620845065368920025317422) (lf 10201382936))) (node (node (node (lf 10134610055) (lf 15033761888) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 14765695172) (lf 3383707)) (node (node (lf 46730922074117) (lf 131954818023496) (lf 46730922074117) (lf 46730922074117)) (lf 139101174472861) (lf 53332690034775) (lf 3260747)) (node (lf 86441664369572614550798350) (lf 7822338331541218279556) (lf 7047274597) (lf 3449251)) (node (lf 128104447385737) (lf 15906480269) (lf 132507057660081) (lf 10469687324))) (node (node (node (lf 92918464454789) (lf 12080431156) (lf 92918464454789) (lf 92918464454789)) (lf 4094074931) (lf 123159866572952) (lf 3326245)) (node (node (lf 87421443301511) (lf 1925206) (lf 87421443301511) (lf 87421443301511)) (lf 106115691405471) (lf 123710025195679) (lf 3473751)) (node (lf 53330676293663) (lf 57729259987013) (lf 876643) (lf 83572547584016)) (node (lf 1925295) (lf 16040714439) (lf 8389615707) (lf 109961766567966)))) (node (node (node (node (lf 1597575) (lf 13422362659) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 123709085573265) (lf 1720444884832075870)) (node (node (lf 17043571204103) (lf 13423370312) (lf 17043571204103) (lf 17043571204103)) (lf 12819341499) (lf 53332555702301) (lf 3522869)) (node (node (lf 32437673631771) (lf 16912449638) (lf 32437673631771) (lf 32437673631771)) (lf 140750441922736) (lf 1153045214564909264) (lf 3342691)) (node (lf 55528894275589) (lf 745549) (lf 139104127590605) (lf 10200834072))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 6107603027) (lf 3252619)) (node (node (lf 936845489248256136) (lf 16107724912) (lf 936845489248256136) (lf 936845489248256136)) (lf 95509714830349899919622172) (lf 139103322218701) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 55531042021381) (lf 129757943210148) (lf 3375473)) (node (lf 11745435815) (lf 7315529805) (lf 1974385) (lf 138548666662936))) (node (node (node (lf 1122313) (lf 1925288) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 52232641372183) (lf 3326229)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 139100905906333) (lf 69825498701911) (lf 3178833)) (node (lf 855771350710796430) (lf 1630279) (lf 7047274569) (lf 3187075)) (node (lf 1044928033423917192) (lf 7449747535) (lf 8892402629997261095088) (lf 10469859356))) (node (node (node (lf 92919001391241) (lf 138550545711156) (lf 92919001391241) (lf 92919001391241)) (lf 3557072917) (lf 8255168603) (lf 3260711)) (node (node (lf 10671546503) (lf 125359358771296) (lf 10671546503) (lf 10671546503)) (lf 12819325087) (lf 1843297) (lf 3391835)) (node (lf 53330676293661) (lf 12101532526851584983048) (lf 1941613) (lf 10939924496)) (node (lf 3288703013) (lf 53331750412361) (lf 2072701) (lf 125354929586206)))) (node (node (node (node (lf 1089541) (lf 704547) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 114912724066449) (lf 141304224686305)) (node (node (lf 96217938927759) (lf 1597526) (lf 96217938927759) (lf 96217938927759)) (lf 1548349) (lf 68725718556701) (lf 3326265)) (node (node (lf 120407194837147) (lf 16912449643) (lf 120407194837147) (lf 120407194837147)) (lf 581699) (lf 1876069) (lf 3359079)) (node (lf 125905692598437) (lf 1679555) (lf 1957999) (lf 105563317338136))) (node (node (node (lf 2617319431) (lf 1335422) (lf 2617319431) (lf 2617319431)) (lf 62125695688721) (lf 51132995510293) (lf 3326211)) (node (node (lf 3422724115) (lf 1597566) (lf 3422724115) (lf 3422724115)) (lf 103916399665309) (lf 121510330736797) (lf 3211591)) (node (lf 120958896808090) (lf 117111747322053) (lf 61029942616135) (lf 3482023)) (node (lf 97318121824421) (lf 14027432133) (lf 62129722499121) (lf 10940022812))) (node (node (node (lf 40133315338245) (lf 105565196386356) (lf 40133315338245) (lf 40133315338245)) (lf 132504104607913) (lf 1540282755446259734) (lf 3293463)) (node (node (lf 47830433718291) (lf 15772319828) (lf 47830433718291) (lf 47830433718291)) (lf 1564735) (lf 69825364451415) (lf 3391829)) (node (lf 999903581552427150) (lf 47833655336967) (lf 7584161865) (lf 3416479)) (node (lf 876591) (lf 7449862223) (lf 1007715) (lf 10470015004))) (node (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1540277) (lf 14967070875) (lf 3195179)) (node (node (lf 13745439023113) (lf 131956428636256) (lf 13745439023113) (lf 13745439023113)) (lf 4362592317) (lf 1585320401457348688) (lf 3277149)) (node (lf 53330676293649) (lf 119311039013061) (lf 68727060930637) (lf 13087408144)) (node (lf 7315234853) (lf 62127843418185) (lf 1711436586065559612) (lf 131951999451166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1162496c35d08b1 0x9ea497c36109aa 0x17b430d49318342 0x24d621a845a9267) (w 0x24de2fd85e10881 0x1c6249cc5e10c35 0x24ee39c87198ebe 0x117a49ec3c90125)) (q (w 0xb1c13f493f89b2 0x250e3b286e89283 0x1c244a2c75f0eb9 0x252628085fb128f) (w 0x18624a5c1c50621 0xa64096494d8b42 0xeba4a7c13d0282 0x110a4a8c4f109de))) (q (q (w 0x1d943b14953886a 0x186c4abc75b12ab 0x25662f684e90bfe 0x256e07580ef0039) (w 0x1ce24aec3470899 0x17042fd895f928a 0x24fe070893e92c3 0x21b233bc7310ced)) (q (w 0x258e43a88770b1a 0xbbe17782f503e5 0x219a4b2c51b0a85 0x1d224b3c86508ca) (w 0x1b724b4c7630eca 0x17a24b5c6e90eca 0x1b2a3a0c64f0e82 0x118c427496d8eb2)))) (q (q (q (w 0x1d94383496f9096 0x235a4b9c76312e3 0x23024bac8c508ca 0x25d64ba846708c6) (w 0x17124bbc7070a05 0x119c46149798aa6 0x179422c497b91ce 0x1c9439f86ee92fb)) (q (w 0x25fe2f2852a8ddf 0x1c244c0c75f0dbd 0x21fc23288809307 0x11644b886e8930b) (w 0x1c3e388870e92e3 0x1b824c3c5ed0c2d 0x178430b46e18e9e 0x11224c5c4591313))) (q (q (w 0x119c442498d867e 0x119c481498f90fe 0x119c3fa499191a6 0x17b430c49938fde) (w 0x68c48481f2932b 0x23da4cbc18d0336 0x196407449998a9e 0x267612a81f29337)) (q (w 0x1f424cfc25f0631 0x1cda4d0c7cb08ce 0x18f432f47378eca 0x197e49d85c68c7b) (w 0xe6c34187050da1 0xf844c5493b83ca 0x97c18943e187ba 0x268e0cd827a9317))))) (q (q (q (q (w 0x1a124d2c2c90c19 0xa12342c1e50c82 0x26a617989a78372 0x196a4d5c2d50c19) (w 0x168430e465b8e8e 0x19863208660935b 0x130e26185930c21 0x1b8e38e873f0dc5)) (q (w 0x26be3da85590f59 0xa124d8c2d504fd 0x12443db49b3836e 0x6340c781d6936b) (w 0x26e63a7874c936f 0x1c7a4ddc9810e95 0x17cc30d471f8eca 0x1a0e34181e4937b))) (q (q (w 0x1d8a4dfc4810a31 0x1d8e30c87378e6e 0x16d2324c6490ea1 0xf141d749c187de) (w 0x145c28c83ed08f6 0x27164dd85ea9387 0x95c0ed49c7888a 0x272e12f83169393)) (q (w 0x27362ca82570bb9 0x1fb63f187ed0039 0x208444f895b0fe5 0x3cc076801c92b7) (w 0x159c12f81d8939f 0x273e45f89ce93a3 0x1d824e9c2cf0631 0x12642ff49d58e9e)))) (q (q (q (w 0x276603c811093af 0xc424edc4810bfd 0x13ca4eec22f044e 0xd1429d447f88fe) (w 0xe6c4b6872a93bf 0x1d3c376496d8b5e 0x11644f1c76913c3 0x279e3a3863493cb)) (q (w 0x166a4f4c00b0d02 0x27ae29a853b041e 0x166c104820f03b5 0x27be16981f293db) (w 0x27ba4f8c481089d 0x279c36649ef8582 0x17fa4f3c39b0016 0x17fa4f9c6450eba))) (q (q (w 0x27de28289f5928e 0x14a24fcc7470d99 0x135c22c49fb8bbe 0xb0c16b81f293fb) (w 0x27fe4b9861a8587 0x24ca31fc6410c7d 0x1da428085ff0602 0x193c32387070eb6)) (q (w 0x10d422c86e90dda 0x17ea180c4910bda 0x35c22146418bda 0x17b42ff464f8926) (w 0x251e4a385049403 0x1402501c2ed0629 0xcbc43f497192e2 0x260c2804a05910e)))))) (q (q (q (q (q (w 0x27d64fa8500940f 0x1b1a504c5810bf9 0x193433146c78e22 0xc5c16582ee8cc7) (w 0x10242814a0b8632 0x283e1978440941b 0x1d82508c0cd0f85 0x17842214a138dc2)) (q (w 0x192c3b086e50bfe 0x191e34986950c8e 0x18d631b86350015 0x10d4221896b13f9) (w 0x176c1e1859c8c6f 0x4740ad464b8baa 0x2194197886c8d27 0x1b9634287348d2b))) (q (q (w 0x17ea50ac5770bad 0xdc1a94a178776 0x1936326869686a7 0x9f234bc9e903c9) (w 0xca429d49e9834e 0x286e20183749433 0x110a340c68103c9 0x177c2934a1d9426)) (q (w 0x1b36366839a943f 0x7ca510c2b903e5 0x1f1415fc2d1057e 0x17842ff4a23911a) (w 0x191436f875d0882 0x1b7e39f873c8c8b 0xbc041470d8e1a 0x1d76105827e8107)))) (q (q (q (w 0x186a508c0d11421 0x18bc0054a258bc6 0xbcc400462f8c62 0x289e17983108c63) (w 0x1402514c4930a01 0x135c1804a2b82e2 0x28b60df83108603 0x14ea517c43513f9)) (q (w 0x46c09f4a31869a 0x213426b885c9467 0x28de08d80c2946b 0x28e606b84930c6d) (w 0x1f9251dc06d0165 0x1dc05b4a3d82de 0x14a43718442947f 0x290601681408dc7))) (q (q (w 0x290e158816713e9 0x1b92522c5790bf5 0x8942f485af0316 0x16e4151827107ae) (w 0x185c499856b0402 0x1d142fd85ff09fe 0x1c443ad87070ed2 0x1bb437887650e9e)) (q (w 0x10d451786370dd2 0x18de26b84910bda 0x1b962c082af0bf9 0x2c2378c9e108b1) (w 0x22c51d47118462 0x278611880a68e8b 0x1172517c07d0225 0xb145104a3b81ba))))) (q (q (q (q (w 0x82e10582da9443 0x27d251fc261147d 0x1cdc2e14a4782ea 0xf1c29b4a498c2e) (w 0xb9430d4a4b8a76 0x284c2ff4a4d89d2 0x35c24f8953149f 0x8c40544a518562)) (q (w 0x1d8e3b185c294a7 0x29561ae84e908bd 0x117452bc5e50a85 0xc541278a2094b3) (w 0x127c4a94a5b862e 0x182a52fc0cd14bb 0x27c05b4a618412 0x29962d0861694c7))) (q (q (w 0x24ea533c49f0885 0x171208bc1170232 0x3e239bc6170e6e 0x1c6a07cc00f001a) (w 0x25ac221471b93aa 0x2484510496b926a 0xb2c0f94a698592 0x28142224a6b8576)) (q (w 0x287650e85fe94db 0x29be06685ed093e 0x24ea538c19104f5 0x151a539c5ab0b5a) (w 0x1d3c39d4a758bca 0x44c01782808e77 0xc641788a6a94ef 0x29ac5014a79862e)))) (q (q (q (w 0x29e412d825103e6 0x29f62ef854294f7 0x29fe25b841b0a31 0x1cda300ca130c01) (w 0x25443f347378bda 0x1c924a8c86310e6 0xfd44df47258e7e 0x2a0603981129427)) (q (w 0x17f2541c099022d 0x13a44004a858af2 0x1c72543c8f31256 0xa5c105471d8e7e) (w 0x1b12105c28104fe 0x89c18b46c58e76 0xb1451082ef0e7f 0xc6412c82ee9513))) (q (q (w 0x27c11d4a8b862a 0x2a24177824f151b 0x2a2654582c51442 0xbb4178825b03e5) (w 0x1d32547c3150632 0x17ac2ff89d593aa 0x1d22549c5ed1523 0x17ac22f8a959286)) (q (w 0x127c5494a9786ba 0x2a6e4b485ea9533 0x2a762f58a9508b5 0xbb40f94a9f886a) (w 0x2a8e08e829c9543 0x24ca552c9e31269 0xca42954aa79536 0x2aae017827a9553))))))) (q (q (q (q (q (q (w 0x26ee2f589bb0885 0x236a556c58d0c15 0x2a9a557c8e10b42 0x10d44754ab189d2) (w 0x2a542f54ab391b6 0x2ade1878a62956b 0x2a7a55cca710a59 0x101c1bd4abb89d2)) (q (w 0x2afe1e18518957b 0x2b062b084270bb5 0x45a31fc63f0015 0x58c09b8139010e) (w 0x45e4ea85ea810f 0x23ba09bc2511441 0x37407887fd1576 0x2a1c54f88f293ab))) (q (q (w 0x2882561c0dd01e2 0x2b1618c831705e2 0x1522563c4e90fe1 0xb944ac4ac986ba) (w 0x2b360f682da9597 0x532567c1a90501 0x199c22284410266 0x1bb43b2874f0dba)) (q (w 0x10d4197845b0dd2 0x171436283788ccf 0x1512362c4070b42 0x271453346e98a36) (w 0x19242f546ed886a 0x1d7414046498e7a 0x1cee39d874c8e7b 0xa123a6c74b0bd5)))) (q (q (q (w 0x2b460d8875d85be 0x29c2569c5a10b85 0xd744444a71853e 0x1ac635986b095ab) (w 0xbe4142823102bd 0x2b66113828495af 0xd7456dc51b0a8d 0x182428485d895bb)) (q (w 0x29344f1845a8a13 0x1e4a4f1c5ed09d2 0x2b7e14f82c71532 0x6b2570c35d06ed) (w 0x2b8e140844d068a 0xc5a537c43514dd 0x1d3c3914ae585de 0x1d3e259844a8e47))) (q (q (w 0xb3616682bd03e5 0x299a573c4e90fcd 0x2b6418b4ae981ae 0x10d44b54ad985e2) (w 0x2bae018844c92d7 0xbcc1424aed8226 0x1da427486f095df 0x19a635986688de3)) (q (w 0x1822578c0f10219 0x17b4526452f8a5e 0xe6c4fc86b695e7 0x15fc57ac33b13f3) (w 0x118c3a74af78af2 0x2b1409b8a8e95f3 0xb1412d8318826f 0x2bf6164827e95f7))))) (q (q (q (q (w 0x299e3ed8a67124d 0x2bfe468832f1219 0x24f2580c4e91265 0x144529493d806a) (w 0x278602889e094a7 0xda22dac5750b69 0xc941aa4369864e 0xd3e192834e86ab)) (q (w 0x6f21a8c32506a1 0x15cc2cc41bd831e 0x166e2b9859a8b33 0x6b22cec5730b39) (w 0x6340d541ad831a 0x6be0c681ae8357 0xd4a4e0c5751381 0x15ac2c54353864a))) (q (q (w 0x16262b585888b17 0x6d22c3c56b0b0d 0x62413541b5830e 0xcf618e833c84d7) (w 0xd9219dc31d0675 0xc7c1b34365863e 0x6660c2819886cf 0xce22d8c56d0b61)) (q (w 0x15b42d74339863a 0x14762b7851c8b5f 0x273a4d4c0f71351 0x203c51149cf907e) (w 0x2b762a88adc9447 0x298252ac0e114a9 0xc944e14a6185a6 0x27b62b989ec9387)))) (q (q (q (w 0x290a1f0c4e507c1 0x15ac57b4a438932 0x29ce2b68a7295ef 0x2a362c5550d89) (w 0x18cc005463b8c76 0x2e31c800a8c67 0x792015c6430055 0x19fc0f246398cfa)) (q (w 0x190e346826a83cb 0x9aa33ec68b04d5 0x1b241cd426b8d1e 0x1a2e365839a8cff) (w 0xe6a346c6cf0735 0x1b4c1cd468f8da2 0xf8e36a83e28737 0x11e2364c6f508f1))) (q (q (w 0x1be423c46cb8dee 0x1b3e389851c88f3 0x1472368c7170a39 0x1d0c2f4451d8e2a) (w 0xf8e3b283e28bd3 0xaa364c7650d91 0x1d7c365402b8ebe 0x17a63af85e88d97)) (q (w 0x19c2332c6b30cc9 0x1d5c31c46718eae 0x19fe3ab867e8c73 0x18ca359c7590df9) (w 0x1d640f246338eb2 0x19f63ac867c83cb 0x19b2345c7590d15 0x1d1c33a466d8e8e)))))) (q (q (q (q (q (w 0x1ade3a386b68ceb 0x1b3a360c7470d81 0x1cc439746cf8e8e 0x1ae639886b88da7) (w 0x1a32005c7310015 0x1c14329468d8e62 0x1aee38286ba8ca7 0x18ea36ac7050db1)) (q (w 0x1c14347463b8e0a 0x19be357866e8d1f 0x195a33dc6af0cf5 0x1abc33546578d5e) (w 0x1a7e357869e8cd7 0x72357c8b30039 0xc9400e43a5874a 0x1b66408801c864b))) (q (q (w 0x7237ac8b10039 0xc9c00e431b8636 0xe7e1cf801c864f 0x721d5c3ab0039) (w 0x229c00e46f7908e 0x1bf644b801c8df3 0x72382c89b0039 0x22ec00e471390fa)) (q (w 0x1c5e45f801c8e2b 0x72397c8b70039 0x22ac00e4731913e 0x1d1e3d1801c8e87) (w 0x723abc8a30039 0x1dfc00e475990c6 0x763e4801c8ebf 0xeba00dc01b075d)))) (q (q (q (w 0x4c1d74765902a 0x5e00b83ae8027 0x1aba1d7c8330ec9 0x60c36c46af9066) (w 0x1bd641886f48db3 0x1b4218dc8130635 0x62c28e46d18316 0x1b3e0c586ce8a3b)) (q (w 0x1be237bc8070ded 0x206437e46f99052 0x1c1640e87048dfb 0x1c52389c80f0e25) (w 0x20fc38b47159076 0x1cbe41b872e8e2f 0x1d0a398c8210e61 0x1e643a34743905a))) (q (q (w 0x1d5e41287568e8f 0x1d7a3acc80b0eb1 0x1efc00e475f8eee 0x1d962ab8a96803b) (w 0x1c4a3bbc31d15ed 0x14f23bfc0f301da 0x6b23d1c6030aee 0x1f26140873d005e)) (q (w 0xe4a408c7190a51 0x20562b084270692 0x20ce07980ed0649 0x211e2cc82130c19) (w 0xe42431c1a30501 0x24ea43ec4270ace 0x14ac2b581fb0776 0xd7443748978a52))))) (q (q (q (q (w 0x18d244fc8651137 0x116c22f843b06be 0x21d42d0886e9147 0x243c19788d2914f) (w 0x20cc193838e9157 0xa02458c0ed01e6 0x157448748b38342 0x15743f748b791a6)) (q (w 0x157446048bb8fee 0x156448a48bf91b2 0xab43e14a978a9e 0x211c3044af7854e) (w 0x21942ae886c908f 0x53454181509607 0x1bda0a6c1510136 0x1d620a8c0f301da))) (q (q (w 0x2a82541c0f301da 0xc6418a824f04b2 0x2c1e1788316960b 0x2c2658282cd049e) (w 0x17ea585c329089d 0x1c644a285290bbe 0x2c3e201837a961b 0x179413d81910a55)) (q (w 0x83c2cc4b118882 0x260438c8b109627 0x9f41e58b129623 0x7ca589c60b0c1a) (w 0xc4212cc259049e 0x13444de4b1585be 0xfec200839a937b 0x134e269850087f7)))) (q (q (q (w 0x162e34787290b15 0x140258bc9730a01 0x2c6e2418b1989a2 0x134a58ec2f31005) (w 0x14843a044d38906 0x2c662438b18963f 0x112a590c3c90129 0x12f44c64b238982)) (q (w 0x146c2d08542964b 0x5c00d8712964f 0x22c05c4b298026 0x100620085049657) (w 0x209a596c2e70c35 0x2cbe0c2818b0a52 0x229445c85790a4d 0x2a12598c31d0646))) (q (q (w 0x1a8415a4b338bda 0x2cd631383188d43 0x17fa59bc03506a1 0x2cee1528b398be2) (w 0x2cf610e821f0c31 0x2cfe190831d0881 0x87610e821f0c39 0x15ac33f87270b11)) (q (w 0x19fc36b4b4183f6 0x1af25a1c40d0daf 0xc7401383390c7e 0x1af617c8a8c8673) (w 0x27ba546c56f0a51 0x2d160c785750466 0x2ce25a3c51b0bd1 0x10c2a34b398542)))))))) (q (q (q (q (q (q (q (w 0x87c10d86e89693 0x1c7638e8750843f 0x2d2e1ec83df0a85 0x2d3616482c70fb9) (w 0x149a5a4c0411691 0xb2413e4b4f8a36 0x2d061de8b4096a3 0x2d4e2b8856d0c2d)) (q (w 0x2d5617085f50c35 0x2d5e44986211251 0x24aa19cc43f0671 0xef42934b5796ae) (w 0x2d6e21585d696b3 0xe325aec51b1691 0x15ac5464b5f8856 0x16140fc85fc951b))) (q (q (w 0x287e50f85fc96c3 0x1d025b1c0370649 0x27ec5b04b658a36 0x5c37c49fb8b0a) (w 0x2a9a5b0c0130036 0x1b1c3a94b6789ba 0xb2441d8a6896d3 0x2dae2668aa694d3)) (q (w 0x2d8a5b6c2df0c35 0x22345944b63831a 0x1e4413189289653 0x2dc62fa861896df) (w 0x24da5b9c7250ea1 0x161a5bac3b3076e 0x16ba5bbc68f0e52 0xaac34b4b798e6a)))) (q (q (q (w 0x4c00b87308d2f 0xc4a5bdc8ef0036 0x1cf45714b7d85e2 0xccc1bb4b7f92ba) (w 0x2e0e39985ae9703 0xecc2fd871b0a4d 0xf141a8471b8b06 0x3c1e2c44b089a)) (q (w 0x110429185fa970b 0x24ca291c981128a 0x13744954b17962e 0x16543054b879002) (w 0x14025c4c1f313de 0x17b44fa4b419682 0xd425c6c4dd1717 0x13443664b8f8026))) (q (q (w 0x8dc5104b9189b6 0x296e5458a8914b6 0x94612d825103e5 0x191212dc18d04f9) (w 0x9ea322cb11053e 0xb1c12d4a89858e 0xd0c1c94a8b8f7e 0x2e4e2f785fa9623)) (q (w 0x14045cac9830885 0x2e662d087f8972f 0x25ce28089730c2d 0x2e6e129809f0169) (w 0x6625cec2bf04fd 0x160c2934b9f8cde 0x2cfc44c4ba1865a 0x2d2e5a585029747))))) (q (q (q (q (w 0x1ca21b2c04506c9 0xcd449b46bb8d76 0x2e964a289810b06 0x2e9e1eb83d30a85) (w 0x1cac2d84b4b9696 0xc741ba88949753 0x7fc0cc4bab863e 0xcdc06784468333)) (q (w 0x2a462f08a90888f 0x2eb638589b90bd5 0xe842634baf8a02 0x13643f244c78996) (w 0x2b3c2328ae28997 0x155c39e88511092 0x2ec640385eb0a9e 0x1d4a5d9c4d91099))) (q (q (w 0xd140d64bb58e1e 0x10d45d8884a976f 0x216c565828c9773 0x9fc2c6869d053e) (w 0xca401385350c76 0x211440284410886 0x26c43e0469d84da 0x2eee248849310b6)) (q (w 0x212c42888590d3a 0x2ec42a5854f0aa6 0x39407386e10bd6 0x3843cd88531772) (w 0x12644a4469d9372 0x28d43e0885b02e2 0x14d44a085770b1a 0x216414583451086)))) (q (q (q (w 0x154c3cd88511092 0x17845dc854f0aae 0x17ac2a584351096 0x2ee632e80e89763) (w 0x2d405b802d0129 0x2ef60bb8a28816b 0x214c5dfc5e11259 0x94c2eb859f0c2e)) (q (w 0x14cc29888590ef2 0x21340d68403080a 0x113c23280371092 0x140c24083f50896) (w 0x1d244aa89430a02 0x27bc14087530e1e 0x201c42b827f05a6 0x1f040bb8a291096))) (q (q (w 0x6b63a9870f1362 0x149c0fb833514e5 0x176442885770a52 0x14fc42484271582) (w 0x8f4426845906ba 0x178430a85f3060e 0x1ac442288050bbe 0x250c3a587190eaa)) (q (w 0xa7c3a4895516aa 0x187c57c884b04fe 0x6c09542538b3e 0x13c4277846714fe) (w 0xd740af81571092 0x10d414284590462 0xb943f2884d01e2 0x250c129861b05be)))))) (q (q (q (q (q (w 0xb044d8874912aa 0x212c42b827f13de 0x4ae403861f15f2 0x109c2a2854b0bb5) (w 0x21240d88b45044e 0x177c16f835d050a 0x185c30e845901ba 0x212c0958435126a)) (q (w 0x1c7c4a1861f15f2 0x215c4f7874912aa 0x9fc4268853100e 0x94e06e82848257) (w 0xb7c2a2845b0362 0x185c30e85df0bc2 0x4ac42c85a10aa6 0x1c7c4a18853109a))) (q (q (w 0x145a095c74912aa 0x2582298c4f1081e 0x292230ac5a10bda 0x2a124b0c5a10bda) (w 0x170a524c767128a 0x2d162bc8a85060a 0x1d8e2bc85ed0ec5 0x4324ddc4351375)) (q (w 0x119c5e0ca8102a2 0x2f162a988529787 0x16345e3c61f0c11 0x199e27486669793) (w 0x214c5e5c5570bd5 0x2174274812b8256 0x2f3e4b7810c979b 0x2b5a5e8c4811375)))) (q (q (q (w 0x9fc09589ef099a 0x201c42b8bcd0fca 0x1162095c84d10ba 0x1d240af8943099a) (w 0x1de42f582f9013e 0x5cc2ab835d0fca 0x27bc3e0885302ca 0x201c42b827f1362)) (q (w 0x13dc5e7884d086a 0x4ae5e188490256 0x2b645828a6104c9 0x188c1648137158a) (w 0x210a530c80710ae 0x199a095ca610256 0x210c42e816505ca 0x2bf44b787c110a2))) (q (q (w 0x29dc4d88acf109a 0x37407881510fca 0x2f0c42484f70256 0x199e2c686088257) (w 0x13d442883a10866 0x144c22283e7065e 0x1bac24089810a32 0x10d4424893512d6)) (q (w 0x213442e87e509d2 0x298606e810c8867 0x10ce42080d70866 0xbc4104c20904c9) (w 0x12ec18a8a8f0c22 0x188c58489d3059e 0xc5253bc857100e 0x3c41798ad9059a))))) (q (q (q (q (w 0x10ce21987c0958b 0x10ce219874f1095 0xb3418c82090c21 0x157c55d80dd15b2) (w 0x201c42e8b0910b2 0x944583420990ae 0x1d3e54782bd059a 0x2164104855f17a1)) (q (w 0x25bc42680d70e9e 0x1f0456287e50866 0x210c3118b0914ee 0x215c0958841050e) (w 0x2f0c42484f7100e 0xcbc322874c8257 0x10ce2ab88528413 0x422322caf10fc9))) (q (q (w 0x217253bc0f10f92 0x255453b87e515e6 0x157442685eb0e92 0x29de420884910a2) (w 0x2bcc2668ad70fc9 0x1d244a1895508b2 0x10d41ae85570bd6 0x2f3c42e884d10a6)) (q (w 0x2b3c13f8151057e 0x210427b880710ae 0x7b402581bc958b 0x54416d82850212) (w 0x2b3c39e827f0416 0xa1c4208a77158a 0x4ac42d8bc31092 0x1c643a642db85fa)))) (q (q (q (w 0x13dc4b781128e9b 0x1524568861894ef 0xd74562c5ed0b42 0x2f3e1ae8852979b) (w 0x17ac3a4894308ba 0x42406e884d086a 0x157c5e1884914ee 0x29de5e1884910b2)) (q (w 0x29ac4208a510f81 0x215c547813715b2 0x2f4631285ed100e 0x2f0c5e9c4331091) (w 0x2aec07887e497ab 0x25bc4268bd101ba 0x29dc5ea885d0226 0x210c095885b09ee))) (q (q (w 0x2b645354a7785b6 0x215c14f8a990f82 0xbcc18a4bd5900e 0x2025eacbd517af) (w 0xc340af8047015a 0x15e4197852c8103 0xc4417781a710a2 0x2aac13d81910102)) (q (w 0x206424880710ae 0x57c01680470ded 0xbcc0a0813f0236 0x2044208a510f82) (w 0x29ac1188284805b 0xc2c54c815f0f82 0x142c283802d053e 0x1d2c42c871917aa))))))) (q (q (q (q (q (q (w 0x215c08385eb17a2 0x29dc16d8843100e 0x2f0c095885b0bda 0xd74362402d821a) (w 0x20614f89da808f 0x1162016c0f10059 0x17ac3a48943179e 0xb43f284e9086a)) (q (w 0x10cc4268bc31092 0xb642e8bc31092 0x1c7c42981511799 0x157c2f5874912aa) (w 0x4ac42d885d109a 0x212c5768bc31092 0x2b627b802d12de 0xd745498a1306f1))) (q (q (w 0x1b1c5478853053e 0x201c42b85eb0ea6 0xb44b78a7700ae 0x2174095885b09ee) (w 0x210c3128bc31092 0x2b442c843305b6 0xb64268bc31092 0x4340898aeb02a1)) (q (w 0x1c1c4a1845a815b 0x69e2f68a428257 0x140216dc5e108b5 0xd744b8412b8256) (w 0x141e5d685028867 0x1d9a0d3c4dd034d 0xac449985ed13e6 0x17844fa46c58932)))) (q (q (q (w 0x11041b785ea92df 0x2124426843508b2 0x26044a189b91782 0x140438487070e16) (w 0x1364322436f8922 0x2ecc3f24645909a 0xdbe322836e93b7 0x2b4425802d109e)) (q (w 0x27ce2af85ea8c8b 0x1c2c5e089b91092 0x1d3a509c4090a06 0x284c42c874f8c42) (w 0x215c322885b146a 0x1916016884f100e 0x284e2af84030a0d 0x284c42480790225))) (q (q (w 0x28d4584862110b2 0x216a521c80710ae 0x19143bc8a4306de 0x2b4425802d109e) (w 0xdbe0368112815b 0x3c43f2816d0ef2 0x2b4086864582a2 0x210a056c02d109e)) (q (w 0x4aa056c0ad050e 0x21343f2843509b2 0x191606e80f10c8a 0x2b442087c9021d) (w 0x1914248885a9487 0xb44278a431362 0x290e05688411096 0x2b44208acf02a1))))) (q (q (q (q (w 0x1bda521c10d1486 0x44c07580ef00da 0xd6c2a14a51821a 0x13744d64a778b46) (w 0x29443bc4aab85ca 0x29460b381750fca 0x1f9442684d91269 0x4325d9c0dd01de)) (q (w 0x1f0442584930c8a 0x1916016884f1486 0x214c0d68bb10865 0x212442e884d146a) (w 0xdc5718a511086 0x1cf424087c10592 0x112c591827f0502 0xb44278807089a))) (q (q (w 0x10ce05688410c8a 0x44a521cbad0a09 0x2a4a528c10d0092 0x2c8e42e88530aae) (w 0xa7c01b8ae31092 0x9fc140873d0902 0x1914403844d0896 0x10cc42d80ad1082)) (q (w 0x10ce1a38bb6815b 0xb4322ca35109d 0x148e2f685229763 0x2a7c2918afd10b5) (w 0x10d422d86eb10ba 0x3c451e452390a2 0x10d4016884f0256 0x2b442684651096)))) (q (q (q (w 0x6a429d4a3d81ba 0xca454f854b0a46 0x116c37589810882 0x2ec451e8843086a) (w 0x1194425810901ba 0x2eec03980ad109a 0x1194425802d109e 0x2eec4254523815a)) (q (w 0xb442780ad08ca 0xca41fa838c947b 0x2a7c22084ff0a96 0x250c26c89810e0e) (w 0x1545d987e50dd6 0x1a408480dd01de 0x251c3014055886a 0xa7c52387c0928f))) (q (q (w 0x2bf442d827f1282 0x28d403c85ed0ef2 0x2bf4084885b10ba 0x212c02a86f701da) (w 0x213c056884d08ca 0x291e51e8523005a 0x1964074869d10b9 0x110422180270c66)) (q (w 0x1c2438580431302 0x5fc095850112e2 0x1bdc03c80bb0ef2 0x54451a80550212) (w 0x148c51e8a471086 0x10d407d8845100a 0x2b442684651096 0x6f2291c02d109e)))))) (q (q (q (q (q (w 0x154c42c42318462 0xb3c3e0469d90a6 0x26ec54980d710b6 0x217429d88510a9e) (w 0x79c4ee81ab053e 0x6ae4298841037a 0x26e430e853f0bd5 0x25c4383870b12aa)) (q (w 0x21743f2816d0a02 0x6ac14282df05e6 0xe0403c877910a6 0x10d40a88109070e) (w 0x1194425884d00aa 0x93c1f880a88357 0xfd405980b9071a 0x110427f808b0652))) (q (q (w 0x260438387c10ef2 0x250c06b854b02da 0x4ac54f87e50dd6 0x374078845b12d6) (w 0x1540d580730212 0x2134232884b086a 0x15642786451082 0x16842f5873b0b85)) (q (w 0x183c42985770aa6 0x188411e885910ba 0x6ae16783150622 0xf6c2d485f51275) (w 0x255422c861d0c36 0x2f142f543879286 0x211440283870e92 0x21640fa843510aa)))) (q (q (q (w 0x7cc42e8a350e9e 0x6ac16f82f105da 0x124c241885b0f82 0x1542408491091e) (w 0x148c42082871086 0x215c232884b109a 0x2b4016884f100e 0x1de40b68a1280ab)) (q (w 0x7cc1678141011a 0x201c178885705da 0x217417987e509ba 0x2bc0a881088357) (w 0x50410382650116 0x11a2057c2cf0622 0x5440a08035089e 0xb3c05789dd050a))) (q (q (w 0x16dc424884f0356 0x2bc2608468815f 0x2b60168055015a 0x140c38589b913e5) (w 0x1f9442e84dd02ce 0x1522057c40305e6 0xd742d087490e3e 0x6c42af88530bd6)) (q (w 0x1f9442e80f1050a 0x213451a8a1302ce 0x2eb427f40af815e 0x213c05788488357) (w 0xb402a80ad0f82 0x59c26e8a12815b 0xa140288230815f 0x13344ed805182be))))) (q (q (q (q (w 0x213c20181ab109e 0x154424855f005a 0x1f9426c81aa840f 0x100c10380f1109a) (w 0x21242af802d109e 0x228c36641ab80aa 0x54422f801f06b2 0x2154422880501ba)) (q (w 0x15c5e7837882a3 0x132c0a842078212 0x250c363820701e2 0x21342f587490ea6) (w 0x100c0d58485092a 0x2b442d802d109e 0x54602a88490abe 0xbcc3f28b6710b9))) (q (q (w 0x213c2af815105be 0x216c02a8849005a 0x215c3a740ad815a 0x29d44964151900e) (w 0x250c38f81b10357 0xb7c06e8749050a 0x155c55387650bd6 0x54442d420786ba)) (q (w 0x213442e8853040e 0x15442480ad10b2 0x54614f8a92815b 0xb44278a350159) (w 0x1de40b687e4815b 0x111413b852a8463 0x140a132c9810e32 0x17aa13bc16f09b2)))) (q (q (q (w 0x214c42e8557035a 0x1d242f541ad946a 0x2102265c55d070f 0xb44278287035a) (w 0x2b442180551092 0x6b62408bae815b 0x2172104c55d0411 0x213451a8853040e)) (q (w 0x2b442d80551092 0x422016c02d109e 0xa2c3cd405580da 0xfd42ec40ad805a) (w 0xa244a088408a47 0x12643e0802d0f36 0x1cee4ff85008c8b 0x1e6c144827f1081))) (q (q (w 0x5c44fa496b805a 0x216c3e085ed0c8a 0x25ac14f82c9058e 0xb43cd82891082) (w 0x2b642e80ad1086 0x18fa322c5a70c2d 0xe6c45180df01c6 0xf841f1496b8d9a)) (q (w 0x250c2d3835907c3 0x1bbc2a143e392aa 0x11224edc45f0ddf 0xa2c42149dd8652) (w 0x96612c831093ff 0x2132056ca350159 0xb1c3e080cd14ba 0x1d84370802d0f36))))))))) (q (q (q (q (q (q (q (q (w 0x216c42e85ed0bfe 0x2b8a370c29f0592 0x2c8c424846112ba 0x2b442786e11096) (w 0xb2442d82c5053e 0xd1422446e1900e 0x18c023476188c2 0x8f43bc8859008f)) (q (w 0x1f945728a5b026e 0x17ac3a4894314aa 0x213440388570aae 0x28f6016879b10a6) (w 0x28f4424846116fd 0x201c16280ad109e 0x1b8424f884b10ba 0xb1c3e082c910b6))) (q (q (w 0x214c52a87e48dc3 0x6ec14280f7109a 0x2af20ddc02d0f36 0x25405c877900c6) (w 0x20c22783290696 0x112c1408acf0a1a 0x1b1c54288510376 0x1d4c42589451286)) (q (w 0x120424f874b0e92 0x21242af8a930bd6 0x1e6c3e080ad109e 0x2a12041c5ed005a) (w 0x214c4288553022e 0x6ee056884f0ec2 0x6ec2408bc51525 0x6ee42c885b0bda)))) (q (q (q (w 0x6ec4258a6f1099 0x189418788590106 0xa7c056884f0dc2 0x216c16387c1058a) (w 0xb43cd82f10592 0x217440388571442 0x250c38f8a588107 0x6ee0708aba815b)) (q (w 0x1772041c08304fd 0xa24420450d884e 0x20e016879b0106 0x27fa168c2d113d1) (w 0xb6016879b0106 0x20e28d854d0a51 0x121426784390255 0x15643a68b308dc3))) (q (q (w 0x189409b49ff914a 0x22bc40984911142 0x291e2a788a8947b 0x11044c0874b0bd6) (w 0x22e418e8321147a 0x6dc5104a59914a 0x97c0d1827d03a6 0x1d2c2f5802d0a96)) (q (w 0x28f452c84411302 0xc8445788131172 0x28f61448861063a 0x66c1898b7d1541) (w 0xb245a8802d04be 0x22bc4098a3d0c42 0x28f645a828910c2 0x2cfa52cc0710225))))) (q (q (q (q (w 0x135c5de4a5d8922 0x8e611c815e94eb 0x4aa550c16d1419 0x112a55dc4d902ce) (w 0xd1c2284ae388c6 0x2cc60d1827a9647 0xdda5bec07d1089 0x1c742954b6996d2)) (q (w 0x2ec616786108e3b 0x274a5d9c2cf0c19 0x1f40874bb784be 0x2f062498ba29777) (w 0x113a38ec71d0bd5 0xd142264bc3869a 0x2f36260860e978b 0x14025e7c0770211))) (q (q (w 0x1d4c2f54bd182de 0x19c0ec4bd58d8e 0x2f6e177831097b3 0x17725eec6230a25) (w 0x153c2f54bdf84be 0x74c117831697c3 0x2f9610a859a97c7 0x17aa5f3c6231349)) (q (w 0x2da618e831f16d2 0x28225f4c3bf0891 0x84c2cd4a098556 0x2fb603e87c897d7) (w 0x2fbe03380710635 0x11025f8c4d90a01 0x2fd62488bf3938a 0x17aa5e0cbc11131)))) (q (q (q (w 0x2fbc4224bf78aba 0x2fe6213839297df 0x21125fdc4d71179 0x2ff6143886110c6) (w 0x1bac4c0844d1781 0x25045fd87c708b2 0x228444e8321063e 0xc7c51c88bc9783)) (q (w 0x2fec44e4bff913a 0xc6c1678a4097f7 0x12407684811172 0x434089844114ba) (w 0x218418e8bff0f8e 0x116437589811782 0xc7c5fe887b17f6 0x2906190889d1142))) (q (q (w 0x2906520844d1131 0x155c45a88151129 0x1d242f588a90aa6 0x3b422e831b1286) (w 0xc8418f80dd01e6 0x2056520889d0222 0x2fba520c5571151 0x205640a810d01da)) (q (w 0x2f0607980690221 0x22745f7cab508b9 0x2fee190831f01ba 0x1d3c45a85531151) (w 0x26c4430828710f6 0x297424988b90f8e 0x119445088991746 0x204c520889508ce)))))) (q (q (q (q (q (w 0x11743758981115e 0x37418f889d0642 0x11744a187490bd6 0x37418f889d0642) (w 0x194c33c4815902a 0x15c084465380ca 0x29062ab8b691173 0xa1252ec2230b61)) (q (w 0x27f445e4b6d96da 0xc7c2f587491286 0x1f40844ba38642 0x22545ffc84517fb) (w 0x22a440a8c019482 0x300e0d88546902b 0x2e8e454854f1745 0x17aa602c815114a))) (q (q (w 0x9943a54b7396e6 0x3016602889c84cb 0x109c603c07d0725 0x157445a8895108a) (w 0x228440a88a50ab2 0x2fec0884c09980a 0x2252606c0571817 0x302c02b8b7d16d2)) (q (w 0x2fec45c4c099812 0x119c44a855d16d2 0x20544528c051142 0x152c6068b68902b) (w 0x302a5fdc8151812 0x2054604854b16fa 0x20545fd8894902b 0x2df62598448902b)))) (q (q (q (w 0x22725fdc4630219 0x2fec4508ba39746 0x225452088a897f7 0x2fec4528815068a) (w 0xc7c2ae8bee9483 0x229444e80dd0642 0x20cc1a38895069a 0x290640a88131482)) (q (w 0x30025f7c4671775 0x22a440a88131066 0x6c45b9854697f7 0xdc44a81d70aae) (w 0xc8c18f80310692 0x2fec4548845102a 0x6d42038652806f 0x150c2a38bab0b4a))) (q (q (w 0x1d243a9871f0d8e 0x225445485eb16d2 0xc7c2b18565116a 0x3ec1918009000a) (w 0x1642280370a96 0x260028ba31149 0x204c41980310225 0x244508467102a)) (q (w 0xde5f6810e8013 0xa02004c00917fd 0x2904002800906a6 0x2fdc44a4353902a) (w 0x99400288a50012 0xc74190835310c2 0x22542ae88990646 0x29040028009114a))))) (q (q (q (q (w 0x26092829c800b 0x1e84144886310c1 0x1c72132c845000a 0xa021a9c323063a) (w 0x229452383530322 0xd4c144886086a7 0x99600287a104ca 0x5c009801b0e09)) (q (w 0x9244ce435391be 0xfbc02683688ca7 0x281a409c3890726 0x2056249864f02ce) (w 0x6d2422c2d50f89 0x22662a185470446 0x22a62bc874d0a4d 0x40e1bc81030a05))) (q (q (w 0x267624885ed12e5 0x1dca503c55514ed 0x18fa520c17f02de 0x1d1a523c0c901b2) (w 0x1ecc00980170036 0x155c2af891494ef 0x2eae14b81f29747 0xa1402780f10149)) (q (w 0xac44eb40a593c2 0xabc2ff49d78bda 0x2fee232811297db 0x5b42814bff80fa) (w 0x1e42344c01880a 0x2632602c109021a 0xf4c1b3498d8962 0x201443188269813)))) (q (q (q (w 0xab44fa4c0b8a9e 0xd742a34c0d8932 0x2992607c18b030e 0x1512608c5eb12d2) (w 0x30564158c138b42 0x207a60bc4811525 0x1d2438f882b181e 0x1e5a60cc8170bd6)) (q (w 0x159c60c4c1b8516 0x61c60a4c198a96 0x1c9441a854b0316 0x152c41e85eb0ea2) (w 0x1b62392c8051832 0x205a36cc0f301da 0x1d2438f8c0f17fa 0x17ac4158c0b103e))) (q (q (w 0x1b62605c82b1816 0x140a36ccc0b1166 0x1dd441184d702f6 0x175c1fa842b084e) (w 0x167c2d0883504be 0x303c2a28577102e 0x1c6438f870f165e 0x17ac3a587490ea6)) (q (w 0x209c2a7818b030e 0x2cbe17889b28eeb 0x20f2605c6d91835 0x203440f882b0eea) (w 0x1b643cb88631816 0x109c2eb46d98e4a 0x1dd6360872c8e4b 0x1f8236cc6d91009))))))) (q (q (q (q (q (q (w 0x262422d4c0b89b2 0x303e5b98c0e9313 0x30560d185650a6d 0x299260cc3bb06e9) (w 0x304a60dc5ed09ae 0x185a0c3c18b030e 0x254a609c5ed09ae 0x10142824c1d8922)) (q (w 0x308615c8b30983f 0x205c40d8bff1009 0x3cc03381089847 0x303e2ab8c0e984b) (w 0x308e6118c279056 0x2022614c345089d 0x1e5c615c6d90512 0x5a45f84c239846))) (q (q (w 0x6760ce81da97e3 0xbcc41e8b010fc1 0xf0c29a4c2d85be 0x20d42a9882a8787) (w 0xc4412f8834985f 0x6dc4158a6b0aa6 0x1f82618c82f0306 0x374078893509d2)) (q (w 0x2ba43de8c31050a 0x1d9c36e85eb185a 0x17a43a086eb0e96 0x62c0c4883d0bda) (w 0xa1c4068c23086a 0x62e36c8809100a 0x20240c582890f2d 0x280c329418b8db2)))) (q (q (q (w 0x20bc0c189d30fc3 0x1f863f0831893a7 0x280e4178183053e 0x201440682cf13a5) (w 0x274e36c8809050e 0x8561e782150b31 0x205a2ccc467145d 0x1e5c4028599184e)) (q (w 0x302c49a4a2f9856 0x1f408480dd01e2 0x11a2605cc27102e 0x308e086810900fa) (w 0x302e4028c0b1045 0x302a200c48f0801 0x28bc61587971286 0xcec35c86a2945f))) (q (q (w 0x193c2af8559056e 0x188c3108823106a 0x111413c83b91406 0x61400181890886) (w 0x203441c81e103ba 0xe36c8809100a 0x274c0eec621185d 0x203400180d70f7a)) (q (w 0x62c41c85eb050e 0x1d2436c8809086a 0x1f82001ca2f0d22 0x786402882f0306) (w 0x1ef414f80d704f1 0x20340ee89d303c2 0x19343a585eb050e 0x62400186e71302))))) (q (q (q (q (w 0x20240c58839030a 0x92c53140038db2 0x6261f38518830b 0x129a0eec5f30bd1) (w 0x118428c41e1876a 0x12b422442b7884e 0xf941b48017094f 0xd142b2838f0726)) (q (w 0x303c40b846500fa 0x20e4001881b105e 0xa243cb88050316 0x2c92326c6d91012) (w 0x303c40b869188ca 0xc40d882b0c9a 0xa243cb818b1072 0x20f2001c6d91012))) (q (q (w 0x1d2438f882b030e 0xc41385590bd6 0xc3a788348007 0x62c41c8287101a) (w 0x1b64404882f0306 0x164c21085dc8007 0x61e1e5859a8307 0x1e82001c003103d)) (q (w 0xc8c28e4005800a 0x147619186ce8317 0x2f92191c3230da1 0x11945e243cf879e) (w 0x1a8e2a78ada8c9b 0x2d72367c54f0dd1 0xa2400246d18a9e 0x1e5e1e08be88db3)))) (q (q (q (w 0x2c9a3d0c4ad0895 0x645bf47bd8a9a 0x201624d8ba48fc3 0x162a404ca3d0009) (w 0xed438d458b8ad6 0x20361248be28e37 0x22a240bc6231611 0x7dc4fd481b8ab2)) (q (w 0xf8e27283e283ef 0xf8a40fc49b16e9 0x66c5a843e387f2 0x120c247839a87f3) (w 0x85610a81409047 0xd7421d80df08b9 0x1454213846c904f 0xd742a1482b8a26))) (q (q (w 0xdd241ac51b105f 0x20e63a986c71616 0x184241ec90916c1 0x143a169c59505a6) (w 0x1522308c42708c2 0xd7c2d0845d0082 0xe6c347863f0316 0x1c7c4a185e507c6)) (q (w 0xfc0da48a98006 0x27ee06f845a93a7 0x116406f836113cd 0x13b24f3c003126a) (w 0x248c276c68b0e06 0xd7422e4703917a 0xcb42bd85269407 0x285c2204a2f8bca)))))) (q (q (q (q (q (w 0x28f64a289810936 0x11042ff80270d2d 0xc4a289810886 0x18bc32a80da8d2f) (w 0x118c0894a638006 0x10140ba8a4295b7 0x13242274b098932 0xe7c1d583250993)) (q (w 0x2c9e1a8844e9617 0x2d7626e84d911e9 0x2d743f984d71005 0x2d862f2845a96bb) (w 0xb2407980ed1615 0x22cc140818d058e 0x13261a884c896eb 0xb2423283a3075a))) (q (q (w 0x1d9448b4b7f858e 0xe8423e8b26974b 0x4225f1c0c30252 0x6345854be596ea) (w 0x2fa616486269617 0x8e62eb84f30471 0xc5c1e583c117d2 0x8e43134be9873a)) (q (w 0x2fa422783c7077e 0xbbc18b84c9073a 0x2c2c0618be3024e 0x194c5f281cf00ce) (w 0xa040c68b7f1442 0xae41638b7510c6 0x119445982c50592 0x8e65ae8bae824f)))) (q (q (q (w 0x2c2a093c12704fd 0xb1c16488b317b2 0x13260e58112878f 0x7641e3807d1709) (w 0xf1e09384c90346 0x49c14081c10225 0xf1c0e781128993 0x49c14084c904fe)) (q (w 0x1dcc0ba87ba824f 0x59c0b68770839f 0x101446741cf839e 0x6c3af43c78812) (w 0x13263c580170026 0x17120c4c1890a25 0x191210dc21b0446 0x7ec2c546458bc2))) (q (q (w 0x17fa2c5c5c10b8a 0x8445d54b0b8556 0x56409e813f046a 0x218c5c2415982b6) (w 0xeec2be893a96eb 0x15f6001852b0a52 0x2dfe2f984df0c2d 0x2eae07084e91311)) (q (w 0x2f6607084e108b5 0x2f8e2338bbb0059 0xc26f84e51275 0x140c1da850097cb) (w 0x21e001808697d3 0x225a539c00314e5 0xc31748978006 0x2e001800a8c5f))))) (q (q (q (q (w 0x18fa319c0030c65 0xc31a463f8006 0x18ee001863a8c6b 0x532341c0030d05) (w 0xc342414d8006 0x1a0600186808d0b 0x79231cc0030c71 0xc45141e58006)) (q (w 0x24ee001893a9147 0x25aa19cc0030671 0xc523496b8006 0x19c0dc81d88007) (w 0x1ebc03b8788948f 0x303e0c98a729817 0x24ea613c63b0d05 0x742120cb430482))) (q (q (w 0x19d40da4c2b80ee 0x5c3ab4c2d8d02 0x30be47e801b0026 0x10762c9841d0ba5) (w 0x2bd2618c63f0735 0x16342ee4c338806 0x183c3db4c35884e 0x74a61bc4810922)) (q (w 0x128a61cc1d9005e 0x170261dc67f0df6 0x25542d3861707aa 0x169e3a886df0e92) (w 0xd7c0d985ad0a91 0xe6c36680030a3a 0xd6422c41b39276 0xc191451d89ca)))) (q (q (q (w 0x266a191c35d06be 0x7b416c499b8c66 0x2f453141ed83ce 0x135426786cc85b3) (w 0x30f61958c3094c7 0xd1c61fc46508a1 0x13a4070845a9883 0x247412f88569887)) (q (w 0x24945ae8932988b 0x1d244aa82df05e6 0x15cc3054c478bd6 0x312e58087fc9893) (w 0x313636686c106cd 0x313e07680f30d5d 0x3112628c2f30ff9 0x17b44a64c538aa6))) (q (q (w 0x244c16f8c4518ab 0x21ca622ca9b124a 0xc346244c578512 0x311449043098612) (w 0xd1429a43098612 0x1d8e2d08762988b 0xc264898c530611 0x102a62cc4931485)) (q (w 0x135c27283b70dae 0x2b4c4c485c516fe 0x102e45785690b42 0x12042ff85ed1249) (w 0x1b5e4908315053e 0x2b6a62dc5811275 0x29a462b4c5d80e6 0x24842b981ef0c16)))))))) (q (q (q (q (q (q (q (w 0x10240bd8a4298bf 0x188c3078c2f0902 0x13242b98c5f061e 0xe8c1d683a904ba) (w 0x97c48e8c531242 0x19244bc4c6190ae 0x19263118c2f0812 0x442631ca59189d)) (q (w 0x12cc03e88df13aa 0x101c47e88cd08ce 0x1d4436f89790812 0x15cc11e86090bd6) (w 0xeb41d4825d0992 0x314c49085a10746 0x249442b825f123a 0x314c3248c610f66))) (q (q (w 0xea412e84c9047a 0x24942d083a3075a 0x248442b825f123a 0x31861ae83748c93) (w 0x102447e86d70a29 0x29944bc84cd07ea 0x1d444a289550dbe 0x16842f5874b0e92)) (q (w 0x249462985ed0bee 0x974264825f123a 0x215c1d183ad0752 0xc26324823d0612) (w 0x25e420385991199 0x189c2f587510dbe 0xe8c1d683a90992 0x249448e85f70b42)))) (q (q (q (w 0x247412e823d0aa6 0xc24324885704be 0x233460a8c568613 0x25e42bc84071212) (w 0x17ac3a886df15a6 0x24742d085730aa6 0x19241848a77124a 0x215c12e825f0992)) (q (w 0xeb41d483a3047a 0x29a462443099226 0x290a324c92103de 0x265c29b46d78902) (w 0x15cc0f881ef1212 0x305614587b292f3 0x119c624c0f10221 0x115c2054c5380fa))) (q (q (w 0x18742ef882f0a86 0x24742a985a1129a 0x244c11e878b04c2 0x102e4aa871f1286) (w 0x2234143827f10e5 0xa02632c29f0612 0x21cc07881090396 0x5e414387fd0f66)) (q (w 0x102c632830702d6 0x1ac4184888d047a 0x23bc3a886df0eaa 0x102e078828482f3) (w 0xb7c17287fd182a 0x5e6184888d02f2 0x17ac439854f12f1 0x244c184888d050e))))) (q (q (q (q (w 0x2aa6554844e98cb 0x31943a481791249 0x7f4100852882f3 0x255449c892c83fb) (w 0x15343b14c659286 0x6ae1ae81aa8ec7 0x2f3a0bcc17910ad 0xb7c2054c6781d6)) (q (w 0x17bc24485fa98d3 0x3743ae893898d7 0x31be140887298db 0x5e40168287039a) (w 0x94a0bcc309111a 0x7140de41cd85be 0x1c7c0d541bd8096 0xd7446641c59286))) (q (q (w 0x215a129c46711de 0x6fc637497992f2 0xc24446802d050e 0x17b42fe417982f2) (w 0x31be26b88ee8613 0x2264638c63b0cf1 0x31d62428a7298e7 0xc5a63bc2c70fb1)) (q (w 0x31dc18c4c7982f2 0x31ee0bc817118ef 0x186263ec4990fb1 0x29262d085ed1492) (w 0x299263fc4d709fd 0xffc2e349e593ca 0x1794391882e9903 0x168453289e50ed2)))) (q (q (q (w 0xcbc222472386ba 0x290c24c8c7693cb 0xfd40bc88fd18f6 0x31ee2b3885698ef) (w 0x152c62b8c770c91 0x15cc2ba85d90baa 0x192648e888d02f2 0x1b1c1bc835d11dd)) (q (w 0x17542a585eb0ea6 0x10b43c5806307ea 0x15d42ec8427119a 0x192448e81790ae6) (w 0x140a2ecc7b31226 0x10ac3c5817b18de 0x19262f58bb507ea 0x175c324854f12f1))) (q (q (w 0x315c2b9857502f2 0x124410446499226 0x81e26b820692f3 0x23345dac91311de) (w 0x189447e89250c92 0x247444686211242 0x14ac0cc85268c93 0xb1c63e8a9298af)) (q (w 0x2ed44904c6f853e 0x189447e89250c42 0x185a5dac91d111a 0x233263bc4db0b56) (w 0x17643248bb518f6 0x11622ecc91d0f66 0x19261ae843909be 0x14aa5dac0f5146d)))))) (q (q (q (q (q (w 0x2d642824c7b804a 0x1112196c3fd065a 0x176263ec00315ea 0x2dc22ecc7b30516) (w 0x3f44dd4b7185c2 0x12141fd4c83953e 0x18fa642c5010a06 0x17f2643c0df01c6)) (q (w 0x244a644c5f10546 0x188c62f4c8b8aa6 0x23f43d98c15111a 0x322c2ec4c159242) (w 0x322e2f68a6498bf 0x1d244aa8913124a 0x176460a8c5f0bd6 0x223457e8872982b))) (q (q (w 0x1ecc490828b0512 0x28ae24c8a2a991b 0x1d4c38789410fb2 0x12445d74c8f8bd6) (w 0x223464788729923 0x323462f828b0512 0x171a60ac7b3182a 0xed42e04c8f876a)) (q (w 0x1d2c4a2857f0bf6 0x1a0a649c7510dbe 0xc5a64ac2e305c2 0x218c4844c9785e6) (w 0xc4414f8a851933 0x5e42f5874b128a 0x21cc62f85d910ae 0x223449285ed0512)))) (q (q (q (w 0x314464687b30516 0x223449288ef09d2 0x176660a87b30516 0x1ece0d886a31931) (w 0x312a51ec4351479 0x253260ac2df05e6 0x15242ef81b10eba 0x23342d08253105e)) (q (w 0x2ec23aec5d908ce 0x2b225d8c6230976 0x187c2844c4b8b42 0x14260bc85730aea) (w 0x1b44111867b0369 0x265c30c839b15ba 0x248414085ed147a 0xa1426f82df0a12))) (q (q (w 0x280c3d98459123a 0x244c28e835d0eba 0x1d244a1871f12aa 0x17ac4ea84350e96) (w 0x119c23188cd11be 0x22bc2b481f103de 0x4342ec45098bb2 0x17644598c4e8ad3)) (q (w 0x1d7428485688ebb 0x1822284c02d11de 0x1bac4c089530902 0x15a621a857308b2) (w 0x94e2ec82531225 0x1ff406b84e90ad1 0x188c5d88c970fb2 0x118c46f81790ae6))))) (q (q (q (q (w 0x15222b4c2530bb2 0x16844ea82850362 0x31e43128913123a 0x1d2438f8955182a) (w 0x94c2b489210bd6 0x21cc2ec846311be 0x94c631810c84a7 0x21cc143888d005a)) (q (w 0x23f447785d90a12 0x1c944664253924a 0x15d42a98557123a 0x152c47e81790ae6) (w 0x1e2a129c91304a6 0xfd4215850302fe 0x1512284c5d704a6 0x15a62d08a650bbe))) (q (q (w 0x135c20581b11226 0x17644aa871f04a6 0xb7c4d689128e4b 0x255412984d70e4a) (w 0x15d42b385088e4b 0x244a284c1790ae6 0x250c20581b10356 0x244a0d5c5d90e3e)) (q (w 0x6ac16f8939125a 0x1c9448e8509119a 0x25544a1825309ae 0x14263a9870f0e92) (w 0x31040b38a2911bd 0x189c16786070fb2 0x17640bc8311062e 0x1e2a303c25309ee)))) (q (q (q (w 0x140c50683f5016a 0xa143ec8a5302ce 0x181c3138c4f059e 0x7ac2db8311062e) (w 0x13dc0bc83a90746 0x2d62ec87fd04a6 0x23342b386210ba9 0x244c4d6892d123a)) (q (w 0x1d220f5c9391242 0x181e49285eb0e4a 0x223401685090bd5 0x2942b38b5a8a13) (w 0x1d240d5815f119a 0x15cc2ba85eb10ae 0xea427b84f302f2 0x94c49284d7075a))) (q (q (w 0x17640788607123a 0x6ac17985088357 0x31bc13f41ab924a 0x13ce1298afd1242) (w 0x1abc4d881290185 0xa1449081b91166 0xb4172875d154e 0x7bc279888d05f6)) (q (w 0x249426b83ad03e2 0x4a60d587fd04a6 0x2d42ef882f1199 0x6ac26b8a650b42) (w 0x255438f8287111a 0x17ac3a9870f0e92 0x21cc4898253124a 0x2ffc46f40b58252))))))) (q (q (q (q (q (q (w 0x2a4c1038491119a 0xc44310829f1242 0x94c2ec8179062e 0x244c143888d124a) (w 0x2474094887310ae 0x311c0f540b5816a 0x250c4aa80b505be 0x17ac42b888d0e92)) (q (w 0x15d40948873050e 0x249426b81790ae6 0x1c408440b584a6 0x88411285448253) (w 0x7ae10085c68357 0x23ba0f7c32f12fd 0x13dc61140b5816a 0x176217dc43d03e3))) (q (q (w 0x175c48e43ad8212 0x1f446684310abe 0x215c1d6843180ee 0x15cc1d483a30aea) (w 0x94c27b85d902f2 0x24221d6c0b50a96 0x313c48981a50a9e 0x5e40ed80b50bb2)) (q (w 0x215c1d680b50a96 0xe8c2ba88570862 0x17640bc85730752 0x2d42a5825309ee) (w 0xf7c1ea85c4816b 0x94e02182d882f3 0x321c31f836308b9 0x207c2bf85c68747)))) (q (q (q (w 0xcd45ac84408753 0x78c3218740875b 0xf6c4c344318ae2 0x1426272845909e7) (w 0x15ce34686ff0949 0x2dc1f8809d06d1 0xe642524575871a 0x2dfc2bc85728733)) (q (w 0x1ef42d08ad306c2 0x1b7c3a489550e3e 0x15bc21845d98ea2 0x181e2c285fc8863) (w 0x20ac26184f11651 0xb2442244c3911e 0x1abe149826a8c87 0x1f7a392c9410fbd))) (q (q (w 0x188c306475d858e 0x1ece2f885fc8f17 0x20023ecca271005 0x170448d47fd95de) (w 0x211657e890c903f 0xe6c1ed898710f1 0x215e438831f0912 0x2a9c148822505d5)) (q (w 0x9aa439ca93130e 0x28f41cd463b8c76 0x223626f84e50bda 0xd9a457c2ab0c0d) (w 0x18fc36080c116ca 0x17b41ed839b0d9a 0x23360218955130e 0x1c5246fc98f0219))))) (q (q (q (q (w 0xd6461848ef80d2 0x172c1c448fd8662 0x30dc4d5862d0b9a 0x1e4c16a84f70902) (w 0x172e24887b70926 0x2244316c9b10f89 0x244e4d887de9213 0x26b248ec9b10f75)) (q (w 0x30c2490c56915a2 0x249606a848b093a 0x254e1e983db0b81 0x2cb24bfc32b0735) (w 0x17cc1cd49ab8bea 0x275630e861b07b6 0xd842d08b7f15e9 0xf6c2b94a5386ba))) (q (q (w 0x2b4e30d861d0be6 0x23f419185f30e81 0x32421a832f0656 0x109c2b083888647) (w 0x1d3c4854b2d88ce 0x1f6a5acc0b51052 0x1e2a5adc7cb165a 0x2d645ad82cf0976)) (q (w 0x3540b3899a96b3 0x28a605e80051452 0x1a3a5adcafd0f39 0x289430b86af07b6) (w 0x140a357cb530bc6 0x28964ea83d3028e 0x2d962fa82910c35 0x2d4c2478a251045)))) (q (q (q (w 0x1ae41ac833a891f 0x129437d86ff0cfe 0x1a3c0c544a58772 0x1b3235cc35906ba) (w 0x1f2a37fc49b0912 0x53a512c8c50976 0x4d4099892507ba 0x221c596887e8267)) (q (w 0x4d6442879f111e 0x1eea1cac3950731 0x11021ccc8010976 0xeec30143dd92fe) (w 0x1164013825292ff 0x1d244c089430882 0x10d42f58a9f0e96 0x10c5144253800a))) (q (q (w 0x1d4c4a1870f08b2 0x10d42f58a9f0e92 0x1f7c53d89289453 0x94a5d8c0b5107e) (w 0xd7c47e42539452 0x39c00148fd8656 0xcac47e839b08ba 0x139c27080c9086a)) (q (w 0x2ec65d888929453 0x305630f86211109 0x323a61bc3bb0b8d 0x5e42398573077a) (w 0xfec61b839a82f3 0x224c3118902986f 0x139c074845c988f 0x2c1cd865d07b2)))))) (q (q (q (q (q (w 0x36400284350006 0x20ac3da400b8192 0x2d444354c4f8f56 0x21d2628c901110a) (w 0x1c5262fc86b0c3e 0x2492631c0ed01e6 0x841bd4925818e 0x7ce05a81f298df)) (q (w 0xbba4e1c0b51385 0x2d450542ef816a 0x192e05a864a9417 0xafa161c0b50585) (w 0x2d44f542bf816a 0x288605a8a2093d7 0x29e2535c0b514d5 0x2d409b4a79816a))) (q (q (w 0x2a3e05a8a8e826f 0xb32572c0b515c9 0x2d44f742cd816a 0x4e05a801293df) (w 0x5a582c0b51609 0x2d400d4017816a 0x2e2605a8b888037 0x2e725c7c0b5171d)) (q (w 0x2d452d4b9d816a 0x94605a825094b7 0x29ea3a7c0b50e9d 0x2d412c4a7b816a) (w 0x205e05a881684b3 0x562329c0b50ca5 0x2d45ed4159816a 0x2f6e1da8c6e816b)))) (q (q (q (w 0x2d74637c0f10211 0x2f44cd4c798f72 0x2f406d4c8d800a 0xe6c57a86571406) (w 0x1f42647c027000a 0x15c5704c999282 0x1fa4078810911be 0x189409b48df8f3e)) (q (w 0x280a64dc7db15c3 0x44c084898f01ba 0x15c1bc898e993b 0x26ea64fc109021a) (w 0x4c3ac4ca18922 0x3c417980509947 0x329607b828480a3 0x2ce45858a3d1275))) (q (q (w 0x29c43014ca7928a 0x7f415a4ca9961a 0x17e62fc8b1e856b 0x1112350c6390d41) (w 0x2b0c5f14b1f924a 0x32ae3db890111a2 0x1c524ecc46713b1 0xe8c1cd4cad8036)) (q (w 0x110459f80c5066a 0x111e21a84470886 0x224c65080cd0e49 0x2a2259fc7b91256) (w 0x33458687df0322 0x15e42f589bb0e96 0x224c41f8ae11252 0x2cfc3dc892b1206))))) (q (q (q (q (w 0x2cfe4a28ca89513 0x21da657c2c7133d 0xa243cf4cb18512 0x1ee265ac85f1967) (w 0x2a2465bc8790512 0x17ac59f874a9513 0x26045074b3f8af2 0x24042cc88d09973)) (q (w 0x32f64e28a0e9977 0x2fd4455807d18f1 0x217407d851f086a 0x97c57d8ae4997f) (w 0x32f44694afb8c4a 0x240c42e84350b32 0x2a26544892b197e 0x2fe603e856717f1))) (q (q (w 0x21f408783571475 0x30ca51dc46700fa 0x1c3c18e8a430802 0x14ea200c5eb0ea6) (w 0x2cc2619c1a30ac6 0x1ee448780cd0eba 0x28823aec02d1512 0x1d744dd4cbd836e)) (q (w 0x6c00b8ca28ebb 0x1d763ae8cb69947 0x158c0cf85910a6d 0x60402c8378997f) (w 0x2bd4335800311fa 0x9c00283a9186e 0xa0202cc0c901ae 0x164429c4181831a)))) (q (q (q (w 0x4321d4c563033e 0x6941b58469139e 0x15dc1dd853915ea 0xea405a829f0c06) (w 0xca4013874b128a 0x133c5ae8bf50bd6 0x10d421e84f709aa 0x97c41f80fb000a)) (q (w 0x2882335c90f0ac6 0x2ec25fac1a3101a 0xc645fa887901ae 0x158c33589030c4a) (w 0x20fc487892904be 0x194c17a83168cd7 0xbd66108b311442 0x1643ef823d1415))) (q (q (w 0x13f417a887901ae 0x133c5ae86270802 0x3ec27b84d909aa 0x25142db883f121e) (w 0x1d4436f87530d8e 0x1d2c4c08441004e 0xb4495866b0bd6 0x16621a8a890eba)) (q (w 0x68c598829f0f45 0xbbc285831485eb 0x4ec25c809314b2 0x954329811d027e) (w 0x200c41f87d904ba 0x803 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,548888),(4,855787295844065427),(5,465523892145839736004465362548103865081862),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,126033025614159698469126149),(22,168),(27,8412688185644134113430),(35,314470925933311835585707712529),(40,999905231423922329),(42,84122707042437),(44,2810156613939612606878554430631035424362463253),(64,1711489367120257146),(65,13134590746619634556964),(67,3166850113202627131669033295454382120826470417),(82,927845987111796879),(86,124825649627337670324174870),(87,4685981954811332124701),(90,7121289985950399873183),(124,86871620378757),(129,58492684702407144246499531251719020567),(139,3121256),(147,8265100717857529208985),(148,92919001432197),(149,29319919527919614859411478),(153,26125523834747035747821853432657438059536396206086),(154,4016402432051002475596771664330776),(155,1153054008711487650),(166,3189150858733424164177580376726053472253952017),(168,851250156950847580),(172,67103500285674912744685718),(188,500916249433730844350698202408922258997276),(192,1482915),(193,77380587593332632860598448),(194,7674633757517367353480),(195,1135039063399309484),(196,1153045214430691535),(197,222108194734179),(204,1315111018065862660),(206,8560081978854747472005),(211,4686035998005518393373),(213,13208337187768711503919),(214,995352698763853856),(215,1026919682631049348),(217,147279036065467034142336513585044173315239148728465484673228046357),(218,161631296610310),(221,4685941416917932957721),(222,97318457368713),(226,124825428261900238379884582),(230,11140587543),(231,711654512695975969),(238,15385156568508619440178),(240,105181121517887267174752284),(242,1769972931565568044),(245,111225344837124888237309997),(246,864795044384989340),(247,107598235323379625314820132),(248,954856040003977313),(249,102266259734690),(251,114861087508177387602190381),(254,13134550210374361653293),(259,4686036001307006525513),(260,6678284360167790911561),(261,1135012672032907420),(266,8855504633851362640029),(269,13577312602188096593959),(270,1720444882952527919),(271,13208337187768912715823),(280,756691608481308705),(284,711625922239496224),(288,1248986025796747394734326425294449235749904430),(296,1085473625552068770),(297,2109610787560546441577093042208789),(300,7121298999747663904913),(301,12617949347),(306,67),(309,1819486138784964626),(315,12986944724889504325663),(346,59157055311385567436227850441782099996),(347,9445818456959310536905),(351,851279847053607069),(353,1139514621251829917),(358,1139516821281816738),(360,125906229502109),(361,9445872508950931742893),(364,163423802254450953630540414980),(365,1540298698834763798),(375,869299742987010207),(378,114856402354980574681079900),(381,761192459732262997),(384,38388006895679902000398401),(388,1711437685778645052),(397,80273342496835),(401,37726427255218218923819748748294928732881879736326),(402,887298196832829572),(403,896305396087570564),(406,7221409360123449572328093277298720),(412,28110329535436439895031814),(413,11953940561512800755716),(414,11953940565911115702276),(423,954875284611965060),(424,1026932878649892996),(425,981901280825409620),(426,1026937276964839556),(434,12027664488512367419431),(435,12027736546106405347334),(436,13826056326),(439,118757524643973),(451,3375208),(458,12839492374438441771036),(460,8302030215556687446044),(461,15053020595190753755202),(463,923326993851793540),(465,8296352310013454361379438493581316),(466,932334193106534532),(468,1085493417432424617),(469,986377388634980484),(470,881516070503235683983752314957),(471,119860593524899),(481,1044961021658767556),(482,1026939476592099460),(483,1080973868241920017),(487,138554573168781),(494,67797524066767048029186841210625007682),(496,68629144009654251201440942259461283910),(497,15237582624165011775561),(508,1139516820744937641),(509,123314603042287727034376258),(512,557131355285954495936033964062),(517,104464746012825),(526,77380587593335931865243849),(536,15238812103564413272082),(537,7859218307238809895077),(547,465562772287855141106436279592508826697753),(572,126941712488478997090025498),(575,123160269275291),(583,4549872030445510235590201543533733273726607383),(594,1382790498649770401601173323471359296974061572),(595,1139531116745236676),(609,23386847547852749235905302103461206804610329477184),(611,1135030266232471708),(612,981897982155816976),(613,27649679433),(617,12986944727088862855199),(630,2555846082366163931527589801771038),(633,14093884498192559104071),(643,468427693869367328),(644,115465033918169381509677135),(646,77380144848956865694474416),(654,12618144951404268740681),(657,9445818464107209556049),(663,9445872504553489531077),(664,9445746394416597770399),(692,945894393560867997995703713830),(697,2515281263158786803703400460992540),(698,574467049787510328196177469576),(702,3969686470582679748221268326546125840978395172),(707,13429734148748914294828),(708,13429788193594314162220),(709,500916249433740747871160036878566971506754),(716,123708548391065),(717,1135039063399170220),(718,1135037413527748780),(723,113945944521174806136946767),(727,13503521126143398363182),(728,13503584177088541343790),(730,16040706222),(741,294037365889487360497210729440112649347096),(748,282116493973542919647869271789852108927696380721758236),(756,1878068121400131634),(764,1022576255403432186992227033138),(768,12581242475300793319484),(771,14020088513049668321325),(776,77380144799411771899814089),(778,314474553079800153585719410768),(790,1139516270988230684),(791,1751936540138848260),(792,1135013221788254238),(793,1769950938648330244),(794,1787965337157812228),(795,314474552673922235021151223861),(796,1751958533056086060),(797,19949416080169151068422148),(798,3318039),(799,1842008532686258180),(800,1711437685778645084),(801,1139514621720789020),(802,14093884491595489370191),(803,11400650838089163833364),(804,12618144960200965808201),(805,633901471333153050184327233708),(806,125908377215129),(807,12544222866021097578525),(809,869296994543542434),(811,3350805),(813,3252503),(815,13171484234767120597040),(816,3350807),(817,3547417),(818,3547421),(819,1153060609002873052),(820,3547423),(821,1183213032339155691104411620585057223198591782141597057045),(822,3252517),(823,3350821),(824,3186983),(826,3252519),(827,3285287),(829,3350823),(830,1769946542883889170),(831,14352044320389790793794),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(837,14499618272979467206722),(838,14794766178158820032578),(839,14942340130748496445506),(840,1139527817472057497),(841,8191210155471250104470),(842,8412616116498780954676),(843,38091780385586974664184160368549709326000882597894),(846,16107503721),(847,3350841),(848,262462633392378466706752110620),(849,1612345298226036774),(855,63473212897509327714118340331534966802),(856,3547457),(857,3219805),(859,3252549),(860,2150183035919168982243682177048642),(861,2990405),(862,8781442908838572581009),(864,3252551),(866,38388006895683748747452445),(867,3514697),(868,124826092304153396034289690),(869,126035018123768025208995866),(870,14610298737421724516418),(871,1612349146651205670),(872,1612345298225651719),(873,3285359),(874,3318097),(875,995352698763739168),(876,548917),(879,3481969),(880,4612122917624860639254),(881,2190757759251544686369216355663892),(882,14020088513050473570349),(884,13208364209916567396390),(886,4612154440623094734868),(887,12654961887705280823366),(888,14130777965448451899423),(890,80273342496875),(891,92368775725188),(892,1026900988382969956),(894,900800198816596040),(895,119688268305299409180672066),(897,38084705520614419095715870),(898,954843394345042004),(902,3023201),(903,3514721),(904,6494042135699504857224),(905,864771401797632064),(906,1134987379439861884),(907,80273342496894),(908,3416421),(909,37783433336941040001228877),(910,468429893160960036),(911,3383655),(913,314473646385417427664969064521),(914,106115019816988),(919,1080944183911415920),(920,80273342496854),(923,314474553079809160784370073648),(925,38387896215219308503482400),(926,1482925),(927,1153027620231045287),(928,1860053722890649650),(929,80273342496870),(930,7674552683927042113669),(931,684627416702812184),(934,2924648),(935,139104395731106),(939,1008886589873487968),(940,810728206269186100),(942,41874596748650211712285868486227042368),(943,657604719426961424),(944,1031448024491663561),(945,38388006967746293205024816),(946,463922444504735766),(954,3006791),(955,309519165997544756919897989124),(959,864775251229179968),(965,1139534415548391612),(971,118761551700173),(976,139102919524565),(985,1711436585125773371),(990,13208440776058035019846),(996,125356473647241),(1008,7969952817076222886035),(1014,711649014467035166),(1022,9298028299147228971038),(1026,1878069770868924493),(1028,106110388969539),(1030,9445777906967457898660),(1032,15385071003414905503780),(1033,8818588621107931717828),(1034,29319919496391666742583325),(1035,1139534413736198289),(1037,563012082607079492),(1039,111230030337156604477898832),(1041,123314344747336099095494722),(1043,12618036865012607426579),(1045,77380144799411771899805848),(1047,108202919607636519910301769),(1049,887298197302730884),(1050,108202919607636520111628361),(1052,113949376025395132522635334),(1054,1026940575633997924),(1058,1026926830060273764),(1059,9445872508401713119436),(1067,67798376111195500999202731406769315892),(1073,15369412777),(1081,7748667836847930531011633986666526),(1086,72846082639502610793832584),(1094,8458775002182810373307018299220034),(1099,484579372508127609298420768501293839138852),(1100,108209708009455645025157126),(1101,810695766582026292),(1103,900818887359651892),(1105,983027757818548728225922727940),(1107,1080962875139153972),(1108,309054892152826122236138738444093915253309514558095364),(1109,1026930674659663941),(1111,14020088513049668362285),(1112,574469467638996422422275620996),(1113,12148088965),(1115,125357748371561),(1116,10268885001),(1117,1026930676807311390),(1119,1026937276695650388),(1126,309054892286630592928740262131003897905269026316279812),(1135,54502242307348113463158373931513266200),(1143,76169742915970285777748092),(1150,2150158273491421285300415744196626),(1156,864790642579472412),(1161,139100368650268),(1166,1139510222130495516),(1168,945894394409481280728995782750),(1170,262471398990104467994314973190),(1174,12618036868861838114889),(1175,12618036870511105556559),(1176,103366241099909),(1177,1720444885033271358),(1178,1540282755446382614),(1179,114860497212369227316109380),(1180,1720444882952806462),(1181,262470492037476332793191841836),(1182,108313439240333),(1183,12618009843414641926169),(1184,12953493661),(1185,3383639),(1186,3416445),(1187,37782916796576829731733536),(1188,37783433354953239219109920),(1189,7121298999746523095177),(1190,14093884496544566927422),(1191,8117549264022925361292),(1192,8302039248048467902494),(1193,13577312604388730724423),(1194,3383679),(1195,3137917),(1196,38388006873161902319960095),(1197,689133764974657566),(1198,118761551634565),(1199,3121521),(1200,314474553079800153585719427120),(1201,8744567407048492089396),(1202,13208364209916567396422),(1203,8006697660041149349940),(1204,3137913),(1205,465523892125557326400555437718122614956036),(1206,2271904730338006202848682145497134),(1207,37782510954696409440813088),(1208,29319919527919614859722784),(1209,38387896273767753061204000),(1210,977365238222061640),(1211,1855536379099480096),(1212,6678284360168126455881),(1213,977365238222078024),(1214,1540285504695230534),(1215,14020088496555383365692),(1216,3416405),(1217,2892117),(1218,8006751703236677795904),(1219,1720444885033402462),(1220,115465033918161135642271766),(1221,9445818439365111021737),(1222,1013428677710029001),(1223,8006751703237483102272),(1224,977365240235425864),(1225,8006598580850152505374),(1226,1720444885033402430),(1227,6863004042621361627236),(1228,1026943867390058592),(1229,19948382936384840604368900),(1230,38388006954232195318456352),(1231,1153054008711545001),(1232,8006589573650897764380),(1233,103366241132713),(1234,1153060607593291957),(1235,104464947265671),(1236,106114214781063),(1237,1720444882952609823),(1238,14093884491596093440062),(1239,1080989265095893016),(1240,16980025501),(1241,104465350074518),(1242,9297843613625530097688),(1243,127554691555464),(1244,3449209),(1245,468424944620576788),(1246,1720444883154198590),(1247,1153045214162190429),(1248,16040648878),(1249,9445746394416664862917),(1250,2793576),(1251,468421095994195988),(1252,8892375573760652378248),(1253,1153054008711561385),(1254,77380587593332631719485609),(1255,84122774044798),(1256,8892235973167320187016),(1257,161631296610313),(1258,8276168942867201469388755357417534),(1259,14020097521897922011165),(1260,1013420427345838225),(1261,272378244514564324466885181462),(1262,120960776314949),(1263,1044961021927170212),(1264,113260906021007),(1265,38388006850641155605127190),(1266,12544240880419607224340),(1267,31240779577655527425639675988981227375052806209540),(1268,125906699329709),(1269,9298240004618901356740),(1270,76171182140357687318487176),(1271,1139514621721690274),(1272,14295793757),(1273,25233858633),(1274,37783433305411993916112928),(1275,37783433305410893599178784),(1276,11990861078954968186946),(1277,12617996332616565071891),(1278,12618144956902162448454),(1279,138553766846531),(1280,1711437685778513980),(1281,12618036865013211799574),(1282,8412616123095850721344),(1283,13208377720165357969481),(1284,14020088513050473668653),(1285,9445602257235269116061),(1286,12987016787982039646225),(1287,12544240884268099321929),(1288,810733700538114069),(1289,508960090515644448),(1290,8892402627796626964589),(1291,14020088513049064480837),(1292,127558718095429),(1293,99136086640987943144570948),(1294,37783433282889047305846804),(1295,940942028867007175288410374204),(1296,869298644079460514),(1297,7084401004151520624668),(1298,9335047906772287815708),(1299,106115489988767),(1300,465523892145832307759323987083322233970709),(1301,12987070831177568067609),(1302,7121298999746523095205),(1303,107598567378292547061915721),(1304,1044961021926867077),(1305,990895282786115731),(1306,11275083871),(1307,87421711728787),(1308,38386973832974677473402909),(1309,846823832953772039052177629266),(1310,15385147574503235821645),(1311,8892267485169498333326),(1312,711647912471830561),(1313,468427693735149600),(1314,14020088513050473963612),(1315,1044931881915850887),(1316,38388006967746293205024828),(1317,127558718431396),(1318,14093884496542821785631),(1319,1535796200598110268),(1320,14496768135),(1321,4259615215139240487698559814562109314013085700),(1322,103367843513964111937658905),(1323,13208364209916567248966),(1324,118758598451333),(1325,9445602259984048185489),(1326,13503584177088541343783),(1327,12544348967910376710169),(1328,14496768023),(1329,119687567288493311217205314),(1330,14093884496544566927454),(1331,841875397895834087070221615124),(1332,869298644079460476),(1333,869298643609600157),(1334,841868142865338988141386137620),(1335,38388006850642804537008153),(1336,12147204133),(1337,314470321470415540720478142508),(1338,106390158035979087915786269),(1339,981897982155882520),(1340,1153027619291414685),(1341,1153054008711331997),(1342,13208422760010325221446),(1343,9445872500154570481865),(1344,118760745934981),(1345,810732055700734004),(1346,14020088513050473963580),(1347,138549069316191),(1348,5111479212445918842839777749409856),(1349,106115020120092),(1350,1603340298196131876),(1351,1153054008711544994),(1352,563007134200651836),(1353,572025879132864572),(1354,3088727),(1355,16106987621),(1356,4686036001855956811805),(1357,3137640),(1358,468426044132179990),(1359,468426044132204566),(1360,12987016787982039638033),(1361,855787295844065437),(1362,1724930340168572950),(1363,572025879132880958),(1364,107602515472418330764918820),(1365,115457101755155197662339103),(1366,1153060609002873020),(1367,1080980467325198420),(1368,4686036001856091045919),(1369,14227914835),(1370,2809960),(1371,636364051456599911014633447560),(1372,107601334736684624502366276),(1373,29319845718422569682706454),(1374,99136086640974748669059080),(1375,9445800442560801079501),(1376,77380144857962415681773744),(1377,9297848146914051948629),(1378,7748766879002470705780076850241606),(1379,7822131125819338842196),(1380,108202919607636519171989542),(1381,38388006873161902521286687),(1382,9298023808193663434908),(1383,15369412741),(1384,10066845735),(1385,4259615216966928964569845422441027113862021148),(1386,864738962110472256),(1387,122057536037014),(1388,140750441799830),(1389,123709353566344),(1390,13208332683068834390054),(1391,3914973049549123985351988359110680),(1392,1085491218207908002),(1393,123709823819929),(1394,9445602257235940229279),(1395,6641539505101927538740),(1396,12544348966810663952413),(1397,118761551110277),(1398,118761551241349),(1399,106114013454486),(1400,14496817305),(1401,14093884498192089227295),(1402,2150183033198643116711202311913476),(1403,810733703222796349),(1404,139103322153113),(1405,72846082535908822301819039),(1406,16980123829),(1407,9298185943824139460677),(1408,14093884498192089202719),(1409,1026930678283706420),(1410,1153027620096721041),(1411,140750441808047),(1412,4612154446119847567377),(1413,14020088513049064382509),(1414,126035128867289459990429732),(1415,99136086640987943144554504),(1416,70125667467949770584162437),(1417,9445872508401712857269),(1418,106115489988671),(1419,38388006895683750760792096),(1420,12987079838376621506589),(1421,12987079838376621940768),(1422,106115690905630),(1423,56494339986559451681841626718876704774),(1424,887303695062114436),(1425,990910679573143685),(1426,1139529467276402889),(1427,8412706206641257250948),(1428,981897982156210240),(1429,7674638254518985359493),(1430,72846230253987597116801177),(1431,106114617516182),(1432,125906699329705),(1433,14020097521898996146236),(1434,9298240000218438795440),(1435,1026932878649893005),(1436,1711436584052072507),(1437,1711436584052023325),(1438,1720444884831576111),(1439,6678284366765666115676),(1440,479138177930515798609932275562850868928544),(1441,2271892346101135253292025345753104),(1442,7708226811039982178460666096820289),(1443,15385134053259932745778),(1444,13208337187768711176199),(1445,886471457437845056170932953120),(1446,869298644079050780),(1447,13134568226422474448964),(1448,139101174407332),(1449,210015244607582),(1450,1720444882952659003),(1451,1157494381789184064),(1452,42041399399142286149732316876756287516),(1453,1139516818797789208),(1454,10603995231),(1455,72846340826363998915141768),(1456,1540285504695230486),(1457,108312969494662),(1458,1720444882952626235),(1459,4686036001856762134559),(1460,57179504140296),(1461,1004372544281444414),(1462,14094060152324136845406),(1463,869292043318198288),(1464,1720444884026400827),(1465,2941032),(1466,7969952816526467080339),(1467,2271899778577775274351287710793772),(1468,15053047628335000698926),(1469,119860593524822),(1470,1139534415280120004),(1471,1720444884026613847),(1472,99135754586070623149162501),(1473,14905473675745324285998),(1474,1026939476592099475),(1475,1134993975838253151),(1476,77380587593307341140115618),(1477,38388006895683750760775712),(1478,38388006895682649101434911),(1479,8412697195593711812805),(1480,119688342092277903713206338),(1481,1711436585126035547),(1482,1589821251701587988),(1483,29319919527918515347783700),(1484,711638567697113118),(1485,8892267488468435869836),(1486,99517480583325),(1487,1842000837849948164),(1488,107599010100150317097787465),(1489,16106987593),(1490,9297717511186293530646),(1491,13208337187768711651407),(1492,14462814868921438027822),(1493,115465033918161135172050969),(1494,2891880),(1495,468427693869465632),(1496,1152990781356113948),(1497,1153060607593291933),(1498,10671595667),(1499,9445872508949119705245),(1500,14757530380152145592326),(1501,972888031773270166),(1502,12986944728738130567197),(1503,12618126945802657652809),(1504,118760745934983),(1505,125908847075461),(1506,125908578640073),(1507,1139543212715417820),(1508,1139543212245655772),(1509,25233776713),(1510,1139540462392541341),(1511,92919001432209),(1512,12986944728738600329247),(1513,13423149161),(1514,2695272),(1515,140750441906335),(1516,12617982821817683009561),(1517,812120101273960655710389968901),(1518,9335065933273747882177),(1519,77380144848956864553558185),(1520,25233776741),(1521,123708548259990),(1522,2576128491667288936085707345477676),(1523,1139534415548391605),(1524,1585320401457225760),(1525,1135039063399170237),(1526,14020088513049064284205),(1527,1013420428419604630),(1528,12986944727638752878617),(1529,468424944486334532),(1530,633895426261130433643538620578),(1531,25233760329),(1532,72846082639502610659614873),(1533,117111478493320),(1534,110512261243030),(1535,117111478624409),(1536,12986944728737324982289),(1537,13208620915095327490118),(1538,1008922875032420497),(1539,70125667467947571225632921),(1540,12027736547755672788998),(1541,761183660417417232),(1542,37783433305411992103944221),(1543,21103746035597721608254844369900052517),(1544,4686022496006152446046),(1545,14093884498193632993367),(1546,1157564208629153856),(1547,995365345026703420),(1548,99135939067026007887781958),(1549,115457101809203891151839319),(1550,12544348973408069525524),(1551,12986944727637813362705),(1552,1031430430090764457),(1553,1008922876106186902),(1554,11342651527),(1555,262463237744553761983627837444),(1556,125908847075529),(1557,6494015113553259995281),(1558,3910970977696532979718),(1559,1008926177124515936),(1560,262470492037476332790507159556),(1561,1085493417432490153),(1562,633901773564580930594388123824),(1564,1044931881915957381),(1565,2150173130585465956269840052797468),(1566,17614096571487847391846150224063021060),(1567,990909029500354713),(1568,990909029500002437),(1569,12618144951404268347417),(1570,1062977070777934025),(1571,1157564200911634496),(1572,118757927362696),(1573,886403455692537632954362961958),(1574,2150187984958800258232302042628102),(1575,633892403614625551791153741848),(1576,8264880003536931782708),(1577,1013420428419653785),(1578,14093884498193834369086),(1579,881501563393400308432514744324),(1580,3837359663230054826013),(1581,20771479616327491572077834781940203566),(1582,1013427027636854917),(1583,9482765963555997745204),(1584,99135754595085519656919108),(1585,1134991228871409788),(1586,124826276812127629019258942),(1587,761195758468882577),(1588,91270136668223),(1589,1711436585126027349),(1590,14094060139677538213911),(1591,10671562888),(1592,1328598175166021636),(1593,7261360160768925103073702306693124),(1594,21104030009139818081447655068085469228),(1595,14093884496543895789647),(1596,612558825065275416),(1597,107598235323386771133341701),(1598,306081192962058623406639624081282296555723038966988804),(1599,12987079838376689066064),(1600,111225344855152481960271920),(1601,31435539712245216116482073),(1602,8276094665860639745236720700375072),(1603,15089828501747556081668),(1604,1711436585125765173),(1605,14093884498193834369118),(1606,1106912743459423043588),(1607,255924466300162247447646320796008174128640316101820437),(1608,4612154446121257312288),(1609,113945870734198511432958029),(1610,14905541226988472623148),(1611,140750441808031),(1612,1008912431550562332),(1613,68009198611775946429956124),(1614,6937059499670387449586680150507584),(1615,6653105765219780576989081657458752),(1616,4612154446120787550228),(1617,981897982156111924),(1618,104464746012807),(1619,4649875535349972493188054355566512753055637550),(1620,1032556847395154903054353735772),(1621,76166901896679061484797976),(1622,76170370343991457789018236),(1623,9445818439364506886301),(1624,138550545711129),(1625,105563317338165),(1626,105565197107264),(1627,12080840830),(1628,15385039471619370270793),(1629,9297920205607601438792),(1630,7121294492298605027490),(1631,132506520494249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703023,get4 s2703023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf5422e803d06f1 0x1a0427688fd0c6a 0x86423b85f10b02 0xa7c53585ff0c06) (w 0x32451487df0802 0xcac17a887901ae 0x164481859911a6 0x1b1c2208329004e)) (q (w 0x1d4c4c089451286 0x19ac2f5874b0e92 0x10d4495890f107e 0xb407d80051512) (w 0x76a02cc9bb0eba 0x224a17ac34f00e2 0x194c188405980b2 0x32da23bc2ef0803))) (q (q (w 0x194a25cc05915fa 0x252c205450b857a 0x2d7407d8b1d18f2 0x217406b87df059e) (w 0x26ec57e887909b2 0xc5417686528b03 0x194c58345f18632 0x19ae2f882bd059a)) (q (w 0x20fc2c0875d988e 0x224c02c84b910ba 0x12e603e81d080b3 0x16063ca80d10fcd) (w 0x1e7443780c50745 0x2d2444c47a3886a 0x28a621580b88fb3 0x2a260d185650a75)))) (q (q (q (w 0x1edc3ce82a70bfd 0x2d740788c22960f 0x13dc21e885d0f72 0x21e261bc0590516) (w 0x5c6564c79850e 0xa2c02c4cad8026 0x28ec4944cc18f72 0x283c59f890311a6)) (q (w 0x1d2c4c08c37086a 0xb42f587491286 0xb4431890f1982 0x1eac068886a9477) (w 0x330e143879c986f 0xa2c3ce4cc58516 0xa1c51d8878998f 0x1f443e4a3b80b2))) (q (q (w 0x28ec495487d88ce 0x158c2c685389477 0x332e14587b89993 0x2cc2666c35f08b9) (w 0xb5648587db05aa 0x2fe2667c5990f95 0x146c2954bf988ce 0x2d7417c840a99a3)) (q (w 0x6044f7885d036e 0x264401b4cd384fe 0x243c2208a0f1156 0x273c21a8863138a) (w 0x3304669802d1166 0x35c3ce48ab9476 0x14d2508ca110f26 0x159c2864a3b8ac6))))) (q (q (q (q (w 0x6400887ec9983 0x1644558c7899a7 0x22ae65d885a80b3 0x327a65dcccf0fa1) (w 0x250c363845d01ba 0x76264fc7490ea6 0x14b266ac2610ace 0xa2c42f4cd78af2)) (q (w 0x336e14487aa99b3 0x7ca4d3c0f3134d 0x1e7a66ec24d04ae 0x4740f94cdf850e) (w 0xb0c0a0813f011a 0x22444d4871499c3 0x5e2671c85b1002 0x32744444179848a))) (q (q (w 0x327627b843500e2 0x1dfc5f18ad510fd 0x2eec43f4c9d993a 0x39c6664ce5931e) (w 0x16424f8724999b 0xbdc0f9472590f2 0xa1416882f785f2 0x15244b281b1121e)) (q (w 0x117440180dd1232 0x20fc1ec83df09ce 0x226628d889885a3 0x243c666891906ba) (w 0x1ee42cc886311a6 0x1c0c37f828b0cea 0x1d244a1871f05a2 0x21e439288930bd6)))) (q (q (q (w 0x22f442e8473086a 0x1f7c24889030936 0xa24168c059093e 0x47453582588e07) (w 0x57c0ad81b7014a 0x2c74078840b07a2 0x22f4266880309da 0x273c08840a5907e)) (q (w 0x26444698a5900fa 0x394501891884b3 0x333445e83310c6a 0x2c2224725886a) (w 0x26044a18725199a 0x9642f5874b0e92 0x1ee405284e70dfe 0x217423984350e06))) (q (q (w 0x1f7c248849b117a 0x2961688059093e 0x29412cc2871125 0x124c48940a585a2) (w 0xb445f3890285a3 0x224c495848110f2 0x1c0e16785f085a3 0xb42285c50b192d)) (q (w 0x1ee405280590512 0x1002168c7b90516 0x56c1678401823a 0x124c58e80f10fbe) (w 0x20fc26684d916ba 0x1d7641f88930eba 0x1d74249891318f1 0x2174052892b05a2)))))) (q (q (q (q (q (w 0x33344694ce780b2 0x22f421a892517de 0x1c945f788d2999b 0x10d43a58981088a) (w 0x17ac42e89cf1206 0x11cc36684ed199a 0x12746738903117a 0x22cc4e780591226)) (q (w 0x217416880a51256 0x102c17c89ee88e7 0x152448781b11662 0x200c5b9883f12ca) (w 0x24641ec83df09ce 0x2ad423943df90ba 0x29449582d107be 0x164168875d18f2))) (q (q (w 0x166052892b10ba 0x94a052c0e1153d 0x94e6508c911906 0x308a168c0d91919) (w 0x37417d43df887a 0x5c00e42fb953e 0x2832239c0130036 0x218c47b449d82fe)) (q (w 0x2b5422c44e790d6 0x1c9608d815889db 0x1b2a3aec28b0f55 0x46c3ac45ef8bde) (w 0x4240ac807100ce 0x159443641599016 0x1fbc50787f68d97 0x23441ae8916917b)))) (q (q (q (w 0x109c2b385da9227 0x17ac54a8458941b 0xd6447e8b1e941f 0x234254ac48b086a) (w 0xbb40f94ad597de 0x252c0e3838e963f 0xa2443c4c798622 0x9f40df8a269907)) (q (w 0x200c57781b71442 0x21e454f80dd01c2 0x324642e87b9107e 0x71e0e381bf0a75) (w 0x1643dc82891921 0x2eec4694c919126 0xcdc61849919322 0x2a7c06e8c22999b))) (q (q (w 0x324442e805919cf 0xd7448c4ce9887a 0x264421a8a0f19d7 0x13dc02c8a9f01ba) (w 0x264642e8c9119d2 0x283e2f88ad90599 0x234a4c8cccb1321 0x250c5f7845919d6)) (q (w 0x2a7c481874901ba 0x16421a82fb0bd6 0x94a02cc85d1322 0x1eda129c4d70922) (w 0xe6a4c8c79f16b6 0x2c6c5f48c8707a6 0x135c07e80cf0a06 0x94c4c840fd863e))))) (q (q (q (q (w 0x1c3c26b8a9f01fa 0x1d244a189fd0ea6 0x94e21a80590bd6 0xcdc4f38afd122d) (w 0x10d45a68b31108a 0x10c18f89911212 0x2a7c3a4894313fa 0x11141dc8ca109ae)) (q (w 0x94c22184930906 0x17ac3a58981086a 0x2192422c02d00b2 0x23f41798aef18f2) (w 0x38406f82cf0fce 0x217c3ce88770f86 0x13dc235802d108a 0x135c54f80dd087a))) (q (q (w 0x250c4fe8357063e 0x11141948ca10e92 0x94c22184930906 0x17ac3a58981086a) (w 0x10fc55c425380b2 0x15e45428a45053e 0x218c57d87ad0f6a 0x21163d587990f2a)) (q (w 0x22341d189410fa9 0x1d244a18435063e 0x211452f80cf018a 0xb42f68719128a) (w 0x94c2f5874b1302 0x22324f3c05909d2 0x218c4ff4ab9990e 0x279c22e8ab91012)))) (q (q (q (w 0xb421a8845019e 0x17b42fb84e904a6 0x250c3a589450e32 0x202602c85eb0e92) (w 0x31406783a31111 0x202443d879f111a 0x1d244a1874b086a 0x335a404c0590bd6)) (q (w 0x1eb40c88a45087e 0x1ed456f8b3104f6 0x1eac3cc879515f6 0x1d2c4a287190bda) (w 0x25043c948458bd6 0x315414882b493cf 0x1f543e98a850a36 0x1efc570886314ce))) (q (q (w 0x25042f685f70fa2 0x25544a28719005a 0xc7434786a50e92 0x13944c08435088a) (w 0x17b42f5874b147a 0xad602c86ed09be 0xad22ecc23d0bb1 0x11da15ac80904a6)) (q (w 0x9a41d14477823a 0x17e42c28be51112 0xa7c51185fd0432 0x218c443833704fe) (w 0xc744a185ed086a 0xc7444682b50f3e 0x202422284430dda 0x25144c0802d086a))))))) (q (q (q (q (q (q (w 0x1d242f6874b147a 0x4fa134c0590bd6 0x33c3d142b588ee 0x218444687491286) (w 0x1642f5874b0f3a 0x95415a46a584d2 0x294c43747a38622 0x11743ac8579003e)) (q (w 0x189406e80f510ea 0x9240db8ae515de 0xa7c53582cb0bfa 0x26a440588610bda) (w 0x110c24082f30f46 0x297c3e186a5088a 0x21ac42f879d0fce 0xb421a82691016))) (q (q (w 0x25144c084e904a6 0x250c2f6874b147a 0x1642f5874912aa 0xf3412e809284d3) (w 0xbbc15a813b0622 0x190c13f42b588ee 0x3d44598ce28597 0x29a440081b70ffa)) (q (w 0x7ca1e6c27f0592 0xbbc577829d036e 0x159c4098a0c853b 0x2d4441d46a584be) (w 0x9a41e647fd831a 0x2026016805909d2 0xa1407b80f50e25 0x9fc4f781b705f2)))) (q (q (q (w 0x3292529c80f1166 0x294c3f44a678372 0xb4404889115bf 0x2026134805909d2) (w 0x188c285c50b0be1 0x217c43b87e715cb 0xb4404880b10d6 0x9a402c84e904a6)) (q (w 0x1aa437f887284d3 0x2f442280cf0c6a 0xf6c54f8043063e 0x11642f689550c2e) (w 0x1642f587491286 0x288413f4809886a 0x2c6e14281b7108b 0xb7c40480e10f32))) (q (q (w 0x16454f80dd154e 0x264405283cc9013 0xb413482531012 0x1d042a0818a9013) (w 0x2d943d982930bf2 0xa4e2f689550c2e 0x23f43a085411899 0x10c17580e50d5e)) (q (w 0xc7434786ad044a 0x11644aa861707b6 0x1a3c14984351286 0x116430b831d07b6) (w 0x25144a18955088a 0x1d2424d84891302 0x17ac4dd8a9f0e96 0x16421a85ed154e))))) (q (q (q (q (w 0x17e41e6802c8bf3 0x1b8a4c8c2691012 0x182c28d84810aee 0x6443d687af17ce) (w 0xb243118b511662 0x264405287ab0f6e 0x17e4129802d086a 0x1eb2305c2691012)) (q (w 0x288c13f46e3999a 0xb7c06e8285036e 0x3344848aa7153e 0x294c05287e89013) (w 0x1e7c40485f91122 0x9a401680590c16 0x1aa442b8872814b 0x250c4aa863508b2))) (q (q (w 0x38c0708c87147a 0x17ac54f874b0e92 0x182e43084350bda 0x21dc354c6230e05) (w 0x284406280cf0c16 0x182e3ce885f1016 0x21dc57281bb0fcd 0x217c3ce860b0bf2)) (q (w 0x9a4052880b10d6 0x296016805904a6 0x1f4c2bc87bf1935 0xb1c54c85fd0fa2) (w 0x135c431827f053e 0x17ac3a589450bda 0x94e3128cae8377 0xf720ddc1bb00b1)))) (q (q (q (w 0xf32134c9250c7e 0x6ee02c84e90376 0xb21e6c6b90e81 0x281446f41bb8376) (w 0x3394444836b10c6 0x1b1c3f480fb01e2 0x4221eec5eb0ea6 0x1c92077c06701de)) (q (w 0x13a41ee40eb81d6 0x9a21eec05909ae 0xf72134c0d5018e 0x6ee052802d0376) (w 0xc4408481b70379 0x6f617980f10816 0x12041eec0f102b1 0xa7c54c8a930f86))) (q (q (w 0x1f9c42f84cd037a 0x164052802d09d2 0x1f9c57288770376 0x6ec405886b10be) (w 0xb402c84d709d2 0x182e1788b1e8377 0x72e13d81cb0621 0xd743478abd1705)) (q (w 0x26843b88489087e 0xa7c1638a991526 0x1dc1ed82250396 0x43422c898700ae) (w 0x250c4aa86c70212 0x1d243a980dd147a 0x17ac54f82df0e96 0x10d42f68aa70bf2)))))) (q (q (q (q (q (w 0xbec07d800500b2 0x72e01680a50376 0x29a41788ac31365 0x2940e5827f0592) (w 0xbec44241cb805a 0x250c2768ce485f7 0x17ac54f874901ba 0x72c17d84f7086a)) (q (w 0x72e0dd80a5005a 0x116217dc43d19cd 0x17ac3a48943113e 0x6ec17d8599086a) (w 0x2960e5802d014a 0x7440ec8563035d 0x72e2338bc08377 0x30f2276c4bb01d5))) (q (q (w 0x3dc3ab45f98662 0x33c31f46b981ea 0x2fc1354703818a 0x2ce432085210e82) (w 0x17b4013843f15ea 0x22cc3a3426b8d1e 0x202645987428e4b 0x1c9406280cf0746)) (q (w 0x31618f8943086a 0x294016828b0e49 0x662392c0f701ea 0x146c2958527004a) (w 0xafa0ccc7ad0f5e 0x20b408d813f15ae 0xec1b180c50faa 0x120424f81990e06)))) (q (q (q (w 0x1d2421a826b0882 0x13344a287191302 0x17b451e84e509be 0x1d2c18f888d0cde) (w 0x218c02c80a50bd6 0x2b5c5ce40c5805a 0x1bb414587990f26 0x250c22e84cd018a)) (q (w 0x2942f584350e92 0x1c0c4f240c58e4a 0x280c1af87af120a 0xb44c08863018a) (w 0x250c22e831f111a 0x17ac3a584350e92 0xa2c05240c580b2 0x16427480c50f2a))) (q (q (w 0x1c0e07a8746818b 0x27bc17b8a671366 0x1edc459827f0e7a 0x26c43ea47258f32) (w 0x26c43e94857922e 0x1c943ca4873921a 0x31446fc28b0e4b 0x164274802d014a)) (q (w 0x6663378198818b 0x10d4002888d04d6 0x137c4a287190e92 0x17ac3a58a3d09ca) (w 0x19be02c85ed014a 0x19bc06782651571 0x218c02c85eb0e96 0x662132c02d018a))))) (q (q (q (q (w 0x143d6888d065e 0x1642f5874b0e32 0x33c5b48ab88333 0x1d2c132819901fe) (w 0x31443180590bd6 0x1b4444c40ff805a 0x265a0ccc7ad0f5e 0xafc09f827b023a)) (q (w 0x6043e987f715ae 0x2ae419b826590c6 0xc74446867b0332 0x26ec22286ed0902) (w 0x1d2c4c0843501fe 0x13342f587490e3e 0x218c22b805909d2 0x237c01680c501ba))) (q (q (w 0x164274802d014a 0xcd454487ac818b 0x17e431f87a50736 0x1eba07fc329004e) (w 0x16a430c419986c6 0xcbc64a85870cdf 0x9ac5858ca70c82 0x25544a28435087e)) (q (w 0x17b451e868f0e52 0x139c2cc88c684d7 0x2fc5a383668da3 0x33441b34729800e) (w 0x1ca406d8001004a 0x3ec38c88630da2 0x202605d88088e53 0x1fe441680eb0e85)))) (q (q (q (w 0x202406d801f0faa 0x11743948a03184a 0x1afc2f684cd1286 0x3ec00284e50d16) (w 0x1ca626b84e909be 0x2f4074800101b5 0x1104240849f0e52 0x26043a4843504d6)) (q (w 0x139426f84e9005a 0x198432b85ed147a 0x31407d8005111a 0x16405285eb0e96) (w 0x1fdc07882648003 0x195e197826590c6 0x1ca647c85991191 0x2fbc08480710df9))) (q (q (w 0x16643f748099846 0x2ec40480f10fea 0xcdc39483630c7e 0x117432b8c2504ca) (w 0x3ec0028435087a 0x1bf400c80ea84cb 0x195c66787ef1013 0x2fbc084807100ce)) (q (w 0x120413280dd1846 0x44dd84450dda 0x260421a843d111a 0x17ac3a489430e96) (w 0x16427484d7099a 0x31407d8005005a 0x2b0c078891c8003 0xdec02b810904cb)))))))) (q (q (q (q (q (q (q (w 0x195e2f587530d8e 0x195c45589b11975 0x3ec0028573076a 0x117401e83768caf) (w 0x1b1c3a4894306be 0xbe43fc403d8ea6 0xd8c3a180ed1366 0x2fbc3f7403b8076)) (q (w 0x3744d982f90fea 0x9fc4f7803b08ba 0x32ac01dc1811166 0x10fc32b8925007a) (w 0x17ac3a48943086a 0x139426f84e909ae 0x3ec002802d00b2 0x21ca1afc001018a))) (q (q (w 0x184c2c582d51866 0x11743a0891306da 0x195406d80bd017e 0x1a3c33f8c8f0316) (w 0x250c1b5832b065e 0x137c3a886df0e92 0x3ec002802d09ca 0x9c1948001018a)) (q (w 0x1d2c4c0835f0882 0x2fe21a80590bd6 0x9944d88ccf1845 0x135c21e80bf1956) (w 0x31407d805909d2 0x9fa05fc001005a 0x1fdc56b80db93de 0x9960c0886315fe)))) (q (q (q (w 0xcbc47e845d01ba 0x13343a4894306d6 0x1401684df09d2 0x110400080c501f6) (w 0x17ac3a5898106be 0x2fc063843500b2 0xe6c19a86d085ab 0x10d4431803b0c7e)) (q (w 0xb5465580fb000a 0x110401380bf018e 0x1d2c4c0843506be 0x135c2f587491286) (w 0x16427284df09d2 0x401680c501f6 0x99407887f68077 0x2fe197836b10c6))) (q (q (w 0x1fb2063c2f70815 0x1fbc5f780ed01e6 0x27bc0db80c70fea 0x604459827f0e7a) (w 0x111405f8cab04cb 0x260421a80010076 0x135c26685eb0e96 0x31407d805909d2)) (q (w 0x27bc5984001805a 0x20bc2ef894c8077 0x31617c89b2817f 0x23da16acad51201) (w 0x2eea19ac8c717de 0x1a5a1afc7cb1342 0x3a4171865b0dfe 0x1d2c57985ed154e))))) (q (q (q (q (w 0x10c18f895516aa 0x1d244a1843508b2 0xdb602c8a9f0bd6 0x62c2d785b90a59) (w 0x2dfc3a089d5044a 0x19f4369839708ea 0x18f4220865706f6 0x9432c865d0cc2)) (q (w 0x3a419880d50042 0x1d2c38c89811336 0x2d5401687530d8e 0xd74021831f12aa) (w 0x2a7c05e836d08b2 0x1d244a184350a3a 0x407d80590bd6 0x2f6c5694021814a))) (q (q (w 0x17e4134844105b2 0x8452682e50be6 0x1b1c4aa874b1302 0x1164021831f0ea6) (w 0x147454f80bd06da 0x17ac3a48943086a 0x29400080fb00b2 0x2a7c06e843d03e2)) (q (w 0xf32010c02d0002 0xc7c21a85ed0912 0x1c443186f88317 0x1fda1cbc10901de) (w 0x266c05d839710c6 0x2b4a1cbc0fb01ba 0x2bcc17280e5152a 0x7c4021831f072e)))) (q (q (q (w 0x11141dc8331065e 0x260421e80211376 0x10d422c89550e96 0x3742f587491286) (w 0x1640528001153e 0xd841b64021805a 0xd7c4d887291156 0xc7c06e899b01aa)) (q (w 0x250c21a84590086 0x2f407d85eb0e92 0x218c19a40d5953e 0x18fc0138c7a866b) (w 0xf6c19a83ad0736 0xb942ef85f30c3a 0x1c644c080d5149a 0x37401689550e96))) (q (q (w 0x10d422c8043063e 0x842f587491286 0x2940008a9f017a 0x37421e81f100b2) (w 0x3560168001153e 0xd7e18f84891199 0x2752132c26505a9 0x99417280e50c7e)) (q (w 0x255419a833706be 0x1164021831f01ba 0x7c41dc8943086a 0x10f406a89bb088a) (w 0x10d406e874b1302 0x454f85eb0e92 0x840168059014a 0xe6c0678c868043)))))) (q (q (q (q (q (w 0x17b451e836d0912 0x1d244a18459063e 0x10d422280bd0882 0x2a7c2f5874b1302) (w 0xa2c3d740cf80b2 0x250c21a845906ba 0x29400085eb0e92 0xf6c06740d58042)) (q (w 0x10d422c8955130e 0x1642f587491286 0x260428d83ac819f 0x1ebc3d68ad30e32) (w 0x237c14582e50266 0xb43aa866910c6 0x1164021831f12aa 0x110401087491286))) (q (q (w 0x260421a8445017a 0x16454f85eb0e96 0x4ce0528001019e 0x3f43c989b10f6d) (w 0x1114067813314ea 0x1d4c387874b1302 0x10d40008459153e 0x2942f587491286)) (q (w 0x1a5a067c02100b2 0x1aba07ec0bd087e 0x31342a085e90182 0xf6c07e89bb0912) (w 0x2a9c4c38a3d05c6 0x25545aa874b0bda 0x10d422c8043063e 0x2a7c2f587491286)))) (q (q (q (w 0x111a060c059014a 0x21cc1b0851b03ba 0x260421a886310ae 0x3343a489430e96) (w 0x3fa07ec043191a 0x29343d785f306c2 0x17ac3a489550516 0x3f207fc31f00b2)) (q (w 0x10c07f8027087e 0x2f44a1843508b2 0x1642f58749153e 0xb405e80270c76) (w 0x10c18f895516aa 0x1d244a1843508b2 0x1640528a9f0bd6 0x35406780c10042))) (q (q (w 0x237c01640bd8002 0x406a80c10042 0x15ca07ec0cf014a 0x3fe1b08a650be6) (w 0xcdc30f86670f59 0x27544d6863f0f6a 0xb943d587b70f5e 0xc7c4aa80fd0516)) (q (w 0x250c21a84590086 0x8454f85eb0e92 0x120400080d50182 0x29405e89bb0772) (w 0x1c9207ec0cf00b2 0xb407e80df01ca 0x3540608021153e 0x1e92060c0cf0002))))) (q (q (q (q (w 0x11641ab82fd0b96 0x17ac3a48943086a 0xa2c21e84f708d6 0xca405e89bb0182) (w 0x401080d5019e 0xf744204001814a 0x2f644f83748043 0x84236851107ea)) (q (w 0xdac01e82690f86 0x21843a986c7087a 0x21ac27284df099a 0x427487e709ae) (w 0x26042208481088a 0x10d402c85eb0e96 0x21942cc8cc68043 0x21ac42080a50042))) (q (q (w 0x86000805909ae 0x101c43a89631475 0x1d6405d88fd06f2 0x30943bd805700e2) (w 0x1d2c1358bcf0212 0x17ac3a986c70e92 0x139426f8861014a 0x219419786950652)) (q (w 0x3c426b886b17de 0x210402c84e90fce 0x1f0a060c0210002 0x1204078849f02b2) (w 0x101c62f8514819f 0x2ec47e837907ea 0x1dec02b80710eb2 0x21845e78109184a)))) (q (q (q (w 0x3c44358bef10ca 0x26ec24080cf10ee 0x17ac3a986c70182 0x135c26f84cd1082) (w 0x402c84e90fce 0x40528cc70042 0x1164000889a8043 0x17ac21a87491286)) (q (w 0x2ff443240c18042 0x2a7c06e88410182 0x328a010c0010042 0x331a060c4ef09e2) (w 0x605280010042 0x15c08480f10ff1 0xb441da8a0306f6 0x250c36384450016))) (q (q (w 0x1d243a9803d1302 0x421a85eb0e96 0x3ec02c84df09d2 0x245c4168ae48043) (w 0x5e43da40a59112 0x194311861f0f3e 0x194428987b706f6 0x2c319849b076a)) (q (w 0x32406b80d9186e 0x1b1c36f844501a2 0x1d4401e89811286 0x1b643a587490ea6) (w 0x413684350bd6 0x16426f84d7099a 0x10f41b5846d0902 0x10f40688c4e807b))))))) (q (q (q (q (q (q (w 0x86010803c80cb 0x2fca01ec35d0149 0x2022010c4350042 0x1fbc078810900e2) (w 0x33e6128599199e 0x63c57740d581ae 0x271a06fcce515ca 0x1334000843501aa)) (q (w 0x164010848109d2 0x1fd403e8c6e81fb 0x13a426b80fd118a 0x10d45f9802100b2) (w 0x3f614380008043 0x26cc06e819908b9 0x1e7c17987a314d6 0x1604005879901fa))) (q (q (w 0x250c22280d11422 0x17ac3a587491302 0x413684350936 0x8402c84df09d2) (w 0x187c032400b8902 0x1eba032c0d10f6a 0xed403285c10b42 0x35c3db8573077a)) (q (w 0x260436f844501a2 0x17ac36c874b0ea2 0x135c2668001086a 0x120402c84e509be) (w 0x1edc572879e80cb 0x8400580648267 0x10d40108cdb17e6 0xb402c84d70002)))) (q (q (q (w 0x863128a7a8017 0xea417b869303e5 0x19640787c514da 0x56617986251395) (w 0x56a032cad700ca 0xbcc0bcca6b0802 0x2b5c41b888f0fb6 0x77653584008333)) (q (w 0x63c0ee8c4b0fa9 0xbcc577815b0362 0xfd464f41dd95ae 0x7743148c9d0a2a) (w 0x1c7c14380650332 0x1d2c3a489811286 0x10d42fb849f0bd6 0x1204194800100b2))) (q (q (w 0x1960788bef087e 0x666312861f1121 0x14541fa88b906f1 0x223a0eec0f10332) (w 0x774493883715ca 0x88430c41dd807a 0x15242ef8041036a 0x117405285a1105e)) (q (w 0x2f540ee40a5807a 0x255405241dd899a 0x17ac3a489430e3e 0x10d403280fd03ba) (w 0x1a2c339848109ae 0x16427284df0772 0x196266800b063a 0x33a052c28710fd))))) (q (q (q (q (w 0x37a0eec481093e 0x1940ee82d501fa 0x13a426b84cd01e2 0x280c3fc406580b2) (w 0x1ffc56287f881bf 0x37c06e84570042 0x421a82870fd2 0x1c7c4a184e90fc6)) (q (w 0x1642f5874912aa 0x133424f87bb019e 0x33e02c848109d2 0x1d2406e894301bd) (w 0x1fa431185eb141e 0x20043f1843501fa 0x77602c84e9019e 0x264c5ee82870fd1))) (q (q (w 0x194067880103ba 0x135c26680010902 0x6ca032c05909d2 0x6f4320887f0a42) (w 0x1d044a28a3d0e3e 0xabc151874b0e92 0x26ec14f8271054e 0x10d42f68a930bd6)) (q (w 0x33e18e800100b2 0x3ac28a861f0e29 0x46c17b815a81d7 0x12ec57f87150752) (w 0x3c45f7832901d6 0x332441440eb984a 0xca4075818d1076 0x20dc276872e81d7)))) (q (q (q (w 0x3ae61280eb124e 0xea466481c1018d 0x1efc3ee87d30fb6 0x3ae038832901d6) (w 0x22a42038b491815 0x11741bc83f501d6 0x1c7c36388fd00ae 0x35c08480031286)) (q (w 0x26ec3a487530192 0x402c84350bd6 0xcc407880fb063a 0xcac1cd832f0656) (w 0x2fbc067831d099a 0x1394005806501e2 0x352075c05909be 0xb544dd80d7144a))) (q (q (w 0x3c45f780cf01d6 0x13a426b84cd0002 0x2c02c84e509be 0x147c45440cf80ca) (w 0x8445e87ef0ffe 0x1fa44c08a3d0b32 0x1d2406480d90e82 0x9c415387bb0e96)) (q (w 0x2a4c15885eb1376 0x402c84350bda 0x2ad406f40d58fc6 0x187c3ff40df81ba) (w 0x1dcc1fa84070a2a 0xe6402b807706f2 0x35c08486c711fa 0x17ac4dd87530192)))))) (q (q (q (q (q (w 0x37c400831d0002 0x33c06a85990fde 0x13a4266843500ca 0x2c18e805909be) (w 0x1fd407883de80cb 0x16426b84e900ca 0x23f4133818a80cb 0x282a067c32f063a)) (q (w 0x5e206ac62504be 0x1e4c3cf82f315ae 0x37455c80df8f32 0xcc4067828708ba) (w 0x17b451e84df099a 0x10d44c08ae91286 0xa2400040eb863a 0x1ebc2ec83108237))) (q (q (w 0x3543da8a85053e 0x1e643cf82f30f26 0x28f44a284d70236 0x1d2c4c08ae90bda) (w 0x10d400080590bd6 0x5e6144874681ab 0x3f406a833b003e 0x19fc35a80f701ea)) (q (w 0x137c27285ed147a 0x1d2c3a480eb063a 0x35602c80010bd6 0x37a075c5a90b85) (w 0x2ba426680d50512 0x1d2c14384351302 0x400580650bd6 0x354144879481ab)))) (q (q (q (w 0x402c806509d2 0x403284d719b6 0x6cc3bb40d580b2 0x843a087b50a42) (w 0x1e7c13882a301b2 0x2fb43cc87ab0f26 0x2a4c4dd8641160e 0x135c13680d50512)) (q (w 0x2c18e84e509be 0x28f44a285f700ca 0x2ba43a4871f0bda 0x1642f5874b1302) (w 0x4ca005c4350002 0x37e3d580d58f32 0x46c3d580d50f29 0x16427484d701fa))) (q (q (w 0x2e016800b00ca 0x32406c86350dfd 0x30a032c4450882 0x2fbc37e87cb0242) (w 0x26cc611818f03e6 0x2a3a06ac9a7050a 0x1ed44d98a6b0c4a 0x3543cc87ab0f26)) (q (w 0x18fc2c2801f026a 0xabc07080e50bfa 0x1a0c1758c8b03ea 0x1a9c1498367050e) (w 0x1a3c1cd80cf0d82 0x122437f84910d16 0x251406e82df087a 0xd5c57485ed147a))))) (q (q (q (q (w 0xf6c0328329044a 0x11640218955130e 0x10d436c89811286 0x32406c8c2680cb) (w 0x2a4c2218bed16ca 0x261c021822500ca 0x25144a1895508b2 0x2a7c3a587491302)) (q (w 0x17b455385eb0db2 0x2c0008059086a 0x2224354891680cb 0x352067c18f0faa) (w 0x1a040fa80cf06ba 0x35616f82e9050a 0x2b5443f85a116b1 0xeb41a7837b06ce))) (q (q (w 0x27542ef83b1076a 0x1c406a861d0c36 0xe54143810900ae 0x18fc4d586bf0df6) (w 0x3234319862f0c6a 0x3641ab804317de 0x111422c80c901ae 0x1c644a189550d8e)) (q (w 0x1d243a980dd1302 0x10f42f58a9f0e96 0x2c0008059086a 0x13dc07d800500ca) (w 0x339440c8a0e81ab 0x46e27b8bef15aa 0x48643f887d111d 0x354099c00b05f5)))) (q (q (q (w 0x1e643548cde81ab 0x11140688a110f6e 0x10d42f5874b1302 0x354032800104da) (w 0x1e64354879e826b 0x9b40688a110f6e 0x266c31f848e8317 0x34406480d90086)) (q (w 0x2554387844508b2 0x1d243a989811286 0x17ac36c8a9f0e96 0x2c0008059086a) (w 0x36409a8cda81b3 0x2db206ac00101aa 0xc7425280cf0be6 0xf43f440d989ee))) (q (q (w 0xf43118a0e807b 0x20b406c8a9501ca 0xcc4197835d122e 0xf602180dd063a) (w 0x2b5408d862319c9 0xa1c01e80d989ee 0x26044a1895508b2 0x2a7c3a5874901ba)) (q (w 0x402c84350bd6 0xf606a80650016 0x46e3a786a90fb5 0x4d643f8bf9111d) (w 0x2224311882d141d 0x116406e835d122e 0x8b420e41b3886a 0x130c59482c30306))))))))) (q (q (q (q (q (q (q (q (w 0x1fa441584ef09e2 0x21fc07081990ace 0x203c3cf888f0f8a 0x66453d41839122) (w 0x6663ee883b124e 0x188c08d8bb30f7d 0x208dc1830332 0x7d434241839966)) (q (w 0x27540f985a90bea 0xbb4178861d0c36 0x60c142882d05be 0x10f408d80ff019e) (w 0xee418e848100b2 0x255454f80dd09ee 0x17ac3a4894308b2 0xd8437140cf886a))) (q (q (w 0x14343d780e50b1a 0x188c12f85670f2a 0x1edc3da87a501be 0x37e02184f7063a) (w 0x540c78aef19a5 0x32cc14480de81ff 0x1eba06fc43508b2 0x79435382eb01c2)) (q (w 0x187410e81fb0bea 0xf6c4a985c50c2e 0x37c4908c4d07a6 0x3f40d980cf0916) (w 0x255436f84590086 0x1d4406e89430e3e 0x10d42f58a9f0e92 0x194005800100b2)))) (q (q (q (w 0xf406a83b9063a 0x6c436787ae807b 0x30e40d781d2819f 0x1f2c3108bb681bf) (w 0x3f643f88d1119e 0x1eba08dc03d0265 0xd7447c848312d6 0xcc421a84590a3a)) (q (w 0xc4a099c3b9063a 0x23fc0ccc25f0c42 0x23e44d98921059a 0x221407087f505e6) (w 0x3743d588251202 0x1e643a787b48367 0x32cc14487b703bb 0x408d8065050e))) (q (q (w 0xc44166862683e3 0xb7c11e89b3062e 0xf4c1ed861d0b8a 0x60c4908c4d105a) (w 0x6cc24181f10b6e 0xee418e8065050e 0x1d4436f89550e3e 0x10d422c804301ba)) (q (w 0x1d244a18133126a 0xf408d80010bd6 0xf602c800b01aa 0x3560da86750d99) (w 0x27542f181490d91 0xcac28e83230bf2 0xc4aa80c90882 0x110c4a184590086))))) (q (q (q (q (w 0xa1c06c40c9886a 0x116402182d10192 0x2a7c3a480dd1286 0x19400580590bd6) (w 0x27142218289000a 0xbec000803d086a 0xa1c0c540d98016 0x3024490840c8237)) (q (w 0x13fc0b683d30766 0x32408d87ab0a02 0xc16886c30db6 0x1c3c22084590086) (w 0x26044a1871f12aa 0x1d2c3a4875301ba 0x1642f58a9f1376 0xa2400280650016))) (q (q (w 0x36421a8001007a 0xed41ba4001805a 0x1c7c41789108007 0x15bc2b685eb0e92) (w 0xcdc31d400b8002 0x1bd448380bb0a4e 0x17f414f89311662 0x15bc0f185710ad6)) (q (w 0x244201ec871115a 0x10c433b81b50a8a 0x1c7c2b7856d03be 0x11741b1891080b3) (w 0x1664a1805901c6 0x247c572828b1115 0x1ec402c8007007a 0x23ec3fd8a6718a6)))) (q (q (q (w 0x186426b84e905be 0x25142f489550c2e 0x17ac3a587490e32 0x15b42b88831086a) (w 0x2c46588550ade 0x1e00089230002 0x6440d18a8d120d 0x1fec2748922807b)) (q (w 0x135c491405998a6 0x16414487b080cb 0x1c42a806511f6 0x1e000800b1196) (w 0x15b400386171245 0x15c42f5874912aa 0x92453540018002 0x1802003c5f114f2))) (q (q (w 0x2e574849f0562 0xe202cca1906ed 0x1c342e24065879e 0x16c63889d28177) (w 0x36610086a08193 0x124c5ca411b844a 0x2bca099c43514ea 0xda41c641838de2)) (q (w 0x6ce4af8a848317 0xad20efc07b19a9 0x78e16389311346 0x14620f8c17f183d) (w 0x168453e421d885a 0x16342b18536845b 0x99e1d084f484cb 0x109c287835507da)))))) (q (q (q (q (q (w 0x9a630f8bf910fa 0x2fe413484b706a9 0x76c113803a84d3 0x1f42b2803b83ae) (w 0x19c38a41d78346 0xafc13d422780e2 0x211c55f860884d7 0x68c4db803a84e3)) (q (w 0x3ae59e80ea8077 0x316a095c1690255 0x136409542938afe 0x1f0c167885e8257) (w 0xad63fe880e854f 0x328a15fc1a304c9 0xda2168c4ab096e 0xb561c7839307ca))) (q (q (w 0x276a17dc35d0f79 0x14e218ec4e506c2 0xc8e2b281a50692 0x1960d2834900ca) (w 0x2f42198c17f0819 0x3dc38a433589b2 0x54c09f433781ea 0xfc41c541538f46)) (q (w 0xd5614f8b148677 0xd7449685df0ddd 0x270c5fc435f8e46 0x14621b3c42710fa) (w 0x3cc37e436d8842 0x19d4531438b81da 0x6340c781d2872b 0xe6620a85b4872f)))) (q (q (q (w 0xeb61b183611861 0xec64d3830d148d 0x26b21dac25d144d 0x182c18943bd85ca) (w 0x12721e6c25f0b2a 0x2ee20482450176 0x1f7a1afc5a106bd 0x99441b43cf81ae)) (q (w 0x8dc1664265831a 0xfd418c83170bb6 0x37449043dd89fe 0x250c38f895508b6) (w 0x26dc32981d887bf 0x20b4335885287db 0x206403e89b687e3 0x308a206c7990803))) (q (q (w 0x5b44bb441d81da 0x1fe43c489430812 0x374078825d126a 0x1d0c0d2812903b6) (w 0x241426b83b1083a 0x2a5c47c891900fa 0x10f43d788c9122a 0x1884000802d0a96)) (q (w 0x18845d183f10c46 0x15a21f8c00107e2 0x2142218c71f12aa 0x19aa21fc859155a) (w 0x42a5843f081a 0x208c04b8c7c887f 0x14045f4814b07a2 0x19a44c0870709a6))))) (q (q (q (q (w 0x1bac4a1816d0026 0x1e3408a81230de6 0x22c329813f126a 0x76c302859701ba) (w 0x69419181290072 0x1074397801f0692 0x6f43ff88150fb6 0x75c26b88750762)) (q (w 0x20dc48588ff00fa 0x246c46788590f6a 0x10fc310862316ae 0x42a585530a9e) (w 0x142fb8435087a 0x3c456c403987e2 0x48e0db83ec812f 0x8cc2ea414b80fa))) (q (q (w 0xb342c681d787da 0x3f43e9865300fa 0x17dc3e087db0f7e 0xf7207ec2cf057a) (w 0x135c249864f1306 0xf76000854b086a 0x21244288c35109d 0x17542c688f6883b)) (q (w 0x1f41f68233141a 0xf74335841c87db 0xf76000854b04a2 0x52e467814b10b1) (w 0x152c15e82cd07ba 0x100440343dd8002 0x77407e83dd0803 0x153c2a9854b0072)))) (q (q (q (w 0x21a0eec3f10002 0x232c3f781390112 0x1dc03e81cf0f02 0x19944a1892f0246) (w 0x124c32786e70dba 0x35c000854b086a 0xfb446940878432 0x94442e850b010e)) (q (w 0x52c000854f0a96 0xb3c15e829f059a 0x100400085530a96 0x140ee87b901fa) (w 0x153c2a9854b0072 0x75a043c3f10002 0x258c03e82cd0ca6 0x1e74405884110ea))) (q (q (w 0xaf42fb808710ca 0x154c2a580390592 0x21e1f880010a9e 0x20dc03e81230599) (w 0x188446788590f6a 0x42a58553010e 0xe61f88039057a 0xfc401c85570001)) (q (w 0x21e1fc860a8073 0x21d2044c25f0626 0x3f61448841133e 0x1bf203fc04900fd) (w 0x48e00d8013002e 0x242a044c0890059 0x22442c8b31152e 0xe5a07ec0fd0002))))))) (q (q (q (q (q (q (w 0x201c41b813984be 0x3f6000854b01fa 0x42a9828910dd 0x214c59889048297) (w 0x42ac85530296 0x2b943fb40fd81fa 0xa24405414b91ee 0x75e2a78918839f)) (q (w 0x37a07ec0fd0071 0x154c43740df836e 0xaf614481dd90ea 0xb243a783138002) (w 0xe407e82c9039e 0x1884189803881fb 0x2a5c000403981fa 0x24120e7c0fd0c42))) (q (q (w 0x2cc4189c90b0aa6 0x401c81cf0d3a 0xe416480fd0c42 0x3f62a788888073) (w 0x2ab444341cf8002 0xe5e01c888f039e 0xe5c1eec5531111 0x22221cbc0390002)) (q (w 0xe40e743ed8aae 0x9340db81ba839f 0x174a161c2c305ae 0x21fc09084271382) (w 0x9842ee42d78b6e 0x5d427f877d07ea 0x124c4c08b970e12 0xb5c44284d70c9e)))) (q (q (q (w 0xb0c3e281ed01ae 0x203c21a858d0646 0x221c1cb885f0a96 0x210c3cf807d039e) (w 0x7b601c887f0002 0x7b416bc3dd111d 0x217c14480390002 0x41f688930072)) (q (w 0x68c29b41ed8072 0x73c443858d1086 0x7b401c80010a96 0x7b601c800105ae) (w 0x1fa40f980090649 0xb7c0a389b3134e 0x24d4280853f0c3a 0x250c4aa870913fa))) (q (q (w 0xca422086dd1302 0x135c000880f086a 0x42a585350efe 0x240cf89c88013) (w 0x152c03e860f0902 0x16dc5ab8c150002 0x21fc19185f703da 0x222442188870b1a)) (q (w 0x2c82004c039039e 0x10ac05c838d0422 0xd5c0ba877d04c2 0x35c2498a39172e) (w 0x1f400482c30f8a 0x21fc19182890f3e 0x42a5880f086a 0x73c443858d10be))))) (q (q (q (q (w 0x16dc5ab8c1509ae 0xe442185f703da 0xb5c01c800107da 0x221a004c0390002) (w 0xe400080fd81fa 0xe4421800910c6 0x144c53f80c08013 0xce201cc53105a2)) (q (w 0x156c51740c18772 0x7b621c8bd8839f 0x192108c00505b1 0x119c1b3406580ea) (w 0xb6657e8a528587 0xeb2149c56b0525 0x18841e64339863e 0x52e414814a86cf))) (q (q (w 0xd7a1cbc5550e45 0x58c0a6435f8aaa 0x58e546857c829b 0x20d2134c46704d1) (w 0x38409543ad8aa2 0xf362ac8b3e8257 0xf7647c81330fa9 0xfb620885b30bb5)) (q (w 0x24121dec4e90779 0x14041ae87091972 0x5dc249843512e2 0x1f4c2a8800087e3) (w 0xfc626b83f10faa 0xfe63d780cd0fa9 0x27bc66e81b703b1 0x502200c27f0582)))) (q (q (q (w 0x13bc289441d927a 0x75c487443f8956 0x21b42a7886e83af 0x23e2223c287088b) (w 0xa1c00444579332 0x24223800088bb 0x11b629f845888d7 0xa2c3ce8a831845)) (q (w 0x21941918009087a 0x1174000886f0aae 0x120e016846b0b1a 0x331a245c0f70e2d) (w 0x2f2416883ef10fa 0x155c43284270ba6 0x120c30f845d10de 0x42a5846b0b1a))) (q (q (w 0x1eba168c02d0012 0x21f7c7ad0a9e 0x153c3e9445d83ae 0x2409989b107ba) (w 0x21ca099c00108ae 0xfbc1fc80cd0a9e 0xf761c58c22819b 0x10041f880cd00fa)) (q (w 0x4cc45989b10302 0x242a5843d0bee 0x115c22e82d1005a 0xb4401682bf0002) (w 0x4ce4f7860c819b 0xfc6414854f1059 0x41fcc28b07dd 0x15741c5446b8012)))))) (q (q (q (q (q (w 0x3cc07886f904d2 0x153c464426981da 0x155c48244838aba 0x2fbc247c483118e) (w 0x10f423588b304d2 0x334168802d0002 0x33601682d1057e 0x334134ca970625)) (q (w 0x156441442d18002 0xa1c0ee4313906e 0x11ae00480cd0002 0x233a24ec1a30a75) (w 0x1eba252c7b500fa 0x12942a988c900fa 0x152c004803b0516 0x2e8c23582d1005a))) (q (q (w 0x2322004c0cd0002 0x1ee2066c8cf0aa6 0x187c48142d189ae 0x12ae171866e88d7) (w 0x2da25bc08b0281 0x12ee050815f07ce 0x74c61c820f035d 0x8a611481f2841f)) (q (w 0x130e12f83670bb9 0x137c21c85f308f1 0x10e40e786cc88f3 0xb6a0e7c45b1146) (w 0x1d8216dca4d09d2 0x1e5c53b44d38966 0x1e5421f81890a32 0xe74133443f8966)))) (q (q (q (w 0x5c00d832484cf 0xd361a6834b075e 0x1162276cb8f089d 0xcf218fc31f0642) (w 0x37456844ef8d6a 0x142e1d9837689e3 0x2ca28eccc510bd 0xd461a880350062)) (q (w 0x137c290c43908b5 0x18d407388a28a4f 0x3c416d87f481cf 0x13a43f4452d81ba) (w 0x14c62668bdd1126 0x6c1d7832516f9 0x1e8421080170026 0x118c25985190312))) (q (q (w 0x1a145bc43af8c3e 0x103620688068a83 0x15462bb8329169d 0x130a2b4c07d13a1) (w 0x2aa2261c5670822 0x11fc0af456f8bca 0x57e04f84bb02ae 0xbda23fc4c11765)) (q (w 0x209433542d385a6 0x15c6166860c8977 0x30ba2b9c28710d5 0x1e92256c4ad097a) (w 0x6ea25ec7af075a 0x26cc2b380f900fe 0x205c30580df036e 0x1fe0f3825f15ca))))) (q (q (q (q (w 0x336207cc18d16a1 0x2b8c66541bb8512 0x32ca2bec4b31126 0x112a2c0c85f075e) (w 0x22cc593458b88c2 0x2f1a2cac4b30742 0x16042ca8b290b26 0x2cdc09e45938966)) (q (w 0x118c138413d889e 0x118c0c442718966 0x3365d180cc8313 0x143a2cac9a510f1) (w 0x129a287c4610836 0x59c3c9452f8a5e 0x112a2cbc50117e2 0x5c43dd459988ca))) (q (q (w 0x119429680368b53 0x1e4c0ba876e806f 0xa9e32182a68b67 0x26b4532829505d5) (w 0x172e0788aee852b 0x174e53285e107bd 0xd7e1cb85e106bd 0x202a1cbc345187d)) (q (w 0x11544c4425b84b6 0x250c2d087bd07be 0x2f321efc9550e3e 0x85616784c1042a) (w 0xa540da86770d55 0x26b45d583630442 0x8862d087bd0d9e 0x39645180e501cd)))) (q (q (q (w 0x39e44382150fa5 0x259214ac2150fbd 0x113a22ac5a306c2 0x2e6c04f808f06a2) (w 0x200c3c884c119c2 0x13b2047c7df107e 0x1e4404784250832 0x9dc281817f0b32)) (q (w 0x4f21a8c7df0982 0x200c1d0811f0b32 0x1f7c260827706a2 0x185c11285ae823f) (w 0x9de2f08939027b 0x117a1a8c62f0d69 0x24b41ae85e50fb2 0x133c24385008833))) (q (q (w 0x63c2b48818884b 0x1d7c12e81d089db 0x20dc40c840900fa 0x4400a818d031e) (w 0x121c1fd45af8032 0xc422ecc5030a02 0xba430e45e9859a 0xc5c11a82cc8beb)) (q (w 0x97403b80b70632 0x1dc0af85e8846b 0x3c4179815f84ba 0x17e63ff878d0bd3) (w 0x1f6c41b816702ea 0xf7c3fc460189ee 0x3fc0af46058fee 0x2bbc0d884310f12)))))))) (q (q (q (q (q (w 0x5d430280f105e6 0x23a302c4f702ce 0x5dc0bf811f07ea 0x1acc0f0408f9126) (w 0x24b420c84390ce6 0x31b208fc71f1286 0x71449687650362 0x7864aa89431112)) (q (w 0x10e433a8c770d99 0x250c49684190bc2 0x18364aa8b530e3e 0x1fe40788bcf0f11) (w 0x14ac21c8c0e8c27 0xca428d845912ca 0xe441c9888906ae 0x21fc4c2807d0ace))) (q (q (w 0x1c6407d8005110e 0x1d2438f89430e96 0x1c3c28183f517d2 0x25544d582870ea6) (w 0x159c20043918e92 0x203c43f885f00fa 0x18be5ff887e8c2f 0x1e02319c5990fdd)) (q (w 0x11945dd463b979e 0x190e078863b0c7b 0x223c44483df1125 0x233a328c749110e) (w 0x20cc08746558b32 0x3c45e7465788a2 0x196e3c087ef0cb3 0xd640e7465d8b32)))) (q (q (q (w 0x4a451b8712839f 0x1fa43e28c2501e2 0x1dc432c87ba8ccb 0x19de3108bde8ce7) (w 0x28fc0c280a10b69 0x11fa050c5d700ee 0x17dc3ed888f16ae 0x28cc094872e830b)) (q (w 0x1304167815301de 0x54e13287db0ffe 0x223a23fc6210cd5 0x78444945d78c02) (w 0x18341fe88388cfb 0x130448a874906ba 0xd7c3ea4185830a 0x182a34ac7df0d27))) (q (q (w 0x9740468311105a 0x1fe234bc16d0f12 0xd1460341bd837a 0x163433b887f130a) (w 0x15941c9469d8ac6 0x1a861a2846500fa 0x1bf2354c64d0f95 0x28cc40c84770122)) (q (w 0xe5c0778141027e 0x24631986a9059e 0x13fc3e583f50d41 0x11ca077c4810982) (w 0x1a8420f84a70826 0x1f2c3b8834508ca 0x4245e1838a827f 0x1a741e3878100ee))))) (q (q (q (q (w 0xf1e1fa86a10012 0x20643f785e90f01 0x120427f83f50d42 0x13dc0b381750cba) (w 0x22c1c544778c5e 0xe5c31d81410f02 0x2440b6813f059e 0x246317847701de)) (q (w 0x6340c78c2b0ebd 0x1d3c00c8011002a 0x4fe20280ef84be 0x9dc015837308b1) (w 0xccc0cb80d3010a 0x39405c8b570832 0x97411a867b0e56 0xe6c34586cd00ee))) (q (q (w 0x21d441b891b0f1a 0x17dc093813f1216 0x250c07d800509ee 0xfdc1fa89550e3e) (w 0x1d2c243867d080a 0xae01685eb0e92 0x222409f82150fb5 0x1d2400485f7023e)) (q (w 0x17e2042c02d0bd6 0x101427b813f106e 0x19ec20c888881a7 0xac069888b0736) (w 0x2fa41fb8085090e 0x1c7c38785030a02 0x284c3a487531286 0x3ec002802d0bd6)))) (q (q (w 0x21e4306886e8057 0x177c5268918810b 0x106448283330a56 0xe6c366867b01ca) (w 0x64407d8005007a 0x255404282810e9a 0x1401689430e3e 0x2fa4015828701f6)) (q (w 0xf61c3850307ee 0x47c526885710f1 0xe1c00485f712aa 0xa1c01e848708ea) (w 0xf628085030056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,99135754550044025355288644),(2,548888),(3,1153027618821652637),(4,16979255381),(5,37783433354946641343717405),(9,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1085491218207752349),(21,344403642642401681792790389603907899228192),(22,168),(27,4259907877084838530895872374890376583166222401),(28,633901772974213047245461512244),(29,9335097462316812542088),(30,3925275558584032074592079206375715532951519263),(35,314470925933311835585707712529),(40,999905231423922329),(42,84122707042437),(44,812158791918094542103326015496),(50,9298240002967754580101),(63,42041723991981111645895754417427464344),(64,1711489367120257146),(65,13134590746619634556964),(67,9334921801040624165026),(68,77380587593311189900632226),(71,263420783768515111769059320600945964007169409102913566),(72,479159614105247267296641148548722066980897),(75,1153027619224281241),(80,4888645092303967447570649074311313),(82,109964048269365),(86,124825649627337670324174870),(87,4685981954811332124701),(90,7121289985950399873183),(93,34156213156237184156049425),(94,6653125580418961248447455465865268),(95,63477898215838766420811390550945636414),(96,3431418694817707868166),(98,96218610131094),(99,774710406245769369),(100,180759194708965270428504367108),(102,16107765865),(103,13208620941484076343320),(106,262470492037476332792386478086),(108,269902967459890680502558244892),(109,139100369043618),(111,70126110063690805383889065),(114,983027757818548728225922801668),(115,76473413554718495625183260),(117,945897415875457571913424764975),(119,9335137974921444139024),(124,139101174407331),(126,125357211328576),(127,106113812054046),(129,58492684702407144246499531251719020567),(139,3121256),(141,2251617368972795316747496375877660),(144,557132866590802964610403598400),(145,981897982156275784),(147,8265100717857529208985),(148,92919001432197),(149,3579082729299630088217),(153,9445872497403442348194),(154,557132262127893157295816245312),(155,1153054008711487650),(156,1085495066498506915),(158,7748786679091591283086777245089855),(165,76472970675210550382428190),(166,389300641935232441916208542080267184160785),(168,851250156950847580),(169,42041703712043761295287695438095040540),(172,1085491218207809695),(175,42041379104351467831075510937420218513),(177,484580867950477526198262923972349360717860),(188,684627416702812213),(192,1482915),(193,38388006850641155940950047),(194,282128004715179870274404878147233211383837028073865244),(195,1135039063399309484),(196,9445746396616023728281),(197,70125372311035192617795718),(204,9335137974922853712041),(206,8560081978854747472005),(211,4686035998005518393373),(213,13208337187768711503919),(214,995352698763853856),(215,1026919682631049348),(217,13614260143428863828028),(218,161631296610310),(221,12886376473),(222,7121289982100833615902),(226,124825428261900238379884582),(227,1031432078687019175),(229,123708548259975),(230,11140587543),(231,3969998170393894388983600433295618092654837764),(235,15301853289),(238,131953475788852),(239,1085478022457639057),(240,1022596505575007030033420722240),(241,7121258456904046469277),(242,1769972931565568044),(245,111225344837124888237309997),(246,1540281106178498585),(247,107598235323379625314820132),(248,12986944727637813633041),(249,102266259734690),(251,114861087508177387602190381),(254,13134550210374361653293),(259,4686036001307006525513),(260,6678284360167790911561),(261,1135012672032907420),(263,71637415128336662732808358),(264,15717068780757343856017412),(266,9335133490566223372445),(269,13577312602188096593959),(270,9445818456959310561425),(271,13208337187768912715823),(272,520010946544903902532153505409177292898329),(275,9297920205609078169724),(276,860289795288826018),(278,108203546882508916916019270),(280,756691608481308705),(284,711625922239496224),(288,1248986025796747394734326425294449235749904430),(296,1085473625552068770),(297,8892344059559182409885),(300,12885934133),(301,12617801780),(306,1139536611148849264),(307,14966956190),(308,16107995241),(309,815247201072857245),(312,77380587588826834210037913),(329,309519165997544756919495245870),(330,76473413554718501866815516),(334,477901681024119832446497931414),(339,1139514613868953628),(346,99516742074432),(347,9445818456959310536905),(350,131953475788825),(351,1139543212245295273),(353,9445818456958035107993),(357,139100368142364),(358,1139516821281816738),(360,684600476050317336),(361,633901773564526866505185640607),(362,8560262138234817020038),(363,131954281095232),(364,1139510222869749824),(365,115465033918148489311936534),(375,869299742987010207),(378,4706043976286440924873786215661721),(379,105014904504479),(381,108203546837467422882717769),(384,38388006895679902000398401),(388,1711437685778645052),(393,131956697489513),(397,80273342496835),(398,314470019275912684101796749334),(399,188022797295683),(401,1062975419631083653),(402,887298196832829572),(403,896305396087570564),(406,7221409360123449572328093277298720),(408,6815166954715201037145109479039009),(410,12986944727638753157151),(411,1134994527406293116),(412,262474421489161483201370275844),(413,65289669037080275546398856),(414,11953940565911115702276),(422,1031444175731146949),(423,954875284611965060),(424,1463706163987136516),(425,981901280825409620),(426,106114683756605),(431,4685981958111276752969),(434,12027664488512367419431),(435,76473450488728050480783522),(436,13826056326),(438,9445818456959310561485),(439,118757524643973),(451,3375208),(453,900804048248143944),(456,18933216330255018940317695429369605331485946070898407268155423),(458,89162190343223924555874370),(459,1031445275242733721),(460,1085498916937015470),(461,15053020595190753755202),(463,923326993851793540),(465,8296352310013454361379438493581316),(466,932334193106534532),(468,1085493417432424617),(469,986377388634980484),(470,13208364209366677250121),(471,1139543211977121945),(472,9482671395114474217607),(474,869298093518217361),(478,115457101755155196991250463),(481,1044961021658767556),(482,1026939476592099460),(483,344403808938026594584661058765188065984576),(486,815220259614924892),(487,702630816807034901),(494,67707668218719331108814920),(495,1022576860013929463194206322775),(496,68629144009654251201440942259461283910),(497,15237582624165011775561),(502,77380144830928721678827695),(503,125354526973976),(504,15302156393),(508,125354526974017),(509,123314603042287727034376258),(512,76473450466203453999038600),(517,104464746012825),(518,127554288156696),(524,886468442133063273955830980681),(526,8117454704924431720592),(530,12986944727088997072925),(536,124826276857169123925016614),(537,7859218307238809895077),(543,633901772974213053840651173912),(546,125356406022196),(547,125356406022209),(554,108203030288100962368938063),(555,125359358812256),(558,125352781996117),(565,1157564208629399648),(566,103367253227169749989515346),(569,981897982155915292),(572,15495837029652341907482),(575,1139543209829277858),(577,13422633061),(581,716155363678781566),(583,15302459497),(590,1044961020786155689),(594,8855198339041673674776),(595,1139531116745236676),(597,14093884496544566616111),(598,9335061429123894853728),(603,990895282651799685),(604,7416383844085530919065),(605,9445872499603270869088),(606,108206240237746418235400216),(609,5192923329040124520107159407894690),(611,1135030266232471708),(612,981897982155816976),(613,27649679433),(617,1139536614907355337),(627,1008899231975211060),(630,8892199931175758929992),(631,14315123807345938309124),(632,4228177943),(633,14093884498192559104071),(643,468427693869367328),(644,115465033918169381509677135),(645,99135754496000829826842632),(646,77380144848956865694474416),(647,77379554490089514330595529),(654,105565197107252),(656,1540282755714834454),(657,9445818464107209556049),(659,1540300897656692758),(662,7748727287287300584275039063040065),(663,633901773269419509667948331221),(664,626465670073295998809543467072),(672,277332120402588641210264829996),(680,13135149241901763059813),(692,8892235973167320187033),(695,107602515472418330764795940),(696,9445872497404247654562),(697,123157382692929),(698,574467049787510328196177469576),(702,1139534415078621310),(704,76473450434695850337140800),(707,13429734148748914294828),(708,13429788193594314162220),(709,123709823819977),(713,42041723991981112383882624701560070208),(714,9445872497404247261236),(715,871556941372119783321576857631),(716,120960574890137),(717,1135039063399170220),(718,1135037413527748780),(723,113945944521174806136946767),(724,5829873742162616893465),(727,594269555763512605581498785864),(728,13503584177088541343790),(729,5756068777312087449624),(730,16040706222),(741,106114013454489),(745,1022653929551479262814497652823),(747,5132043892025601551772008315355169),(748,8276094662233603991441753449431069),(759,126035128804232467466305562),(760,1153027620096778402),(762,14093884489946221633567),(768,5132043899279636098339039689318433),(770,309066402760631381076871412478769767626623072740843549),(771,14020088513049668321325),(773,106115691282594),(774,68623971405938607291108791166635155522),(776,77380144799411771899814089),(777,761192456510488592),(778,314474553079800153585719410768),(779,626470504743345117265698226228),(790,1139516270988230684),(791,7859177759447724916800),(792,1135013221788254238),(794,1787965337157812228),(795,314474552673922235021151223861),(796,1751958533056086060),(798,959377232891158678),(799,1842008532686258180),(800,1711437685778645084),(801,7859074171158737256464),(802,14093884491595489370191),(803,11400650838089163833364),(804,12618144960200965808201),(805,633901471333153050184327233708),(806,125908377215129),(807,12544222866021097578525),(808,933479333582933650945346297920),(809,869296994543542434),(810,8855428064406863216712),(811,66498890031600238475673732),(812,92919404109969),(813,7379458821938317869072),(815,13171484234767120597040),(816,3350807),(817,3547417),(818,7084310916758428172316),(819,1153060609002873052),(820,3547423),(821,1153060605781156002),(822,3252517),(823,14093884496544566591535),(824,3186983),(825,6235702142570351263760),(826,3252519),(827,76473450484245892672528553),(829,3350823),(830,124828674893360810888339520),(831,14352044320389790793794),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(837,14499618272979467206722),(838,14794766178158820032578),(839,14942340130748496445506),(840,1139527817472057497),(841,47152792946923700818092060),(842,5755893109438158544924),(843,3914970570042452486226038061539359),(847,3350841),(848,8449568166842304110745),(849,1612345298226036774),(850,5192893613643810465444967877189801),(856,3547457),(859,3252549),(860,1008893737839919200),(861,2990405),(862,8781442908838572581009),(864,3252551),(866,38388006895683748747452445),(867,3514697),(869,8597088060841141239860),(870,14610298737421724516418),(874,3318097),(875,995352698763739168),(879,3481969),(880,4612122917624860639254),(882,14020088513050473570349),(884,13208364209916567396390),(891,92368775725188),(892,1026900988382969956),(894,900800198816596040),(897,5866749245605119295512),(898,954843394345042004),(903,3514721),(904,6494042135699504857224),(905,864771401797632064),(906,1134987379439861884),(907,80273342496894),(908,3416421),(909,37783433336941040001228877),(910,468429893160960036),(911,3383655),(919,1080944183911415920),(920,80273342496854),(923,314474553079809160784370073648),(925,38387896215219308503482400),(926,1482925),(927,1153027620231045287),(928,1860053722890649650),(929,80273342496870),(930,7674552683927042113669),(931,684627416702812184),(935,139104395731106),(939,1008886589873487968),(940,810728206269186100),(942,123155503644737),(943,657604719426961424),(944,1031448024491663561),(945,38388006967746293205024816),(946,463922444504735766),(954,3006791),(959,864775251229179968),(965,1139534415548391612),(976,139102919524565),(985,1711436585125773371),(990,13208440776058035019846),(996,125356473647241),(1004,108209708009455645025157143),(1008,7969952817076222886035),(1014,711649014467035166),(1026,1878069770868924493),(1030,9445777906967457898660),(1032,15385071003414905503780),(1033,8818588621107931717828),(1034,29319919496391666742583325),(1037,563012082607079492),(1039,111230030337156604477898832),(1043,12618036865012607426579),(1047,108202919607636519910301769),(1049,887298197302730884),(1052,113949376025395132522635334),(1054,1026940575633997924),(1058,106115020210338),(1059,9445872508401713119436),(1073,15369412777),(1086,8892344063958369771673),(1099,484579372508127609298420768501293839138852),(1100,108209708009455645226483718),(1103,900818887359651892),(1107,1080962875139153972),(1111,14020088513049668362285),(1112,574469467638996422422275620996),(1113,12148088965),(1115,125357748371561),(1117,1026930676807311390),(1119,1026937276695650388),(1143,76169742915970285777748092),(1174,12618036868861838114889),(1175,12618036870511105556559),(1177,1720444885033271358),(1178,1540282755446382614),(1179,114860497212369227316109380),(1180,1720444882952806462),(1181,262470492037476332793191841836),(1183,12618009843414641926169),(1184,12953493661),(1185,3383639),(1186,3416445),(1187,37782916796576829731733536),(1188,37783433354953239219109920),(1189,7121298999746523095177),(1191,8117549264022925361292),(1192,8302039248048467902494),(1194,3383679),(1195,3137917),(1196,38388006873161902319960095),(1197,689133764974657566),(1198,118761551634565),(1200,314474553079800153585719427120),(1202,13208364209916567396422),(1203,8006697660041149349940),(1204,3137913),(1206,2271904730338006202848682145497134),(1207,37782510954696409440813088),(1209,38387896273767753061204000),(1210,977365238222061640),(1212,6678284360168126455881),(1213,977365238222078024),(1214,1540285504695230534),(1215,14020088496555383365692),(1216,3416405),(1218,8006751703236677795904),(1219,1720444885033402462),(1221,9445818439365111021737),(1222,1013428677710029001),(1223,8006751703237483102272),(1226,1720444885033402430),(1230,38388006954232195318456352),(1231,1153054008711545001),(1233,103366241132713),(1234,1153060607593291957),(1235,104464947290247),(1236,106114214781063),(1237,1720444882952609823),(1238,14093884491596093440062),(1239,1080989265095893016),(1240,16980025501),(1241,104465350074518),(1242,9297843613625530097688),(1244,3449209),(1246,1720444883154198590),(1247,1153045214162190429),(1250,2793576),(1253,1153054008711561385),(1254,77380587593332631719485609),(1255,84122774044798),(1256,8892235973167320187016),(1257,161631296610313),(1259,14020097521897922011165),(1260,1013420427345838225),(1262,120960776314949),(1263,1044961021927170212),(1264,113260906021007),(1265,38388006850641155605127190),(1267,869294244085596184),(1268,125906699329709),(1269,9298240004618901356740),(1270,76171182140357687318487176),(1271,1139514621721690274),(1272,14295793757),(1273,25233858633),(1274,37783433305411993916112928),(1275,37783433305410893599178784),(1276,11990861078954968186946),(1277,12617996332616565071891),(1278,12618144956902162448454),(1279,138553766846531),(1280,1711437685778513980),(1281,12618036865013211799574),(1283,13208377720165357969481),(1284,14020088513050473668653),(1286,77380144857960215047700649),(1289,508960090515644448),(1290,8892402627796626964589),(1291,14020088513049064480837),(1293,99136086640987943144570948),(1294,37783433282889047305846804),(1295,940942028867007175288410374204),(1296,869298644079460514),(1297,7084401004151520624668),(1299,106115489988767),(1300,8892235963819860525192),(1301,12987070831177568067609),(1302,7121298999746523095205),(1304,1044961021926867077),(1306,11275083871),(1307,87421711728787),(1311,8892267485169498333326),(1312,711647912471830561),(1313,468427693735149600),(1314,14020088513050473963612),(1316,38388006967746293205024828),(1317,127558718431396),(1318,14093884496542821785631),(1319,1535796200598110268),(1320,14496768135),(1322,103367843513964111937658905),(1323,13208364209916567248966),(1324,118758598451333),(1325,9445602259984048185489),(1326,13503584177088541343783),(1327,12544348967910376710169),(1328,14496768023),(1329,119687567288493311217205314),(1330,14093884496544566927454),(1331,104464947339399),(1333,869298643609600157),(1335,38388006850642804537008153),(1336,12147204133),(1337,314470321470415540720478142508),(1340,1153027619291414685),(1344,118760745934981),(1345,810732055700734004),(1346,14020088513050473963580),(1347,138549069316191),(1349,106115020120092),(1351,1153054008711544994),(1352,563007134200651836),(1353,572025879132864572),(1357,3137640),(1358,468426044132179990),(1360,12987016787982039638033),(1361,855787295844065437),(1362,1724930340168572950),(1363,572025879132880958),(1365,115457101755155197662339103),(1367,1080980467325198420),(1368,4686036001856091045919),(1369,14227914835),(1371,636364051456599911014633447560),(1373,29319845718422569682706454),(1376,77380144857962415681773744),(1379,7822131125819338842196),(1380,108202919607636519171989542),(1381,38388006873161902521286687),(1382,9298023808193663434908),(1383,15369412741),(1387,122057536037014),(1388,140750441799830),(1389,123709353566344),(1390,13208332683068834390054),(1391,9334917291942632488990),(1392,1085491218207908002),(1393,123709823819929),(1394,9335065917327406284959),(1395,6641539505101927538740),(1396,12544348966810663952413),(1397,118761551110277),(1398,118761551241349),(1399,106114013454486),(1400,14496817305),(1401,14093884498192089227295),(1403,810733703222796349),(1404,139103322153113),(1405,72846082535908822301819039),(1406,16980123829),(1408,14093884498192089202719),(1409,1026930678283706420),(1410,1153027620096721041),(1412,4612154446119847567377),(1413,14020088513049064382509),(1414,126035128867289459990429732),(1415,99136086640987943144554504),(1416,70125667467949770584162437),(1417,9445872508401712857269),(1419,38388006895683750760792096),(1420,12987079838376621506589),(1421,7121298995898232357014),(1422,106115690905630),(1425,990910679573143685),(1426,1139529467276402889),(1428,981897982156210240),(1429,7674638254518985359493),(1430,72846230253987597116801177),(1431,106114617516182),(1432,125906699329705),(1433,14020097521898996146236),(1434,9298240000218438795440),(1437,1711436584052023325),(1438,1720444884831576111),(1440,479138177930515798609932275562850868928544),(1441,2271892346101135253292025345753104),(1442,7708226811039982178460666096820289),(1444,13208337187768711176199),(1445,886471457437845056170932953120),(1447,13134568226422474448964),(1448,139101174407332),(1449,210015244607582),(1450,1720444882952659003),(1451,1157494381789184064),(1454,10603995231),(1455,72846340826363998915141768),(1456,1540285504695230486),(1457,108312969494662),(1458,1720444882952626235),(1459,4686036001856762134559),(1461,1004372544281444414),(1463,869292043318198288),(1464,1720444884026400827),(1465,2941032),(1466,7969952816526467080339),(1467,2271899778577775274351287710793772),(1469,119860593524822),(1470,1139534415280120004),(1471,1720444884026613847),(1472,99135754586070623149162501),(1474,1026939476592099475),(1475,1134993975838253151),(1476,77380587593307341140115618),(1477,38388006895683750760775712),(1478,38388006895682649101434911),(1480,119688342092277903713206338),(1481,1711436585126035547),(1483,29319919527918515347783700),(1484,711638567697113118),(1486,99517480583325),(1487,1842000837849948164),(1488,107599010100150317097787465),(1490,9297717511186293530646),(1491,13208337187768711651407),(1492,14462814868921438027822),(1493,115465033918161135172050969),(1494,2891880),(1495,468427693869465632),(1496,1152990781356113948),(1498,10671595667),(1500,14757530380152145592326),(1501,972888031773270166),(1502,12986944728738130567197),(1503,12618126945802657652809),(1504,118760745934983),(1506,125908578640073),(1507,1139543212715417820),(1508,1139543212245655772),(1509,25233776713),(1511,92919001432209),(1513,13423149161),(1515,140750441906335),(1518,9335065933273747882177),(1520,25233776741),(1521,123708548259990),(1522,2576128491667288936085707345477676),(1523,1139534415548391605),(1524,1585320401457225760),(1525,1135039063399170237),(1528,12986944727638752878617),(1530,633895426261130433643538620578),(1531,25233760329),(1533,117111478493320),(1535,117111478624409),(1536,12986944728737324982289),(1537,13208620915095327490118),(1538,1008922875032420497),(1539,70125667467947571225632921),(1540,12027736547755672788998),(1542,37783433305411992103944221),(1544,4686022496006152446046),(1545,14093884498193632993367),(1546,1157564208629153856),(1547,995365345026703420),(1548,99135939067026007887781958),(1549,115457101809203891151839319),(1550,12544348973408069525524),(1552,1031430430090764457),(1553,1008922876106186902),(1554,11342651527),(1556,125908847075529),(1558,3910970977696532979718),(1561,1085493417432490153),(1564,1044931881915957381),(1565,2150173130585465956269840052797468),(1567,990909029500354713),(1568,990909029500002437),(1569,12618144951404268347417),(1570,1062977070777934025),(1571,1157564200911634496),(1572,118757927362696),(1576,8264880003536931782708),(1577,1013420428419653785),(1578,14093884498193834369086),(1579,881501563393400308432514744324),(1580,3837359663230054826013),(1582,1013427027636854917),(1584,99135754595085519656919108),(1585,1134991228871409788),(1586,124826276812127629019258942),(1587,761195758468882577),(1588,91270136668223),(1589,1711436585126027349),(1591,10671562888),(1593,7261360160768925103073702306693124),(1594,21104030009139818081447655068085469228),(1595,14093884496543895789647),(1599,12987079838376689066064),(1600,111225344855152481960271920),(1601,12080627737),(1602,8276094665860639745236720700375072),(1604,1711436585125765173),(1605,14093884498193834369118),(1609,113945870734198511432958029),(1610,14905541226988472623148),(1611,140750441808031),(1612,1008912431550562332),(1617,981897982156111924),(1618,104464746012807),(1620,1032556847395154903054353735772),(1622,1135026966690889852),(1624,138550545711129),(1626,105565197107264),(1627,12080840830),(1630,7121294492298605027490),(1631,132506520494249),(1632,77380144848953015792959657),(1633,98966247579672),(1634,12080840769),(1640,13134550211474074664996),(1643,107599010140684363212816420),(1645,123155503644725),(1646,1085469776657326242),(1653,69275071619143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2703023 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c33d841910dd 0x250c07d800510e2 0x19ec20c40858e3e 0x31c3fd87f90736) (w 0x60406d81e7036e 0x250c07d8005010a 0x24b430940858e3e 0xe1c4a180850872)) (q (w 0x2fa41fb8405007a 0xac143802d0a06 0x8543e1402b975a 0x18b442f403d824e) (w 0x2d5c5d8403d807a 0x17dc2db80ef03c2 0x59c01685eb0e92 0xa52042c02b02da))) (q (q (w 0x59c10a87db0d26 0x13040e7883881a7 0x3743bf801f0806 0x1f143be80770212) (w 0x39c069888b111e 0x140b3816d010a 0x1d2c38c802b01f6 0xb42f587491286)) (q (w 0xdac0f0808e810b 0x1d4c38787490056 0x1f8a047c0850bd6 0x11fc310825f192e) (w 0x23e042802d011e 0x34e401835f0ff1 0x6c40af81c50f11 0xbcc078840b01fe)))) (q (q (q (w 0x1804069c0d309ee 0x21401685eb0e92 0xac0ba812f011e 0x1fa432c877c81cf) (w 0xac0ba80e7023f 0x1802073c085005a 0x39c33282150d2a 0xac0168085011e)) (q (w 0x1f9c32c877a810b 0x5fc14386731362 0x2140b7808f82ee 0x199a015c02d0056) (w 0x188433b83f50dae 0x1d22042c58d0ac6 0xb404285eb0cfa 0x183448a40e78056))) (q (q (w 0x1d4c3878be91252 0x3ec00285eb0e92 0xe1a073c0e71426 0x21bc43c82e518ca) (w 0x21d209fc287057e 0x4fc0afca1310c6 0xac01680e7050e 0x31940d88c68827f)) (q (w 0x9840504197838a 0xfd4202877b0143 0x21e40cb87070a06 0x163415f87e710de) (w 0xa1c0af82870ac6 0xac016813f01ce 0x5b4077867c81cf 0x39c0b785eb0e92))))) (q (q (q (q (w 0x6142eb40ef805a 0x17ac0b380fb000a 0x3bc01680e702de 0xb3c34b814081df) (w 0x130441c835d1112 0x17ac07784030d2a 0x39c016816f02ce 0x19940ba811e81df)) (q (w 0x18040978152823f 0x34a09fc26508fe 0xd740de40d382ea 0x34c34a82cf1072) (w 0x4fc20184ff0902 0x1d243a9870f023e 0xac073802d0bd6 0x39c077808f01de))) (q (q (w 0x49c43f402b805a 0x13b423f408f90ca 0x39e620865681a7 0x3ec46784a508ca) (w 0x234c1ef88c881df 0x1f4073411f918e 0x3bc08f846501cf 0xac01680d30b5e)) (q (w 0x140424085030e92 0x3be2f587530e1e 0x3bc32883911125 0x17ac015802d0012) (w 0x140c2808481078e 0xb42f587530e1e 0x176401e411f8056 0x49c06988710caa)))) (q (q (q (w 0x120407d800509ee 0x185c328403d8a02 0x17ac3a9870f007a 0xb4146869f0056) (w 0x1a44651403d81f6 0x129c1c7803b07ca 0x34e35083450aca 0x23c232807d007a)) (q (w 0xf6015802d09ee 0x26143f480f11775 0xb400480ef10fe 0xf1c01e811f0056) (w 0x1c3c28185010902 0xac01685eb0ea6 0x26ac44b8306807b 0x1fbc16f851b1696))) (q (q (w 0x10940c888c911a6 0xe2c14080c7050a 0x8640db87cb053e 0x26c413f88b303ce) (w 0x231c40c886501b6 0xf414380fb000a 0x1d5435889550e3e 0x1d4c387874b0e32)) (q (w 0x1664016802b0bd6 0x2192047c1ad070e 0x1f406940ef90c6 0xa1c04780ef08ca) (w 0xf6015802d007a 0x180446986050f95 0x23e40c847f042a 0x5bc0bf86430fdd)))))) (q (q (q (q (q (w 0x23c387809081a7 0x18bc2f587490ea6 0xac01e8bff01a6 0xeb4488402b805a) (w 0x15b440f403d8ada 0x88c5d4408f8ad6 0xf41d68add0d16 0xdd4011833c807b)) (q (w 0x2b7448c409186f2 0x243c58e840b0362 0x1d2438f8b5d1126 0xac26c84d70bd6) (w 0xcb41ca89d281a7 0x2b7428d85a506f2 0x3be201835d075a 0x246401e851b0659))) (q (q (w 0x47e07d80050b6e 0x47c49480ef1231 0x1c6438f86c70e1e 0x17ac3a587490ea6) (w 0x3ec0028923121e 0xac26784d509ae 0x24435b8a6281df 0x1b1c52183750772)) (q (w 0x1e4208fc5eb0ea6 0x47c1fa84050142 0x158c2c6891906ba 0x147c07d80050012) (w 0x2865ae84d71246 0x28408f84031251 0x147c07d80050012 0x3bc26b8ceb1246)))) (q (q (q (w 0x71a050c02b005a 0xb341ba83110652 0x224c6758b1d15de 0x1b1c27e84d901a6) (w 0x2b5c41f85eb0ea6 0x135c5ae84cd01e2 0x34e050802d0056 0x34c0bf86590f21)) (q (w 0xac26b802d16ba 0x2ffc46940a18142 0xb401584d70142 0x15c44e680de8057) (w 0x214310825f0ace 0x1d3c2e987b4810b 0x17ac3a487af12aa 0x1e643cf82d10f72))) (q (q (w 0xd141c640a18056 0xa1c05040d38aca 0xee2b2803a81bf 0x3be3068497175d) (w 0x47e3cc89b301b5 0xb6c3ca8a670e05 0x250c459811f01ba 0xaa4183411f92aa)) (q (w 0x140c5f4824114e6 0x1d543a986b10e1e 0x187449785ad0bd6 0x47c16f89bd1272) (w 0x250c4aa8b5501de 0x1e4c05087b1000a 0x1e743dc802d1362 0x1ebc1c3802b01be))))) (q (q (q (q (w 0xf7c1c340ef8056 0x1dbc03d803b0f5a 0xd7c2d087a50176 0x1e743dc80ef0f5e) (w 0x284015802d01be 0x179422985428077 0xac66280a08177 0xac168803a81bf)) (q (w 0x1e4c4d880de8077 0xac050803b02ee 0x219201dc2890057 0xfd4240860d010a) (w 0x1c3c281850117d2 0xb42f587490ea6 0x174a042c80b10c2 0x37e1c380a192aa))) (q (q (w 0x21e442f808510ea 0xec43740858076 0xee015828b010a 0xec26b8c830055) (w 0xb2404381988077 0x21e0708ade810b 0xce402b80cb0209 0x250c2b3845f03b2)) (q (w 0x1d2443f843b0cc6 0x17ac3b28a9d0eaa 0xb044f78cdd036e 0x17dc15a8085010e) (w 0x224c3e28b1904fe 0x17dc15a802b010a 0x2fa4016803b1362 0x1d2c2bb8810810f)))) (q (q (q (w 0x242c28d85eb0c1e 0xb245a88b310322 0x14042408087111e 0x21e5d6803b005a) (w 0x224a065cafd0075 0x21e04380cb01be 0xa2c04380cb1115 0xb645ae40878056)) (q (w 0xb401d80870516 0x3d424540878056 0x21c57e88888197 0xee015828b0076) (w 0x1dea043c289054d 0x21c14487e7076a 0x5c40be802d0376 0xac01d817b02d2))) (q (q (w 0xec0be81710596 0x154c3da402b8056 0x1a4400b403b8f5e 0x129c1c783e506d2) (w 0xd14232807d0d42 0x9a4066803b010f 0x16d42ea40ef8a96 0x6dc16683670986)) (q (w 0x1f44e8825f0c42 0x152c24783f101fa 0x1d3a09fc02d0056 0x21fa0a9c5b704ca) (w 0x54c0afc8890aae 0x152c016813f010e 0xa24222413f8056 0xfc407e83ef010a))))))) (q (q (q (q (q (q (w 0x61609f802b005a 0xfa40cbc34d0a69 0x188433b85d50f42 0x11bc0af858d04be) (w 0x11b45bf415f8a96 0x31140af41998872 0x13dc09f81850b1a 0x4fe015854b005a)) (q (w 0x1f4200802b088e 0xfc4247854b005a 0x4fc01583f90056 0x24642ab88d282bf) (w 0x21bc2ab8864830b 0x4fc0158287035b 0x6f40438cc4837b 0x57c09f802b0a96))) (q (q (w 0x6dc0e9413f805a 0xb044f78cdd037b 0x99409f81a31662 0xac2a5802d02be) (w 0x127415e413f8b6e 0x9a406680ef068a 0x4fc015854b005a 0x29342748bbe8057)) (q (w 0x2df209fc9551286 0x14641fa83750652 0x57e1ae84b308c6 0x229c5d580390fcd) (w 0x1341c4403990f2 0x305425d404d8726 0x240a0e3c02b110a 0x17ac3a4871f05f6)))) (q (q (q (w 0x23dc22b81cf918a 0x1d5a0f0c02b11fe 0x43c07980ed12ba 0x71c0f0846500fa) (w 0x71e016802b0f56 0x12cc3cc807f0ae1 0x1e640158c15010a 0x71c01683af0f3e)) (q (w 0x856311827083c3 0x21fc4498b7305f5 0x9a410a888f110e 0x18ba11ac1c703c2) (w 0xb411a821506d6 0x12f210ac1e1038e 0x2c94423423596e6 0x8d431184610966))) (q (q (w 0x1ed43cf87b90b42 0x78413482150f5a 0x209404241c7838e 0x856144886a83c3) (w 0x71c016888503c2 0x3e440541e18056 0x3ec042807e8483 0x71c14482410ae2)) (q (w 0x30540f084b3005a 0xbe411d407f8056 0x29542c987e90146 0x1604099824d1126) (w 0xeb456e859f0362 0xac60a802d10fe 0x250c40781e10966 0x3f42f587490e3e))))) (q (q (q (q (w 0x28e03f8887038e 0x28342ee85511025 0xa2442f8133049a 0x28c2b38461084e) (w 0x3f42f5874b0e32 0x12cc03f880f110e 0xb40158c1503c2 0x73c47f407f838e)) (q (w 0x21d2051c02b11ee 0x1652099c86505f6 0x4ca0e7c6230966 0x1c7c14481cf17ce) (w 0x28c25985eb0e92 0xd7c274814a8147 0x28c48588c7121e 0xb2458940a38056))) (q (q (w 0x71c015828910d6 0x22cc10a413380fe 0x6c43fa8aef0d72 0x311c2d086e91756) (w 0x250c38f89550266 0x23dc47f85eb0e92 0x9a40e3802d0056 0x12cc4d2413380fe)) (q (w 0xa2401c414b8c46 0x17ac3a4894312aa 0x4cc31184610296 0x9a40e3802d0146) (w 0x143c423403980fe 0x88417d84cd10fe 0x2214259888f1126 0x255438f89430056)))) (q (q (q (w 0x28e44385eb0e92 0x170410d857b01a9 0xa2416c885e81ab 0x311c2d08bab0fd2) (w 0x1d244a189550146 0x9a401c888f0bd6 0xb401581c700fe 0xfb4256844a8073)) (q (w 0x93446289750ace 0x31a03fc82501b6 0x4fc56e87f50362 0x21ac06d81e700fe) (w 0x17ac3a4871f050e 0x240c01588250012 0x1fd203fc02b11ee 0x23144d9813f05f2))) (q (q (w 0xa1c435803701b6 0x1d244a189550a5a 0x1fc23588250bd6 0xdc2b9407f8056) (w 0x23fc48182fb118a 0xb401c87ab00fe 0x1d244aa871f1286 0xac22b88f70bd6)) (q (w 0x200c17d87ee806f 0x12cc2c5407f8ffe 0xd5c2a883888147 0x11842b38427178e) (w 0x4fc49c87a508b2 0x250c25982e509d2 0xb4c08f40db92aa 0x36c3ca8cc30f32)))))) (q (q (q (q (q (w 0x17ac3a587490e32 0xebc3d6861f0966 0xe417e802d0afa 0x2be401b40db806e) (w 0x4fc32a41338f72 0x1fa0a5c955077a 0x195a03fc46315e2 0x1f46208c530fc6)) (q (w 0x1d2438f814b00fe 0x1fe25984630bd6 0x20a423180e7118d 0x13a457887f681cf) (w 0x1fc48580e706be 0x1e7203fc4b308c6 0x47c61681630326 0x1416f82e105c6))) (q (q (w 0x133428840e78f62 0x3541fa80e7135a 0x11543748b7f06c6 0x1c7c4aa86df0f7a) (w 0x1d2c3a487510e32 0x1ec425980050bd6 0x8d423085a10a36 0x1fc3d687b50b42)) (q (w 0xe401680db0266 0x28c247407f806e 0x2e0201bc03700fe 0xd8c22f407f80c2) (w 0x10ec4fd40a381c6 0xd744138c7281ab 0x38c1b180ac81b7 0xe4145803681c7)))) (q (q (q (w 0xe62598bc8806f 0x129c40685330c11 0x1e2c27a82cd0a5e 0x2b94231818917ba) (w 0x12cc44987b9107e 0x39e0158c471206 0x39a08fc565010d 0x39e0168037050e)) (q (w 0x3740d88aef0fe9 0xd7c056854909d2 0xd740a988ff0b42 0x1d2438f802b118a) (w 0x22143d5811f0bd6 0x39c01b802d0056 0x206457287ee8267 0x188c0af414b90fe))) (q (q (w 0x14c40d8840a82a7 0x223c2d080a10a92 0x118c259835d02a6 0x13a4050415f8e3e) (w 0x1b1c0af88cf0296 0x47c2f587490ea6 0x28601680370072 0x2b943ca84e901bd)) (q (w 0x2843cc879f0f6a 0x4cc01c80e705be 0x233a050c02d006e 0x52a0a9c88f02a6) (w 0x186427485df105e 0x1b1c0a985a1135a 0x1d243a9871f12aa 0xdc01c811f0bd6))))) (q (q (q (q (w 0x11843d2411f805a 0x13a42ef843f105e 0x1c7c4aa89ad0c32 0x1ed41c385a10c46) (w 0xe4050811f0f3e 0xa1c07380370266 0x231404387aa8143 0x152c07785570072)) (q (w 0x28428f84e6810f 0xac0168037010e 0x1c7c4aa80be81cf 0x2be407340bf8b42) (w 0x39c431879c81cf 0xb401580870142 0x68c6284087806e 0xac2fb828910d6))) (q (q (w 0x73c44940a18516 0xdc04382890142 0x2b9457340e7805a 0x9045f3887506be) (w 0x3bc431885e81df 0xa2405080390966 0x3be3b0887e8073 0x3bc5f384d310c9)) (q (w 0x12cc14480e70072 0xb401b80870142 0x1eba01bc0870516 0xdc01588f915f2) (w 0xa245f3886e8073 0xdc01588f90966 0xa2c444402b8072 0xae01c80370056)))) (q (q (q (w 0x203a01bc25d0621 0x1c7c06d403981f2 0x1c440e840879286 0x22c0d0826b0496) (w 0x23a050c0770022 0xb2047c91b0806 0x159c01640db8ac6 0x126415889f481cf)) (q (w 0x47e1dd858681df 0x4ce5d383d512f9 0x22020a5c22f0e7d 0x243d441538516) (w 0x2204015888282bf 0x62614487a882c7 0x71e433800910d1 0x73e004802b1095))) (q (q (w 0x74601580090e09 0x6400880151042 0x2084335884c83c3 0x19ac0e742158c46) (w 0x854004802b103a 0xba433741cf8c46 0xd4c0048b7a842b 0x8862b2802c8437)) (q (w 0x3182035c06b0059 0x218c247422f8aaa 0xaac1508be4846b 0x1dec03c88648477) (w 0x92e242839a8483 0x58c132c0011105 0x2401588d684d7 0xd145e082d484e3)))))))) (q (q (q (q (q (q (q (w 0x71a13bc07d0aca 0x1bda0e3c8690056 0xa5600a80110032 0x242001c3b90005) (w 0x202a150c5790b7e 0xa9e0c682870502 0x4400c80150e26 0x2e9c1ad83748553)) (q (w 0x155c4ef8818856b 0x202a15ec18d0a96 0xf6449d41818302 0xaf615e83f0857f) (w 0xb060c6856113bd 0x42a585570819 0x201c11e84b88597 0x63c0c6857912c2))) (q (q (w 0x1f8c07880fe859f 0x13b441b82cf09d2 0xdac0e8883b052a 0x20841658705057a) (w 0x20fc00a80190022 0x14f207fc2a90f32 0xb041a28397030e 0x6340f480ff1052)) (q (w 0x2084165870503a2 0x5400c80110f32 0x31540e680ac81ff 0x1fb20c3c9550b42) (w 0x6416f82f31602 0x1fb20e6c0150022 0x374078876509d2 0x1d244aa81cd050a)))) (q (q (q (w 0xaf407f86fd0bd6 0x744165883b0e0a 0x4400c883f1042 0xaa43cc818f002a) (w 0x736548844281ff 0x292a14aca9b130d 0x7a429b859b031a 0x1a2412341e9831a)) (q (w 0x15fc49b42bd83ca 0xd942a142cb8656 0x12145c942cf8a8a 0xb4e25a845085a3) (w 0x16842f681b30b85 0xe20d9c5790a9a 0x7a41894039854e 0xd740c341e98a96))) (q (q (w 0xd1437e8743107e 0x17f441485770a7a 0xa7c0c7818d150a 0x17ac3a589450e92) (w 0x16dc0f4883b1042 0x5400c80110072 0xa9c2f6883e854f 0x1c1412d80391076)) (q (w 0xe40f4826d0002 0x16dc00a80190022 0x5400c80110e62 0x3fe07f882c8073) (w 0x4401c87590512 0xb2a01cc0150032 0x1b0416741e98936 0xa9e04f8a6a84b7))))) (q (q (q (q (w 0x152c2ac89eb1079 0x11940bc42cb8b6e 0xe7c1d283ab0246 0xc9422642d98072) (w 0x1d0a16cc2d90072 0x2dec38280010aa6 0xe941cf83ab05b2 0x15e465442d98072)) (q (w 0x16dc4f582db8df2 0x1c144f8874b128a 0x1d6416585eb0002 0x74438a832505b2) (w 0xe7c1d283ab16f6 0x159416d42fb8072 0x1d2c4a289f105f6 0x1c1438a81230bd6))) (q (q (w 0xc940e882cb0002 0xeac1cf83a516f6 0x1bdc16c87590072 0x15242788c548247) (w 0x168453280bb1406 0x1c7c4a1855f06ba 0x48c4f9874912aa 0x2dec0e887150bda)) (q (w 0xe41d5839f074a 0xacc075893a8177 0x48e250848d054a 0x2ee38b80bb0e85) (w 0x74620184cf09fd 0x27aa165c46305a5 0x17f2169c3890786 0xb6634282930566)))) (q (q (q (w 0x19042d381231509 0x1d2c4a285790bda 0x1d4436f874912aa 0x3b407987308247) (w 0x2aac4de8b4085b7 0x1c3c18385291696 0x1ac438c871f12aa 0x1d543a587490ea6)) (q (w 0x153c28d85eb154e 0xb7c5ae87f302de 0xa640f989b3018a 0x23ac61287310186) (w 0x23a414f88f505b6 0x218c13f81910336 0x208447382811166 0x1ea41438869113a))) (q (q (w 0x1132062c02d0516 0x230c19788d508c6 0xca40d188e900fa 0x25ec19788d485f7) (w 0xbec08884f708c6 0x17ac3a587190a56 0xb6c475854f0a36 0x6440d181a111d2)) (q (w 0x1ea414388690502 0x316062802d0516 0x1cc2104c49f0411 0x287217dc06700e2) (w 0x191c13c85e30bce 0xc1e248892a84f3 0x260438c81ef0881 0x18402d808683df)))))) (q (q (q (q (q (w 0xc4e24a8504810f 0x2172127c24f14d5 0xcae14488790346 0xcb625f84af0025) (w 0x240a199c4b106d9 0xf34494823915c2 0x24ac41f844f0902 0x1c7211cc8f50056)) (q (w 0x75c06582390652 0x8e648789190a36 0x8e21a6c6251315 0x32c3ef880302c2) (w 0x217443c81a11282 0x5860c8832b0512 0x189c25a841d089d 0x1c188825d04be))) (q (q (w 0x58447242398c16 0x504106823882c3 0x66c3058b1a8473 0x20fc0b08c8310ba) (w 0x584145889282c3 0x120419a880282c3 0xca40d8844f018e 0x1c7c387852b15ba)) (q (w 0x1d243a989030e32 0x146c2f584630e96 0x234c45b8919078a 0x68448789cf0c7a) (w 0xa1c43c81a30336 0x23d40c8883f005a 0x31e0b087b911ca 0xfd43c880770171)))) (q (q (q (w 0x1d4c38784ff1802 0x22dc101820d0bd6 0x1d220d7c8d3035e 0x6140d885eb038a) (w 0x67c30582851232 0x136441f89cf035e 0x2e43c841af91a6 0x13fc6008b6f07ea)) (q (w 0x1d4c586870f0af2 0x243c45b85eb0e96 0x6bc0178033034a 0x6be46984d90322) (w 0x26cc06e87651231 0x1c11c8a6b0616 0x6bc24084990fbe 0x49c41f846511a6))) (q (q (w 0x240c26c802b1256 0x43452c89ce835f 0x4220d7c1af0407 0x2c74078840b0382) (w 0x80a0d7c1af1006 0x23d447281af08c6 0x5843dc80c71126 0xecc19e40c790ba)) (q (w 0x6be12f81d282c3 0xc8c1c9841b13d9 0xb245f542038692 0x8e625a844a841b) (w 0x21b4581889f12c9 0xc8e437834b067e 0xcae2c785630bb9 0x2e2a034c0690eb1))))) (q (q (q (q (w 0xf04651433d89ae 0x328a19fc47b07ce 0xb21a5c423082e 0xcec3a2407180e2) (w 0x7ca19dc0730826 0x1084651435b846e 0x9140234363882a 0x118c031879c86cb)) (q (w 0x1334363851306f2 0x12a42f58aa70ea6 0xd8c432889f0ef6 0x21dc1fa8427085a) (w 0x84c1ad4063838e 0x84e14b85dd0bb6 0x6b4000806310cd 0xc6416f8213084e))) (q (q (w 0x2104405825f062e 0xd6e54d8c5480c7 0xd9e0e3887710de 0x56c02783eb014d) (w 0x133427487e702ba 0x97432982990e6e 0xc5c18a823d0492 0x1452027c3f51016)) (q (w 0x11844df40a7982e 0x101c4a288650bfe 0x13344c387370ece 0x97414f877b014e) (w 0xc5c18a804f047a 0x4433836705be 0x18c43a88a703ba 0x21040e388770bda)))) (q (q (q (w 0x2194350886c809f 0x1dec1fa84070af2 0x8f412e85c50b86 0x29e240844a80c7) (w 0x18c188829f1526 0x18e16f887508c6 0xd5c44f834505a5 0x171459e81b50a92)) (q (w 0x229c2f6851107ea 0x21dc4378c8b099a 0x6c40c3424990ea 0x118444f82d38a92) (w 0x2a4c43684810492 0x25140008867150a 0x1d4436f871f0e96 0x322c27286cd0cea))) (q (q (w 0x1d244aa8b7f10e2 0x21bc2f58c9310c2 0x17b40ee88a710ea 0x21b2124c1c710ee) (w 0x15dc2bc8865188a 0x8f43bd85c3008e 0x92414f8311006e 0xb7c031879d01c6)) (q (w 0x1d444aa86df0c32 0x17b443785eb0e92 0x229c43a81c710ee 0x18940ee800110ce) (w 0x4aa023c841009e 0x2c12027c4350922 0x76a031ca79049e 0x16c31a40e38b9e))))))) (q (q (q (q (q (q (w 0x109c0ee406180c2 0x157c43a412b835a 0x4433424990ca 0xd9e231824f90d2) (w 0x2604221843510d1 0xfd424085050e12 0x21e21b6c86b10ce 0x21a449a837389ae)) (q (w 0x1c1c4a1836d0202 0x21ac24083f50a0a 0x572080c79d10ce 0x9741798311054e) (w 0x5a43f3880b005a 0x5ec3bd817d10be 0x131423e81010f3a 0x71c19f84c70782))) (q (q (w 0x10c108410190d6 0x110422c8935004e 0x1c1c4c089430886 0x10d426b84ff0e12) (w 0x12041fa887910d2 0x40407d812f10d6 0x9e43381c7098e 0x4065f182031161)) (q (w 0x922013c12b004d 0x12a46518363081e 0x14d20aec0270782 0x152c43c86410aee) (w 0xd142828709128a 0x10ac3bd817510d6 0x12bc3e1844503ba 0x71c43b848107ea)))) (q (q (q (w 0x6b4013815d10d6 0x328c20881dc804f 0x9e1e081ad004e 0x2f920aec4a906c5) (w 0x29942bf85c5047e 0x21d44538b3b0ef6 0x12a40ae87c30696 0x80463f886b096a)) (q (w 0x255438786df0c82 0x1d243a98751128a 0x17b454985eb0e96 0x21a4000886710f2) (w 0x71c43b802710de 0x12041fa887110c2 0x10bc1cb851c804f 0xe841d3802709ee))) (q (q (w 0x2b8c662415d8b6e 0xbf40ae886b0423 0x219c013857910da 0xfd430a887882bb) (w 0x197a0aec55302ba 0x1dec2bc8b4f048a 0xfd43b0842910da 0x9c23089dd004e)) (q (w 0x90c5cf423f8aa6 0x281c2e380290736 0x1b7c0418b4f1742 0x1d243a887190e3e) (w 0x17ac28d85790e96 0xfd4438886110da 0x8fc432855308e2 0xca411788688107))))) (q (q (q (q (w 0x1d4c363886507ea 0x219c2a9823f0bd6 0x8c02d83508487 0x8bc00183790122) (w 0x1e74434889f104e 0x1b1c121844906ce 0x17ac3a487531286 0x8fc43280830a3e)) (q (w 0x154c01383f510c2 0x206a02dc86702ba 0xca41a2886d0a36 0x16c2178cc5187e) (w 0xe841d38867004e 0x71c43b405b8b6e 0x27140e6405b80b6 0x21042b38c068107))) (q (q (w 0x73603d802c82bb 0x186a117c0451859 0x46c4c3413d827a 0xa444a289550bf6) (w 0x2a9c549874b0e92 0x2caa08dc5ed0bd6 0x4434424380de 0x145c0138512848b)) (q (w 0x21e416f8aa6804f 0x14ac4364249850a 0x41406080251852 0x21bc051833900ba) (w 0x117c438800110ce 0x2fa460088650902 0x1c644a1870f0a02 0x1d4c2f2843b0cc6)))) (q (q (q (w 0x2a743aa874b0e92 0x202c010886b0bd6 0x1dc016402581c2 0x5f40b8811a80bb) (w 0x17ac3a9870f0a02 0x24ec15582ea8183 0x186c4c3822516ca 0x41634786ad0bda)) (q (w 0x302153c1230bd5 0x29ac18842ab8932 0x3be2f680ee867f 0xd4638c8945143d) (w 0xd601a83c9069d 0x1c12099c3d30265 0x23621a7c0f301da 0x814114436397c2))) (q (q (w 0x1aec0b04205852e 0xa40ff8525023e 0x47e0bb8c0c8053 0x117c22c85e50fb1) (w 0xb20b0c71f1286 0x2ec39741d583aa 0xe601c883683ff 0x8a63058a2113d1)) (q (w 0x1fd20afc15f0f4d 0x17ba1b6c78702d6 0x3621c8c4370912 0x29744b240d98522) (w 0xedc60c43938d46 0x1d2c4a280030c82 0xe562f587530d8e 0xe5e4998225130d)))))) (q (q (q (q (q (w 0xe2160c2c10071 0x4e401c43af89da 0xece16289a28273 0x212161c6250585) (w 0x11844c6408581f2 0x8a6178822881f3 0x84a1dac5590bd5 0x15ac06c4205840a)) (q (w 0x84e2b6854081b3 0x2fa18ec5ab0639 0xcbc0f740bf8aaa 0x39618f80e483df) (w 0x9da18fc4d90b2d 0x1d4101427788ca 0x48e2ac81228407 0x412150c5bd0541))) (q (q (w 0x8ac054410596a6 0x2192059c0b90166 0x155c48b422b846a 0x8d443743bb91a2) (w 0x2f8a115c22b0aae 0x21dc21a89e301ba 0x8d63f388790012 0x1fda115c2870455)) (q (w 0x24321e0c7f90a9e 0x75a1e1c9170a9e 0xd5c1e083c30306 0x314c21a826910fa) (w 0x4004802d0456 0x60c43182348307 0xb4115828718a6 0x218c01641838002)))) (q (q (q (w 0xa2c0c183ef198a 0x255c4c341838002 0x28342bb859f0c82 0x1e9424f84e91982) (w 0x2bec2ae87930f2a 0x1eb4129862504be 0x1edc3cc8001135e 0x2b043d2422b8012)) (q (w 0x1ebc01d85570c4a 0x30843298a210466 0x194c0e9827d0f32 0x1e7c1158c210346) (w 0xb4000854b0f32 0x32f413e422b8306 0x152c610865303a6 0x297a119c02d0346))) (q (q (w 0x6f211ac49f149e 0xa7c11a8a23049a 0x22442f68b3105ae 0x68c000854b0012) (w 0x6f409c8232837b 0x60c01680010a96 0x1f4c2a787d4837b 0x29bc1e14235858e)) (q (w 0x24000829f046a 0x3845528b00846b 0xd341e082df09d2 0x8d41e1826915f6) (w 0xb42a580090272 0x3f411581bd0002 0x60c000822b037a 0x4e411981d6837b))))) (q (q (q (q (w 0x42a581bd1126 0x32dc0dec183005a 0x33042bb800a8457 0x97c01087a50f26) (w 0xec2f685570c4a 0x11c14487b70f5e 0x4e40de84350012 0x8ac01680010a96)) (q (w 0x2e0c181bd196a 0xdf4088c8b10221 0x21fc4c781210692 0x22242db8557026a) (w 0x152c27b80fd05ae 0x203c005802d0002 0xb0c13441218306 0xea209ac48f005a))) (q (q (w 0x182c0c1c19f05ea 0xc5c18c82050842 0x152c09c862504be 0x6f60668135005a) (w 0xb0c03e84670201 0x48409c8135037a 0x2421e802d0016 0x245a005c0010a96)) (q (w 0x34443b41018aa6 0x40449340d18f6e 0x48623689868203 0x34209ac4df0331) (w 0x155c3ea40d190c6 0x4c0ff41998f96 0xb6425186408027 0x1bec1cd85ed0526)))) (q (q (q (w 0x79c56641bd8cfe 0xc24255829283cf 0x25142f684e509be 0x8163a489550e96) (w 0x220a115c00911b1 0x2912119c8810016 0xf5c10942358bda 0x13fc53982250b72)) (q (w 0x236a129caa7130e 0x13ca16bc0090056 0xf544c342d987b2 0x69451842f587ae) (w 0x26cc65f81f28693 0xdf603c8bfa869b 0x10240b684d90a0d 0x238c00588f2878f))) (q (q (w 0x1cc08543c988c6 0xf5625a8b2287a7 0x74a1ecc4a90ec1 0xf7e0d18c210ca6) (w 0xf960b486310621 0xcdc35e85c91871 0x5a418b878f1002 0x6dc597825f02f6)) (q (w 0x12042b743e785e2 0x1c64387831f07d3 0x1d2c3a988e3058e 0x17ac0008a9d04fe) (w 0xcdc48683c31002 0x74c61c83df0322 0x1d9446885670ad2 0x20ec48b88f309ae))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c14280dd04be 0x189448082fd0b6e 0x2e1c5d288f283a7 0x3742b4840b11a2) (w 0xc7e3128901050a 0xc7c3db81d31961 0x124c0f741d3862e 0x67603a819c83df)) (q (w 0x401680d10785 0x2cc41e140d181f6 0xb43ee8877058e 0x2e5c44884930512) (w 0x10d426b80d10516 0x24ac000800b1202 0xf941f38a6a81a3 0x1e3c41d8263005a))) (q (q (w 0x1f740be889102f6 0x2c48080d102e2 0x189c003885a82f7 0x5c444887dd02f6) (w 0x240441d80d102fa 0x40400040d18016 0xa1c431887682f7 0x5f600083c310b6)) (q (w 0x205443b88630785 0xc7c64b8800863f 0x20ec12f80070fba 0x5ec0be889110b6) (w 0x24ac26b8001086a 0xf0a0bdc00b1202 0x1c5411381db034a 0x308c2a583b101da)))) (q (q (q (w 0x189c12f8001087a 0x1edc0bd862b10b6 0x76a068c00b01a2 0x1cc477417b834a) (w 0x5f64598c6280e7 0x1cf414c81e703e5 0x1c520f3c0c304fe 0x79c459820b134e)) (q (w 0x4320f3c17d1076 0x5f40f381270792 0x8e442d80d111c6 0x79e48088f308c6) (w 0x43c31e87e100e5 0x2dd4113810e80e7 0x216a039c07310b6 0x117a039c07302fa))) (q (q (w 0x250c63281c509e2 0xe1c0bec35d09ae 0x24ac48b83bb0417 0x79c479846511a2) (w 0x344479407380e6 0x1ce03981e791c6 0x133c1cd83fb0625 0xc22113cc8509aa)) (q (w 0x251438c858503fa 0x2a4c098811a83fb 0x26e424284790a02 0x4c626b87530e1e) (w 0x17aa189c4d7072d 0x81c2d8431f83ba 0x100c1fe868f0e66 0x20bc11188390266))))) (q (q (q (q (w 0x24b40e285e50872 0xd74433886110e2 0x2f2c3a4871f1286 0xec633a8160870f) (w 0x40c09983fd0d9a 0xdcc496845f0872 0x250c38f86c70e1e 0x21c45e587490ea6)) (q (w 0xd743ce855710c2 0x1b341d887488207 0x21c41ca85ab1796 0x10e40e3887710c2) (w 0x155c2f2835d0a86 0x18428583788763 0x16c4395872d0d16 0xde401180c880c3))) (q (q (w 0xec403083d7056a 0x10ec21c886110e2 0xd742a385430446 0x21da030c5570bca) (w 0x32606e81c70492 0x16ac526868d1771 0x17841ae8557072a 0x2c42124c43b0872)) (q (w 0x137439d42b580ea 0x26721d8c2e502de 0xc0626b83010a7e 0x17b432080d90bfd) (w 0xade31282b68793 0xf5e07084e916c1 0x21e21f2c3f70a05 0x344435816f0602)))) (q (q (q (w 0x21a40e3824f0016 0xc7a1f3c43d10de 0x154c12743eb8b6e 0x2d8a127c43d10de) (w 0x2740ed857518ce 0x1f42158a3f04c2 0x21e41808868813b 0x21ac04e877b02fe)) (q (w 0x71c420887718a6 0x21d4122854b035a 0xf9c3f3886f049e 0xd943bd409d998a) (w 0xd9c432834b0f3a 0x1454013823f00b6 0x71c43b8869096a 0xb8405f405b90ce))) (q (q (w 0x2f2c1af8749040a 0x21942308026817f 0x218402d8af7017e 0x219c0e3887710d2) (w 0x9c2668c10804f 0x21d443b85ed10de 0xbf40e3862903ba 0x304c4b4831e804f)) (q (w 0xb94558405b914e 0x16c013886a817f 0x9e0e3887710d2 0x17ac0d68be31989) (w 0x1845a4824880b7 0x21c43b2892d0bca 0x274c56e406190c2 0x14441fa809106f2)))))) (q (q (q (q (q (w 0x12040dd879d06ce 0x19fc50086790d6a 0x133426f823b0d1e 0x6b444f839500c2) (w 0xbf4430887110ca 0x21a40e388770b6e 0x21bc2d585ad013a 0x42c1e9806880c3)) (q (w 0x922034c86708ca 0x250c0e289fd0082 0x227c5e587650e92 0x2ed40348865035a) (w 0x1e744378af30fce 0x1f0c43888610516 0x17b443484d7023e 0x81604e81c710ee))) (q (q (w 0x17ac016863d0359 0x255410289868477 0x135c3ce823b0e92 0x71c43b88690516) (w 0x842102c09d10ce 0x81443587c3096a 0x6ea108c09d10ce 0x3e403041bb85fa)) (q (w 0x1b1c38f89430646 0x1e7423184490ea6 0x21a43a489550376 0x8441568a010902) (w 0x21ac02d874b128a 0x71c43b8027040a 0x2192030c09d10ce 0xfd4213812b017a)))) (q (q (q (w 0xca403089510a22 0x6ec3ce84630892 0x8441568a010902 0x25144aa86c715e6) (w 0x16c3a587490ea6 0x21a4013820510d6 0x27443381c710ee 0x109c1a3815c804f)) (q (w 0x1f9c274876510ca 0x21bc07884631506 0x37404e886710d2 0x21b202dccc5004e) (w 0x1b7c4328b4500ca 0x1dac3b2802d128a 0x1f9c1de84e90ece 0x6ec3ce80f11506))) (q (q (w 0x16c43a81dd114e 0x21dc2f6886910de 0x16e01380dd038e 0x1f9c59184810761) (w 0x3c4541886512ce 0xa2c26b879d0eca 0x9c06e805b10d6 0x21a40e388770bda)) (q (w 0x9e04e886710de 0x16e3e18bb500d1 0x1984020843b01d1 0x13f41cd81c5125a) (w 0xb2020c94307fa 0x9c43c4061979e 0x13fc1db85fa804f 0x9040894065892a))))) (q (q (q (q (w 0x14043ce816d12ce 0x432034c4d917e2 0x2762328c411506 0x27443281ad070d) (w 0x21bc240849110ce 0x21e204ec1c710ee 0x71c43b886f040e 0x90c5418108817b)) (q (w 0x40ee884104be 0x1f0c05e80690482 0xfd40b681670ef6 0x217c04e84ff0a02) (w 0x2a2034c4d9004e 0x2dc0dc81b707a2 0x2ac03d81df1686 0x1112054c5b707ea))) (q (q (w 0x2a43bd80251852 0x217c430887104be 0x1d944328143004e 0x96437879d01c2) (w 0x34c14f8a8510d9 0x97403d8357166a 0x1dec2f0894502c2 0x2a743a587490cf6)) (q (w 0x77418f8227078e 0x2184438802510ea 0xb427b802710be 0x13c43386e117d2) (w 0x5a428183f50902 0x21bc070876510ca 0x2fc424c87c309b2 0x71c43b80690f3a)))) (q (q (q (w 0x10d40908878804b 0x71c43b827710ce 0x13e4378841088a 0x24fc29f8c1310f1) (w 0x17ac432804f0f3a 0x250c4aa89b91796 0x21dc01287070e16 0x21a443784d9038e)) (q (w 0x14041b98868804b 0x2b7411189d280d3 0x19d435b8091075a 0x21c427c8a6306f2) (w 0x43a4871f10c2 0x1b1c1b5889f0006 0xe43785570ea6 0xc03dc09d0205))) (q (q (w 0x1c3c034886f10d2 0x3ec08140038ea6 0x1d9409984390082 0x218443884ff125a) (w 0x1d2438f8943004a 0x21bc2ab87530e1e 0x21a41b988690006 0x13ec03d88688083)) (q (w 0xe43780030082 0x2102020c0f100b5 0x217c00f87591352 0x12643e18bb5004e) (w 0x21e202dc1c710ee 0xe6c22c85e118ee 0x35402d863f0672 0x21bc43088710146))))))) (q (q (q (q (q (q (w 0x12543a489551286 0x1244020879d090a 0x21dc24c80250fce 0xdcc0018865038e) (w 0x41409a81308007 0xbd42f680650bfe 0x9c437886110e2 0x250c3a58945004a)) (q (w 0x71c43b874912aa 0x21e43a9870f09fe 0xe434800306e6 0x1e72020c07502f5) (w 0x5c44a18955009e 0x12642ff89f50eb6 0xa7414f8a6b0f86 0x2cbc1a68cbf024a))) (q (q (w 0x135c020875901ea 0x21d42f6825f10d2 0x2194179880b07d6 0x26a4222854b1796) (w 0x71c43b85eb1082 0x943f3886f0006 0xe43c802710be 0x152c434804710f1)) (q (w 0x322012c02710be 0x24b43b285e51806 0x227c43c802509d2 0x2f2c3a4871f1286) (w 0x21ac434886510de 0x5642b387e70006 0x21a443c80471082 0xc435802710be)))) (q (q (q (w 0x13e070845e804b 0x1c7c43c88a705a5 0x21a444f85eb0e92 0x21ac0e7887710de) (w 0x21d4013885f0006 0x91202dc02503ba 0x206a034c02503ba 0x21bc28d846113ba)) (q (w 0x9c42f81cf10ee 0x219c02d876110da 0x21d4001886b00d2 0x48c365407b804a) (w 0x12d43e18879008e 0x218443885eb00f6 0xc43581cf10ee 0x77443a802710be))) (q (q (w 0x1a4433805b004a 0xcaa001c84110d2 0xd41df82170616 0x16440cf83a90306) (w 0x7ec15e402584be 0x3012013c5c10b8a 0x296c18680b702aa 0xdc42640359042)) (q (w 0x100c4618079006a 0xb2452d862111e2 0x2ef4441843d1042 0x5c43d484ff07ea) (w 0x1c3c28081750f0a 0x288201bc8e70926 0xf344784047956e 0xc440d4826311d2))))) (q (q (q (q (w 0x30144ad804704f6 0x296c1fa843d00f2 0x301202dc7f31042 0x16a034c36f12b6) (w 0x1a42348079006a 0x1e143f9803700e6 0x5d40b383f50f52 0x140427f888302e2)) (q (w 0x124c21e870f177a 0x23a201bc8e70f9e 0x25401983cd0a72 0x83404f80730162) (w 0x288416282c9061e 0xce478882114b6 0x27642338a8112b5 0x124c019405b8286))) (q (q (w 0x1f3c1bf841f0706 0x208452d82c7008e 0x50c03488d500f2 0x9fc1be805b11ce) (w 0x11e02383108067 0x296c131842b006a 0x16c1be80791042 0x188404440338066)) (q (w 0x192a01ac8210592 0x16e162825f17ea 0x2b6c2318b8505f5 0x23a410488d5024e) (w 0x15a4461805b0ac6 0x1f3c18b814b046e 0x20844cf82c71442 0x16e12f803500e6)))) (q (q (q (w 0xa7c549854f11d5 0x79434d828c80d3 0x308c141831080f7 0x230c03e89d100d2) (w 0x124447a825f12f2 0xd4039812711aa 0x16e02d862511ce 0x16e02d886311d1)) (q (w 0xa034c9cb0059 0x109c35240899442 0x27e1648002813b 0x2dea051c3b9142d) (w 0x144c28b84a9082a 0x20ec42240a98666 0x182c12f81d28157 0x37a058c83b0766))) (q (q (w 0x2a1c05889270202 0x24ac3058285066e 0x245c41d88b30766 0x6dc05540b18056) (w 0x8aa055c02b0162 0x8b453240b18056 0x2f60838aea816f 0xac432785e113ed)) (q (w 0x124428287091302 0x17741cc85d48193 0xac00488e081a7 0x3a665e83de81ab) (w 0xe442c8b310aca 0x40e00088e081f3 0x69c3ed80070059 0x249c47f80390c4e)))))) (q (q (q (q (q (w 0x49649488f101aa 0x2b6451085f110b1 0xe447880d50c4e 0x136451589268257) (w 0x1f6c3da88f101aa 0x17ac3a9870f1282 0x3e646780f904d2 0x2a0413484650205)) (q (w 0x3b447881ff159e 0xc09580f901e6 0x3e647f88cf024a 0x308c081c4650219) (w 0x249a092c02d01e2 0xa24001412b81aa 0x2884516827c826b 0x216459782890006))) (q (q (w 0x1ed41798039050a 0x201cc7ff024a 0x22cc42c414b84d2 0x3d40ff87b5026a) (w 0x1ffc092803901ee 0x56c1f981568073 0x233c07c8038824b 0x3e62b282028073)) (q (w 0x40c62e80ed03fd 0x72c478800b11c2 0x9a454989288207 0x112c5e2829f0902) (w 0x2384230892704fe 0xc47881cf0016 0xe408187b50512 0x6742ce4039919e)))) (q (q (q (w 0x159c2868041056a 0x109c312802d04be 0x1ee44a283088207 0x5661e5859c82ab) (w 0x56e426800b1095 0x342b380750315 0x1ea20aec343073a 0x56a0bdc7a70016)) (q (w 0xada0aec42702ba 0x5760ae81838962 0x40e0e784610205 0x62e47a800b11c9) (w 0x33040ce80410b39 0x18940e7825f0ace 0xe40ae810302b6 0x207400588208083))) (q (q (w 0x1f3c00587cc8207 0x2dec005835282bb 0x12c0248284833b 0x16741a2809c8097) (w 0x97c66081cf0766 0x204a04ec4610c4a 0x1c820d4c461068a 0x83c3d680cf02aa)) (q (w 0x1edc3c982b10352 0x73c04e80030512 0x4e400382c3084e 0x15dc506859f0ace) (w 0x1894016825f1982 0xc09c8ae0800f 0xb0c003817b0512 0x1e01c802d0ace))))) (q (q (q (q (w 0x201c04ec5670271 0x23ac00588da819f 0x1244e8815a8273 0x4dc09a404980a6) (w 0xe7c076817b0c4a 0x60c08181830092 0x2cbc2da8a0c8093 0x56c1ce862504be)) (q (w 0x10400381830092 0x7f449d40078072 0xb9c3a584a1091a 0xa243d24041863a) (w 0x189409b80030093 0x14e00388190072 0x8743c08a610299 0x1db424084a10cd2))) (q (q (w 0x234c274893312b2 0x182c17981f50fde 0x2344465889505be 0x13dc21e8975039e) (w 0x2a3c14f80210f96 0x2122081c6251032 0x230c02981031396 0x14e00380390c4a)) (q (w 0x14c460800b1185 0x2cbc0164007800e 0x4d615880828207 0x45e98a5907b9) (w 0x53621e88c308d2 0x19412981450721 0x13745538b650a02 0x1c3c3a489550bda)))) (q (q (q (w 0x251432082010ea6 0x51624885eb0e96 0xce20a6c0070299 0x2d7422f845b0876) (w 0xe2c078801f1186 0x29aa0aac8cb01ba 0x250c3e58155165e 0x1d2424a8499090a)) (q (w 0x234c40c85eb1526 0xe2c1a64155853e 0x12643e582bb0692 0x5d432d415b9032) (w 0x51c5978a6b0f96 0x24cc29f845f01ba 0x1d6c4a189551826 0x123c0ad85ff067a))) (q (q (w 0x230c26b81550a96 0x97c4648311053e 0x1d3c46888d30bda 0x322449d41559032) (w 0x26604c8b7702b7 0x26e42f58cbf091d 0x1fbc26e861b0ed2 0x55416f860b05e6)) (q (w 0x234442488d30bda 0xe40a688c10e9e 0x53600388c51032 0xa240aac9410005) (w 0x17b439d84990f96 0x1fbc26e816905be 0xa0c1c8d305e6 0x234431082891712)))))))) (q (q (q (q (q (w 0x206417682f10306 0x212404280028307 0x122042c7a50512 0x97c1884049829a) (w 0x60c42482c70353 0x2cc42474183918a 0xcf426b829f0182 0x234c42488c30006)) (q (w 0x60c3e581710932 0x21446880490006 0x232c462814d0f4a 0xb2024c0070072) (w 0x1cec14f82df0352 0x2160b885ed13ea 0x96a074c0e91661 0x1d245398b910e3e))) (q (q (w 0x17ac38d82b3054a 0x146c2a78a431526 0x17b444e88eb11d2 0x3a426d84d109ae) (w 0x23b40b88567013a 0xe40428a3509ae 0x1f3a042c0030092 0x97c5ae8a27058e)) (q (w 0x53601c84d7146a 0x3020b8c2c7144d 0x1f543eb87d30a9e 0x1cec11280d88183) (w 0x5a45c689731292 0x1fec08d40d98bda 0x3a406081710782 0xc12f8567013a)))) (q (q (q (w 0x94204ec2fd01b2 0xbcc16381711546 0x3060018a8b0f82 0x27417e80d90fca) (w 0x12401c8085029a 0xba449d40858006 0x6dc4e8409d85ce 0x112c4f883810866)) (q (w 0x1cf413f82811442 0x25043df87cd0902 0xe404284910932 0x216a042c0030092) (w 0x2ae47981e70156 0x1eda042c003010a 0x279c00140d980e6 0x53626b87a88237))) (q (q (w 0x1c3c320806504a5 0x1d4c098894512aa 0xacc152874b0e92 0x12642f68a930bd6) (w 0x1584074879a8263 0x1ea20b8c0030f32 0x5340b883ef0262 0x1417e87b10236)) (q (w 0x894100807a8237 0x25244fa82910ada 0x17b417e873b12e6 0x536086811a80f7) (w 0x124424c89410f99 0x301411841718006 0xd5454941839846 0x60c03d41a9954e))))) (q (q (q (q (w 0x2d740a6846502e2 0x1e4023414d8236 0x2882023c2630856 0xbcc142818f0206) (w 0x5d43bc41038006 0x40c188825f0182 0x5c2060c03905e6 0x1ea081c4810b32)) (q (w 0x40c09b80470182 0x5341798285031e 0x12400180390236 0x16c0284047800e) (w 0x53402384cd09ae 0x1c02480030236 0x288418840478072 0xebc2b481b70506))) (q (q (w 0x12643e6405184be 0x144016407b8922 0x21406c811b008e 0x11e00180490072) (w 0x2a9a028c8b3109d 0x146c0d485eb0082 0x159c07484e708ae 0x1ae43fa84e9109e)) (q (w 0x23e406e88fb1142 0x288410c82b904a2 0xc16387d1104a 0xc473827f00a2) (w 0x2884597884e8083 0x2404020827f104a 0x1240038039008e 0x6dc42e40418006)))) (q (q (w 0x6ba023c18f1442 0x32c42e85670342 0x2aec0b3896e80a3 0x23d40288b5d1006) (w 0x182c24c828501ba 0x11c41f892b0fbe 0x240c14f82c7058a 0x146063827c808f)) (q (w 0x20fc0eb80e910b9 0x447a40858a96 0x1240238051010a 0xc0208039000e) (w 0x20c00315fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,1474612),(2,548888),(3,123708011053128),(4,16979255381),(5,15100207189),(9,8855419053362740609158),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,1085491218207752349),(18,40047699459089256299476213930176880793),(19,61146779990770191806619569453269368848),(20,4132561611055247695909),(21,16980287575),(22,168),(25,60755643694086521913221206),(26,1139543209829376086),(27,129665559110251301636325461),(28,131954348261448),(29,131951596740632),(30,487305287043602413890328299680920874065986),(32,106110388863028),(36,109964115705928),(37,12751806599),(38,8560262142083443753095),(39,12617996332615759814681),(41,1013427027099648072),(42,84122707042437),(44,812158791918094542103326015496),(45,8892199937773231349846),(46,10268844169),(48,10268885137),(49,1153027618351849617),(50,114860939934234693262360653),(52,140753663172798),(53,13490004103),(56,10268778629),(57,138550613057660),(61,954848891298914397),(63,99135754586070623149301765),(64,1711489367120257146),(65,4612154443371874058260),(67,8376892688969767052955846304800777),(68,869298643609600052),(71,13577884560991651110985),(72,6653432566578965862614287772098630),(75,1153027619224281241),(76,284361177789628146903222318492939530303885657541582863),(78,2576128490155799620174094440693791),(79,139101174472756),(80,6678482549341814923397),(81,1711436586065436741),(82,109964048269365),(83,14497259613),(84,77380144799411771631378518),(85,138551418593404),(86,124825649627337670324174870),(87,4685981954811332124701),(88,139103522553943),(89,62871743390167550533894278),(90,7121289985950399873183),(91,945894393560867997995703713862),(93,80273342496881),(94,959350843404001413),(95,4686036001856091070495),(98,704577),(99,11073994836),(100,37782510914157413711216669),(102,16107765865),(103,132504641609891),(104,138546787311701),(105,77380144848956865694269614),(106,139104327958615),(108,138550612819992),(109,16175145189),(111,4685981958661636603991),(113,72846525433422369961312392),(114,119998505593084561550729220),(115,16175145161),(116,8560320680630919962786),(117,945897415875457571913424764975),(119,38388006895683748143300637),(124,623994323798630750735520047237),(126,125357211328576),(127,1335320),(128,138554572243049),(130,63473212974262819592171896764212158494),(136,70125667436400930471346308),(139,3121256),(143,4612235510914549817373),(144,7748727257969816233773376708730962),(145,933445177628144475216412164125),(146,932349587141902486),(147,8265100717857529208985),(148,92919001432197),(149,131949717749847),(152,172884213733463817585076351986313428631581),(153,108211478896886720404004943),(154,37782769200102391815577620),(156,15101231206),(158,945896811412547764048678862926),(159,124826276812123779788972063),(162,314474552747709210215202660383),(165,131956696866901),(168,851250156950847580),(169,116561118134297),(170,12953296948),(172,1135037413527888044),(173,517249969098023311461261407400700556984364),(174,123709286481948),(175,139102449238040),(176,124832438029156795909070918),(177,139101106503744),(188,684627416702812213),(189,123709286449176),(190,124826276816636177120157769),(192,1335348),(194,13422805097),(195,8377046200789189599088324385628230),(196,10201251893),(197,15101231230),(203,8707908163813171175630),(204,109961632620572),(206,1013429777154556108),(211,4686035998005518393373),(212,58337164622345682574622812),(213,13208337187768711503919),(217,38388006967746293205008432),(218,161631296610310),(222,34712080154089011957989825642064308485680303390766),(230,13490069641),(231,16980385985),(232,106389641527147773230243913),(234,1044931881714614408),(235,15301853289),(240,2072739),(241,7121258456904046469277),(242,1769972931565568044),(243,16913170556),(244,114860497212371975625351241),(245,111225344837124888237309997),(246,1540281106178498585),(247,1032473428561996328411739750429),(248,12986944727637813633041),(249,102266259734690),(251,114861087508177387602190381),(254,126035202730826948493983789),(255,131951194325124),(259,4686036001307006525513),(261,4685941425714831745097),(265,33854018585804027250196524),(266,14093884496544566468639),(269,1139530566720929996),(271,13208337187768912715823),(272,15638241481),(276,1031430430359199906),(279,3911029531088892821543),(281,123709286776896),(282,14020097521898996146268),(284,123709555384477),(293,1010196854899879905402200621122),(296,1085473625552068770),(300,12885934133),(306,105560096284736),(307,14966956190),(308,16107995241),(309,139101106667584),(312,139103254085719),(316,37782326446705681499455508),(329,309519165997544756919495245870),(330,572025879535616094),(336,54504919637412299927791182603600052273),(339,314474553079791146386330239005),(340,1573027),(341,2576175536713955068365874802171929),(351,2150170653798176453410861072367660),(352,125908377215139),(353,8892344063958034227353),(357,1013427027301343385),(358,1139516821281816738),(359,7261909808262209505806627541467208),(360,1711436585126076507),(361,68628656699508942316479973387907293254),(362,8560262138234817020038),(363,16979378263),(364,1720444885033148487),(365,84122774044758),(375,869299742987010207),(378,1720444885033164879),(379,105014904504479),(381,761192459464155222),(387,1134976381840236629),(388,1711437685778645052),(393,14093884498192760496175),(397,80273342496835),(402,887298196832829572),(403,896305396087570564),(406,995412629462950021),(408,6815166954715201037145109479039009),(410,12986944727638753157151),(412,262474421489161483201370275844),(413,534852666298923245296348700805),(414,38388006895682650913603616),(415,7121298993149788831901),(422,72846230096353361875189910),(423,954847243776589908),(424,126035128867289459990233148),(429,4686036006805034557502),(431,4685981958111276752969),(433,1693478818444795988),(436,13826056326),(438,8264852992934283845665),(453,900804048248143944),(457,7424248318089935564405844560429126),(458,4686036001855420047430),(459,1720444885033271343),(461,15053020595190753755202),(463,923326993851793540),(465,8296352310013454361379438493581316),(466,932334193106534532),(468,1085493417432424617),(469,986377388634980484),(470,13208364209366677250121),(474,25233858661),(477,138551887888489),(481,138553766936681),(482,1026939476592099460),(483,4169432588351757869073),(484,7707630123939939599821518391328796),(486,815220259614924892),(487,702630816807034901),(490,8302007727800288780421),(491,12618144958001673658393),(492,1031448024424554697),(496,68629144009654251201440942259461283910),(497,15237582624165011775561),(498,12986944728737727979552),(500,107602256727107289643376676),(503,125354526973976),(509,123314603042287727034376258),(530,12986944727088997072925),(536,124826276857169123925016614),(555,125359358812256),(558,125352781996117),(569,981897982155915292),(572,15495837029652341907482),(577,13422633061),(583,15302459497),(603,990895282651799685),(612,981897982155816976),(613,27649679433),(631,14315123807345938309124),(632,4228177943),(644,115465033918169381509677135),(656,1540282755714834454),(657,9445818464107209556049),(659,1540300897656692758),(698,574467049787510328196177469576),(708,13429788193594314162220),(718,1135037413527748780),(723,113945944521174806136946767),(724,5829873742162616893465),(729,5756068777312087449624),(741,106114013454489),(759,126035128804232467466305562),(762,14093884489946221633567),(771,14020088513049668321325),(773,106115691282594),(776,77380144799411771899814089),(795,314474552673922235021151223861),(796,1751958533056086060),(800,1711437685778645084),(802,14093884491595489370191),(804,12618144960200965808201),(805,633901471333153050184327233708),(806,125908377215129),(820,3547423),(822,3252517),(824,3186983),(825,6235702142570351263760),(826,3252519),(829,3350823),(831,14352044320389790793794),(832,1783483730447679532),(833,1819512527466643500),(834,1842030525603495980),(839,14942340130748496445506),(849,1612345298226036774),(859,3252549),(864,3252551),(866,38388006895683748747452445),(867,3514697),(870,14610298737421724516418),(874,3318097),(879,3481969),(882,14020088513050473570349),(892,1026900988382969956),(894,900800198816596040),(898,954843394345042004),(903,3514721),(905,864771401797632064),(906,1134987379439861884),(907,80273342496894),(908,3416421),(911,3383655),(920,80273342496854),(925,38387896215219308503482400),(926,1482925),(928,1860053722890649650),(929,80273342496870),(931,684627416702812184),(935,139104395731106),(939,1008886589873487968),(942,123155503644737),(943,657604719426961424),(945,38388006967746293205024816),(946,463922444504735766),(954,3006791),(959,864775251229179968),(985,1711436585125773371),(996,125356473647241),(1014,711649014467035166),(1026,1878069770868924493),(1043,12618036865012607426579),(1049,887298197302730884),(1052,113949376025395132522635334),(1073,15369412777),(1100,108209708009455645226483718),(1111,14020088513049668362285),(1112,574469467638996422422275620996),(1113,12148088965),(1117,1026930676807311390),(1119,1026937276695650388),(1174,12618036868861838114889),(1177,1720444885033271358),(1178,1540282755446382614),(1181,262470492037476332793191841836),(1183,12618009843414641926169),(1185,3383639),(1186,3416445),(1187,37782916796576829731733536),(1188,37783433354953239219109920),(1189,7121298999746523095177),(1191,8117549264022925361292),(1194,3383679),(1195,3137917),(1202,13208364209916567396422),(1206,2271904730338006202848682145497134),(1209,38387896273767753061204000),(1210,977365238222061640),(1212,6678284360168126455881),(1215,14020088496555383365692),(1216,3416405),(1218,8006751703236677795904),(1219,1720444885033402462),(1226,1720444885033402430),(1237,1720444882952609823),(1240,16980025501),(1241,104465350074518),(1242,9297843613625530097688),(1244,3449209),(1253,1153054008711561385),(1259,14020097521897922011165),(1264,113260906021007),(1269,9298240004618901356740),(1271,1139514621721690274),(1272,14295793757),(1276,11990861078954968186946),(1279,138553766846531),(1284,14020088513050473668653),(1289,508960090515644448),(1290,8892402627796626964589),(1293,99136086640987943144570948),(1299,106115489988767),(1300,8892235963819860525192),(1301,12987070831177568067609),(1307,87421711728787),(1312,711647912471830561),(1316,38388006967746293205024828),(1318,14093884496542821785631),(1320,14496768135),(1322,103367843513964111937658905),(1323,13208364209916567248966),(1330,14093884496544566927454),(1331,104464947339399),(1333,869298643609600157),(1336,12147204133),(1337,314470321470415540720478142508),(1340,1153027619291414685),(1351,1153054008711544994),(1352,563007134200651836),(1353,572025879132864572),(1360,12987016787982039638033),(1363,572025879132880958),(1367,1080980467325198420),(1368,4686036001856091045919),(1369,14227914835),(1379,7822131125819338842196),(1380,108202919607636519171989542),(1381,38388006873161902521286687),(1383,15369412741),(1389,123709353566344),(1390,13208332683068834390054),(1392,1085491218207908002),(1393,123709823819929),(1396,12544348966810663952413),(1398,118761551241349),(1400,14496817305),(1401,14093884498192089227295),(1406,16980123829),(1408,14093884498192089202719),(1412,4612154446119847567377),(1413,14020088513049064382509),(1415,99136086640987943144554504),(1419,38388006895683750760792096),(1425,990910679573143685),(1428,981897982156210240),(1430,72846230253987597116801177),(1431,106114617516182),(1432,125906699329705),(1433,14020097521898996146236),(1437,1711436584052023325),(1447,13134568226422474448964),(1454,10603995231),(1455,72846340826363998915141768),(1458,1720444882952626235),(1459,4686036001856762134559),(1461,1004372544281444414),(1464,1720444884026400827),(1467,2271899778577775274351287710793772),(1474,1026939476592099475),(1484,711638567697113118),(1486,99517480583325),(1488,107599010100150317097787465),(1493,115465033918161135172050969),(1498,10671595667),(1506,125908578640073),(1515,140750441906335),(1521,123708548259990),(1522,2576128491667288936085707345477676),(1524,1585320401457225760),(1531,25233760329),(1536,12986944728737324982289),(1538,1008922875032420497),(1540,12027736547755672788998),(1545,14093884498193632993367),(1549,115457101809203891151839319),(1550,12544348973408069525524),(1554,11342651527),(1556,125908847075529),(1561,1085493417432490153),(1565,2150173130585465956269840052797468),(1569,12618144951404268347417),(1572,118757927362696),(1578,14093884498193834369086),(1579,881501563393400308432514744324),(1580,3837359663230054826013),(1589,1711436585126027349),(1591,10671562888),(1594,21104030009139818081447655068085469228),(1599,12987079838376689066064),(1600,111225344855152481960271920),(1604,1711436585125765173),(1605,14093884498193834369118),(1609,113945870734198511432958029),(1610,14905541226988472623148),(1612,1008912431550562332),(1618,104464746012807),(1622,1135026966690889852),(1634,12080840769),(1640,13134550211474074664996),(1643,107599010140684363212816420),(1645,123155503644725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2703023 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239a023c2d711d5 0x2c4474405184e2 0x33c3a78038810b 0x31d2024c0490072) (w 0x1a9c17540c1892a 0x69401640cb83ca 0x40e00488e6819f 0x46e3e680090f9d)) (q (w 0x3ba09bc2f31949 0xf6c10940ef82ea 0x2460e80d0829b 0x5c6267852082cf) (w 0x235a0adc6e502b5 0xcbc1a841038206 0x5c00941838af2 0x2444140138036))) (q (q (w 0x29c466b40179102 0x156c19787190306 0x4e20d80128037 0x2cca0c1c67f09dd) (w 0x4820c7cc8b12ae 0x152090c94312aa 0xd1c16a405581e2 0x6b61638002834b)) (q (w 0x2462bc857f0121 0x2a4a0d7c27f0005 0x28520a2c491028a 0xd740b041bb8b3e) (w 0x71e26a83e4838b 0x72e48f802b11b9 0x74e05183ff06f5 0x11cc65682ad1651)))) (q (q (q (w 0x66e0cd800283bb 0xa0efc27d0005 0xb1400141e58502 0x6860d0800283f7) (w 0xa100c26d05b9 0x1cf400141a38346 0x8164f780028407 0xa104c8630005)) (q (w 0x2bf4001420d8f92 0x8465ce8002841f 0xa093c1270005 0x2b3c00142199166) (w 0x88e4bc8002843b 0xa113c9b10005 0x30cc001422b879a 0x8c65988002845b))) (q (q (w 0xa11bcae10005 0x78c001423b9932 0x8fe1368cc483c7 0xa050c0a10005) (w 0x1cc00142298452 0xde01b800280e7 0xa074c0e90005 0xd400140d981b2)) (q (w 0x16e02d8002806b 0xa019c0330005 0x6c00140ab8156 0x6e16d81088007) (w 0x3a4118854b02a1 0x9a408b823482a3 0x23c4410815111d2 0x146c2d082ce822f))))) (q (q (q (q (w 0x1c7c36686c111d6 0x1d2c3a485a70006 0x23a413485790bd6 0x126c0ae81ad0462) (w 0x17b408b849f0912 0x23b411b818b11e2 0x79c46a889d1042 0x56a001c02d039e)) (q (w 0x15e42d38c6b01d6 0x25543a589450bda 0x45e3a886df0e92 0xa7c24f80d70105) (w 0x18940108a8f02ba 0x1d2c402811711e2 0x227441088ed0bd6 0x62c0e781e711aa))) (q (q (w 0x15742ac80068107 0x9430540838106 0xb431282c31396 0x23c42a988ea804b) (w 0x624410854b004a 0x3e416d41178006 0x3e60168be308ce 0x574535894b0035)) (q (w 0x6c42a285e515d2 0x168462a82df050a 0x208416d8b2f11d6 0x62401681cf03ce) (w 0x1c7c3a589810316 0x45c2f5874912aa 0x2354001808311d2 0x4d624f81348037)))) (q (q (q (w 0x2720a8c1290059 0x3c43f984eb09c6 0x23ac6458c5502a2 0x3e446181e90036) (w 0x227447685b70dca 0x79c0c585ed0312 0x1d2c4a28981039e 0x45c2f5874912aa)) (q (w 0x2354001808311d2 0x23c42b180248037 0x208404188e90036 0xe0018189005a) (w 0x2a416f8b6b11e9 0x62412f8463062e 0x23cc3128003005a 0x23aa00dc8f1039e))) (q (q (w 0xc029801b0aae 0x6e4788821046e 0xc012c46315d9 0xb6c086405391ce) (w 0x239c001846300a6 0xac00487f080a7 0x4e20780128107 0x223a04ec4630471)) (q (w 0x2406840a98072 0x213402d88f081a3 0x163c2b0853480b7 0xc47340f98682) (w 0x213208bc43d0922 0x14c44141518412 0xe8421780b282b7 0x154045894f074e)))))) (q (q (q (q (q (w 0x322007c00f001a 0x193466d405582ea 0x3260d1802c8167 0xa1c3cf860b062d) (w 0xb042e785cd0512 0x68c1a283a90c9a 0xd142b08535005a 0x7a4071853883d3)) (q (w 0xd1401683850ac2 0x118405940e3978a 0x68c29d40b3978a 0x213c2b083450166) (w 0x2242059cbc508c2 0x193411f41a38156 0x25cc0dd894883d3 0x15d42d941bb8bda))) (q (q (w 0x1e5415d853b0382 0x3740a3834d050a 0x304c3d7853f08be 0x1d6c4a189551266) (w 0xc440d4829f0bfe 0x1ee426b85ed0376 0x7a43cf825f0c16 0xb043d4802b0f6e)) (q (w 0x2cc07185610c9a 0xa241a283a90902 0x8b401640b3805a 0x30a41a280b301c7) (w 0x6ee104802c8167 0xb20f4c25f0059 0x974016407580ea 0x1c7c52b8458845b)))) (q (q (q (w 0x13542d183611286 0x4c626b81308463 0xb211cc4dd1355 0xa1c10441a18342) (w 0xbdc5588794847f 0xac3db879905be 0xa1c00087a70406 0xa6406142418f3e)) (q (w 0x26cc0dc81f30e8e 0x80c3dc8241050a 0x8fc1f782190f32 0x1e7c14387a9005a) (w 0x8fe3cf8287035e 0x1e7c06283ef0001 0x90e01580c48483 0x1da44dc83ef0bd5))) (q (q (w 0x9263dc8af3048b 0x1e543d482430f6e 0x1e9c10c874701ea 0x1e7c01682870482) (w 0x9243ca424f847e 0x1edc3d4824f01ee 0x1e7c12087a70486 0xa1c0168209047e)) (q (w 0xb8c5f2423f8f3e 0x31546458c9316e2 0x28243a489550b42 0x9062f6874b128a) (w 0xbd42d584e507c1 0x1ea2121c9551286 0x67c01642498056 0x57e124815e849f))))) (q (q (q (q (w 0x1edc3dc82451601 0xbcc3ca82df0f52 0x158c069424582be 0x18941288591005a) (w 0xec1ad40d38f32 0x9143d780d30f6a 0x1e64305815f0f6e 0x1ee416f82f105da)) (q (w 0x1eac01d8b6681a7 0x2d9a124c7b90f6e 0x92405987a50aae 0x9143d780d30f56) (w 0xbcc3ca87b905be 0x1dba069c15f0f6e 0x5b45358217011a 0xb439d8793033e))) (q (q (w 0x1e6412885910d8a 0x1e9c24884dd0bda 0x1401d8144811b 0x34c114808d0f4e) (w 0xbcc3ca815f0f6e 0xbb43cc860b0f72 0x1eaa046c2df05e2 0x236069808d02f6)) (q (w 0x5ec3d583ef0289 0x1edc06987a7011a 0xbcc3dc879502be 0x3224341408d800a) (w 0x239400488f481a7 0x67e0ba894682bf 0x85e20481750a09 0x49609289e102ad)))) (q (q (q (w 0x55e3c180090f09 0x26e275809b029d 0x2352093c1270059 0x16a114c12718b2) (w 0x9160a888e90ab2 0x45c4a2823500b5 0x23a412285eb0e96 0x49c46a405b82a2)) (q (w 0x13dc47a805b046b 0x16c11388f280b7 0x92401b82348493 0x9142f5875309ee) (w 0x8d627b8126806f 0x230c11a81ef11a9 0x9142f5874b0066 0xdc5ae815111d2))) (q (q (w 0x5d411440338322 0x13dc01987850812 0x16c479803511e2 0x23cc04f81df048a) (w 0x78c016403380b6 0xdc5ae80330f9e 0xb2019c0531042 0x66c016403583b6)) (q (w 0x16e033802c806f 0x234c3c88b090fbd 0x54626b8aa680cf 0x1d244aa82f51071) (w 0x213c074845682eb 0x235c41280010a96 0xdac02040e98066 0x66e13485b7091e))))))) (q (q (q (q (q (q (w 0x66c0008a9311c9 0x1cc14f80330412 0x1ec01681af013e 0x27c03981ad01d2) (w 0x2b6a03dc127035e 0x3b407981ff017a 0x3a603d8181046e 0x23643f884e9031d)) (q (w 0x1cc14f80f101d2 0x1ec00581af013e 0x834084409f8066 0x182c044809f1366) (w 0x6ec0d781fb0302 0x118c074810c813f 0x27c47240e980f6 0x8dc07488db11c2))) (q (q (w 0xcc03d800b0302 0x1d2438f82d28067 0x1ee2d085eb06ba 0x204fc5530001) (w 0x126430140e9830a 0x39c1c741278562 0x66e23083d4831f 0x1fb20d6c00b0f4d)) (q (w 0x1fc2050c7bb0142 0xd3a0edc7f30016 0x3cc00e88330596 0x5940ed41e381da) (w 0x1dca0f7c46302ba 0x1eec3f6817300da 0x740368770841b 0x3b4106816502d6)))) (q (q (q (w 0x7bc0868a510226 0x1e14005878282cb 0x5740b9806103df 0x5940788af108c6) (w 0x2c612870482bb 0x42401682fb0252 0x3c451b8af108c6 0x80c17b412982ba)) (q (w 0xbc0f241658096 0x1fcc45d8000805f 0x1dc0f7816b0fe2 0x119c23181290412) (w 0x78a03bc02d021a 0x87406281e38016 0xb6a104c2fd0552 0x5ac0ed41e383c6))) (q (q (w 0x78c03680bd03de 0x4bc17e82a900ee 0x2fa036c12902ba 0x31400587f1117e) (w 0x4a411380730316 0x118c09781090412 0x574036811308ce 0x1d5c0b787ec80db)) (q (w 0x2f6520836c80ef 0x1dc0b78219109d 0x1b407880f301da 0x5dc05087e480ef) (w 0x3b405e80770fea 0x1de03680f101e6 0xbe03b802f0211 0x4240b28a370ead))))) (q (q (q (q (w 0x1843c340a18552 0xbc05087d102e6 0x1fd403682fd00ee 0x19cc01640a180da) (w 0x2fe050817f02ee 0x1e243c082070f09 0x1cc084817f00ba 0x31c0868465044e)) (q (w 0x1dc05f81e5087a 0x28dc3af40738142 0x1cc60280bd02ca 0x2840bf8109017e) (w 0x1dc03682fd0552 0x18405e402f805e 0x1b403b802f0286 0x1b6145823e805f))) (q (q (w 0xb2017c2fd005e 0x299c01640738372 0x28607f832480ef 0x28419282890301) (w 0x2f60f087148143 0x1c5205fc0fb01fd 0x1c4a07fc7310056 0x3fc10d4129850e)) (q (w 0xe941cf87150756 0x3440e540bd817a 0x4e213801281ff 0x342034c62500d1) (w 0x15b44b6412f8c6e 0x5762b58b768287 0xe4a0b2c2890555 0xd84121416b8a9e)))) (q (q (q (w 0x37e2a980de82df 0xb20b9c57f0541 0x95c016418184aa 0x6fe0df802c8373) (w 0xb20e5c24d0059 0x1bc016407d80fa 0x7260e4802c80df 0xb20dbc1b70059)) (q (w 0x70c01641c18382 0xb60ec802c8387 0xb20ecc0c90a75 0x10438941db83d2) (w 0x78605d828b0512 0x73607381cd16bd 0x78e3f68c6f0e8d 0x14ea0c7c07d031d))) (q (q (w 0x182c19f41ef81b6 0x740db81290413 0x1d5c3af824f00aa 0x73401a802d07ea) (w 0x76403e838d165a 0x153c2ab86f90dfa 0xc9c05080bd0a96 0x15638281ff017e)) (q (w 0x1bf43ab8207018d 0x2f423284630e62 0x1c7c265420d887a 0x63c37e873115ba) (w 0x1be405081ff041a 0x8360d8818d064e 0x1d0a10cc465071d 0x31a10dc24f041a)))))) (q (q (q (q (q (w 0x17ac3a589450612 0x1c4c104801d0562 0x65c0ec8577050e 0x6dc3a1820d0aae) (w 0xe941d580bd0436 0x86437e81bf087a 0x63419381c10386 0x11940c741978142)) (q (w 0x6fe0ec86f8831f 0xc6418b82970401 0x67a0e1c2cb0c4a 0xa120cfc2b10932) (w 0x251c0b687ed05de 0xa6c09641d9817a 0xa7c05a83110276 0x113c083848103b2))) (q (q (w 0x10140cf801d089a 0x1d7c04981c30eae 0x1c4c0f4802d00ba 0x15dc2c783ab050e) (w 0x14d40c68197049e 0x2cc06d81ef0dfa 0x2f42fb80a103fe 0x1c5c1038730803b)) (q (w 0x4a205ac0bd0e86 0x1c5a094c1ff03d2 0x4b616f80bd1562 0x1cc409682f30fd9) (w 0xa1c3898625062e 0x157405a87570252 0x2fc193818f0dfa 0x2840ff801d0df2)))) (q (q (q (w 0x2fdc2a581be803b 0x78a05ac0a10bd6 0x7c419a84c900ba 0x1d5c05a87530e1e) (w 0x119423184810dfa 0xeac1d2844d089e 0x1c4c1548731073e 0x3ec050801d0066)) (q (w 0x7340498140803b 0x32437c82230dfa 0xa7c0ee81df006e 0xe9419380a103fe) (w 0xaa41d5839f098a 0x1d5c05e85f70066 0xcf201bc01d0e0a 0x1d7c38b873102fe))) (q (q (w 0x2f405081ff039a 0x24e15483270e26 0xdc04982230df9 0xcc00e87050eae) (w 0x28407186f9017a 0xe7c00e819d03fe 0xcc15483a50756 0x12440ce8756806f)) (q (w 0x2f400e8705006e 0xaa41d283ab073e 0x1543a140378066 0x4143871303d2) (w 0xdc00e87050e62 0xde0bc801d83fe 0x5ac21c83a30e69 0x209c1ae871f007a))))) (q (q (q (q (w 0xbcc03440559286 0x29543ab87ed0127 0x1fc0998055040e 0x21c3638ba106f2) (w 0x1d4c38c89430e3e 0x2ec18d874b0e92 0x1c4c2ae81ff017a 0xd7437c851b0516)) (q (w 0x743a381e10e86 0x1be40f08bf70e62 0xdc071801d0e8e 0x68a00ec1ff0142) (w 0xb202ac2890516 0x72c0f940a180fa 0x11940d240b58372 0x15fc640400d801a))) (q (q (w 0x1c0434384a3048e 0x43205dc6850c72 0x16c00e40bd81da 0x12c00e40bf8226) (w 0x3943e5404b8226 0x7c56d80310596 0x26ac16f86810096 0x118c05e84e91602)) (q (w 0x2f401280be8063 0x13a406f87ae804b 0x26545cc87fe8097 0xac3d340bd9602) (w 0x12c3ca40bf8f6e 0x17c05d404b8512 0x17ec03281d30562 0xa1c149893b0612)))) (q (q (q (w 0x17e2f686e50abe 0x284c246803111f1 0x149c0a4814708f2 0x1b9434080e500be) (w 0x1c3c36f82e905ce 0x250c4aa83e30d8e 0x236c2f68aa7128a 0x1d243a987511372)) (q (w 0x448b84e90e96 0x1fe446489110bd6 0x142db80cd008e 0x2302018c04b01f6) (w 0xd7c468804b8056 0x27c2a985a1052a 0x152427880bc80bf 0x1d2438f8955015a))) (q (q (w 0x20043f7835d0bd6 0x16dc02f84e90106 0xc601885530b42 0x2c8a02fc28702b5) (w 0x3408840ad865a 0x2f603e88250177 0x8ba064c1a103c9 0x151462a80eb05ce)) (q (w 0x1c8439c87670a86 0x6ba071c5ed0b42 0x2ea040c44b0102 0x2f205dc8ff01ce) (w 0x235c462897501ce 0x23dc14381ba817b 0xde405a852281cb 0x167c539803f051e)))))))) (q (q (q (q (q (q (q (w 0x2b741d688af1132 0x39401fc35d0bda 0x209415683090aee 0x1b1c38f874b128a) (w 0x19ec17e862b0ea6 0x5bc4a186490736 0x23fc05e835d072a 0x1d2447d88a10482)) (q (w 0x14448080010bd6 0x15dc01f815c816b 0x2d461d86411616 0x19241ca839b0cf6) (w 0x17b441280bd06ba 0x250c3a589450002 0x1d4c363816f0e3e 0x23fc17e862b0e92))) (q (q (w 0x23ec2f588a10482 0x16201fc0511202 0x42402b81c90382 0xa140d886a311ee) (w 0x13a43fa82f301e2 0xe541cd867b038a 0x23ec450835d0c92 0x1d240b7871f1286)) (q (w 0x24042f587530d8e 0xfe01f888500a2 0x1fd42748c8b0175 0x23144ba807d1892) (w 0x446b8825007e 0x24042f5874912aa 0x33c00e403f80a2 0xd403980ed00b3)))) (q (q (q (w 0x22140f481db0212 0x23fc03e81bb050e 0x155c22b8553118a 0xfe47c803f0a96) (w 0x2ee3ae80b59206 0x25944c381ab057d 0x17b428d8a730c32 0x16140c98528817b)) (q (w 0xf0c05983ba81cb 0x4460e7888081d7 0xda012c4630049 0x8fa01bc05b00e2) (w 0x23c465405b8512 0x4a61328880811f 0x7aa096c0b511cd 0x6c4564413b83f2))) (q (q (w 0x4d606b81348283 0x119c0a3c07d0225 0x56e13a81668293 0x1eaa0aec1770849) (w 0xa1c1194167825a 0x1ed42af87a482d7 0x5e6036888482ef 0x178421d80650671)) (q (w 0x5c422d845f003e 0x7e46e80dd069e 0x5c644380330f59 0x6400880150039) (w 0x88406780348023 0x443a7401580ea 0x5fe12780348033 0x75208ec11d0249))))) (q (q (q (q (w 0x12444484125819e 0x124446d418d910a 0x26d43d3418f922e 0x65e18388e48327) (w 0x2e40db85d103b5 0x12dc045806f14d6 0x18e00881e900c6 0x182a010c0110041)) (q (w 0x1be0088a790302 0x29aa044c0110111 0x44166408b8022 0x60600882048173) (w 0x8420cec0111161 0x44128419f8022 0x68e008860a8343 0x8220d2c01105ed))) (q (q (w 0x8840bf40118022 0x1c7c0a0818682ff 0x32a0a0c35d0b42 0x25540f68933072e) (w 0xc42065c4df1286 0xabc30341878116 0x17b4609823914e6 0x2442d189f88357)) (q (w 0x22a048c5c70b8a 0x42204bcbd7012e 0x1bc18a41b9806e 0x4740d0406f8c4e) (w 0x3c4142831104c6 0x2ed40dc411d85e6 0x36c09241a181e2 0x138408c85ee824b)))) (q (q (q (w 0x6e607680368233 0x4da05dc0bb1109 0x6fe5da801d00e6 0x1ae03a806b0039) (w 0x40a03ac0f70039 0xf2004c0090222 0x1eb201ec4cf09aa 0x13fa07bc7a50166)) (q (w 0xda2081c5010662 0x1eba026c389009a 0x11c48b41c18512 0x70e24281d0808f) (w 0x87c0b981f701a5 0x1a3c04881830d6e 0x8e1bc80230d9a 0x238a048c1cf1105))) (q (q (w 0x24447940d38222 0xdac0bb807a8123 0x7043da809f017e 0xa243dc81890512) (w 0x15b460988fa80f7 0x5ce13889008223 0x2340be80690f55 0x6242f5874900f6)) (q (w 0xa243cf81c10aae 0xdd2034c2890f72 0x1ee1fe849512fe 0x17d2034c28700d1) (w 0x244473417789ba 0x70606988d68307 0x230207fc0ff11d9 0x34a0e4c8c301a2)))))) (q (q (q (q (q (w 0x1440c1800b0056 0x12e02588c280a3 0x61c03581b70059 0x402016c2f3176a) (w 0x1254125406b81d6 0x1354099850281d7 0x239c00d88828203 0x4ce003887e8037)) (q (w 0x3f443d80bd110d 0x4cc05480b3000e 0x28c2c18b4e830f 0xe00188828147) (w 0x73627286450a11 0x2fa046c08d0621 0x16dc01d40bf81a2 0xa2402d8069000e))) (q (q (w 0x1ee40718794839f 0x14a40cd8719037e 0xac413982af0f26 0x73c3d2817b0f62) (w 0x1c2bc87af0a36 0x62405f805b00d2 0x2ccc3dc40e38512 0x38c2f5874b128a)) (q (w 0x2fc02d8069000e 0xa243d581cf0312 0x1341ce89ea81c7 0x8841a283d90026) (w 0x1c2db80e30f5a 0x1e943d5817b08c2 0x2fc02d85f700d2 0xfba009c2890312)))) (q (q (q (w 0x4843ad404d8512 0x23414f85ff0f5e 0x1ee421a84d70bda 0x13405987a70326) (w 0x1a43d280130bee 0x62405f805b03d2 0xb43ca404d8512 0x1943c984850356)) (q (w 0x135c2f689d71526 0x7a43d280e7000a 0x1e9c07b80bf00b6 0x1d2c4a280690002) (w 0x1d4c387874912aa 0x624009804d0bd6 0x2f2016c2890f5e 0x9bc15187410872))) (q (q (w 0x135c2f6802d00ca 0x1ebc28d80e50f72 0x251438f89550e1e 0x1d243a980f70e32) (w 0x42f587a70e96 0x1ec40028069009a 0x6240098289017e 0xb4144803a805b)) (q (w 0x255460d87b88077 0x17ac05f87af0e92 0xec01687b50026 0x17c009c2890312) (w 0xb6c0388112805b 0x4a01dc013021a 0x434009404d804a 0x2d4012813880b7))))) (q (q (q (q (w 0xd2016c013005a 0x85a02fc05d045a 0x2c3c3c2832913e2 0x157c009805700ba) (w 0x79c143801680af 0x1c60ad85fe80d3 0x1c2046c75b0dba 0x1c62488981128a)) (q (w 0x4c08981b900b5 0x374030879080b7 0x200c5ae87651802 0x4c012812d0342) (w 0xf448740b39232 0x1ec54880db125a 0x19c24c82b100be 0x4c07d80050fbe))) (q (q (w 0x1c7c4a1874b128a 0x17ac3a986c70e92 0x2464469835d0b6e 0x10f406388d30166) (w 0x17ac3a9870f025a 0xf60098259004a 0x49c14f806f0fbd 0x286c011857f00f6)) (q (w 0xd740e184030462 0x23c48c88d31252 0x1b1c38786df007a 0x1d4438c89450e3e) (w 0x17ac3a587490ea6 0xac21e80fb000a 0x4c12c8025025a 0x8e015892b030a)))) (q (q (q (w 0x8c01ec46500b5 0x3c16d40238026 0x23d2007c4c10212 0xa1c44440238046) (w 0x19e10380a480bf 0x17c033804d0259 0x4a026c0130046 0x5d2026c04d007a)) (q (w 0x1204242814306b2 0xc448a81e90352 0x275c03287d50342 0x1d4c11289450e1e) (w 0x5442f582950e96 0x17b400980fb000a 0x1e22018c8c909ae 0x6843ea80ef00c2))) (q (q (w 0x22a033c01301e2 0x1be1888285036e 0x1c1c4aa8b0105be 0x17408387891802) (w 0x16203dc4d70026 0x42401a80ed01e6 0x69c0cc805b00f6 0x3340f480670ff2)) (q (w 0x2324018854b091e 0xe2a018c4d70026 0xa144638107024a 0x22c24281b70356) (w 0xc4402d81a90fde 0x275c03287cb0342 0x1d4c4a289550e1e 0x17ac16f874b0e92))))))) (q (q (q (q (q (q (w 0x17b407d800502a2 0x135c06f803903d2 0x1660098031040e 0x1f2c07780610f01) (w 0x18600980f10342 0x25140a7809b0131 0x1d9c24a84850cd2 0x2c0458b81f50eda)) (q (w 0x5b403782df0346 0x41c0618781022a 0x3ec002803700ba 0x37c01c81e91196) (w 0x1f2c02d80590906 0x135c03087ef034e 0xde0098031040e 0x42401a80cf0715))) (q (q (w 0x1642a5848f006e 0x81c06f803903d2 0xc626b80130062 0x39c006819d021d) (w 0x4b401e8030801b 0x4c011804d004a 0x3603e800c8063 0x249c0be88d108ca)) (q (w 0x135c2f580df0e92 0x11c0358025025a 0x8c009802b0062 0xb6c2408062804b) (w 0x23c4116806f0352 0x2d9c645878505be 0x6843f98b5d1802 0x255438789d70f9e)))) (q (q (q (w 0x1d2c3a48753128a 0x8c46185570bd6 0xa1c441805311d6 0x4c01e80250026) (w 0x23c402b81088063 0x3c40d080190f9e 0x60c441801311e6 0x17ac3a9870f0d8e)) (q (w 0x230c2ab8031050e 0x1f3a01bc02511d6 0x17400788f1015e 0x2d7460087850032) (w 0x1d4c38780370fe6 0x220c04881830bd6 0x8c4618557050e 0xc401288f311d6))) (q (q (w 0x3e009803d0026 0x232011c0e911c9 0xc621a80258242 0x1f7c01bc2b104f1) (w 0xd40088191079e 0x76c0f481b702fe 0x24a40cb82871126 0x4b403e854b03ae)) (q (w 0x8c00080d1013e 0x23940af818b1232 0xc2011c013001e 0x17dc4408129031a) (w 0xa1c26b84f70bda 0xc6011800f00be 0x3c018816b0259 0x155c0be40318026))))) (q (q (q (q (w 0x3c0188068807b 0x16ec3ba813c8063 0x142402183711812 0x1d9c49a8c7f1826) (w 0x403886eb0e12 0x2acc0c7812f09ae 0x17dc007802d11b6 0x1f32016c0230bda)) (q (w 0x1c3c4eb801f00de 0x1d243a989451286 0x5442f582df0e96 0x37c01c81e9001e) (w 0x8c009820709ae 0x1e0a00fc031005a 0x3e407780951452 0x540bf80110f9a))) (q (q (w 0x6dc00f854f11b2 0x230403e80e703b6 0x37c01c81e9001e 0x8c009820709ae) (w 0x9200ac031005a 0x5421a80010922 0xb401185ed09ae 0x7141798ac6802b)) (q (w 0x18940f48679062e 0x50432488e10d1e 0xe543a4894302de 0x142ab835d0bd6) (w 0xb4018802301f6 0x54096800b11ba 0x1fc200fc00f0026 0x37c03e84e91892)))) (q (q (q (w 0x7c4ba80071182 0xb40188023001e 0x4c00a812d0016 0x1242ab820a802b) (w 0x3440e084d701be 0xbf400a81e7008e 0x5600780230062 0xa1c00184690075)) (q (w 0x189a00fc00f002a 0x1f3c14f8097023a 0x51409a8a930fe6 0x17dc47a80fb000a) (w 0x8e08b8013025a 0x443e780d7006d 0xd40bf81b70322 0x23a447881e903b6))) (q (q (w 0x8c2a5854f0aa6 0x220c08b801f00fa 0x235400982870006 0xe00a88eb001e) (w 0x8b42e2840902ad 0x2e42d08311047a 0x6417981b711e2 0x60c47588f50b96)) (q (w 0xc00981e7002e 0xa1c2f587510dbe 0x23c2008c00f002a 0xfea00fc0170032) (w 0x17cc02281b50cf6 0x2dc2188177004e 0x7c2d08aa114ca 0x443f98b5d0472)))))) (q (q (q (q (q (w 0x1c7c4aa870f0dbe 0x17ac3a487530ea2 0x23d400980fb000a 0x60c0f388eb11da) (w 0xc0078015050e 0x155c2a980488023 0x79c14380170022 0x3c00a88eb0006)) (q (w 0xd1c19d80ac8007 0x261403c810b0efe 0x1924539400f90fe 0xc0dd4011875a) (w 0x255416c81748027 0x120424281430e92 0xc4c60980650792 0x17b426b81510262))) (q (q (w 0x25543a589450f62 0xc3a9870f0e92 0x10e42468118802b 0x7e00181e4802f) (w 0x15fc011c4a10c81 0x50c2ab81c4804b 0x44407584850cf6 0x19428081c70626)) (q (w 0x251427b84d71826 0x1c3c3a489550e96 0x6f2013c5ed0ea6 0x2c0400b821505ce) (w 0x5e4a280250bda 0xc3d480331105 0xb600181ae804b 0xa32018c00303f5)))) (q (q (q (w 0xc04440358006 0xe60018202806f 0x83a01dc0030301 0xc0cf40438006) (w 0x1260018222808b 0x8aa026c003044d 0xc11d40538006 0x1660018c5680af)) (q (w 0x2aa02dc00301b1 0xc020405d8006 0x17e00181308083 0xca030c00302a9) (w 0xc01740338006 0x18e0018080805f 0x5c2033c0030191 0x31444140038006))) (q (q (w 0x1ae09183b480d3 0x2a4c5ae829f144d 0x1040f4855d02ca 0x9447688e911e2) (w 0x1ac009849905fa 0x4c47688e9113a 0x9402188f2804b 0x1a447380610f9e)) (q (w 0x2d3c0ca8588804b 0xe34194805919a2 0x19d4393816106ae 0x1b3433f83f50cda) (w 0x2fa428180e700fa 0x1c3c080804b02ba 0x1c644a1871f007a 0x146c3a587490ea6))))) (q (q (q (q (w 0x34426b854f06c6 0x2c401780d501fe 0x4c015804d0236 0x1405f8163008e) (w 0xf6012805b01a2 0x72c021c0e70141 0x81c02288c7036e 0x1b54081404b8026)) (q (w 0x19464a80c10022 0x7f44a1871f0e1e 0xb842b685ab128a 0xa543a587490ea6) (w 0x153c28d85eb154e 0x1eb2008c5ed09ae 0x4448587d30096 0x17b426b811f000a))) (q (q (w 0x4c48240118026 0x9e0138bf68097 0x6dc0e580431192 0x1f5448a802f008a) (w 0x17b426b811f0096 0x4600280110f5e 0x4a443f89850019 0x221c2a782070002)) (q (w 0x223c3cf88890026 0x36012803d0022 0x460db82f90509 0x3440a9802b00a9) (w 0x192a017c025001a 0x167c02280390396 0x59414a80e70f8a 0x135c103854f10fe)))) (q (q (q (w 0x4c44588870bee 0xa2c44780251112 0xbc2fb862b001a 0xbe0158890801b) (w 0x3401ec02b00b9 0x545fb4043804a 0xc02082070aba 0x4c01982fd000a)) (q (w 0x1361b58040802b 0x4c3e987c7004d 0x84c16c893e804f 0xacc4a189550ff2) (w 0x25cc38382250522 0x12645158b17067a 0x81c2f684d7004e 0x9e0068041004a))) (q (q (w 0x4dc01381690b51 0x34033801d00e6 0x1342378b8500c2 0x940068033002a) (w 0x4aa00ac0130086 0x9400681e70032 0x12446d4019802a 0x6402082070096)) (q (w 0x360068025002a 0x5600980851219 0x9426b80df008d 0x37c0254019801a) (w 0x3c3be402789ae 0x1f141e3879f0806 0x48c08288af0276 0xb445b280651276))))))))) (q (q (q (q (q (q (w 0x1b7c112856d1666 0xa544a289550e1e 0x1d4c3a885a7154e 0xed42ac874b0e92) (w 0x1421e85ed09ae 0x3401280270af2 0xa2c443400f8032 0xf5c0fe40278026)) (q (w 0x2d94032893b020a 0x8942b68b3305a2 0x25144a189550e1e 0x1d4c2d38aa7052a) (w 0xed42ac874b0e92 0x17b42fb84d713fe 0x9c021c0130af2 0x640068025001e))) (q (q (w 0x236404f804a801f 0x2abc14a40278026 0x16dc26b85590002 0x9400c800f004e) (w 0xf4012400f801a 0x1843c94027801e 0xc3d8855900be 0x4c01982fd000a)) (q (w 0x18402f87d2800b 0xbf4452890704d2 0x9400280430026 0x9c007800d0b6e) (w 0xc0c98052800b 0x4c2fb803305fa 0x4c0a588d8804f 0x6401385b70086)))) (q (q (q (w 0x94006800f000a 0x140b98024800b 0x9400280ba801b 0x1fd452a88f8801f) (w 0x19c00e8073026e 0x250c002802502ce 0x2fdc2378749170a 0x9401f804106d6)) (q (w 0x4c007800511ee 0x48c02b800e8033 0x23ec45085590bd6 0x1447b800d0032) (w 0x1040bc400d8026 0xfc47b80010aba 0x14012800d11ae 0x1564000400f8026))) (q (q (w 0x23dc00688d7001e 0x60098025000a 0x1fda002c01311d1 0x2bc415684811596) (w 0x118c04e87d315c6 0x5400187ad001b 0x14000800b11b2 0x1d400840038026)) (q (w 0x3e0338045176a 0x13a407087651209 0x221c04980070fee 0x242c00080030516) (w 0x28a001c013000a 0x31400d40058a9e 0xb200ac00109ee 0x3c400881e70076))))) (q (q (q (q (w 0x118c2f680628033 0xcc135823300b6 0x174017401b8002 0x2c27b80d300a2) (w 0xc8462187ea804b 0x15b45d587fa804f 0x26ac1cb814c805f 0x542748bab009e)) (q (w 0xec2f281fc8077 0x29c59d403b9886 0xf40658186807b 0x54000813308c2) (w 0xf644589550e3e 0x5642ce82670c21 0x421380e70bba 0xc4016403f8026))) (q (q (w 0x40498625007e 0xcc3f4403183d2 0x160c011403f8f2a 0x146c0fe80bc8047) (w 0x5401d80028083 0x10e23081468077 0xf12022c2fd047e 0xbf4022823f08c6)) (q (w 0x4145801300ce 0x8fc0a48000808b 0x4fc023404985fa 0x643f88bf70e92) (w 0x5400180d10392 0xa1401c81a48097 0x1c7c1ae86a30362 0x5400185eb0e92)))) (q (q (q (w 0x29343f8813901e2 0x23042f5874912aa 0x400a800b117e 0x12402580130bda) (w 0xa2c02282fd047e 0xc4021879e8073 0x13a40e240438002 0x8fc04987af007e)) (q (w 0x1d2c3a489450036 0x10c0998bf70aba 0x17dc01a86990ce2 0x400a8039004a) (w 0x14539401b8006 0x1c644a281fd0196 0x2a9c3a5874905ce 0x146c2a785eb052a))) (q (q (w 0x222c43d80030bda 0x1f1201ac01509d2 0x7f40078005007a 0x1d243f48719128a) (w 0x17ac28d80350e96 0xdac01880fd1112 0xc2f685f70072 0xd401d40058026)) (q (w 0xe8c01483e88063 0xe6c15287b31676 0x1fc1bb83790082 0x21c0b78649104e) (w 0x157421e851b06ba 0x255438f89430e32 0x8c3a986c70e92 0x545fb874b128a)))))) (q (q (q (q (w 0x1f1444480238006 0x222c01887e9001e 0x250c3a5855d10f6 0x4cc5fb874912aa) (w 0xc01c8001000a 0x157452a803a801f 0x1d244aa89430e96 0xa6001801517ee)) (q (w 0xa43fc80230f75 0x840498027005e 0x1d244a18955001e 0xc002813317ee) (w 0x6c01c8001002a 0xe40008015004a 0x8cc01981ac8007 0x1c01487f0800b))) (q (q (w 0x1400a80010016 0x2411981e70126 0x400a84f70006 0x8c48a40038072) (w 0xcc3da80610fb6 0x238401c888f0152 0x54000812b0016 0xe001891b116a)) (q (w 0xc3b183051491 0x1418181b2800b 0x1600282ff0006 0x220c03082a70f9d) (w 0xc2ac88ed113a 0x31427b818311d2 0x37a003c0130002 0xac00c808309d2)))) (q (q (q (w 0x1c001805b017e 0x1c00080250516 0x3d40084009808e 0x1dc016801d006e) (w 0x73400b87f705e6 0x1d2c3a4894312aa 0x2c00688d8801f 0x1b40008009000e)) (q (w 0x4e2006c01305fa 0x240068005008a 0x3c2f540058002 0x221c13480610fa6) (w 0x16dc27b88a5120e 0x24003800b0006 0x4c0008067000a 0x2ccc14f802c8003))) (q (q (w 0x15642f5874b128a 0x600480030002 0x31c00f400391ea 0x2392002c001087a) (w 0x4c001800508ba 0x2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h60 h64 h74 h80 h91 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2703023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3979,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),Z2025,(R Z3183 u58 58)⟩,⟨⟨Z190,Z4068,Z190,Z190⟩,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z2329,Z3521⟩,⟨⟨(R u28 Z568 28),Z4139,(R u28 Z568 28),(R u28 Z568 28)⟩,Z1609,(R (R Z2458 u44 44) u64 64),Z3749⟩,⟨Z798,Z1859,Z2768,Z3906⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),Z2051,Z3305⟩,⟨⟨Z335,Z4085,Z335,Z335⟩,Z1504,Z2349,Z3598⟩,⟨⟨Z650,Z4159,Z650,Z650⟩,(R u37 (R u1 Z1677 1) 37),Z2547,Z3786⟩,⟨Z923,(R u101 Z1891 101),Z2811,Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4017 u20 20),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1196,(R (R Z2138 u44 44) u58 58),Z3328⟩,⟨⟨(R u1 Z420 1),Z4103,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1533,Z2374,Z3645⟩,⟨(R (R Z723 u74 74) u80 80),Z1750,Z2606,Z3833⟩,⟨Z1018,(R u101 Z1933 101),(R Z2880 u64 64),(R Z3943 u20 20)⟩⟩,⟨⟨⟨Z156,Z4036,Z156,Z156⟩,Z1227,Z2260,Z3430⟩,⟨⟨Z519,Z4120,Z519,Z519⟩,Z1557,Z2395,Z3710⟩,⟨Z778,Z1782,Z2685,Z3876⟩,⟨(R u21 Z1053 21),(R u37 Z1974 37),(R u57 Z2924 57),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3983,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1106 85),Z2031,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z262,(R Z4072 u115 115),Z262,Z262⟩,(R u60 (R u28 Z1410 28) 60),Z2335,Z3546⟩,⟨⟨(R (R (R Z612 u74 74) u80 80) u92 92),Z4143,(R (R (R Z612 u74 74) u80 80) u92 92),(R (R (R Z612 u74 74) u80 80) u92 92)⟩,Z1634,Z2472,Z3759⟩,⟨(R u21 (R u1 Z847 1) 21),Z1865,Z2777,(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4002,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),Z2055,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R Z352 u69 69),(R Z4089 u115 115),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1514,Z2356,Z3609⟩,⟨⟨(R Z668 u69 69),(R Z4164 u127 127),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1712,(R Z2563 u58 58),Z3816⟩,⟨Z929,(R u101 Z1896 101),Z2815,(R Z3930 u107 107)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4022 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1213,(R (R Z2164 u105 105) u122 122),Z3335⟩,⟨⟨Z469,(R Z4107 u115 115),Z469,Z469⟩,Z1539,Z2379,Z3661⟩,⟨Z736,Z1754,(R Z2619 u59 59),Z3858⟩,⟨Z1025,(R u101 Z1938 101),Z2890,Z3948⟩⟩,⟨⟨⟨Z176,(R Z4040 u107 107),Z176,Z176⟩,(R u57 Z1254 57),(R (R Z2270 u107 107) u124 124),Z3467⟩,⟨⟨(R Z533 u27 27),(R Z4125 u107 107),(R Z533 u27 27),(R Z533 u27 27)⟩,Z1573,Z2401,Z3716⟩,⟨Z784,(R (R Z1817 u107 107) u115 115),Z2700,Z3883⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1110 85),Z2043,(R Z3210 u122 122)⟩,⟨⟨Z290,Z4077,Z290,Z290⟩,(R u21 Z1449 21),Z2341,Z3563⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4148 u115 115),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R (R Z1653 u80 80) u92 92),(R Z2483 u80 80),Z3763⟩,⟨Z883,Z1869,Z2792,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4007,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),Z2059,Z3318⟩,⟨⟨(R Z400 u80 80),Z4093,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1519,Z2366,Z3619⟩,⟨Z674,Z1727,Z2583,Z3823⟩,⟨Z936,Z1905,Z2830,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4026 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1217,(R (R Z2169 u74 74) u122 122),Z3352⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,Z1543,Z2385,Z3668⟩,⟨Z749,Z1761,Z2650,Z3862⟩,⟨(R Z1036 u92 92),Z1958,Z2902,Z3952⟩⟩,⟨⟨⟨Z181,Z4044,Z181,Z181⟩,Z1294,Z2276,Z3498⟩,⟨⟨(R u91 Z544 91),(R Z4129 u107 107),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1584 91),Z2417,Z3722⟩,⟨Z790,Z1824,(R u37 (R u21 Z2720 21) 37),Z3896⟩,⟨(R u85 Z1073 85),(R u101 Z1997 101),(R u57 Z3112 57),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,Z2047,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z308,Z4081,Z308,Z308⟩,(R u85 Z1481 85),Z2345,Z3581⟩,⟨⟨Z622,(R (R Z4153 u115 115) u127 127),Z622,Z622⟩,(R (R Z1658 u80 80) u92 92),(R Z2487 u80 80),Z3776⟩,⟨(R Z904 u20 20),(R u37 Z1879 37),Z2802,Z3921⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4013,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1171 85),(R u57 Z2076 57),Z3323⟩,⟨⟨(R Z405 u80 80),Z4099,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1527,Z2370,Z3637⟩,⟨Z697,Z1734,(R Z2590 u113 113),Z3827⟩,⟨(R u91 Z970 91),(R u37 Z1910 37),Z2862,(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z148,(R Z4030 u20 20),Z148,Z148⟩,Z1222,(R (R Z2191 u44 44) u59 59),Z3424⟩,⟨⟨Z479,Z4116,Z479,Z479⟩,Z1547,Z2389,Z3694⟩,⟨(R Z772 u80 80),Z1770,(R u60 Z2658 60),Z3868⟩,⟨(R Z1040 u92 92),(R u37 Z1969 37),Z2909,Z3956⟩⟩,⟨⟨⟨Z185,(R Z4049 u127 127),Z185,Z185⟩,(R Z1313 u58 58),Z2299,Z3505⟩,⟨⟨(R Z560 u107 107),(R Z4134 u115 115),(R Z560 u107 107),(R Z560 u107 107)⟩,(R u91 Z1596 91),Z2437,Z3737⟩,⟨Z794,(R Z1843 u44 44),Z2764,(R Z3900 u20 20)⟩,⟨(R u21 Z1078 21),Z2017,Z3166,(R Z3974 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3980 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1103 85),Z2028,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z191,(R Z4069 u107 107),Z191,Z191⟩,(R u91 Z1384 91),Z2330,Z3524⟩,⟨⟨Z570,(R Z4140 u127 127),Z570,Z570⟩,(R u28 Z1611 28),(R (R Z2460 u44 44) u64 64),Z3752⟩,⟨Z830,Z1861,Z2770,Z3907⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3999,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z2052,Z3306⟩,⟨⟨Z346,Z4086,Z346,Z346⟩,Z1507,Z2351,Z3602⟩,⟨⟨Z654,(R Z4160 u127 127),Z654,Z654⟩,(R u37 (R u1 Z1678 1) 37),Z2553,Z3787⟩,⟨Z924,(R u101 Z1892 101),Z2812,Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4019 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R (R Z2140 u44 44) u58 58),Z3330⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z4104 u107 107),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,Z1536,Z2375,Z3651⟩,⟨Z724,Z1751,(R Z2615 u59 59),Z3835⟩,⟨Z1019,(R u101 Z1934 101),(R Z2881 u64 64),Z3944⟩⟩,⟨⟨⟨Z159,Z4037,Z159,Z159⟩,Z1228,Z2262,Z3439⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,Z1562,Z2398,Z3712⟩,⟨Z779,Z1785,Z2686,Z3880⟩,⟨(R u21 Z1057 21),Z1983,(R u57 Z2925 57),Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),Z2033,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z284,Z4073,Z284,Z284⟩,(R u60 (R u28 Z1413 28) 60),Z2336,Z3555⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z4144,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1636,Z2473,Z3760⟩,⟨(R u21 (R u1 Z849 1) 21),Z1866,Z2778,Z3913⟩⟩,⟨⟨⟨Z61,(R Z4003 u115 115),Z61,Z61⟩,(R u85 Z1158 85),Z2056,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z353,(R Z4090 u115 115),Z353,Z353⟩,Z1515,Z2358,Z3610⟩,⟨⟨(R Z669 u69 69),(R Z4167 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1723,(R Z2565 u58 58),Z3820⟩,⟨Z930,(R u101 Z1898 101),Z2823,Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4023 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3337⟩,⟨⟨Z470,Z4108,Z470,Z470⟩,Z1540,Z2381,Z3663⟩,⟨Z746,Z1755,Z2647,Z3859⟩,⟨Z1027,(R u101 Z1939 101),Z2896,Z3949⟩⟩,⟨⟨⟨Z177,Z4041,Z177,Z177⟩,(R Z1256 u27 27),(R (R Z2272 u107 107) u124 124),Z3475⟩,⟨⟨Z539,(R (R Z4126 u107 107) u115 115),Z539,Z539⟩,(R Z1574 u27 27),Z2402,Z3718⟩,⟨Z785,Z1818,(R u37 (R u21 Z2710 21) 37),Z3884⟩,⟨(R u85 Z1064 85),(R u101 Z1988 101),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),Z2044,Z3225⟩,⟨⟨(R Z296 u69 69),(R Z4078 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1458 21),Z2342,Z3566⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u92 92),(R Z4149 u115 115),(R (R (R Z617 u74 74) u80 80) u92 92),(R (R (R Z617 u74 74) u80 80) u92 92)⟩,(R Z1654 u92 92),(R Z2484 u80 80),Z3769⟩,⟨Z901,Z1870,Z2793,Z3918⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),Z2060,Z3319⟩,⟨⟨(R Z401 u80 80),Z4094,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1520,Z2367,Z3620⟩,⟨Z678,Z1728,Z2586,Z3824⟩,⟨Z955,(R u37 Z1906 37),Z2842,Z3935⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4027 u20 20) u115 115),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,Z2181,Z3357⟩,⟨⟨Z476,(R Z4113 u127 127),Z476,Z476⟩,Z1544,Z2386,Z3670⟩,⟨Z762,Z1762,(R u60 Z2652 60),Z3863⟩,⟨(R Z1037 u92 92),(R u37 Z1959 37),Z2906,Z3953⟩⟩,⟨⟨⟨Z182,Z4045,Z182,Z182⟩,(R u28 Z1299 28),(R u37 Z2278 37),Z3500⟩,⟨⟨(R u91 Z546 91),(R Z4131 u107 107),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1585 91),(R (R Z2429 u107 107) u127 127),Z3724⟩,⟨Z791,Z1825,(R u101 (R u85 Z2736 85) 101),Z3897⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R u57 Z3117 57),(R Z3971 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2048,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z309,Z4082,Z309,Z309⟩,(R u85 Z1487 85),Z2346,Z3582⟩,⟨⟨Z645,Z4154,Z645,Z645⟩,Z1659,(R u57 Z2490 57),Z3778⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),Z2803,(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z88,Z4014,Z88,Z88⟩,Z1180,(R u57 Z2080 57),Z3325⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,Z1529,Z2371,Z3639⟩,⟨(R (R Z718 u74 74) u80 80),Z1735,(R (R Z2591 u113 113) u122 122),Z3828⟩,⟨(R u91 Z979 91),(R u37 Z1911 37),Z2865,Z3940⟩⟩,⟨⟨⟨Z150,(R Z4032 u20 20),Z150,Z150⟩,Z1223,(R (R Z2193 u44 44) u59 59),Z3425⟩,⟨⟨Z480,(R Z4117 u115 115),Z480,Z480⟩,Z1550,Z2390,Z3696⟩,⟨(R Z773 u80 80),Z1771,Z2659,Z3873⟩,⟨(R Z1041 u92 92),(R u37 Z1970 37),Z2910,Z3957⟩⟩,⟨⟨⟨Z186,Z4065,Z186,Z186⟩,(R (R (R Z1335 u74 74) u89 89) u92 92),(R u101 Z2304 101),Z3506⟩,⟨⟨Z565,Z4135,Z565,Z565⟩,(R Z1603 u127 127),Z2439,Z3742⟩,⟨Z795,(R Z1844 u44 44),Z2765,Z3901⟩,⟨(R u21 Z1080 21),Z2019,(R (R Z3179 u58 58) u64 64),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3981 u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1104 85),Z2029,Z3198⟩,⟨⟨Z247,Z4070,Z247,Z247⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2332,Z3525⟩,⟨⟨(R Z587 u44 44),(R Z4141 u115 115),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u28 Z1617 28),(R (R Z2461 u44 44) u64 64),Z3756⟩,⟨(R u21 (R u1 Z836 1) 21),Z1862,Z2771,(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4000,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),Z2053,Z3310⟩,⟨⟨(R Z348 u69 69),Z4087,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1510,Z2353,Z3603⟩,⟨⟨Z656,(R Z4161 u127 127),Z656,Z656⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3789⟩,⟨Z925,(R u101 Z1894 101),Z2813,Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4020 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨Z463,Z4105,Z463,Z463⟩,Z1537,Z2376,Z3654⟩,⟨Z727,Z1752,(R Z2616 u59 59),Z3840⟩,⟨Z1021,(R u101 Z1936 101),(R Z2884 u64 64),Z3946⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4038,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1231,Z2264,Z3458⟩,⟨⟨Z525,(R Z4123 u127 127),Z525,Z525⟩,Z1563,Z2399,Z3713⟩,⟨Z780,Z1787,Z2689,Z3881⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u57 Z2926 57),(R Z3963 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3987,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2034,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,(R u28 (R (R Z1415 u20 20) u27 27) 28),Z2339,Z3559⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z4146,(R (R (R Z614 u74 74) u80 80) u92 92),(R (R (R Z614 u74 74) u80 80) u92 92)⟩,Z1641,Z2478,Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),Z1867,Z2790,Z3914⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),Z2057,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z385,Z4091,Z385,Z385⟩,Z1516,Z2361,Z3611⟩,⟨(R Z670 u69 69),Z1724,(R Z2567 u58 58),Z3821⟩,⟨Z932,(R u101 Z1901 101),Z2824,Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4024 u20 20) u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R (R (R Z2167 u74 74) u105 105) u122 122),Z3339⟩,⟨⟨Z472,Z4109,Z472,Z472⟩,Z1541,Z2382,Z3665⟩,⟨Z747,Z1758,Z2648,Z3860⟩,⟨Z1028,(R u101 Z1940 101),Z2899,Z3950⟩⟩,⟨⟨⟨Z178,Z4042,Z178,Z178⟩,Z1288,(R (R Z2273 u107 107) u124 124),Z3491⟩,⟨⟨(R u91 Z541 91),(R Z4127 u107 107),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1580 91),Z2406,Z3719⟩,⟨Z786,Z1819,(R u37 (R u21 Z2716 21) 37),Z3886⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z3106 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),Z2045,Z3226⟩,⟨⟨(R Z298 u69 69),Z4079,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1462 21),Z2343,Z3569⟩,⟨⟨Z618,(R Z4150 u115 115),Z618,Z618⟩,(R (R Z1655 u80 80) u92 92),(R Z2485 u80 80),Z3773⟩,⟨Z902,(R u37 Z1873 37),Z2794,Z3919⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4009,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),(R u57 Z2067 57),Z3321⟩,⟨⟨(R Z403 u80 80),Z4095,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1521,Z2368,Z3632⟩,⟨Z684,Z1729,(R (R Z2588 u113 113) u122 122),Z3825⟩,⟨(R (R Z957 u20 20) u27 27),(R u37 Z1907 37),(R (R Z2858 u115 115) u127 127),Z3936⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4028 u20 20),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1219,Z2185,Z3412⟩,⟨⟨Z477,(R Z4114 u107 107),Z477,Z477⟩,Z1545,Z2387,Z3680⟩,⟨Z767,Z1763,Z2653,Z3864⟩,⟨Z1038,(R u37 Z1960 37),Z2907,(R Z3954 u115 115)⟩⟩,⟨⟨⟨Z183,Z4046,Z183,Z183⟩,(R u28 Z1300 28),(R u37 Z2284 37),Z3501⟩,⟨⟨(R u91 Z550 91),(R (R Z4132 u107 107) u127 127),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1587,(R (R Z2434 u107 107) u127 127),Z3733⟩,⟨Z792,(R Z1839 u44 44),(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨Z1076,Z2011,(R u57 Z3118 57),Z3972⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3996,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2049,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z331,(R Z4083 u107 107),Z331,Z331⟩,(R (R Z1496 u89 89) u125 125),Z2347,Z3586⟩,⟨⟨Z647,Z4155,Z647,Z647⟩,(R u37 (R u1 Z1666 1) 37),Z2511,Z3780⟩,⟨Z921,(R u101 Z1889 101),Z2804,Z3923⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4015 u127 127),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,Z2117,Z3326⟩,⟨⟨(R u1 Z408 1),(R Z4101 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1530,Z2372,Z3641⟩,⟨(R (R Z719 u74 74) u80 80),Z1737,(R (R Z2592 u113 113) u122 122),Z3829⟩,⟨(R Z985 u115 115),(R u37 Z1913 37),Z2872,Z3941⟩⟩,⟨⟨⟨Z152,(R (R Z4033 u20 20) u127 127),Z152,Z152⟩,Z1225,(R (R Z2194 u44 44) u59 59),Z3427⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1551,Z2392,Z3707⟩,⟨(R Z774 u80 80),Z1773,(R u60 Z2661 60),Z3874⟩,⟨(R u21 Z1045 21),(R u37 Z1971 37),Z2911,Z3959⟩⟩,⟨⟨⟨Z187,Z4066,Z187,Z187⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3517⟩,⟨⟨Z566,Z4136,Z566,Z566⟩,Z1606,Z2444,Z3743⟩,⟨Z796,Z1848,Z2766,Z3903⟩,⟨(R u21 Z1081 21),Z2022,(R (R Z3180 u58 58) u64 64),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3982 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1105 85),Z2030,Z3200⟩,⟨⟨Z261,Z4071,Z261,Z261⟩,(R u60 (R u28 Z1407 28) 60),Z2333,Z3545⟩,⟨⟨Z600,Z4142,Z600,Z600⟩,(R Z1630 u64 64),Z2467,Z3758⟩,⟨(R u21 (R u1 Z842 1) 21),Z1864,Z2776,Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4001,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),Z2054,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1513,Z2354,Z3608⟩,⟨⟨Z657,Z4163,Z657,Z657⟩,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58),Z3810⟩,⟨Z927,(R u101 Z1895 101),Z2814,Z3929⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4021 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1203 u20 20),(R (R Z2143 u44 44) u58 58),Z3333⟩,⟨⟨Z466,Z4106,Z466,Z466⟩,Z1538,Z2378,Z3658⟩,⟨Z730,Z1753,(R Z2618 u59 59),Z3854⟩,⟨Z1022,(R u101 Z1937 101),(R Z2885 u64 64),Z3947⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u57 Z1245 57),Z2267,Z3463⟩,⟨⟨Z530,(R Z4124 u107 107),Z530,Z530⟩,Z1569,Z2400,Z3715⟩,⟨Z781,Z1788,Z2692,Z3882⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R u57 Z2928 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2042,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z288,Z4075,Z288,Z288⟩,Z1447,Z2340,Z3560⟩,⟨⟨(R (R Z615 u74 74) u92 92),(R Z4147 u127 127),(R (R Z615 u74 74) u92 92),(R (R Z615 u74 74) u92 92)⟩,Z1647,Z2482,Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),Z1868,Z2791,Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4006,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2058,Z3317⟩,⟨⟨Z391,Z4092,Z391,Z391⟩,Z1518,Z2362,Z3613⟩,⟨Z671,Z1726,Z2579,Z3822⟩,⟨Z934,(R u101 (R Z1904 u69 69) 101),Z2829,(R Z3933 u115 115)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4025 u20 20),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3341⟩,⟨⟨Z474,Z4110,Z474,Z474⟩,Z1542,Z2383,Z3666⟩,⟨Z748,Z1760,(R u60 Z2649 60),Z3861⟩,⟨Z1031,(R u101 Z1941 101),Z2901,(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z179,(R Z4043 u115 115),Z179,Z179⟩,(R u28 Z1289 28),(R (R Z2274 u107 107) u124 124),Z3496⟩,⟨⟨Z543,(R Z4128 u107 107),Z543,Z543⟩,Z1582,Z2412,Z3721⟩,⟨Z787,Z1821,(R u37 (R u21 Z2719 21) 37),Z3895⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z3111 57),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3993,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,Z2046,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z305,Z4080,Z305,Z305⟩,(R u85 Z1475 85),Z2344,Z3570⟩,⟨⟨Z621,(R Z4152 u115 115),Z621,Z621⟩,(R (R Z1657 u80 80) u92 92),(R Z2486 u80 80),Z3774⟩,⟨Z903,(R u37 Z1875 37),Z2796,Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u57 Z2070 57),Z3322⟩,⟨⟨(R Z404 u80 80),Z4096,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1524,Z2369,Z3635⟩,⟨Z694,Z1732,(R (R Z2589 u113 113) u122 122),Z3826⟩,⟨(R u91 Z967 91),(R u37 Z1908 37),Z2859,Z3938⟩⟩,⟨⟨⟨Z141,(R Z4029 u20 20),Z141,Z141⟩,Z1221,Z2188,Z3420⟩,⟨⟨Z478,Z4115,Z478,Z478⟩,Z1546,Z2388,Z3689⟩,⟨(R Z771 u80 80),Z1765,(R u60 Z2655 60),Z3866⟩,⟨(R Z1039 u92 92),(R u37 Z1961 37),Z2908,Z3955⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,(R u28 Z1302 28),(R u37 Z2290 37),Z3503⟩,⟨⟨(R u91 Z555 91),Z4133,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1591 91),Z2435,Z3735⟩,⟨Z793,(R Z1842 u44 44),Z2753,Z3899⟩,⟨(R u21 Z1077 21),Z2016,Z3158,Z3973⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3997 u107 107),Z35,Z35⟩,(R u21 Z1133 21),Z2050,Z3304⟩,⟨⟨Z334,(R Z4084 u107 107),Z334,Z334⟩,Z1500,Z2348,Z3587⟩,⟨⟨Z648,Z4158,Z648,Z648⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3784⟩,⟨Z922,(R u101 Z1890 101),Z2806,Z3925⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4016 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1192,Z2135,Z3327⟩,⟨⟨(R u1 Z414 1),(R Z4102 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1532,Z2373,Z3644⟩,⟨(R (R Z720 u74 74) u80 80),Z1749,Z2600,Z3830⟩,⟨Z1016,(R u101 Z1932 101),Z2875,Z3942⟩⟩,⟨⟨⟨Z154,Z4035,Z154,Z154⟩,Z1226,(R (R Z2195 u44 44) u59 59),Z3428⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,Z1553,Z2394,Z3708⟩,⟨(R Z775 u80 80),Z1774,(R u60 Z2664 60),Z3875⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),(R u57 Z2923 57),(R Z3960 u127 127)⟩⟩,⟨⟨⟨Z189,Z4067,Z189,Z189⟩,(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),(R u101 Z2317 101),Z3519⟩,⟨⟨Z567,Z4137,Z567,Z567⟩,(R u28 Z1607 28),(R (R Z2456 u44 44) u64 64),Z3746⟩,⟨Z797,Z1855,Z2767,Z3905⟩,⟨(R u21 Z1083 21),Z2023,(R (R Z3181 u58 58) u64 64),Z3977⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
