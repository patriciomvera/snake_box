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
private def s2716365 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15772057652) (lf 155653) (lf 155653)) (lf 7449468967) (lf 8855446076609906966728) (lf 3326231)) (node (node (lf 110512261243017) (lf 16912449622) (lf 110512261243017) (lf 110512261243017)) (lf 35738221912093) (lf 139103053717709) (lf 3424599)) (node (lf 10268893319) (lf 1630403) (lf 7584161893) (lf 85771570872336)) (node (lf 125905692598437) (lf 1679437) (lf 141303419314385) (lf 10603905054))) (node (node (node (lf 1089541) (lf 12885934144) (lf 1089541) (lf 1089541)) (lf 62126769446957) (lf 52232641372183) (lf 3244331)) (node (node (lf 113810124972175) (lf 1925222) (lf 113810124972175) (lf 113810124972175)) (lf 139101174472885) (lf 69825364418639) (lf 3309923)) (node (lf 1286173) (lf 125907571875973) (lf 1941613) (lf 85772107743256)) (node (lf 97318121824421) (lf 15906480269) (lf 8389615675) (lf 1335363))) (node (node (node (lf 2617319431) (lf 1925315) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 14967087323) (lf 3309885)) (node (lf 1237139) (lf 69823216607263) (lf 1013431976714764496) (lf 3285391)) (node (lf 999903581552459918) (lf 113812943986823) (lf 139104396091565) (lf 15771828248)) (node (lf 876603) (lf 16040714439) (lf 69827243663423) (lf 1925283))) (node (node (node (lf 40133852209159) (lf 13422805064) (lf 40133852209159) (lf 40133852209159)) (lf 434201) (lf 68725718556749) (lf 3244363)) (node (lf 14295670941) (lf 11806208975238779502624) (lf 1062977070777794724) (lf 3539321)) (node (lf 53330676293657) (lf 8560226109437932765320) (lf 1974385) (lf 125354795368476)) (node (lf 7315234853) (lf 101553310987325458780586000) (lf 3227907) (lf 1376358)))) (node (node (node (node (lf 548883) (lf 12885450816) (lf 548883) (lf 548883)) (lf 11879702671) (lf 5704933395) (lf 3522847)) (node (node (lf 1155085) (lf 15033262176) (lf 1155085) (lf 1155085)) (lf 68723570810909) (lf 8265136760400524181660) (lf 3178845)) (node (lf 1253401) (lf 55531042054213) (lf 132506789388489) (lf 11275468816)) (node (lf 125906229502117) (lf 6241755205) (lf 9445818464107209818288) (lf 10604077086))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (lf 106114751783081) (lf 1540282755446259734) (lf 3277107)) (node (node (lf 927837190414786694) (lf 16107044971) (lf 927837190414786694) (lf 927837190414786694)) (lf 103915996946589) (lf 123710025195679) (lf 3457381)) (node (lf 10478164998020239958042) (lf 8412634141899923931268) (lf 68727060930637) (lf 11275534360)) (node (lf 128104984289447) (lf 7449747535) (lf 68727732019293) (lf 14227767331))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 53332555817045) (lf 3350935)) (node (lf 14295441555) (lf 12953575599) (lf 1153045214430691536) (lf 3441009)) (node (lf 35736342749213) (lf 44535120453701) (lf 9298226494919463764140) (lf 86871887822876)) (node (lf 1532077) (lf 1712209) (lf 1720444884026638398) (lf 16912769148))) (node (node (node (lf 9740205138888510980100) (lf 14227914836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228358203) (lf 105180088500219139439820828) (lf 3490125)) (node (lf 954862087519223940) (lf 141300197728433) (lf 61029808365639) (lf 3391869)) (node (lf 319523) (lf 647235) (lf 62129722695761) (lf 131951865233436)) (node (lf 15906250925) (lf 114912858284177) (lf 3350935) (lf 16912810108)))) (node (node (node (node (lf 1335429) (lf 12885606464) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 1531274456545771588) (lf 3162407)) (node (node (lf 86321394720901) (lf 15033417824) (lf 86321394720901) (lf 86321394720901)) (lf 106115557187765) (lf 69825498701915) (lf 3318163)) (node (lf 118757524684936) (lf 55531042021381) (lf 131957033566408) (lf 109960827043856)) (node (lf 8412526040113556504708) (lf 100344827939109294114897932) (lf 1007699) (lf 10604232734))) (node (node (node (lf 1155205) (lf 15033983072) (lf 1155205) (lf 1155205)) (lf 132504104607919) (lf 123709622395033) (lf 3424565)) (node (node (lf 44531361882121) (lf 1032299) (lf 44531361882121) (lf 44531361882121)) (lf 7084401006900703232156) (lf 1843297) (lf 3424615)) (node (lf 34636831121435) (lf 47834058006599) (lf 68726792429613) (lf 13087473688)) (node (lf 1044931881915957412) (lf 7449862223) (lf 14020088513050138345532) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 13422477384) (lf 10134610055) (lf 10134610055)) (lf 4094074917) (lf 51133398294557) (lf 3227973)) (node (lf 10537345157) (lf 12819226783) (lf 59930162520133) (lf 3391859)) (node (lf 53330676293663) (lf 12101532530700077023300) (lf 62129856897071) (lf 98966515908636)) (node (lf 1532067) (lf 53331750412305) (lf 141303419248833) (lf 12886278208))) (node (node (node (lf 110511187370119) (lf 138552693194836) (lf 110511187370119) (lf 110511187370119)) (lf 12685107355) (lf 139103322218715) (lf 3375445)) (node (lf 47830433718279) (lf 140750441922736) (lf 13208364209916567142438) (lf 3539325)) (node (lf 1368227) (lf 1794253) (lf 13577312605488510992432) (lf 10940039198)) (node (lf 15906349229) (lf 132505178579145) (lf 3482023) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 12885778496) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 14832804037) (lf 3309863)) (node (node (lf 43432789811215) (lf 131956697071716) (lf 43432789811215) (lf 43432789811215)) (lf 139100906021045) (lf 69825498701903) (lf 3473761)) (node (lf 102815008792731) (lf 125907840344261) (lf 876643) (lf 15771762704)) (node (lf 96218610196615) (lf 14832738501) (lf 1666398938913718322) (lf 12080930868))) (node (node (node (lf 1613957) (lf 1597542) (lf 1613957) (lf 1613957)) (lf 106114751766673) (lf 123159866572952) (lf 3211577)) (node (node (lf 936845489248256136) (lf 16912466044) (lf 936845489248256136) (lf 936845489248256136)) (lf 69823350956091) (lf 1585320401457250336) (lf 3309933)) (node (lf 86441664369572614550765582) (lf 56630687948871) (lf 139104396091621) (lf 123155503644696)) (node (lf 1044931881915941000) (lf 14966989007) (lf 140754468700348) (lf 835619))) (node (node (node (lf 13356032135) (lf 13422649416) (lf 13356032135) (lf 13356032135)) (lf 12819161239) (lf 53332555767837) (lf 3424585)) (node (lf 14295441541) (lf 35738356260897) (lf 130307766132933) (lf 3424633)) (node (lf 53328528777233) (lf 119310502125705) (lf 69826438291503) (lf 109961632350236)) (node (lf 3288703013) (lf 62128917192777) (lf 141303352131776) (lf 14228455508))) (node (node (node (lf 110512261111941) (lf 835670) (lf 110512261111941) (lf 110512261111941)) (lf 68723839311931) (lf 139103322218709) (lf 3490133)) (node (lf 87421443301523) (lf 581699) (lf 57731273498697) (lf 3441023)) (node (lf 55528894275589) (lf 1925327) (lf 141303419347177) (lf 10603749406)) (node (lf 3288719399) (lf 132506252353737) (lf 3178761) (lf 123157382692916))))) (node (node (node (node (node (lf 286725) (lf 131953475846196) (lf 286725) (lf 286725)) (lf 7449600047) (lf 8855378520966094717072) (lf 3375385)) (node (node (lf 6198790635083801870468) (lf 1032278) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 68723839311917) (lf 121510330736797) (lf 3473751)) (node (lf 10671546515) (lf 1613893) (lf 62129454227529) (lf 86871082516496)) (node (lf 99517145063557) (lf 5436448837) (lf 9445818464107210014928) (lf 123155906297886))) (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 1540282755446358086) (lf 3309867)) (node (node (lf 113810124955783) (lf 16107044966) (lf 113810124955783) (lf 113810124955783)) (lf 106115557073053) (lf 52232641437727) (lf 3375461)) (node (lf 33537319477275) (lf 125908377247941) (lf 68727060930661) (lf 86871619387416)) (node (lf 92919941079177) (lf 1695823) (lf 8523833435) (lf 1597603))) (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (lf 132504104607889) (lf 14967070875) (lf 3211583)) (node (lf 1269907) (lf 11732417495893935505438) (lf 1153045214564942040) (lf 3342703)) (node (lf 999903581552427150) (lf 113263121064130) (lf 139104127590573) (lf 131951596797976)) (node (lf 10994736881380318609442) (lf 13893165199) (lf 1720444884832075870) (lf 16107044899))) (node (node (node (lf 13745036271621) (lf 14227783764) (lf 13745036271621) (lf 13745036271621)) (lf 532505) (lf 51132995575837) (lf 3260747)) (node (lf 14295670917) (lf 106115691421873) (lf 127558718357668) (lf 3187075)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 62129856946281) (lf 10469818396)) (node (lf 7315365933) (lf 101553901283135817486237712) (lf 3252619) (lf 1376363)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 6107619411) (lf 3227941)) (node (node (lf 24740957921293) (lf 15772418144) (lf 24740957921293) (lf 24740957921293)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3195229)) (node (lf 1261025489527685128) (lf 46734143692805) (lf 132506789388457) (lf 98965710602256)) (node (lf 125906229436549) (lf 7315497029) (lf 9445818464106941382832) (lf 15771877406))) (node (node (node (lf 1122437) (lf 704579) (lf 1122437) (lf 1122437)) (lf 97318524493969) (lf 123709622493385) (lf 3309875)) (node (node (lf 927837191354318991) (lf 16108052592) (lf 927837191354318991) (lf 927837191354318991)) (lf 139100905971885) (lf 123710025097375) (lf 3506533)) (node (lf 10478164998020239958028) (lf 8412670170696942895236) (lf 68727060930605) (lf 98966247473176)) (node (lf 128104984289445) (lf 6375989319) (lf 1711436586065690716) (lf 14228414548))) (node (node (node (lf 10134560903) (lf 1032259) (lf 10134560903) (lf 10134560903)) (lf 11289668610479358230546) (lf 68725987057755) (lf 3522881)) (node (lf 12147990675) (lf 12953575583) (lf 6913040483) (lf 3457393)) (node (lf 53328528793629) (lf 57729259987013) (lf 1957999) (lf 10469269532)) (node (lf 1925293) (lf 53331750412361) (lf 141304224686305) (lf 1032227))) (node (node (node (lf 84122371432583) (lf 14227955796) (lf 84122371432583) (lf 84122371432583)) (lf 4228341811) (lf 105181121531399715726917660) (lf 3359055)) (node (lf 1237015) (lf 106115624304816) (lf 13208364209916567371846) (lf 3416479)) (node (lf 417827) (lf 12175328519692063703106) (lf 62129722695729) (lf 138548935098396)) (node (lf 11611185293) (lf 132506252353743) (lf 3391749) (lf 1376382)))) (node (node (node (node (lf 1597573) (lf 123158187999296) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 186923151433810) (lf 3211559)) (node (node (lf 95118293082253) (lf 15301656676) (lf 95118293082253) (lf 95118293082253)) (lf 106115557187741) (lf 53332690001999) (lf 3375457)) (node (lf 1269787) (lf 97926681079912863791333380) (lf 1925227) (lf 116557896908816)) (node (lf 1368103) (lf 14027432133) (lf 1007667) (lf 1376291))) (node (node (node (lf 11074117765) (lf 15301640259) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 123159866671304) (lf 3506485)) (node (node (lf 82209907429036952849072140) (lf 1925246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 9298023808194401632412) (lf 53332689952801) (lf 3457383)) (node (lf 34636831121431) (lf 56630151028807) (lf 110016382146554406048989228) (lf 109961363914776)) (node (lf 8560081976655523119240) (lf 7449731087) (lf 1711436585126035516) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 123158724870216) (lf 11208351879) (lf 11208351879)) (lf 1387141674136125476) (lf 68725718605853) (lf 3260741)) (node (lf 12147990681) (lf 864796144299262110) (lf 13134568226422340206660) (lf 3252619)) (node (lf 18143888220177) (lf 12101532526851584983048) (lf 69826572574799) (lf 105563585773596)) (node (lf 1925307) (lf 53331750395977) (lf 141304157569248) (lf 1376323))) (node (node (node (lf 110512261111943) (lf 14228111444) (lf 110512261111943) (lf 110512261111943)) (lf 12819325083) (lf 139103053766869) (lf 3391829)) (node (lf 47830836371475) (lf 140750441906352) (lf 1908841) (lf 3359103)) (node (lf 1351717) (lf 1925325) (lf 13577312605488242360368) (lf 11275583518)) (node (lf 15906218125) (lf 114912724066449) (lf 3514795) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 15772155968) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 120960776315076) (lf 3326247)) (node (node (lf 87420906365063) (lf 138553766936676) (lf 87420906365063) (lf 87420906365063)) (lf 139100906021021) (lf 69825498701855) (lf 3490145)) (node (lf 102815008776339) (lf 112713432342661) (lf 1007723) (lf 131951059927056)) (node (lf 11342766215) (lf 15906480325) (lf 3080296) (lf 12885426211))) (node (node (node (lf 13221798021) (lf 876611) (lf 13221798021) (lf 13221798021)) (lf 132504104607917) (lf 1794139) (lf 3326265)) (node (lf 936845489248239752) (lf 69823350956079) (lf 1585320401323032608) (lf 3211631)) (node (lf 855771350710796430) (lf 56630687883271) (lf 132507057823949) (lf 125354526933016)) (node (lf 368675) (lf 16040730831) (lf 139104060407996) (lf 1335398))) (node (node (node (lf 7305658333200028598407) (lf 15772221512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368215) (lf 68725987057741) (lf 3490121)) (node (lf 14295670937) (lf 4362592305) (lf 130307497435301) (lf 3449251)) (node (lf 53330676293661) (lf 119311039013001) (lf 110620845065368920025317422) (lf 116558702215196)) (node (lf 4094042157) (lf 53331750363153) (lf 3162371) (lf 1376342))) (node (node (node (lf 92919001391241) (lf 876630) (lf 92919001391241) (lf 92919001391241)) (lf 68723570860085) (lf 123709890928797) (lf 3539285)) (node (lf 10268893331) (lf 680003) (lf 7584161895) (lf 3506559)) (node (lf 10773132750418740527108) (lf 1794243) (lf 141303419347153) (lf 13087522846)) (node (lf 4228259887) (lf 123709085524113) (lf 3522833) (lf 125356405981236))))) (node (node (node (node (node (lf 155655) (lf 138550545711156) (lf 155655) (lf 155655)) (lf 11879702695) (lf 5839167571) (lf 3522841)) (node (node (lf 7379382255801213173892) (lf 125359358771296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 68723839311901) (lf 139103053717661) (lf 3391835)) (node (lf 10671546503) (lf 46734412161093) (lf 7047258185) (lf 9663963152)) (node (lf 125906229469349) (lf 6241787981) (lf 9445818464107210014896) (lf 125354929586206))) (node (node (node (lf 4630814725) (lf 13423370312) (lf 4630814725) (lf 4630814725)) (lf 11215908654132681342992) (lf 1540282755446358038) (lf 3326251)) (node (node (lf 113811198828687) (lf 16912449638) (lf 113811198828687) (lf 113811198828687)) (lf 139101174472877) (lf 69825364418591) (lf 3391845)) (node (lf 10478020867438799962124) (lf 125908377182341) (lf 62129722662989) (lf 10200834072)) (node (lf 128104447402149) (lf 5436465223) (lf 8523833403) (lf 13422362659))) (node (node (node (lf 2617434119) (lf 16107724912) (lf 2617434119) (lf 2617434119)) (lf 8855234388183685070992) (lf 122060556427418) (lf 3277119)) (node (lf 10537345171) (lf 12953575611) (lf 1153045214564942032) (lf 3375473)) (node (lf 18144022470681) (lf 113263053914246) (lf 8855504637150434525356) (lf 138548666662936)) (node (lf 1433773) (lf 14966972559) (lf 1720444884832075838) (lf 16107462768))) (node (node (node (lf 40133852209157) (lf 123159530176596) (lf 40133852209157) (lf 40133852209157)) (lf 171528109326360) (lf 68725718556701) (lf 3293515)) (node (lf 810733705035399300) (lf 141300197744829) (lf 129757741613220) (lf 3219847)) (node (lf 1335331) (lf 8560262142083443769480) (lf 62129856946257) (lf 10469859356)) (node (lf 11879686309) (lf 123709085573321) (lf 3293443) (lf 1925288)))) (node (node (node (node (lf 1106053) (lf 109964048269376) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 5839151123) (lf 3309861)) (node (node (lf 42333143965709) (lf 131956428636256) (lf 42333143965709) (lf 42333143965709)) (lf 95507501207548606221221916) (lf 1826911) (lf 3277149)) (node (lf 14563877015) (lf 55530236715013) (lf 128108474212521) (lf 105562780467216)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 9445818463007429755056) (lf 131951999451166))) (node (node (node (lf 11074084997) (lf 1597526) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 123709622493337) (lf 3375413)) (node (node (lf 927837191354310790) (lf 16912449643) (lf 927837191354310790) (lf 927837191354310790)) (lf 139100905971869) (lf 123160269373646) (lf 3359079)) (node (lf 990895282651873420) (lf 8412670172895966150788) (lf 62129722466349) (lf 105563317338136)) (node (lf 128104447385737) (lf 7449731143) (lf 1711436586065690684) (lf 704547))) (node (node (node (lf 11208302727) (lf 1597566) (lf 11208302727) (lf 11208302727)) (lf 1482805) (lf 53332555816989) (lf 3547567)) (node (lf 14295474323) (lf 106115691307167) (lf 106993846205060452603936802) (lf 3482023)) (node (lf 53328528793625) (lf 57729796874311) (lf 69826572574823) (lf 10940022812)) (node (lf 1532079) (lf 62127843434569) (lf 141304224686273) (lf 1335422))) (node (node (node (lf 92918464454791) (lf 15772319828) (lf 92918464454791) (lf 92918464454791)) (lf 8254906427) (lf 105181121517887267174711324) (lf 3178833)) (node (lf 47830433718291) (lf 1153027620231151792) (lf 13208364209916567371814) (lf 3441021)) (node (lf 811043) (lf 1695949) (lf 62129722499121) (lf 10470015004)) (node (lf 15906218149) (lf 123709085573265) (lf 3416479) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 125357211287616) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 186922681647172) (lf 3227943)) (node (node (lf 918828892453707908) (lf 15301697636) (lf 918828892453707908) (lf 918828892453707908)) (lf 139101174472891) (lf 69825498701911) (lf 3408225)) (node (lf 32437673631771) (lf 97926681115943859833552900) (lf 893035) (lf 9664380944)) (node (lf 1324083581831888902) (lf 14832771277) (lf 811091) (lf 1376419))) (node (node (node (lf 13221601413) (lf 15302418532) (lf 13221601413) (lf 13221601413)) (lf 97318390276241) (lf 123159866671256) (lf 3522869)) (node (node (lf 936828446616682632) (lf 138554572243056) (lf 936828446616682632) (lf 936828446616682632)) (lf 9298010295745849426076) (lf 1585320401457348688) (lf 3506535)) (node (lf 34636696870927) (lf 56630687899719) (lf 110016824881924623630434348) (lf 116558433779736)) (node (lf 1044928033423917192) (lf 100949364644900102929432590) (lf 140754468831452) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 125357748158536) (lf 11208417415) (lf 11208417415)) (lf 12685058213) (lf 53332555767885) (lf 3211591)) (node (lf 14295474329) (lf 1581121) (lf 13134568226422340206628) (lf 3375481)) (node (lf 53328528777241) (lf 12101532530700077023240) (lf 69826572574767) (lf 10469531676)) (node (lf 1053944579064430754) (lf 62128917192781) (lf 141304157569216) (lf 1597608))) (node (node (node (lf 92918464454789) (lf 15033172054) (lf 92918464454789) (lf 92918464454789)) (lf 104466222637210) (lf 121510733455517) (lf 3424597)) (node (lf 47830836371463) (lf 1597507) (lf 62129454243941) (lf 3383707)) (node (lf 55528894341157) (lf 1695939) (lf 13577312604388730732592) (lf 98966650126366)) (node (lf 8707709976289488437388) (lf 132506252353741) (lf 3547567) (lf 116560312827956)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 62125695688721) (lf 52232641470535) (lf 3162411)) (node (node (lf 96216999387271) (lf 15301853284) (lf 96216999387271) (lf 96216999387271)) (lf 106115557138605) (lf 69825364451415) (lf 3514795)) (node (lf 120407194820755) (lf 125908377215173) (lf 1941739) (lf 138548129792016)) (node (lf 11745419399) (lf 13758931085) (lf 8523849851) (lf 12886237248))) (node (node (node (lf 1105927) (lf 1925187) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 6376104027) (lf 3178813)) (node (lf 1204243) (lf 69823350956063) (lf 123709890961617) (lf 3244399)) (node (lf 999886538786652302) (lf 98530627489893313900199942) (lf 132507057823917) (lf 10201382936)) (node (lf 876591) (lf 14027448463) (lf 1153060608667254972) (lf 1925155))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 12752044182) (lf 53332555702301) (lf 3162443)) (node (lf 12147990661) (lf 4362592289) (lf 129757943210180) (lf 3473785)) (node (lf 35736342700049) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 10469687324)) (node (lf 7315267629) (lf 62127843385361) (lf 3187075) (lf 15033761888))) (node (node (node (lf 110511187435657) (lf 1925206) (lf 110511187435657) (lf 110511187435657)) (lf 68723570860061) (lf 139103322218701) (lf 3359063)) (node (lf 87421443301511) (lf 811075) (lf 62129454243913) (lf 3539327)) (node (lf 99517413531813) (lf 1925339) (lf 141303419347121) (lf 109961766567966)) (node (lf 7449485359) (lf 132505178546321) (lf 3211543) (lf 12080431156))))) (node (node (node (node (node (lf 548871) (lf 12080627764) (lf 548871) (lf 548871)) (lf 12819243183) (lf 6107603027) (lf 3522845)) (node (node (lf 7379454313395251101828) (lf 15033221216) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 68723570810925) (lf 139103053652125) (lf 3440987)) (node (lf 711652314142883974) (lf 55530505183301) (lf 7584161865) (lf 10939924496)) (node (lf 125905424130181) (lf 7315529805) (lf 8892402629997261095088) (lf 10604036126))) (node (node (node (lf 9592613182895642705925) (lf 14227767363) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 11216124835161333678124) (lf 1540278906820018198) (lf 3211569)) (node (node (lf 927828394321764486) (lf 1032294) (lf 927828394321764486) (lf 927828394321764486)) (lf 139101174472861) (lf 105785658228184424664121374) (lf 3424613)) (node (lf 10478164982626875817996) (lf 7822338331541218279556) (lf 62129722662957) (lf 10939990040)) (node (lf 97318121824393) (lf 6376005711) (lf 2072701) (lf 13423108168))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (lf 8855301943827497320592) (lf 1810525) (lf 3309887)) (node (lf 12147957907) (lf 106115691405471) (lf 1153045214564909264) (lf 3408241)) (node (lf 18144022470673) (lf 1646665) (lf 9298240007368015970476) (lf 10201579544)) (node (lf 1417379) (lf 16040714383) (lf 1720444884831944766) (lf 16912449571))) (node (node (node (lf 40133852274697) (lf 125358553464916) (lf 40133852274697) (lf 40133852274697)) (lf 1531963) (lf 68725718491165) (lf 3342667)) (node (lf 954848893111255172) (lf 141300197744817) (lf 61029942616135) (lf 3375485)) (node (lf 303139) (lf 8560262142083443753096) (lf 62129856913489) (lf 15771861020)) (node (lf 12685025453) (lf 132505178595529) (lf 3326211) (lf 16107503728)))) (node (node (node (node (lf 1204357) (lf 116561118134336) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 1744981) (lf 3326245)) (node (node (lf 42333143932933) (lf 138553498501216) (lf 42333143932933) (lf 42333143932933)) (lf 95509714830349899919622172) (lf 53332690034775) (lf 3211615)) (node (lf 14563877001) (lf 55531042086981) (lf 132506789159081) (lf 13087408144)) (node (lf 8412490009117514285188) (lf 7315496973) (lf 1007715) (lf 138549069316126))) (node (node (node (lf 13221568645) (lf 15033172035) (lf 13221568645) (lf 13221568645)) (lf 106114751783057) (lf 119311307448473) (lf 3391797)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 139100905906333) (lf 122610177917086) (lf 3408231)) (node (lf 1302559) (lf 1630279) (lf 68726792429645) (lf 10201096216)) (node (lf 792726454291169416) (lf 5302181903) (lf 1711436586065559612) (lf 1335382))) (node (node (node (lf 13355786375) (lf 116561655005256) (lf 13355786375) (lf 13355786375)) (lf 4094074931) (lf 68725718605909) (lf 3178821)) (node (lf 14295670931) (lf 12819325087) (lf 1876069) (lf 3359091)) (node (lf 53328528793617) (lf 44535120453641) (lf 62129856897103) (lf 11275567132)) (node (lf 1925295) (lf 62128917192783) (lf 141304224555201) (lf 12080971828))) (node (node (node (lf 92919001325703) (lf 131955623329876) (lf 92919001325703) (lf 92919001325703)) (lf 12819341499) (lf 123709890978005) (lf 3293521)) (node (lf 47830836387863) (lf 140750441922748) (lf 13208337187768711561254) (lf 3506557)) (node (lf 1351843) (lf 1679555) (lf 13577312605488510992464) (lf 10603487262)) (node (lf 12684992653) (lf 123709085556937) (lf 3449251) (lf 12080144436)))) (node (node (node (node (lf 1335431) (lf 12885737536) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 186923151433796) (lf 3260711)) (node (node (lf 25840603766799) (lf 15772450916) (lf 25840603766799) (lf 25840603766799)) (lf 103916399665309) (lf 53332690001951) (lf 3440993)) (node (lf 50029859676187) (lf 117111747322053) (lf 909419) (lf 9664512016)) (node (lf 11745435815) (lf 15906513101) (lf 679987) (lf 12080021539))) (node (node (node (lf 1351813) (lf 835651) (lf 1351813) (lf 1351813)) (lf 132503030833321) (lf 119311240331416) (lf 3178809)) (node (node (lf 936845489248256140) (lf 16107159664) (lf 936845489248256140) (lf 936845489248256140)) (lf 1564735) (lf 1585320401457348640) (lf 3178861)) (node (lf 86441664369572614550798358) (lf 47833655336967) (lf 110016824868412175078228012) (lf 10201251864)) (node (lf 1044931881915957384) (lf 14027448519) (lf 140754468831420) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 13422608456) (lf 13355901063) (lf 13355901063)) (lf 12617949348) (lf 68725987057749) (lf 3227975)) (node (lf 12147957893) (lf 4362592317) (lf 13134550210374361710628) (lf 3408249)) (node (lf 35736342732817) (lf 110514274869385) (lf 69826438291535) (lf 13087506460)) (node (lf 1417261) (lf 53331750395921) (lf 141304157438144) (lf 13423149128))) (node (node (node (lf 92919001325701) (lf 15301640278) (lf 92919001325701) (lf 92919001325701)) (lf 1548349) (lf 123709890928845) (lf 3473749)) (node (lf 10256524826167014998022) (lf 565315) (lf 7047274597) (lf 3408255)) (node (lf 55528357404677) (lf 1794255) (lf 141303419363561) (lf 105563719991326)) (node (lf 1433647) (lf 123709085556881) (lf 3383707) (lf 12080300084)))) (node (node (node (node (lf 873787397950718084) (lf 138551351017536) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416605713) (lf 47834326425623) (lf 3195179)) (node (node (lf 96217938927759) (lf 876646) (lf 96217938927759) (lf 96217938927759)) (lf 106115557138589) (lf 52232909938719) (lf 3539297)) (node (lf 981886983818403986) (lf 117111478853765) (lf 1958123) (lf 9664708624)) (node (lf 783718705347707014) (lf 15906611405) (lf 8389615707) (lf 1597475))) (node (node (node (lf 1543577607) (lf 1597547) (lf 1543577607) (lf 1543577607)) (lf 132504104607913) (lf 104576584825608357357961242) (lf 3277117)) (node (lf 3422740499) (lf 69823216705567) (lf 9445746397716005191888) (lf 3260783)) (node (lf 999903581552459926) (lf 98531217785703672605851654) (lf 139104396091597) (lf 10201423896)) (node (lf 483363) (lf 14966972615) (lf 69827243663455) (lf 1335403))) (node (node (node (lf 13745036271623) (lf 138551887888456) (lf 13745036271623) (lf 13745036271623)) (lf 532533) (lf 68725987057693) (lf 3195211)) (node (lf 14295474309) (lf 4362575921) (lf 129757943210148) (lf 3506553)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 131407344681134) (lf 123155772080156)) (node (lf 4094009381) (lf 62128917192721) (lf 3195139) (lf 15302197348))) (node (node (node (lf 110512261177481) (lf 16107044950) (lf 110512261177481) (lf 110512261177481)) (lf 68723839311925) (lf 139103322218653) (lf 3408215)) (node (lf 10671562903) (lf 1614019) (lf 7047274569) (lf 83572547584016)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 132507057660081) (lf 116558836432926)) (node (lf 4228243495) (lf 132506252353681) (lf 3277079) (lf 12080472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108a45dc3350845 0x171a45ec3390926 0x101421248bf8b3a 0x16ac2c884109183) (w 0x23162c885c69187 0x1b1c463c6eb0d49 0x232e24b84289193 0x1ba2466c6f50cf9)) (q (w 0x234634a88cf8dd6 0xbaa469c4b70b56 0x15342e241a7834e 0x14e401c832891ab) (w 0x180a46bc5b50836 0x12a41bf4603919a 0x101420948d98956 0x237637a86f291b7))) (q (q (w 0x16bc2e388df8dce 0x1b1a470c59d094a 0x15bc2d588e3919e 0x232e07788ca91cb) (w 0x75230bc6c10c2d 0x13aa166c2c7059a 0x10bc3fa48e78996 0x1bd436a48e98fe6)) (q (w 0x1bd433848eb8de6 0x1662477c67d11db 0x197a367c5f70d9e 0x10b43ee48f18dca) (w 0x1bd434948f38fb2 0x23de25c88f58de6 0x108c47cc8ef0829 0x10bc43248fb880a)))) (q (q (q (w 0x10b442748fd90a6 0x15ca47ec8fd0862 0x10c442848ff89f6 0x1654211490190ea) (w 0x1acc36686829207 0x241637586728d07 0x143440a49078d2a 0x203a484c7d1101a)) (q (w 0x1372485c80d085e 0x1a5425d490d8a1a 0x1a6a487c6730bda 0x16742e1469b8d3a) (w 0x19d636d86749223 0x108c489c5910b85 0x245e18b841a922b 0x246640684311025))) (q (q (w 0x246e43084311121 0x24763be84310f05 0x5f40c2889703a9 0x13dc442491f82de) (w 0x17f62fe80f69243 0x248e3a880db0eb5 0xbca492c23303a9 0xfe42644927847e)) (q (w 0x1d64218875e9253 0x1f6406d87ce9257 0x24be06d87f2925b 0x1bd43624931909e) (w 0x201c06d88729267 0x23264648574926b 0x24de40180db10dd 0xdac31186910cc9))))) (q (q (q (q (w 0xecc48a49398386 0x8fc17643af875e 0x245615085b88767 0x18960e185e90c49) (w 0x108a49dc0590369 0x66c12e493d918a 0x16a4a0c2cb127f 0xab42dc49438336)) (q (w 0x34c06a87f4928b 0x15342e449239246 0x18062f48600928f 0x18ba4a4c1e503a9) (w 0x14fc2de462f8dd6 0x1b3433b4487890e 0x135c20a86778d52 0x1d0c280873a8d53))) (q (q (w 0x25360cb825c9297 0x1d124a7c69d0cf1 0x8fc0dc495188ae 0x5bc0b881b492a7) (w 0x255e36d86d892ab 0x1ab24acc9050dad 0x168c2e346ad8dea 0x255428787c492b7)) (q (w 0x188e31181c292bb 0x1bca4afc4470991 0x25862e289339266 0x157a2f8c5f10db9) (w 0xe641bf49638782 0x131c26483bf0882 0x25964ac859a8883 0x8dc0dc4967882a)))) (q (q (q (w 0x8cc0be81b892d3 0x25b611f82f092d7 0x25be2a082370b19 0x1dee3b8877b003d) (w 0x25c608080fb003d 0x25ce287823f036d 0xbca4b8c84d12e1 0x1b6c3764975854e)) (q (w 0x25e622f85ae92ef 0xbaa4bdc07d0221 0x7a4bec20d040a 0x12b24bfc0d1018a) (w 0xc7427144438886 0xdac47886ba9303 0x1b6c34048f18ab6 0x108c4c2c6f91307))) (q (q (w 0x1a5c36d8658930f 0x17824c4c4b906aa 0x7b42a3498b8da6 0x6e24c6c4dd09c6) (w 0x263e2a381e903da 0x264614c82ab03a9 0xdac005898b0cc1 0x17b437485ae9317)) (q (w 0x264e46885ae8dd3 0x1b4c33049958976 0x26662c784d4932f 0x7524cdc4950845) (w 0x171a14dc29b055e 0x17a42f3499d91ea 0x17a62ca84d28bcf 0x17b433986a50822)))))) (q (q (q (q (q (w 0x16bc16c88be8bdb 0x1a4c37386f9096e 0x19f434085f70bde 0x115c2ce84050846) (w 0x17de2ce85aa85b3 0x16ba33ec4590825 0x234425d46818b3a 0x234616282ee8d4b)) (q (w 0x267e40a83091019 0x12da4d0c907096d 0x14ac2d649939326 0x196e34e865a9347) (w 0xb32302c5f50c09 0x269617982f10546 0x1bb24d3c3df0971 0x164420949a98cea))) (q (q (w 0x17cc37686790b5e 0x17be31886330bde 0x17862f185e10015 0x101420988ef1335) (w 0x162c1cb85488bc7 0x46409f45f38b0a 0x1fcc18487fa8c63 0x19e61c585aa8c67)) (q (w 0x95a2fac5f50c69 0xf641a846358312 0x188631081c29357 0x16ac4d6c9a90825) (w 0x1986330836a935f 0x7524d8c29103a9 0x1d4c14bc2a9052e 0x1b3436542a99036)))) (q (q (q (w 0x1d4a34cc6991367 0x171a4dac16102aa 0x176c00549b78b26 0xb2c3c745db8bba) (w 0x26e616582ea8bbb 0x12da4ddc459096d 0x125416c49bd82aa 0x26fe0d082ea85b3)) (q (w 0x138a4e0c4051335 0x117c3a749c3864a 0x1f6c24a87ea938b 0x272622c85e2938f) (w 0x19f24e5c07b0171 0x243e2028459121e 0x19de26a86770825 0x2736144814b1325))) (q (q (w 0x178a4e7c5230b55 0xa1c2d649d188ae 0x260c21149d38a56 0x275610780a89307) (w 0x272a4d8c29d1361 0x24cc2b849cb8482 0xe6c26f49d78b86 0xaf42e349d989c6)) (q (w 0x26a42d749db894a 0xa244eec46511b6 0x278610780ac93bf 0x10a24b0c9610ae1) (w 0x13aa4f1c335094a 0x279e21389e58b2a 0xbc4177822f1361 0x27ae23288da93d3))))) (q (q (q (q (w 0x42a4f6c1e90b6d 0x2e2301c9e30c06 0x15342e149ef813e 0x27ce232841293e3) (w 0x45608a81171271 0x24ce2e189330ae5 0x27d60e281c905a5 0x41e007800d020d)) (q (w 0x95a353c9770d4d 0x23bc20949f7806e 0x22bc4d848ef9182 0xa8c0ea49f98542) (w 0x267c20a49fb8526 0x26b64d685ae933f 0x27fe2ce89fd88ca 0x7260e4818f04ad))) (q (q (w 0x28062ab85591271 0x1b22501c59509dd 0xb244fd46c98db6 0x2342502c2f105e6) (w 0x8ec11881d513f6 0x163c2754a07940a 0x11f41f784c89413 0x16c64d485b09417)) (q (w 0x24ca379c8ed0de5 0x23643ba48ed8b3a 0x1aca46cc7f11002 0xf244af46b38d9a) (w 0x25e04b81148d9b 0x24ce144846511c1 0x1e3a506c5230b59 0x283e44088b9094a)))) (q (q (q (w 0x1d4a508c02b0221 0x3644bf880f13be 0x19624bfc79d1016 0x81417846598d92) (w 0xa744d882cd1427 0xbcc11c82cc942b 0x27c10c4a1785de 0x2854166822f1433)) (q (w 0x285650b829d1362 0xb14164823b03a9 0x1b6250dc2ef05e6 0x166c2d7897792ee) (w 0x1b5250fc59d143b 0x166c2148a21919a 0x119450f4a23866a 0x289e475859a944b))) (q (q (w 0x28a62cd8a210849 0xb140ea4a2b880a 0x28be08c8274945b 0x22fa518c9851181) (w 0x25642094a33944e 0x14e42db49598b36 0x28de2db88ae946b 0x28e6437854d10d1)) (q (w 0x21e251dc4a51465 0x217251ec869080a 0x252251fc87f066a 0x19cc4f94949840e) (w 0x129436b87490dd6 0x19ce2028a330b36 0x27ba520ca210b35 0x12945154a4385d2))))))) (q (q (q (q (q (q (w 0x291e1cb84c8948b 0x292628483f90b15 0x2a1d0c3a10129 0x22c08a45e78bce) (w 0x22e0a381290256 0x26c208ac9770b35 0x291443e41298462 0x25de07580ff0f16)) (q (w 0xbcc17882c91361 0x2936252877e9497 0x16ba527c33509e1 0x19641aa4a5188ca) (w 0x19661ee854d0ae6 0x27ca529c4cb09d9 0x166a52ac40512ca 0x1b622f8c6cb0be2))) (q (q (w 0x1b5c2cd46c98d92 0x1b6615b825c8d97 0x29662e48a578326 0x205a52dc54d0ae1) (w 0x19343254a5d866a 0x297e37e82e10c97 0xb4412e820f0285 0x298e102825c94c3)) (q (w 0xcd4532c4cb09dd 0x16d425e858894cf 0x276c4c28424897b 0x27fa4c2c59d094a) (w 0xb341784a69880a 0x1ac636d86b094d7 0x1b6e152829503a9 0xad2536c4a50ee9)))) (q (q (q (w 0xbc2537c1c5039a 0x23ba531c2c914c6 0xb2c12e48ef880a 0x1be4252898294e3) (w 0x167452f89da9307 0x19343044a5f857a 0x136626c85b48c13 0x1942539c59d13b5)) (q (w 0xc4c4cbc36b132e 0x29de28e85b494eb 0x4a652581291435 0x29e614e823b05e5) (w 0x29ee3b489f31169 0x278253ec4a5117d 0x14c4ea49e180a6 0x157e28f855e94ff))) (q (q (w 0xd0a1a2c3010689 0xbfc19643438602 0xc9e17f8326865b 0xcaa194c2ff0651) (w 0x5c40cf432b85fe 0x151628e8544833f 0x15222a3c51d0a8d 0x5bc0c745498a3a)) (q (w 0x6360b7818c831f 0x258a0c8c16f0321 0x5bc4a449638a3e 0x14de28a85369293) (w 0x14ca29ac5150a69 0x5a40ca45338a2a 0x92e0b5824a832b 0xc4a18ac2f70629))))) (q (q (q (q (w 0xbe419e431385ee 0xcfe17c833e867b 0x15720bdc16702f5 0x145c2ad455d8a2e) (w 0x133628c84cc8ab7 0x25c24a0c1051281 0x1e7415449718f9a 0x299e27c8a668553)) (q (w 0x27b24f1c0ef13c5 0xbfc22049ed8556 0x263e28e898e8883 0x235a0e4c1d10391) (w 0x12841d741d186f6 0x235e22f89cc875f 0x19624e6c5171401 0x344bf465989fa))) (q (q (w 0x17962f2800a92ff 0x9a005c5df0015 0x18740e140278bd6 0x70e30f81c28bbf) (w 0x92a2f5c6290495 0x19741b5424b8c56 0x187e32f836a8c3b 0xdaa314c66306d5)) (q (w 0x199c1b5462b8cca 0xe46334839086d7 0x10fa1dac66b0769 0x1a1c21f465d8d0a) (w 0x133635084cc887f 0xed22ccc6d10b31 0x1bac01343b58dea 0x1976375865c804f)))) (q (q (q (w 0xe422ccc6eb0b31 0x193430343918d3a 0x17ee32685fa8c0f 0x177a308c6e30c21) (w 0x1b8c30e45df8dc6 0x1936372868a8c3b 0x70a005c6e50015 0x1b9430f41c38dca)) (q (w 0x182e369860a8c3f 0x194230ac6d30c29 0x1b4c32b46518da6 0x197e36086be8caf) (w 0x18a2329c6c10ca5 0x1a4433746298d82 0x179634885e48cc7 0x183a315c6910c55))) (q (q (w 0x192430d460f8c92 0x18ee324863a8c37 0x7a324c841003d 0xbfc00f437586ea) (w 0x19963cf801e85ff 0x7a333c83f003d 0xc0400f42f585ea 0xdbe1b7801e8603)) (q (w 0x7a1bdc37b003d 0x20d400f46698faa 0x19be412801e8cd7 0x7a342c829003d) (w 0x212400f46879016 0x1a46426801e8d17 0x7a34ec845003d 0x20e400f46a1905a)))))) (q (q (q (q (q (w 0x1b06398801e8d7f 0x7a368c831003d 0x1c3c00f46d38fe2 0x7e3ab801e8dc7) (w 0xdfa00ec01d06fd 0x4c1bf46e58f46 0x6600c837e8027 0x19221bfc7c10dc9)) (q (w 0x59433246498f82 0x199e3df86668ccb 0x133217ac7a105e9 0x1e5433444cd82da) (w 0x19ae3db866a8cd3 0x1a12337c7a70cdd 0x1e7434346858f56 0x1a2e3e4868a8d0f))) (q (q (w 0x1a72348c7cd0d21 0x1ebc350469d8f8a 0x1afe3dd86be8d43 0x1b42360c7270d81) (w 0x1e6436946d18f66 0x1b8e38386e28da7 0x74200fc74d003d 0x13fc51141d186e2)) (q (w 0x40407d86868dcb 0x1bd646384d48dd7 0x14241fc832106cd 0x40407d82fe8e0f) (w 0x153452c8a528e1f 0x15140f885b88e63 0x32406c86688eaf 0xfe428783648f3f)))) (q (q (q (w 0x1fcc19a87fc8f47 0x103419b85e08f83 0x18aa3eac4250852 0x1ff23f8c4a3093e) (w 0xd8a405c8030a9a 0x3ec080870f0602 0x2184282889c904b 0x219c282884e9053)) (q (w 0x219c280886e905b 0x13dc28088a29063 0x9fc1428750906b 0x1d5e3ab85b49073) (w 0x20fe3f985050ff5 0x26409b80970271 0x3ec33440978272 0x3ec36940998202))) (q (q (w 0x8e451641378202 0x4e617982ef045e 0x8bc420c2c905e1 0x722422c1390db6) (w 0x163c2d541c993ee 0x212646388cf09aa 0x102620484071315 0x105a426c1ed0a89)) (q (w 0xe7c4264a01920a 0x21362db85b904ae 0x8be11c822f03a9 0x256a511c2b705d5) (w 0xf541b5495b8922 0x145c2b84a2d879e 0x1ae429b4a598a2a 0x23d425b45378c56))))) (q (q (q (q (w 0x2a0e16587909503 0x241446e88c50825 0x2a1625b86950d26 0xbfa268c4d10d9d) (w 0x7940c74a878136 0xe7411c80949513 0x2a2e1ce80948473 0x13aa240c481122d)) (q (w 0x1a1a546c4cb0a9a 0x2a3e0098019003a 0x104a048c0910175 0x2a4e2dd8a91888e) (w 0x1ed254ac2bf0b8d 0x2a5e0b3816d09aa 0x134a54cc17304ad 0xbf441988470a46))) (q (q (w 0x16745064a9b85ee 0x2a7e31e828c953b 0xbca550c6251459 0x16842d74aa38ba6) (w 0x7f42e24aa584fa 0xbdc2084aa783f6 0x7f42e44aa985f6 0x18743364aab83f6)) (q (w 0x2862556c3e30cdb 0x146426a4a1985a2 0x147c1088990955f 0x11c2774ab182e2) (w 0x7f40fc8a529567 0x105c187840883fb 0x1daa204caa90826 0x2aca20bc2a1053e)))) (q (q (q (w 0x132c2694aa9808a 0x2ad615082569567 0x2ade28d85170b85 0x2ae615c85a50b8d) (w 0x22e441085cd116d 0x2af61c684d29577 0x2aa255fc3fd0b0d 0xff41b04ac18996)) (q (w 0x12e41d485c29587 0x14545574ac58932 0x14c40ed85ac955f 0xee01d82fe83b7) (w 0x76e298899903b5 0x19aa0c7c541031d 0x2666009801d0032 0x1a2a563c49b1465))) (q (q (w 0x196c36f4ac981c6 0xa843e489f89597 0x2b362468a3293f3 0xea567c2b70b8d) (w 0x206c547403b82de 0xe0c1c385ec951f 0x1c7c12188b68bdb 0x2b4e2d285c495a3)) (q (w 0x14ca56ac6b30db9 0x1ae60f1862b0d72 0x1a8256bc6c30ab5 0x21f400e80130032) (w 0x2b6e16781d495b3 0x134a56ec30d06a5 0x14bc1c185ab0d4e 0x2a0654088be8d4f)))))))) (q (q (q (q (q (q (q (w 0x7544c885410b6d 0x2b862ce899295bf 0x12443304ae38936 0x8544d84ae58932) (w 0x27a650b8a1513d2 0x8c611d823103a9 0x7a50ac16f04ad 0x285250bc0e101c6)) (q (w 0xd9a573c74d053e 0x167c2d54ae98636 0x285e0678a1695d7 0xbe1b2802f06b9) (w 0x12dc576c9070825 0x2bc634d84b695df 0x23d625b88f50b85 0x16dc4fb818f04ad))) (q (q (w 0x183e307817a831f 0x2bce183852f09a5 0x230a19ec0490679 0x233c482852f061e) (w 0xea41d284ea9187 0x2bde35d855c95eb 0x287257cc1e102f5 0x255c2cd4a1d8b22)) (q (w 0x12dc57ec69715f7 0x2c0624b87da95ff 0x3da581c69b0dbd 0xa404a4b058bfe) (w 0x13b2014c0b70172 0x9743f0819309f6 0xadc15e877301fa 0x1ab42e185c90b1e)))) (q (q (q (w 0x15343f040b791ba 0x31c33486d5016e 0x28d40c740b793ee 0x2de05b87e70b96) (w 0x1f74583c15b1375 0x1a6c126892d016e 0x2de069874f0dbe 0x24b2584c5911175)) (q (w 0x34c3a7815b1376 0x2c2e12686df0d36 0x134c0ec830f1399 0x16243ef852109aa) (w 0x139c3eb83f91492 0x86c3ed8423066a 0x16442e085a305c2 0x192c3e987930b1e))) (q (q (w 0x233436b88c70dc2 0x9dc36a88dd1572 0x172c06d87d9016e 0x7408f430f8a96) (w 0x12ac25484311416 0xcd40a1813b0fae 0x101412e8423041e 0xaf43b987db01fe)) (q (w 0x233418785c7056e 0xa6406986d511ba 0x1f643f280b71322 0xc3e3ca85cb01b6) (w 0xfe427684f30b15 0x1f5c0c98ab1040a 0x163c15b833504ba 0x170c2e4842301d6))))) (q (q (q (q (w 0x1f6418784051182 0x1ab446685cb01b6 0x1f944c886d511ba 0x2dc3ed87e10f2a) (w 0xc3e075825c816f 0x2ac627684250326 0x17242c78591056e 0x1f9c2a684fb0b86)) (q (w 0x23343f087db016e 0x2de36a88dd0d5a 0x2c3625583e5098d 0x23962a6859d11c9) (w 0x275e2a6859d13ad 0x2c3e37b88cf1419 0x2582588c3bf0689 0x25624b0c5230b3a))) (q (q (w 0x1f643ed8959880a 0x14042de844708f2 0x286c17987e703d2 0xb2416286db03aa) (w 0x2c4e3ef87950fca 0x31c58ac0710cd1 0x35c04c8b178222 0x2c6e12f8b198f9e)) (q (w 0x1b6c0ea85430b6d 0x173c58982c9058a 0x1e543f28b1b0fa2 0x31458a45438862) (w 0x2c4e06880990222 0x1e7c3ec89330fb5 0x2c4c3a7811100e2 0x24cc06c87d8962b)))) (q (q (q (w 0x1d3c58a80990fb6 0x24ce15b87eb1626 0x2c6258ac0d7162d 0x10c42a187e91266) (w 0x10c458c45438ee6 0x129423288ee9267 0x26406c87db0fb2 0x29bc4be4b1781d6)) (q (w 0x44412e8071033e 0x2c4c3a787eb162e 0x24cc126825f0fa2 0x150c3b984310b4e) (w 0x29be27d87e09267 0x1f645378a450fd5 0x3ac04c80d90fb6 0x1b6c11887e714c6))) (q (q (w 0x173c17782f1052a 0x24cc3f48b1b0fa2 0x1e543f287730a86 0xf144ea45438862) (w 0xb2c09d825d027e 0x19a412f80c30fa2 0x2c54038807d0f9e 0x24ce07f8a110222)) (q (w 0x16d22a1c4310a86 0x2c5629c89d58b96 0x1f8458bc4ff0b35 0x2de3f584a5016e) (w 0x16ec58cc44712b1 0x1f8412b81ed09fe 0xb44167899103aa 0x2c6e3ca87e504ba)))))) (q (q (q (q (q (w 0x1f7c0a1818915b5 0x1ab42118a65091a 0x13fc2cd86d5119a 0x26443f08257066a) (w 0x2c6c0c9819d00a6 0x1f9406380d70cd2 0x93449684050f2a 0x1f6c05b877315b7)) (q (w 0x1d3c0a48772816f 0x1f6c05b80d315b6 0x91205bc5430fae 0x292c531813913da) (w 0x1f942e782a10252 0x2dc3e841398f2a 0x35c04c40b78272 0x14e42da40b7816e))) (q (q (w 0x1f7c1b884030273 0x10541dc8309095e 0x111c48284c90986 0x1f5c46088ef0cfe) (w 0x1fac3b984a5080a 0x540434adb8fb6 0x3ac508811101d2 0x21e207812115b6)) (q (w 0xb240f4c1e90489 0x11fc1778a1b0b7a 0x173c4228975054e 0xbba122c7e50f2a) (w 0x3fc1658a630db6 0x21e043874e95b7 0x12bc1b881d10805 0x11e426484c30772)))) (q (q (q (w 0x16f2043c0870fb2 0x298c36d82f303d2 0x1f9c2838a4501d6 0x1f943ca87eb108a) (w 0x1b6c118884083d3 0x2c6258dca1b052a 0x2c6c3f381e90a0e 0x1dcc04388f30fb6)) (q (w 0x173c422824515b6 0x2dc3e7825f0fa2 0x1f5c25887950fca 0x280436540878a86) (w 0x287c3f540b78612 0x13fc3f041e988ca 0x259a0f4c1e9048b 0x34c3e74adb880a))) (q (q (w 0xa140f4892c963b 0x1f5c12f8b1d0e9e 0x7a604387e90a86 0x262496c8c70d95) (w 0x23cc0888b1f81b2 0x1d3a590c4b10fb2 0x26406887db14aa 0x2c8e04387e90222)) (q (w 0x15342788a570b89 0x2c9e19a8b258b3a 0x1ab446e87eb0fc2 0x4343ed859b0daa) (w 0x1f5c04387e91646 0xcd43f04b298a86 0x1f9c5948b209657 0x150c3eb87e70a0e))))) (q (q (q (q (w 0x1f3c4ef874e9643 0x286c0948a6313f6 0x17442ce87950fca 0x2ca612287d693bf) (w 0x2c8e5918b2d8a86 0x4445918b1f0fb1 0x291407f8772963f 0x23cc3ed89df01d6)) (q (w 0x2c8459687eb163e 0x1f4404387e90962 0xb2c17749df83d2 0x2c8608789de963f) (w 0x314334804d14e1 0x21c3f48a550e9e 0x28444ef81e90fa2 0xcd432c4b219642))) (q (q (w 0x2c8607f8b208cb3 0x1b544668b2b0845 0x1dcc25284050b36 0x1f6c2a187d71642) (w 0x1fac2a187d7048a 0x1f8404c8b269643 0x166c36a88dd0d5a 0x1fa43f587db0a0e)) (q (w 0x3642a187d7010e 0xd52591cb210fb2 0x9dc19a8a1f0d9a 0x1b7c32d8a1b0fc2) (w 0x1743ca87e50b36 0x12c459088f313be 0x1f5c3f580870fd2 0x7a43e885d10a86)))) (q (q (q (w 0x1f5c59187e7048a 0x2622043c7db0a86 0xf6c4e387e1066a 0x1ac3eb870902b2) (w 0x1f6c088805d00e2 0x1d3c3cf80d90132 0x91404387dd01aa 0x26408880710fae)) (q (w 0x10920f4c0d90f3e 0x235a122c693119a 0x164421245438b3a 0x91612284b68d9b) (w 0x150a3cfcafd0971 0x1ba437b45438936 0x117c14488bf0b3a 0x235e2c889928dd3))) (q (q (w 0x1a5448289f30512 0x166a479c457096e 0x101421184110696 0x1d3c58987d70fb6) (w 0x2414466895711e6 0x12dc34a86930d2e 0x236c3ed434b88ae 0x2626580877291e7)) (q (w 0x26224efc45711e5 0x12ec1ed87d71266 0xd2c4ef89050d2a 0x1f6404387dd08ae) (w 0x141c2cd493383d2 0x2c4c4ab87d71313 0x243c25c874f0d2e 0x173458d490f87be))))))) (q (q (q (q (q (q (w 0x243c580c7e713bf 0x24cc3f489c70fb6 0x21c3ee87950fca 0x1e7a487c1e90fb2) (w 0x23ba499c50707b2 0x4443a780eb08b2 0x24cc3eb807d1626 0x271c42285cd0fce)) (q (w 0x2c6e3ed87950fca 0x2c6c3f489c70695 0x21c3ee890f0e12 0x1d3a1a5c1e90fb2) (w 0x1dcc0a5890f81a2 0x4ea58dc09901fe 0x1dcc384819f013e 0x30c3a7814b02b2))) (q (q (w 0x9740268669018a 0xd2c58d81111422 0x9121a5c0870fba 0x3ac3ed89c7080a) (w 0x2c8e22b8a849643 0x1c2403580c50cd1 0x53c0888a11164f 0x150c591874f1636)) (q (w 0xb2c3b9849b056e 0x21c3ee81e90fb2 0x1d3a591c34b0fd6 0x2c9e0a5814f164e) (w 0x2c4c3eb89331601 0x2c9c54284590e9e 0x1e543f281111422 0x11645424b018936)))) (q (q (q (w 0x2c8422c890e950b 0x1fa458080991636 0xb2c3f587731646 0x21c3ee834b056e) (w 0x1f4204cc1e90fb2 0x2c7404cc09904be 0x1ac07e811083d3 0x153c19984ea8697)) (q (w 0x35c0638668921f 0x5643b987090696 0x24144794b018296 0x116458089bb0d2a) (w 0x7a43a787d9138e 0x21c3ee80990f9e 0x63e0c7884c83d3 0x2643e780db03d1))) (q (q (w 0x7a657e84ba8133 0x1fac3f084ff143d 0x2c064e387dc91e7 0xd82589c18b09c5) (w 0x1a942d94b1b8792 0x56c4e384b68d4b 0x116420989050d2a 0x21c3ee80d30e9e)) (q (w 0x10bc3ec87db080a 0x8e405a4b1d8132 0x1dcc1b0809b0172 0x5640a583c90e12) (w 0x108c25b84b5065e 0x1f444e382398e9e 0x24144668695163a 0x256420984f30ce2))))) (q (q (q (q (w 0x31c3a7866908b2 0x1f7408780d701a6 0x10bc3ec8405010e 0x67a58ec0990fb6) (w 0x97409d819f841e 0x1d3c0a587730596 0x83e33480c50186 0xbac27d82310fcd)) (q (w 0x4ec4fd87e10232 0xb2c12e8053033a 0x1f9a590c7950fca 0x90c591c7e109f6) (w 0x24c05d4b278172 0x97416281d5045e 0x1c245938053013a 0x8e45908773029e))) (q (q (w 0xf241b08039041e 0x108c25b84b5065e 0x19c448288cd0d2a 0x43c4ac841309e6) (w 0x10143ca87e5021a 0x2c043ed842f0fb2 0x1b242b8409d8fba 0x148427d854d0b36)) (q (w 0x1f9c3f585bb0fc2 0xbbc17585cd0436 0x169449c410d854e 0x17242e383ad0aaa) (w 0x83e46688dd0846 0x83c36a8a6f0b35 0x10143f187d30f26 0x271c4ef87e703ae)))) (q (q (q (w 0xb2416281d50fd6 0x1fa43a7810d056e 0x115c22a84590892 0x97c3e8809d088e) (w 0x1f643ed8b1d0f9e 0x1f743ca87e5085e 0x10ca04ec099010e 0x2a40a1410d81aa)) (q (w 0x2740868098841f 0x255c4c44099810e 0x126c0a584b90d2e 0xf6416587730fd6) (w 0x1b5435684f0821b 0x1f842cd83350a9a 0x3fc12e81930a0e 0x24cc0a587730fd6))) (q (q (w 0x1f5c08687db138e 0x27404c874f0fba 0x126c4994099810e 0x14c0cf410d8296) (w 0x277a0cfc14304ba 0x22ea11cc7950fca 0x1ab40c98a039406 0x3ac36a825d119a)) (q (w 0x28cc372859b056e 0x1fa2580c33509fe 0x1fac3f08b010472 0x1f5c04c87e70fb6) (w 0x9dc50f4099813a 0x1f744e380988473 0x125c25c4099810e 0x2c2c2cd4b1d82a2)))))) (q (q (q (q (q (w 0x2c2e4e387e109fe 0x1414590c6d50b35 0x97c58587ce964f 0x2743eb80870fba) (w 0x2da04cc0990fa2 0x4143b9409d8a0a 0x38c0678668816f 0x26413187289617)) (q (w 0x98407087ce9657 0x1f643a780990e52 0x1f42596c45708be 0x12da597cb2b05de) (w 0x7b42db499d933a 0x1f9416482c503aa 0x1f4455a8b2f0f2a 0x1ca413087cf1656))) (q (q (w 0x1ab45584b2f8132 0x16442cd86d5119a 0x2bec37c85c30b1e 0x1f6c3f084fb0a9a) (w 0x15542d28aa09563 0x17244ad85c70972 0x1b5436f88dd0d36 0x6243ef85010b36)) (q (w 0x1dcc0ea814d03ae 0xadc16582c9058a 0x2cbc2e687e71562 0x1f4c3c987e5156a) (w 0x2cac3e887950fc6 0x1ca413087cf0fd6 0x5345784aa18132 0xb2c45f87730df6)))) (q (q (q (w 0x90c3f34ab1856e 0x57c2b482eb0e12 0x16ac2cd84b7096a 0x1bec46789570d36) (w 0x2ac42ce86f70df2 0x1fac55087e9165a 0x2643948b2b0fa2 0x1c2412185d28ad3)) (q (w 0x12c40af82ef05d6 0x2a843f48b2d1562 0x1ca459587d10fd6 0x13dc2ad4af18132) (w 0x158c1eb83d10a66 0x72626781c887a3 0xe3c0598135024d 0x1c241e881c90a66))) (q (q (w 0x1e543f282430462 0x26439482610f9e 0xbac2b187e70406 0xb0c1468563044e) (w 0x1aec31e86b70b36 0x17ec4ab86270c86 0x1a5c0e185df0c0e 0x12dc0f182690d3e)) (q (w 0x80c57888d31326 0x2ac42b488bf0b86 0x2a843f4859d165a 0x2cac3e887e30f26) (w 0x26439487eb04c2 0x2cb40aa89928167 0xa7c3f4874f0b3a 0x1f3c05982770542))))) (q (q (q (q (w 0x1f4404c872904c2 0x170a059c7eb1656 0x3c42f341278aa6 0x19841b587d501da) (w 0x7261d783b4826b 0x237446685530662 0xe3e34184ea844f 0xc0c20d43af8852)) (q (w 0xf4618486a8876b 0xbaa2b1c2630fa1 0x271c059422f845e 0x1d3c4f587da8167) (w 0x16bc3768675053e 0xa843f487eb0b3a 0x26043ef456984ee 0x1f5c3f084f704aa))) (q (q (w 0x13cc2b487d911e6 0xa843f48277143e 0xc7420d45698fd6 0x196231ec42b0bf7) (w 0x1c243f3865980ce 0x29ac4f481290436 0x1b5446689e30ee6 0x1e543f284ff0b36)) (q (w 0x26439487e10fb6 0xafc0f089cc8ceb 0x29f426b84d30b86 0x1dcc46388dd094a) (w 0x166c08286d70daa 0x67426584f704ba 0x106c33487df0606 0x10ac06780e30c7a)))) (q (q (q (w 0x1f6c3f086750fae 0x2cc3ee87d30f26 0x1f944d882c9053a 0x111c3f5859d0f2a) (w 0x11943ec845308ce 0x1d3c15087e90ad2 0x278c3b941e1853e 0x97408287db0fc2)) (q (w 0x2c2c04c8729033a 0x119436a87d9119a 0x1f5c2838a1f0b36 0x454506419d8e9e) (w 0x18f43f087df09f6 0x287a2b4c0b30fba 0x16742b4844714de 0x1f6a2b4c7e70fd2))) (q (q (w 0x6742b487d914d2 0x1f740f085d10fce 0xa7c3a782770166 0x26c416482a10fd2) (w 0x6763f587950fca 0x78646686ad13cd 0xbbc52582c51291 0x67412b87950fca)) (q (w 0x28cc25287da8ad3 0x1dcc0c487df0a02 0xadc16482cb03aa 0x19a20c4c7950fca) (w 0x3ac0608a45016e 0x75427d897d04ba 0xbac0f287db0fc2 0x1fac3ca87e50312))))))))) (q (q (q (q (q (q (q (q (w 0x2de0ce89f704ae 0x1dcc0c4c0ef1489 0x30c27d80e70232 0xb1413a87db0fc2) (w 0x17443f487e7016e 0x1ca44fb85690b9e 0x67405987dd0132 0x15ca05bc7d90fd6)) (q (w 0x16320cec4c10792 0x14c0a1467587f2 0x12943b9810504ba 0x17142e182b7091a) (w 0x15342cd86d511ba 0x1f9c3ed87e109f6 0x173c3f4859d0ba2 0x1f742b48b0b0fd6))) (q (q (w 0x1f3a029c0b70166 0x264394805304c2 0x2ce13b8a9880a7 0x26439480530ac5) (w 0x132c27a84d480a7 0x123c20582448133 0x24b454d40b78896 0x106a2b1c8330a02)) (q (w 0x125458345698072 0x1a7e0a789a68d07 0x1aa624b814b0489 0xbdc17c85071355) (w 0x23ce04087d28ddb 0x50a4becacb06a5 0xa9c2dc49e7877a 0x25d611f897493d3)))) (q (q (q (w 0x12da525c4850b75 0x1b7c2cd4a6f829a 0x1bb42838a9b8cb6 0x2a8616682ea8ddb) (w 0x1632558c5cf0985 0x13dc2cd4acb847e 0x6c410682f095e3 0x2c2e2e7891495f7)) (q (w 0xbdc17c897d0b35 0x106a595c05d12fb 0xa0c4d14b2d8726 0x88c1ee85729347) (w 0x2cc647b85c8965f 0x2cce037807705e9 0x166a59ac497096d 0x2ccc3e94b378a0a))) (q (q (w 0x2cee1fc83669673 0x2cf641584951095 0xbe459e82f711f5 0x2ce247dc82b105e) (w 0x23ec59cc8270192 0x36408082f4967b 0x209c59e81110192 0x1c1c41148fb91f6)) (q (w 0x20dc27d84ff1086 0xbd446686d50b36 0x3ac08080fb084e 0x20ac08882fb05f2) (w 0x105459c470791f6 0xbdc17d86d7120a 0x13fc41b4b398e0e 0x21c0408823167b))))) (q (q (q (q (w 0x1c1c47d8b390b36 0x4040388110810f 0x324599811080e3 0x23ee52084268e0f) (w 0xbec17c80eb1056 0xbdc17d89669667 0x8042ae4b3989fe 0x1ab427784eb167f)) (q (w 0x1bb42cd865f0daa 0x108c24b80f70bfe 0xda417c8a41084e 0xbf4004800705f6) (w 0x972003c4ff0212 0x29044cd4009959e 0x10b4417882b000e 0xbe427f8b39104e))) (q (q (w 0x266c425400785f6 0x166c36a88cd06d3 0xda22ffc2fb05f2 0x209c47c82fb05f2) (w 0x10c4217882f1056 0xbdc17d80071046 0x13ba043c837010e 0x13dc2ff43698326)) (q (w 0x21c419865f906e 0x23e656a859a8ddb 0xd9a376c6ed1055 0x1f4c1fc8acf8102) (w 0x140428288431046 0x1bb441780871066 0x2cce59981109673 0x25f44114b4180ba)))) (q (q (q (w 0x2ce4599805d11e6 0x208c28289669673 0xbec2168431104e 0x20cc376882f05ee) (w 0x2d044be4087810e 0x259e0438b3909e6 0x2ce427988f31665 0x259c4114087810e)) (q (w 0x11e420d4087810e 0x259e595811091e7 0x20aa383c42d0e0d 0x1f4c383882f0cbe) (w 0x13fc00389668cbf 0x21c18e8823106e 0x23ea003c65f1066 0x3ac17d82f90a0a))) (q (q (w 0x208c19288331056 0x1e84003870f063e 0x2040884007810e 0x208c383c4310cbf) (w 0x1c3a41bc59b167a 0x21e04387a10072 0x241436b88370fa5 0x1bb44178087082a)) (q (w 0x1c41382f705f6 0x21e08d8274800f 0xd74017839b0659 0x4c00e8684805f) (w 0x1a121cdc86d0032 0x95a376c0c701ae 0x8a4492470f830a 0xf0402783448f43)))))) (q (q (q (q (q (w 0xcb23e9c35d06ce 0x268220cc0390832 0x20de22c867d0296 0x23ee1c6843d06d5) (w 0x249622b859d11a5 0x6524b3c2ad0ea5 0x25f627584ef0402 0x2686291892d09a5)) (q (w 0x2cae22b859d11e9 0x1b02487c4fd121d 0x1d040098019003a 0x47e139811e9667) (w 0x9ce27f85071145 0x16d40f8826f03a9 0x3fc0534b398b72 0x29e53f825d00a2))) (q (q (w 0x2cf601b802b035d 0x25e208fc11f0279 0x12e209ec59d0512 0x245a4bcc3db029e) (w 0xe9419f491788ee 0x117c14289929683 0x2d162a687b89687 0x13ba5a3c1e7035d)) (q (w 0x2d260b68169066a 0x2d2e2cd88eb13e1 0x1ee45a6c54d09d9 0x2d462238a1e969f) (w 0x1ab43dc8b490f59 0x2d4e3d2859b0daa 0x135a5aac2630f35 0x2d5e0b681670612)))) (q (q (q (w 0x2d4e279850f16a5 0x13cc0b68169169d 0x166c36e86b30f86 0x1e4c5a984f30f96) (w 0x2b5656a84ec8d67 0x2d3e08080fb0cc9 0x16ec4638521152d 0x1f1c2cd84470dae)) (q (w 0xb3c27b867312b2 0x9540c289490f6a 0x9740db81b5056e 0x1ea4332819b00de) (w 0x36c06380d301ae 0x1eb43e586b30f7a 0x35c5a746738f72 0xac0da46738ce6))) (q (q (w 0x2b542cd4b4f8306 0x13dc11f87c30a9a 0x61413187b50f36 0x199402581b5036e) (w 0x5a4060825b169e 0x1ee43e586b302da 0x12e256ac6730e4a 0x1c143d8849502be)) (q (w 0x161c1e483fd07f2 0x152c2a687c3047e 0x2d2427685210f4a 0x231c356869b152e) (w 0x166c36b86d50dbe 0x1ed427b816d02d2 0x19cc39286b3030a 0x1ace3dc87ad0f96))))) (q (q (q (q (w 0x26c4382c2c91299 0x1ef40b286b304ae 0x19cc3928b5515aa 0x1ace1fc85868ce7) (w 0x1e4a54bc6570d79 0x244c21246738ce6 0x2b5647c8b489227 0x2d2623e85450b6d)) (q (w 0x2d3e0c2850d09bd 0xd425a9c0c304e9 0x12544f84b558716 0x5a45a64b598b3a) (w 0x12542e1416982da 0x115c46d4b4d8b3a 0x14ce29985ac96b7 0x1d2a5aec2910e1d))) (q (q (w 0x5ac06a82530512 0x2d7e339879702ce 0x2b52317c7a90c5e 0x9843cb4ad589fe) (w 0x18bc3928b618ce6 0x2d8e0a68b348c5f 0x2d96339825f0f2d 0x1dba0bfc17f0371)) (q (w 0xadc16587cb14fa 0x98406a872496cf 0x2d7a5b4c6730f2e 0x1d2c09e86f10bea) (w 0xbc42e887b116d2 0x1e4c11f82610e4a 0x19cc3cb825f0f36 0x97c3cd8b670f96)))) (q (q (q (w 0x1bdc3d486730f2e 0xe5c26e46f18c5e 0x1f0c27d87b896bf 0x1b5c378859b16d3) (w 0x8fc3e1462f8c5e 0x1ee44fd84fb05d6 0x1bc63de8165032e 0x3fc46084a50edd)) (q (w 0x1d2c378825d01d6 0x19c42cd8b6713e6 0x1b3c33f86d70dee 0x5ac3e5859d0b32) (w 0x1e6c317840502da 0x19cc3cb879304be 0x5b4130872482db 0x1e820b6c6730f2e))) (q (q (w 0x9dc317c2f311a2 0x24a2378c7bd02ca 0x24b45ab476f8862 0x97c3cd48d18a0a) (w 0x1ed446887a49253 0x23462e581390ede 0x16e4496c27704a5 0x141c2cd86e10bea)) (q (w 0x19cc3cb816702d6 0x1e6c53186da96af 0x1ef40b285b904be 0x3ac3e386730f2e) (w 0x10c4261848d1182 0x23443e18b570f4a 0x23460b687c70e4a 0x233446885cf1251))))))) (q (q (q (q (q (q (w 0x2a445b086730f2e 0x23460b687c7080a 0x125415b8b450b91 0x1e4c0cd87cb04ba) (w 0x2d943cd89df0f86 0x34406286650202 0x23443d8867d0e96 0x59446e8b610e4a)) (q (w 0x10140b687c70f7a 0xc4c329863e8ccb 0x19f42838501051e 0x173c2e687b10f86) (w 0x105412983890de2 0x59c001816b0826 0x1e6c3e381bf0376 0xe33987970f26))) (q (q (w 0xa0ddc5cd16d1 0x10140b6859b04be 0x18b436a86730f2e 0x59431740038cca) (w 0x6ec49687930f7a 0x1b5c2cd825f0f36 0xc33d89050bea 0x5b43e3816702d6)) (q (w 0x16e2001c6730f2e 0x8ac4f7416788fe 0x6ee1dc84c882d7 0x13220dfc38508d9) (w 0x266a147c3f90856 0x11b656283a50b22 0x6423fc4730835 0xd8c1b383b7068a)))) (q (q (q (w 0x10bc040831d0a1a 0x1ea43de8ad50f4a 0x1e4c0b687c70006 0x19cc3cb82610e4a) (w 0x18be21784808c5b 0x1ee43168ad50f4a 0x5b43e380030f52 0x19cc3cb82610e4a)) (q (w 0x1ee40b487ca8007 0x14042cd86d50d5a 0x1f0a001c0030f6a 0x97c3cd800313be) (w 0x1ef40b2816d0f8e 0x1632001c6730f2e 0x151a0b2c53f07ea 0xc3d64169873e))) (q (q (w 0x1e003872e8007 0x10620b6c2fd0999 0x36c37642fd8732 0x106627b8a648733) (w 0x2b02266c4f714a5 0x984003462d89ee 0x19961ca8b2c8c7f 0x742339c51511f5)) (q (w 0x13d454641d188e6 0x1bc623088c28ddb 0x1a9a29bc5150a6d 0x8a457d46a7870a) (w 0x1cbe2e788448e4b 0x76a3a5c5011341 0x128411341db83b2 0x17b61c285ec844f))))) (q (q (q (q (w 0x2ad2113c3cd044d 0x11541b543cd82fa 0x12144a247938892 0x10340768426890b) (w 0xfe421b4797866a 0x27ca21bc4c3098a 0x164c2cb85af1352 0x1e9619a84ea8f37)) (q (w 0x225c4cc47a98996 0x150415585bc8f5b 0xfe421584be8b7b 0x109c02284f08f63) (w 0x179c0b683370a9a 0x1654113836b0c56 0x1ed600186ad119a 0x1092020c0410329))) (q (q (w 0x66c0da47b981da 0x3407447bd80de 0xce44c547c3802a 0xc460842301da) (w 0x187c34784a68f8f 0x1a3e19a8426894f 0x241423086790821 0x5640f447cb919e)) (q (w 0x220a422c45f07b6 0x1e42461c49b092e 0x230e4618781092a 0x1d22468c5950849) (w 0x1c0247dc70302b2 0x23ee47d814b029e 0x24a61ef83db10b9 0x64009801d0dc5)))) (q (q (q (w 0x6ec261492d8e32 0x7e410085728377 0x49e2c8812683f3 0x15bc2b981dd0a6d) (w 0x23de47b89f08a6f 0x13541c585271271 0x170a4c5c00309ae 0x244a4ccc5a3093a)) (q (w 0x10924d0c0ef094a 0x14a4f7c0ef093e 0x24e2532c4310cbe 0x2a36001849d0942) (w 0x2a4625c8385096d 0x2732045c0030115 0xc2ed49cd8006 0x2e001800a8bb7))) (q (q (w 0x17822f3c0030bcd 0xc2f245e18006 0x188e00186228bcb 0x189204bc003012d) (w 0xc31046258006 0x177e00185de8c43 0x1f520e1c0030385 0xc20447d58006)) (q (w 0x24e600189388813 0x6da001c0030269 0x2b0603781358336 0x24e2562c1751399) (w 0x2a4456acaad043e 0x1ec0d74afb8972 0x7b40f28586965b 0x1a42ed85f8968b)))))) (q (q (q (q (q (w 0x188430a819480d3 0xf4626583d08bf3 0x7400980190da1 0xfc42c146219116) (w 0x179c1b54b578a7e 0x2d960a58afe96c3 0x2d9e1fc85390b19 0x111c22b85bb0e89)) (q (w 0x6dc01681b096d3 0x170c1d3856e96d7 0x26cc36a88dd0aa6 0xcc421145538dba) (w 0x2c2fe4b6d8942 0x7140e682b08017 0x124c2478660839b 0x17f61828b608563))) (q (q (w 0xd7a5b7c039064d 0x109218fc31f0056 0x1f925b8c4a501de 0x22fa5b9c8ab047e) (w 0xadc16588b31186 0x2dd62cd86d511ba 0x225a5bbc51d0b6d 0x29f43c54b7989c2)) (q (w 0x198432b833e96f7 0x21b452a876696fb 0x4425bfc0db01a6 0x4043244b818182) (w 0xb2c3c54b8381f6 0x2e1e27d8b72970b 0x2dcc5c4c59d11a9 0x289c45988a1056e)))) (q (q (q (w 0x2e2e130880096e7 0xb8e17182e716ed 0xb8e1718b73115d 0x14745b9c31d09b9) (w 0x25862a68960971b 0xb8e4508b8705c5 0x12841c3866d07c1 0x244c2b98999092a)) (q (w 0x20f4289854d14b6 0x16bc2ce88b287c3 0x22bc1778277088e 0x14ae29589388cdb) (w 0x73c2db89f91715 0x7a25c7c8af0a3a 0x188422383df02be 0x2e3c17485cf0b76))) (q (q (w 0xde411e892d0a3a 0x2e1c457837306fa 0xba63f2823f1156 0x18841ef85f111fd) (w 0x36443645f18b9e 0x4425c8cb8312ee 0x11e4040886d12ee 0xf74445885b0862)) (q (w 0x1b744d988ff07be 0x147410d85b50b36 0xdf41bc823d125a 0x2e1c457854d06e6) (w 0x22cc3f2823f1156 0x2e1c2f882e90e82 0xde411e892d0436 0x22cc2a6837306fa))))) (q (q (q (q (w 0x22bc3f2823f1156 0x17c619a835085d3 0xf7c445866d0989 0x27c447f848d0792) (w 0x1b7446788dd1366 0x15342cd86d70daa 0x22cc5c3859d0b4e 0x8f4496823f1156)) (q (w 0x1f941b9837d06f2 0xb8e174821b05c6 0xd9c02b80390c91 0x10c41b28b810222) (w 0x225c42d850d0102 0x23fc29183c907ba 0x166c36e89b314b6 0xdf41bc892d0ba6))) (q (q (w 0x22ac2d3854d06e6 0x8f410d84fb1166 0xba43f2823f1156 0x2d3c5c5405785c6) (w 0x148c1ee889710b6 0x1b744d98a5b11fe 0x153428e84fb0b36 0x15c59988b31156)) (q (w 0x8f411f892d05d2 0xde41b9821b0fca 0x2dda02bc8a106fa 0xb8e45781cf13f2) (w 0x1922174c44703d1 0x2942336c0c701ae 0x24b613b89f90b3a 0x111c5a7c5bb115d)))) (q (q (q (w 0x173c24485ba96ef 0xdf41b988af05c6 0x97c4004b878a3a 0x225c48f84de9727) (w 0x2e5628e81d3039e 0x4425cbc2630e81 0x2042188b9981fe 0x2e7613187411737)) (q (w 0x22ac2ec8b89146d 0x222c0b187190482 0x228402b881b0a3a 0x13ac21083e0946f) (w 0x23542e4858f0f4a 0x90445584fb0a9a 0x2334450821b0e32 0x216a1f0c8dd0d5a))) (q (q (w 0xb4c20283d1173a 0x36c0b9825d10da 0x27dc12b84f71706 0x98c4008741172a) (w 0x206c0e981cf04be 0x9dc43e88a100ae 0x12dc45f8b7687a3 0xf444458a37092a)) (q (w 0xf4643e851d04ee 0x1d9c3a080d31001 0xb840ab815d04be 0x206c10d83e107a2) (w 0x1b8432588dd00ae 0x1b744d986df0d36 0x3fc12e415d90fa 0xaf43c58b9707a3)))))))) (q (q (q (q (q (q (q (w 0x15c40d815d056e 0x200427b8b9482bb 0x15c40d825f0b36 0x10145494a379142) (w 0x36c142886d115e 0x9dc28e80d30ece 0x1b540ae88b29527 0x78c26a415d946e)) (q (w 0x2e3442d4a3783be 0x225e27b84ff112e 0x233446e88c51175 0x258627a896096ef) (w 0x72c12b80d30565 0xcd450142b383a6 0x5760ae87e49407 0xf425c6c0c50c91))) (q (q (w 0x113c2d54b9d856e 0x1b644624b9f8b3e 0x55c3b34ba181d6 0x2a4c15683e105c2) (w 0x192c48289b30566 0x1b5436e82b704ae 0x166c12e86e10dae 0x1d0406d886d12ee)) (q (w 0x97c13181ab1002 0x574279821b00a6 0x21f445980571036 0x6ae15b830e82bb) (w 0xc3e46686ad1405 0xf860d481a109c1 0x13dc3f28b951725 0x216a549c8a109e6)))) (q (q (q (w 0x2e4e218887d066a 0x19b25d1cb950fc9 0x20043a08ba58336 0x206c029825f04c6) (w 0x16b202bc15d00ae 0x125443e415d8b3a 0x2ea618887c6974f 0x25f45d5c5e50c31)) (q (w 0x2ebe22589cc975b 0xbc25d8c29f0ecd 0x2ec41794bb380ae 0x2ed602b81551763) (w 0x15342ce8b0f0b89 0x2ede24a84b4961f 0x261c4f84bb987b2 0x165435887a4930f))) (q (q (w 0x15344f889870df2 0xc2420a4987866a 0x7a422f8bb09777 0xf2402b888b176a) (w 0x2ed628787e49763 0x13cc5c58bb105c5 0x147428f85890b0a 0x2ec6455881b00ae)) (q (w 0x196c1aa833510f9 0x1614279859b0dbe 0xffc38c80670792 0x147c2c483f910b6) (w 0x2ec445580570a3a 0x12e22c4c7411142 0xff438c815f174e 0x2e9e2cd8b030792))))) (q (q (q (q (w 0x161c5d384f71745 0x2e2c28e851f00ae 0x115c04e4b8b9142 0x2c0624a8b009747) (w 0x216c5d3c8a110fa 0x174444588b31716 0x22ac40d85cd115e 0x135c57c84d29717)) (q (w 0x17345d388ae95f3 0x206c2e8888b1166 0x155c2e14ba79156 0x2ed442d4bb18932) (w 0x1d042c48b8b174e 0x127421145899156 0x12ea5c5c3350816 0x2af61e98307157a))) (q (q (w 0x16263a082630b11 0x17b629285ed0ae9 0x2e9e1d281270845 0x292a5dac3fb0981) (w 0x55440d8767054e 0x28b2525c51d02c2 0x2ef625b84b90896 0x2efe07680f10bcd)) (q (w 0x2f062d0827b0b59 0x29da5e1c4fb1141 0x173c5c74a7788f2 0x222c3a08b971036) (w 0x2f0c2c44b8f915e 0x2f0e2ce89f0972f 0x1b5446e88a11166 0x16245c78b970b36)))) (q (q (q (w 0x292e525886c8b13 0x206c40089f905d5 0x15c0e7826304c2 0x292a5c7c2b70e82) (w 0x1a6c46284b70826 0x1b5436f890511ba 0x16ec223859b0dae 0x206c40089f91166)) (q (w 0x2e3c5cb826304c2 0x162428e81cf115e 0x115c4ac4a4b8e82 0x26f622f89bc971f) (w 0x2e3c43680e10ece 0x21f42cd86df0d36 0x292c5cb82611002 0x22ca2c4c7410b12))) (q (q (w 0xe142ba4a4b892a 0x16ac1c2856e978b 0x26cc36b88cf0a52 0x24b43b34bc78dba) (w 0x188a496c1cf053e 0xbc25e4c2bb0572 0x33c3244bcb8596 0xbac496886d01c6)) (q (w 0x1e2c36b8941119e 0x1f9402b84a50b36 0x22cc1308801172e 0x16243a082631036) (w 0x22cc43e84a5170a 0x16243a082631036 0x216c038866c8b13 0x1d062c483351726)))))) (q (q (q (q (q (w 0x22843a0854d09e1 0x22bc2e782e28e83 0x9740c9874085c7 0x24b65d285888e83) (w 0x22aa3e5c4050f95 0x15c17887410ba2 0xadc1658b7a8e83 0x1d0406b8b8296f7)) (q (w 0x1d0643e858916f6 0x23525bfcb7f0b11 0x13c42c781930db2 0x216c2a68b930f4a) (w 0x293a36cc5890862 0x172c25e4b858a9a 0x12f602b851d0a3e 0x18b4100861b0329))) (q (q (w 0x247c2e2836b14ce 0x22bc159859d0f96 0x97424e82b7097a 0x1a3c49684231156) (w 0x22845b683350db2 0x1b5446686ad11ba 0x166c4bb84050dae 0x10c4216885b10da)) (q (w 0x20f428981d3039e 0x1bc33642b38b12 0x21b225ec5890222 0x16244bb8b8301c6) (w 0x144c15984bc8a27 0x1d02159c05310fa 0x166c36a86ad11ba 0x16d2159c2b305c6)))) (q (q (q (w 0x19fc48288db088e 0xb8e202851d0846 0x12f62c48b931141 0x2f2c3c584a505c5) (w 0x10b443680570b9e 0x13c2171c4bd0b12 0x15344bb825d0326 0x2ecc2e888a11156)) (q (w 0x1b5435688dd16f6 0x12f417188af0b36 0xb8e2c4842d10da 0x21b42578b191561) (w 0xde42e78a771796 0x206c171805706fa 0x12f6159880104be 0x1d9c43682891449))) (q (q (w 0x1bc32480c50192 0x22bc5c88a110222 0x206c02982e3097a 0x1624159880104be) (w 0xace459888b10fa 0x13fc45586b310b5 0x15c28e851f09f6 0x228415984f31116)) (q (w 0x36c0698b868567 0xb8e2c485a70542 0xff425c81630e31 0x12f62c382b30792) (w 0x15344f8858f09d9 0xf440c988a10c93 0x237435682b3092a 0x251c450466d8b12))))) (q (q (q (q (w 0xacc24a866d056e 0x143c25e466d91ba 0x12f602b851d0a3e 0xf440c98a031141) (w 0x1ace2c486ad119a 0xadc46288bb1141 0x22ac25e885b0d66 0x233415984950cda)) (q (w 0x1b7c34d86d511ba 0x52c4dd886c897b 0x174c153876701b2 0x162402b82eb05e2) (w 0x1c6236cc2b30962 0x12e44d383c90052 0x9743b389e10296 0x1b642e98b83054e))) (q (q (w 0x72c2b082eb05e2 0x12c402b837906e6 0xa62c4878b0566 0x216c28785cd0b09) (w 0x22844a388bb1156 0x1b5236cc8c5115e 0x19b6459859b0cda 0x206c02984bd0b35)) (q (w 0x29c2878abe897b 0x1b54359814310b6 0x147428f859b0fca 0xde425884ad00ae) (w 0xacc459849506fa 0x162407f866d1156 0xde416584bc86f3 0x2dfc45743799166)))) (q (q (q (w 0x2e9412e42e385c6 0xb8c16980530a26 0x22cc2c481d3039e 0x125401441cf86f2) (w 0x1a6c12f881b06f2 0xacc459859b0dbe 0x21b2014c1cf1002 0x22bc50f845701aa)) (q (w 0xbac2e68277056a 0x15c0e981cb05e2 0x206c45982b30b12 0x22ac0e7880104be) (w 0x2dd436c40298052 0x233446e8029056e 0x166c3f2881b0daa 0x147c0e7880104be))) (q (q (w 0x22cc24a80570a3a 0x80c27640298566 0xa245a741cb83fe 0xdf41b987670912) (w 0x9dc15984b10a3a 0x16240688b8c839f 0xa6014887c83a7 0x2b040e942d39526)) (q (w 0x162401484f300ae 0x13dc45041d38fca 0x1f9401484f3172a 0x22bc2e688aa85c7) (w 0x1e6c27d878b1796 0x292c12988a1106e 0xa402b8173039e 0x19ec2fa8459081e))))))) (q (q (q (q (q (q (w 0x10143b388010cfa 0x14145bc41cf8566 0x6e4040885b16de 0x15c28e8373039e) (w 0x1f94207802909e6 0x21f40e982e30b12 0x228202bc2d31036 0x13cc02b886d112e)) (q (w 0xe9c2b940298052 0x2df421340578762 0x179c19d8426839f 0xab40b341d3977e) (w 0x17ac36741678b96 0x2442159c51b0382 0x128421182d3875a 0x18a4346846a85c7))) (q (q (w 0xf0c04d834486e7 0xdca1bcc3610172 0x296c19c89990a46 0x237435686ed0a9a) (w 0xdf636e89b30daa 0x16b2159c5190565 0x12ac54744898a62 0x121e40e8437090e)) (q (w 0x92a256c2a112cd 0x173c2dc44bd84d6 0x1476344846a8a27 0x24e435b85a10a65) (w 0x16b228fc44f0c3a 0x173c3c145338b42 0x162615089b905e6 0x1e3a2d0c9b90f21)))) (q (q (q (w 0x147c28e45eb94e2 0x15bc454451d8c3a 0x92e2f2824a8a3f 0x12842ce87cb06d5) (w 0xa0c24445f5893a 0x24e413c851c8cdb 0xcc45b0451d889e 0x173c17946b38616)) (q (w 0x15e41ae46d98542 0x2da44a285d90af6 0x1c8415684b1088e 0x15e622b874508b2) (w 0x1db22ecc0d30ea5 0x407b471981a6 0x1c3c98a750c02 0x251a3a0c4490712))) (q (q (w 0x1cb23b3c64914ae 0xeb42b7478b8bb2 0x169454a479b874a 0xeb42d1836a8fcb) (w 0x29d2400c5c90b8e 0xcd419c854d1332 0x168c1d683729037 0xd7241ec5c70b92)) (q (w 0x216e21883f90a12 0xa43db89df1131 0x21f604d805a90db 0x18aa3c5c78b0fd9) (w 0x26dc2e184bd075a 0x171a25ecab70b26 0xc4a445c5a504d2 0x1a3430e86530662))))) (q (q (q (q (w 0x11ae1c4846b0d12 0xcc419a862b02d9 0x1a360b686ce8ca7 0x225e230844f0cc1) (w 0x228629c850909c1 0x207440a885b1019 0x16ca455c8130e5a 0x21b440a438b8716)) (q (w 0x1db450388b690db 0x1aca457c0290f9a 0x2082359c305066e 0x173440948af915e) (w 0xe345e248b38b96 0xe3602b843d06e6 0x236e41085cf1121 0x223c4098ab50ff1))) (q (q (w 0x1fe42e58802923f 0x16fc2a6868c925b 0x75601481d48b7f 0xb32220c0290881) (w 0xa44d242cd8052 0x17ce01485f28d1b 0xa5a14dc0290535 0xa44c642978052)) (q (w 0x259e01489b0928b 0x28124bbc02913f5 0xa4094498d8052 0x252601489488253) (w 0x29aa4d2c0291435 0xa436d49b18052 0x264601489908db7 0x62009c0290025)))) (q (q (q (w 0xa400e40198052 0x26de0148ade803b 0x277a118c0290461 0xa450349bb8052) (w 0x8be014822e93bf 0x2ce2397c0290e5d 0xa43d049e18052 0xa60148aa08f43)) (q (w 0xbaa4fdc5d10251 0x4c3694a038436 0x3fc165819e940b 0x281e082825c833f) (w 0x1342146ca370519 0x177c54f44d18b52 0x177e00e868a8b53 0x1cb250dc29f124d))) (q (q (w 0x292e3f68a2584c2 0x29ae40382610e8d 0x174411f8a791361 0x2042878b3a94ef) (w 0x61428584e294f3 0x2a560cb89669527 0x281600e80191409 0x142c0c0853d09bd)) (q (w 0x15e10d8056953f 0x142c0c0853d09c1 0x61439289669543 0xc9c03b81b8957f) (w 0x2c663d082ea95bf 0xa543d04b39859a 0xa40c081b8969f 0x16e45ae8b4896d3)))))) (q (q (q (q (q (w 0x1b6449389ed0f42 0xb143d046d98542 0x21024f6c2f305de 0x27b414a86db0f42) (w 0x50a5a4c8db1083 0x28e07e80a3023e 0x25f208fc081035d 0xff405d4b6f9552)) (q (w 0x2de612f880696eb 0x177e00980190bbd 0x98c5bdc25f0e55 0x2e0e131872a96ff) (w 0x1e8e21880810f45 0x2e1e285853909c1 0x109a5c6c2630e8d 0x10c453c4337866e))) (q (q (w 0x2e4626584d694f3 0x1dea5c9c50f0ce9 0x6da5cac01b0022 0x6d25cbc2410a1e) (w 0x1fb25d2c1850a1a 0x98439c4bb384c6 0x24fe080893e978b 0x2f3606280d10da1)) (q (w 0x7525e7c25f1025 0x6cc5e8c22d046e 0x97c39641b38a1e 0x207c4a0868a97a7) (w 0x20325eac7e90f1e 0x2ed25ebc9190cbe 0x3d419b4bb58862 0x129c02b85a0866f)))) (q (q (q (w 0x22444fd88b71096 0x2a6404c40578f9a 0x22dc14f840509a2 0x201c232876d13f6) (w 0x16863e684571122 0x5ec2c981df0b59 0x22dc29180990b42 0x1f3422b889113f6)) (q (w 0xa7c387889d0622 0x1fac40384650eda 0x24142028415114e 0x1b5436b88cf118e) (w 0x26cc02b87f10c1a 0x10f422b859b0dba 0x1db414f884b08c2 0x15e403895908ca))) (q (q (w 0x5ee16882cf03a9 0x1d1a0efc4cb12f9 0x15c410826301a6 0x2564232876d100e) (w 0x8ba2d0c26100af 0x65c053811912ee 0xf441d18143027e 0x1e442538a8301fe)) (q (w 0x18363e6884b091a 0x2043f8c9710221 0x2a6648d886101a2 0x1784079868f114d) (w 0x101419b884b0616 0x24144668415066f 0x2a642cd86d70daa 0x1d1c30684a3112e))))) (q (q (w 0x1fac21e84050b42 0x1db422b84611096 0x20822d0c95908ca 0x15c2d0860d84be) (w 0x1db4065869080af 0x27dc46184591282 0x2c2c44845a18542 0x22e422388070b42)) (q (w 0xa9c4f645a19042 0x2d3e5a78bca9533 0x1fac4ac82610b41 0x1d1c131874700ae) (w 0xb43 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,465523892125557326400555437718122614956036),(3,548888),(4,14094060152324136845406),(5,19948382936384840604368900),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,15384890822040441913349),(20,7121289985950399873183),(23,586853704731496090487578239174),(29,108312969494662),(32,161631296610313),(41,168),(43,38085775481317987873120341),(52,21763099804354644795244548),(56,118760745934983),(67,855787295844065427),(69,386578382959305069783817540949021254983697),(72,7674638254518985359493),(75,3189150858733424164177580376726053472253952017),(76,13134590746619634556964),(78,55531511914569),(81,549711271537546043973914738823),(83,927845987111796879),(89,12147204133),(91,4612122917624860639254),(131,86871620378757),(134,4685981954811332124701),(138,3121256),(143,7416383844085530919065),(147,14093884491595489370191),(148,1153054008711487650),(154,1044931881915711623),(155,810732055700734004),(156,1153060609002873052),(158,14020097521897922011165),(174,1711437685778645052),(178,77380587593332632860598448),(179,1139543211976859805),(180,1135039063399309484),(181,7674633757517367353480),(182,222108194734179),(189,105014904504479),(191,8560081978854747472005),(196,4685941416917932957721),(198,810742502202318980),(199,9445872501801958678696),(200,1026919682631049348),(202,161631296610310),(206,7464483874264993665980293779882032),(207,999905231423922329),(211,7121298999746523095177),(213,11140587543),(217,596747854320938922644857962632),(221,1153045214430691535),(223,105181121517887267174752284),(225,1769972931565568044),(228,68629144009654251201440942259461283910),(229,13208337187768711503919),(230,864795044384989340),(231,3813571725621793613659475018310772546181709830),(232,77380587593325485431103688),(233,8296352310013454361379438493581316),(234,102266259734690),(237,114861087508177387602190381),(239,108209708009455645226483718),(240,124825649627337670324174870),(244,468427693735149600),(252,13577312602188096593959),(254,13208337187768912715823),(263,549707644132965457223742521478),(275,15237582624165011775561),(279,7121298999747663904913),(280,1085473625552068770),(284,851250156950847580),(290,29319919527919614859411478),(293,19949416080169151068422148),(313,16106987593),(326,59157055311385567436227850441782099996),(327,9445818456959310536905),(331,851279847053607069),(333,1139514621251829917),(340,7084401004151520624668),(344,119687567288493311217205314),(345,15238812103564413272082),(358,869299742987010207),(361,14093884498192559104071),(364,38388006895679902000398401),(369,115465033918169381509677135),(372,995352698763739168),(378,80273342496835),(382,15302631621),(383,887298196832829572),(384,896305396087570564),(391,124825428261900238379884582),(393,11953940561512800755716),(394,11953940565911115702276),(399,7969952820925856006277),(403,954875284611965060),(404,1026932878649892996),(405,1026937276696404100),(406,1026937276964839556),(411,983027758999140355540873945119),(414,12027664488512367419431),(415,12027736546106405347334),(417,13826064583),(418,13826056326),(421,972864940955279495),(436,13208620915095327490118),(437,15053020595190753755202),(439,923326993851793540),(441,2515281263158786803703400460992540),(442,932334193106534532),(444,574467049787510328196177469576),(445,986377388634980484),(446,282116493973542919647869271789852108927696380721758236),(447,119860593524899),(453,14020088496555383365692),(454,500916249433730844350698202408922258997276),(455,12654961887705280823366),(456,129661279064764051601522700),(460,99516071067732),(461,981901280825409620),(464,1067447680156934276),(471,272378244514564324466885181462),(473,9445818439365111021737),(474,120960776314949),(486,1139516820744937641),(488,104464746012825),(496,8707894634869595381927),(516,841831266974935055394060419076),(523,869298644079050780),(524,1612345298226036774),(539,77380144799411771899805848),(543,126941712488478997090025498),(544,9445746394416664862917),(545,123160269275291),(565,1382790498649770401601173323471359296974061572),(566,7748752081750438496603893685411872),(575,1139531116745236676),(576,1139529467276402889),(578,1153060607123431581),(579,23386847547852749235905302103461206804610329477184),(580,14020088513049668321325),(595,2555846082366163931527589801771038),(598,1139514621720789020),(606,63473212897509327714118340331534966802),(614,1612349146651205670),(616,1022576255403432186992227033138),(620,9445872504553489531077),(649,1139534415548391612),(654,2329486768452633779432194458349429922262410535196420309020),(655,111230030337156604477898832),(661,20771479616327491572077834781940203566),(665,1711436585125773371),(666,13429788193594314162220),(667,500916249433740747871160036878566971506754),(673,4686035998005518393373),(674,1080994217999302828),(675,1135039063399170220),(676,1135037413527748780),(681,113945944521174806136946767),(685,13503521126143398363182),(686,13503584177088541343790),(687,16040706222),(689,138553766846531),(692,120960776315013),(700,294037365889487360497210729440112649347096),(708,9334921795542729883678),(716,1878068121400131634),(720,45943830202301224927813717),(724,262462633392378466706752110620),(728,12581242475300793319484),(734,9445872508950931742893),(735,8377635460247446709232008524611634),(748,864790644525629468),(749,1751936540138848260),(750,1135013221788254238),(751,1135026966690889852),(752,1787965337157812228),(753,4685909894469455093830),(754,1823994134176776196),(755,1842008532686258180),(756,13134568226422340083780),(757,9298028299147228971038),(758,1032553218108844285700589854768),(759,1391681010508931132),(760,99135754595085519656919108),(761,633901471333153050184327233708),(762,8458775002182810373307018299220034),(763,1711437685778645084),(764,3910970977696532979718),(765,1031445275444158665),(766,17614096571487847391846150224063021060),(767,57181114916931),(768,3350807),(769,2576121061608684877563108461297672),(770,3547417),(771,3547421),(772,3547423),(773,3252517),(774,12885934133),(775,1842000837849948164),(776,3186983),(778,3252519),(779,3285287),(781,3350823),(782,14352044320389790793794),(783,14499618272979467206722),(784,1008926177124515936),(785,1819512527466643500),(786,1842030525603495980),(788,14794766178158820032578),(789,14942340130748496445506),(790,1612345298225651719),(791,1139527817472057497),(792,8191210155471250104470),(793,8412616116498780954676),(794,125906699329709),(797,3350841),(798,1031448024491663561),(799,548917),(804,945894393560867997995703713830),(805,3547457),(806,3219805),(808,3252549),(809,2150183035919168982243682177048642),(811,3252551),(812,314470925933311835585707712529),(813,3514697),(814,126035018123768025208995866),(815,972888031773270166),(816,14610298737421724516418),(817,3318097),(818,118761551700173),(819,80273342496875),(820,92368775725188),(821,1026900988382969956),(822,14020088513049668362285),(823,900800198816596040),(825,15053034108739421585474),(826,77380144848956865694474416),(827,267426484283635825972804730916),(828,14020088513049064480837),(830,1531277205324840989),(832,1711437685778513980),(833,106390158035979087915786269),(834,954843394345042004),(835,864771401797632064),(837,1134987379439861884),(838,9445602257235269116061),(839,12618036865013211799574),(840,80273342496894),(844,3023201),(845,3514721),(846,1080944183911415920),(847,12987016787982039638033),(848,80273342496854),(850,37782916796576829731733536),(851,37783433336941040001228877),(852,29319845718422569682706454),(854,3383655),(856,3449191),(857,2150158273491421285300415744196626),(860,2271899778577775274351287710793789),(863,80273342496870),(864,684627416702812184),(868,3088753),(869,3407976),(870,1540298698834763798),(871,1860053722890649650),(872,1008886589873487968),(873,810728206269186100),(876,77380587521253595392843938),(877,1139516821281816738),(881,657604719426961424),(882,463922444504735766),(884,38388006895683748747452445),(885,864775251229179968),(886,13208440776058035019846),(888,1878069770868924493),(889,3137877),(890,15385071003414905503780),(898,106114617516182),(899,1013420428419604630),(903,125906699329705),(908,99516071002140),(914,9445777906967457898660),(919,1139534413736198289),(920,7748766879002470651731933452345438),(928,1182075624587667325345406371240467051877425158),(933,563012082607079492),(939,9445872508401713119436),(947,945894394409481280728995782750),(951,9445818456959310438553),(957,711649014467035166),(965,864726316317114392),(969,123314344747336099095494722),(971,12618036865012607426579),(973,13577312604388730724423),(975,468427693869367328),(976,869296994543542434),(977,8892344063958369771673),(978,108202919607636519910301769),(980,108202919607636520111628361),(982,1026940575633997924),(984,77380144799411771899814089),(986,309054892152826122236138738444093915253309514558095364),(988,12617996332616565071891),(990,1044928033289609351),(992,900818887359651892),(993,116560313417863),(995,31240779577655527425639675988981227375052806209540),(997,15385147574503235821645),(1001,8818588621107931717828),(1002,983027757818548728225922727940),(1010,1720444882952609823),(1016,972861641279438974),(1024,8276168942867201469388755357417534),(1029,1080962875139153972),(1037,4259615215139240487698559814562109314013085700),(1042,574469467638996422422275620996),(1044,125357748371561),(1046,1026937276695650388),(1048,1080989269122424916),(1050,16106987621),(1051,3579091735399373201437),(1052,810733703222796349),(1054,4259615216966928964569845422441027113862021148),(1055,1026930678283706420),(1056,1153060605781156002),(1058,4612154446119847567377),(1060,126035128867289459990429732),(1062,9445872508401712857269),(1069,72846230253987597116801177),(1078,1139536057567313984),(1086,59847953106111429574983815),(1093,1720444882952626235),(1099,119688268305299409180672066),(1104,9335137994714801275044),(1109,4016402432051002475596771664330776),(1111,1152990781356113948),(1113,1157564208629153856),(1117,12618036868861838114889),(1118,12618036870511105556559),(1119,1720444885033271358),(1120,1540282755446382614),(1121,10603995231),(1122,1720444882952806462),(1123,3416421),(1124,13171484234767120597040),(1125,12618009843414641926169),(1126,3383639),(1127,3416445),(1128,1540285504695230486),(1129,37783433354953239219109920),(1130,14093884496544566927422),(1131,37782510954696409440813088),(1132,8302039248048467902494),(1133,1157564200911634496),(1134,3383679),(1135,3137917),(1136,38388006873161902319960095),(1137,3121521),(1138,314474553079800153585719410768),(1139,13208364209916567396422),(1140,8006697660041149349940),(1141,3137913),(1142,314474553079809160784370073648),(1143,423388948346871830),(1144,2271904730338006202848682145497134),(1145,1139534415280120004),(1146,38387896273767753061204000),(1147,314473646385412920766806753312),(1148,2941032),(1149,711654512695975969),(1150,977365238222061640),(1151,13577312605488175251504),(1152,977365238222078024),(1153,1540285504695230534),(1154,3416405),(1155,2892117),(1156,1049444273005068352),(1157,8006751703236677795904),(1158,1062975419631304873),(1159,13208377720165357969481),(1160,1720444885033402462),(1161,115465033918161135642271766),(1162,1153060607593291957),(1163,1013428677710029001),(1164,8006751703237483102272),(1165,977365240235425864),(1166,8006598580850152505374),(1167,8264880003536931782708),(1168,1026943867390058592),(1169,84118277095452),(1170,38388006945224996063715360),(1171,1153054008711545001),(1172,1080973868241920017),(1173,8006589573650897764380),(1174,9482765963555997745204),(1175,959376682060939316),(1176,900804043751358516),(1177,508960090515644448),(1178,84121095929908),(1179,1080948030725324852),(1180,262470492037476332793191841836),(1181,8560185559446818193543),(1182,115465033918152339079348286),(1183,104464947290247),(1184,106114214781063),(1185,7305671843998910709895),(1186,9298240004618901356740),(1187,14093884491596093440062),(1188,105015844151461),(1189,1080989265095893016),(1190,104465350074518),(1191,3514709),(1192,9297843613625530097688),(1193,8892375584755768656008),(1194,127554691555464),(1195,3449209),(1196,57180779372629),(1197,1720444883154198590),(1198,905316444773875824),(1199,1153045214162190429),(1200,38388006967746293205024816),(1201,16040648878),(1202,2793576),(1203,869298644079460514),(1204,8892375573760652378248),(1205,8560158544446727987336),(1206,1153054008711561385),(1207,77380587593332631719485609),(1208,84122774044798),(1209,8892235973167320187016),(1210,9445872508949119705245),(1211,869298643609600157),(1212,12986944728737324982289),(1213,972888030699503761),(1214,108209708009455645025157126),(1215,475415221405583225763406544949),(1216,1044961021927170212),(1217,14130777965448451899423),(1218,38388006850641155605127190),(1219,314473646385417427664969064521),(1220,25233858633),(1221,3969686470582679748221268326546125840978395172),(1222,1153027619291414685),(1223,76171182140357687318487176),(1224,1139514621721690274),(1225,37783433305411993916112928),(1226,37783433305410893599178784),(1227,11990861078954968186946),(1228,1720444884026613847),(1229,12618144956902162448454),(1230,38387896215219308503482400),(1231,102767107283366575700852800),(1232,115465033918161135172050969),(1233,14020088513050473668653),(1234,1153054008711544994),(1235,12987016787982039646225),(1236,3121493),(1237,99136086640987943144570948),(1238,4612235508165166907452),(1239,4612235516961729716306),(1240,9445602257235940229279),(1241,3481969),(1242,864776896871931929),(1243,77380587593307341140115618),(1244,106115489988767),(1245,139104395731106),(1246,12987070831177568067609),(1247,7121298999746523095205),(1248,12618144956902162473030),(1249,1044961021926867077),(1250,756690507694612573),(1251,11275083871),(1252,4685909891720541683741),(1253,8892267485169498333326),(1254,314470321470415540720478142508),(1255,14020088513050473963612),(1256,4686035998007800537158),(1257,14020088513050473570349),(1258,1139543212715417820),(1259,314474553079800153585719427120),(1260,127558718431396),(1261,14093884496542821785631),(1262,4612235505416387657757),(1263,1153054008711331997),(1264,9445872497404113436834),(1265,103367843513964111937658905),(1266,13208364209916567248966),(1267,8191295734861366812822),(1268,1153060607593291933),(1269,1531292598621872157),(1270,1153027620096778402),(1271,12617982821817683009561),(1272,14093884496544566927454),(1273,1531292598487629853),(1274,105565935476894),(1275,12617949317),(1276,869298644079460476),(1277,1085491218207908002),(1278,4612235504316674703389),(1279,4686035991410395021341),(1280,229254349103172),(1281,106115624304689),(1282,981897982156111924),(1283,104464746012807),(1284,13208422760010325221446),(1285,9445872500154570481865),(1286,14020088513050473963580),(1287,138549069316191),(1288,118757524684933),(1289,1153027620231045287),(1290,12617949347),(1291,117110136160284),(1292,8781442908838572581009),(1293,9445818439364506886301),(1294,563007134200651836),(1295,572025879132864572),(1296,3088727),(1297,106115489988671),(1298,105563317338165),(1299,3137640),(1300,468426044132179990),(1301,468426044132204566),(1302,123314603042287727034376258),(1303,855787295844065437),(1304,1724930340168572950),(1305,572025879132880958),(1306,1153060609002873020),(1307,13134550210374361653293),(1308,1080980467325198420),(1309,4686036001856091045919),(1310,14227914835),(1311,1080973869248733255),(1312,2809960),(1313,636364051456599911014633447560),(1314,4685941416917932957718),(1315,9445800442560801079501),(1316,77380144857962415681773744),(1317,105565197107264),(1318,7822131125819338842196),(1319,108202919607636519171989542),(1320,14020088513048594579485),(1321,13208364209916567396390),(1322,563007133865123869),(1323,10066845735),(1324,1657386792460812336),(1325,111225861386506744800010288),(1326,864738962110472256),(1327,314474552120375782775898505247),(1328,122057536037014),(1329,140750441799830),(1330,123708548259990),(1331,13208332683068834390054),(1332,4686035992510107975709),(1333,12080840830),(1334,6641539505101927538740),(1335,12986944728738600050713),(1336,106114013454486),(1337,14093884498192089227295),(1338,2150183033198643116711202311913476),(1339,72846082535908822301819039),(1340,8892344063958235553945),(1341,102767992907206309456814162),(1342,14093884498192089202719),(1343,113260906021007),(1344,38388006895683750760792096),(1345,106115690905630),(1346,38386973864499874327953437),(1347,59545574077252983581696132),(1348,1026918033095172228),(1349,887303695062114436),(1350,2576128491667288936085707345477676),(1351,981897982156210240),(1352,1585320401457225760),(1353,1085493417432490153),(1354,7121294492298605027490),(1355,3006791),(1356,9445872482559229968541),(1357,2695272),(1358,14020097521898996146236),(1359,132506520494249),(1360,1085493417432424617),(1361,9298240000218438795440),(1362,1711436584052023325),(1363,1720444884831576111),(1364,13208337187768711176199),(1365,1720444882952527919),(1366,2271892346101135253292025345753104),(1367,1603340298196131876),(1368,9335065933273747882177),(1369,13134568226422474448964),(1370,139101174407332),(1371,210015244607582),(1372,1720444882952659003),(1373,1157494381789184064),(1374,7221409360123449572328093277298720),(1375,633895426261130433643538620578),(1376,1044931881915850887),(1377,72846340826363998915141768),(1378,21103746035597721608254844369900052517),(1379,4686036001856762134559),(1380,9298118379385845235836),(1381,77380144848956864553558185),(1382,1004372544281444414),(1383,70125667467947571225632921),(1384,869292043318198288),(1385,1720444884026376251),(1386,1248986025796747394734326425294449235749904430),(1387,15053047628335000698926),(1388,119860593524822),(1389,57180443811908),(1390,99135754586070623149162501),(1391,4706043976286440924873786215661721),(1392,38388006895683750760775712),(1393,38388006895682649101434911),(1394,119688342092277903713206338),(1395,106115020120092),(1396,70125667467949770584162437),(1397,1711436585126035547),(1398,194069977014354),(1399,3579091739247865643040),(1400,25233776741),(1401,107599010100150317097787465),(1402,13208337187768711651407),(1403,14462814868921438027822),(1404,881501563393400308432514744324),(1405,263407902779857504551511232188004648206913078919807008),(1406,2891880),(1407,468427693869465632),(1408,4686036001307006525513),(1409,3088737),(1410,14757530380152145592326),(1411,12986944728738130567197),(1412,12618126945802657652809),(1413,1139534415548391605),(1414,9445746394416597770399),(1415,38388006967746293205024828),(1416,14966907014),(1417,1044961020786155653),(1418,1139543212245655772),(1419,25233776713),(1420,7121298999747663962274),(1421,8560194582591139020881),(1422,12986944724889504325663),(1423,140750441906335),(1424,3375208),(1425,16107503721),(1426,7748766879002470705780076850241606),(1427,27649679433),(1428,13423149161),(1429,38388006954232195318456352),(1430,6494015113553259995281),(1431,111225344864159680946511889),(1432,38387453493361538668937248),(1433,981897982155882520),(1434,12986944727638752886815),(1435,25233760329),(1436,58337607609941672504606879),(1437,72846340934460285912645768),(1438,96768366002309),(1439,13503584177088541343783),(1440,12027736547755672788998),(1441,37783433305411992103944221),(1442,8892402627796626940069),(1443,6973648475517619568776),(1444,76471679295035153111056448),(1445,4686022496006152446046),(1446,14093884498193632993367),(1447,77380587377136207488368799),(1448,995365345026703420),(1449,104466222637203),(1450,99135939067026007887781958),(1451,77380587593335931865243849),(1452,115457101809203891151839319),(1453,1531292599292977237),(1454,1031430430090764457),(1455,1044961021658767556),(1456,262470492037476332790507159556),(1457,12986944727638752878617),(1458,3837359668178662449181),(1459,633901773564580930594388123824),(1460,4706086062922787807425692590923912),(1461,1044931881915957381),(1462,12618144951404268740681),(1463,108209708009455645025157143),(1464,12618144951404268347417),(1465,1062977070777934025),(1466,8892235963819860525192),(1467,124826276812127629019258942),(1468,12080627777),(1469,98966247579672),(1470,2150187984958800258232302042628102),(1471,12080840769),(1472,118757524660360),(1473,98966247579700),(1474,886403455692537632954362961958),(1475,9335137994714465509540),(1476,14093884498193834369086),(1477,12618144960200965808201),(1478,10201579585),(1479,563007134536228949),(1480,13134550211474074664996),(1481,77380144848953015792959657),(1482,89620801962014),(1483,8892235959972979155080),(1484,118757927362696),(1485,1013420428419653785),(1486,91270136668223),(1487,1711436585126027349),(1488,14094060139677538213911),(1489,563005485268770889),(1490,8449514108801221181576),(1491,945889557857589533980372901967),(1492,255924466300163609241788862052647153520837195420868614),(1493,1328598175166021636),(1494,7261360160768925103073702306693124),(1495,21104030009139818081447655068085469228),(1496,14093884496543895789647),(1497,105565196288025),(1498,8302034753246343667857),(1499,12987079838376689066064),(1500,106390158108042179981795401),(1501,1531279404348096585),(1502,8276094665860639745236720700375072),(1503,15089828501747556081668),(1504,1711436585125765173),(1505,14093884498193834369118),(1506,123155503644725),(1507,113945870734198511432958029),(1508,14905541226988472623148),(1509,140750441808031),(1510,1008892638462525536),(1511,123158187999285),(1512,1085469776657326242),(1513,105563317248024),(1514,9297816611271299563550),(1515,58034675030132327017152576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716365,get4 s2716365 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716365 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c58cc1191631 0x2a0c07f876d027e 0x123424b88c308b2 0x1f344108b490f9a) (w 0x116438c8b789693 0x15c45c85a11692 0x2aa5ecc9590fd6 0xd7c02d83e50426)) (q (w 0x132c5d2889c80b7 0x24fc02d832f12fa 0x31c348803d0336 0xcdc48d88610102) (w 0x241435684150606 0x224420286d70daa 0x1e443f58971114e 0x105419b886080b7))) (q (q (w 0x1b5c02d8905176a 0x4bc30a8891080a 0x123433084a70b36 0x2f64425843d088e) (w 0x35c4ac871908c6 0xb444c8405b8b42 0x64c38783d10157 0x1f3447384f1113a)) (q (w 0xec4251879111f2 0xcde3f588a70756 0x168419b8a4100b5 0x2d245bc80571172) (w 0x22e43f589590b42 0x3bc515405780ae 0xc443e3881680b7 0xd8219bc4051212)))) (q (q (q (w 0x2034040843d8a1e 0xf24181832f0692 0x128e0be825688c7 0xd840b183fd0e15) (w 0x7400c801e894f 0x58c4d345a18026 0x24260758a2a8f8f 0x1ce24d3ca5d0845)) (q (w 0x3743604a4184c6 0x197252ec7210196 0x31c371459f8b3e 0x1976037807b00ee) (w 0x22925a4c50d0ff5 0x162a5d2c85f066a 0x108a5dac3f90a1e 0x10525ecc59b1442))) (q (q (w 0x2f6e22884050d66 0x217a5eecbcd0ebd 0xb140ea4bdf8e0e 0x69c0d4836297c3) (w 0x98440341a785d6 0x95c0d089b897c7 0x1e44538819712ce 0x201c51580eb01de)) (q (w 0x2f963f587470f9a 0x6a60d481a109c5 0x15c3a3826117c9 0x197c4304be59042) (w 0xc445b0491b9236 0x229c44e88bd17cf 0x3cc2198ac10a1a 0x24fc3c8811105ce))))) (q (q (q (q (w 0x1a44023894100de 0x31420a842313da 0x241446682a701a2 0x115436b86d50eda) (w 0x25642cd844908b2 0x22e43e6884b080a 0x224451580eb171e 0x2f9441087eb00ae)) (q (w 0xcd44534455881e 0x246c2028bd917d3 0x12c402b8a2b01d6 0x11563f58be508aa) (w 0x2f964f68a630db5 0x1c625f5cb8d08a9 0x242448d471988b2 0x15c5f587190fd6))) (q (q (w 0xcd45ec471992b2 0x15c20288a70e32 0x143458d8b1c80af 0x15c5bc47198e82) (w 0x148426a405788aa 0x2ad42dd84cb02e6 0x1c3c3a2873d0e76 0x2ea444d4455882e)) (q (w 0xd7a484c405114a 0x15141cb802f035a 0xf3448a85bb0b9a 0x1c3c22a8909156a) (w 0x1b5c463840f082e 0xc0c2cd86d5119a 0xd8c0398686805f 0x1d4c19b80dd0196)))) (q (q (q (w 0x1b54466802f0e5a 0x19ba017c3030b36 0x374065877d1282 0x1ccc406875901de) (w 0x103c2588435005e 0x266c023832f05f2 0x125451586d5119a 0x111c20a8389171e)) (q (w 0x101420984590892 0x15c2cd86d7120a 0x1154396402f80a6 0xbc5b6830b0006) (w 0x266c17c88c7092a 0xe245c786d5119a 0x11642248447082a 0x1b5c48284050826))) (q (q (w 0xbe02980570b36 0xb2c53881a70fe5 0x3b415387750d66 0x1cac402875101de) (w 0x10d4029802f0fda 0x28ac075840f0962 0x266c19782f9092a 0xc0c5c786d5119a)) (q (w 0x104c22c8449082a 0x166c36b8905080a 0x2efc2fa402f80ae 0x1c8c4a08a5c834f) (w 0x2e24134828c835b 0xdf435f428d8996 0x19ac10d823f0d3a 0xcde38789411372)))))) (q (q (q (q (q (w 0x283414681a7039d 0xc24188803d0f1a 0x1dc43c2877b13f6 0x37438783370f06) (w 0x14c202829f0196 0x237446688cf118e 0xbdc31586410daa 0x166c36b87cb0942)) (q (w 0x15c252849d0b3a 0xa3610d837c839f 0xcde38789b90ec2 0x29c459e80c1003d) (w 0xa444b387a1032e 0x250453d8763066e 0x1d7c3a6874913f6 0x169c02981ad039e))) (q (q (w 0xbdc209859d0f96 0x1b5c4828405082a 0x2954252802f0b36 0x46459c41ad80ae) (w 0xaa425181d4839f 0x41412e82d1059e 0x32c06e86870336 0x6b43ce87770ea6)) (q (w 0x15c252805314aa 0x8440d87fc835b 0x200c21386d30a46 0x29c42e880eb0206) (w 0x16b411481971362 0x167413b89770546 0xa8e4a087990fde 0x4fc01880c10da5)))) (q (q (q (w 0xbac11981cf025a 0x111c4a082cb0546 0x27ac3a884150826 0x1e643fc87ed0eea) (w 0xbc0298405035a 0x233c48284a5091a 0x23342ce86d70f96 0x15c2cd86d511ba)) (q (w 0x6b62e786d8825b 0xa8e39c87270e8a 0x29c413a819703a9 0x1f4c5da4337859a) (w 0x1e821bec23f0a1e 0xa840c186d116a6 0x247c4a082cb0b12 0xe5e3d98783111e))) (q (q (w 0x179c05e89f701cd 0x54c5df810b00be 0xe34188836b0242 0x24144d984150bda) (w 0x1b5c36e871d0c0a 0x256410d823d0dc2 0x226c45a89b90b36 0x6b44fd88470f1e)) (q (w 0x12742528405081e 0x1c3c15180570942 0x5bc55a87c880bf 0x2cf40608bd48547) (w 0x27e43d081970bd6 0xa8c0d6805f0522 0x15c252812d072e 0x281a02fc053005e))))) (q (q (q (q (w 0x30c09f438d8336 0xe3434380c1082f 0x95c4fb817d02f6 0x2c447f44558f3a) (w 0x181c4d9810b024a 0x166c37086dd0c0a 0x5042a681530226 0x8ac104881d0e1a)) (q (w 0x39c59e821b045a 0x97440b80eb0182 0xaac4c8817b032e 0x115413b84ad055a) (w 0x1e74396881f0eee 0x1234029840f00be 0x17e0968057094a 0x173c058cb4f13d9))) (q (q (w 0x1fb440287750227 0x14c02f87990ff2 0x4b402b84a5005e 0x1b3c274816c80bf) (w 0x222c299826b09a2 0x4962ce88dd0b86 0x1acc36784e916f9 0x11c16180f3097a)) (q (w 0xbdc31586470406 0x108c46e85c3075a 0x18ac0928405119a 0x108c2e182f7075a) (w 0x233c46688dd082a 0x1b54230844f120a 0x166c4ac8a2b0dae 0x15c202859d1466)))) (q (q (q (w 0x29c40c98648825b 0x3ac35688dd114a 0x1e3c2cd8a2b0daa 0xa8c4fd81ad116a) (w 0x14c0178057072e 0x19da0a9c05f025a 0x16dc26584470a42 0x5cc39d873d1616)) (q (w 0xa842e78ab50e1e 0x54c02d87390e8a 0x4b40178053080a 0x2f9c39d415380be) (w 0x30c13a81d482db 0xe3412e8687032e 0x95c4fb817d02f6 0x5ec4a642098f3a))) (q (q (w 0x824135c2ab1322 0x1e7451580eb04eb 0x134402d877689a3 0x54c396812d103e) (w 0x2a6202dc05f00a6 0x6243ba41538b9e 0x1cac09688050226 0x16c3cc87f90fda)) (q (w 0x14c02b802f00be 0x16e2e88a1a805f 0x1d2202fc6530d9d 0x31c06b801f1282) (w 0x15c2528a5501a6 0xa8c0d68bd48313 0x1e840dc4397872e 0x13460c28b5d0a1a))))))) (q (q (q (q (q (q (w 0x62406380d7072d 0x129424a802f00a6 0x11942ec418980ae 0x2ac49f439792b2) (w 0x35c343879d08aa 0xe5c40f80ab818e 0xbc02981890eee 0x62602b84a5091a)) (q (w 0x34406289410da5 0x44c4028a550ea2 0x1e643fc87ed0eea 0x15c24a84a50312) (w 0x25ca0c4c02f00a6 0xb245f043978336 0x14ce1e6893f08ab 0x1d3406380d7003e))) (q (q (w 0x2e3c22c80d30ed6 0x14cc368458992b2 0x162444785890f66 0x4442188ba48a67) (w 0x1626075868b00de 0x108a2dbca150359 0x28ac36a88cd0b12 0x14cc2db84050b36)) (q (w 0x66403781ae8a67 0x9543e4868b0f42 0x14cc150829113f2 0x14c06380d7025a) (w 0x2562148c189005e 0x204c3c5853388b2 0x269c5eb45898212 0x28ac36a80eb119a)))) (q (q (q (w 0x162425884050b36 0x62401780530522 0x6dc28581908523 0x251c3fe4589835e) (w 0x26ec49f8803056e 0x31446e86d30f32 0x166c3a886d501a2 0xbc3f687f90a66)) (q (w 0x4b4402805700a6 0x2f92017c2910312 0x1dd4522879901d6 0x201401781130b9e) (w 0xa443cc87ed025a 0xbe02b80530312 0x17f2096c43100e1 0x41436841898616))) (q (q (w 0x40c36042918206 0x1cf431681de8a67 0x156428e45b78e76 0xa5c251451d9712) (w 0xe340828a6102f6 0x1c9c3918a5d0e42 0x12942468a5504c6 0x15343a145d980ae)) (q (w 0x65c0ca81b3099a 0x27dc14c899103ee 0x2f407381830056 0x1ccc393833f0bce) (w 0x18ac30c836b14ea 0x6ce17b861f0caa 0x304135c26b0e1d 0x8418880e70e76))))) (q (q (q (q (w 0x1cf22f5c727081e 0x128424e81b30676 0x17b4347873c8bdb 0x2334202840f084e) (w 0x129439185eb0d5a 0x108413585b68bdb 0x1c8c3a285ed01d6 0x186425286ad0e4e)) (q (w 0x15c250849d0c56 0xdcc090826305ee 0xe2424a86d50bb2 0xbdc250849d12b2) (w 0x1b5c4828405082a 0x14c01780570b36 0x16de2aa85c484d7 0x14722ecc17b07a1))) (q (q (w 0x1d8c2e281d70612 0x4b415b817b0eb2 0x1d243a6801f127e 0x233c2ce8a550ebe) (w 0x42400386d511ba 0x241420284150712 0x15c4ac859b0dae 0x17b64c8870e8a3b)) (q (w 0x17d644987bb114a 0x66c0d781e702f5 0x614387806f127e 0x17f63e4889b0d16) (w 0x24fc12b817d02f5 0x1edc335862d9322 0x2352320c0d7018e 0xadc329c7a50b1e)))) (q (q (q (w 0x5c43e283d10a9a 0x6143878b871322 0x35c2fe85f50c82 0xb444a645f5818e) (w 0x6ba2fac0ff0bea 0x66c2fec991040e 0x614387806f127e 0x1e3c3b887850ef6)) (q (w 0x17d606b80c70bea 0x1b5446e86ad0612 0x241420284150606 0x223a320c59b0dae) (w 0x5c316465597be 0x19bc38386d08c5b 0x24fc168862c8cef 0x18b607f86550cee))) (q (q (w 0x247433bc0710ef5 0x1904316c62d0efa 0x34c06380d70a3a 0x12842528495005e) (w 0x9ae135805300ae 0x19063ac892b0cbd 0x10142ce844f00bd 0x2f6c41e405f85f2)) (q (w 0x1b6653982bd01e6 0x2374356851d0be9 0x34c36a88cd16da 0xc2418180d7018e) (w 0x1b5c4828405082a 0x237436c80570b36 0x1b54466842305f2 0x101420a83891456)))))) (q (q (q (q (q (w 0x25642cd86d7120a 0x2c742fa451d80ae 0xc241a4851d171e 0x1b5c48284150606) (w 0x1b7c34d88dd0d5a 0x2334202826b0846 0x15c017859b0daa 0x28dc170434980a6)) (q (w 0x17242ac89cd15f6 0x654529451d8996 0x14722e0c2bb0b82 0x132c2cc85c1128e) (w 0x231c07b8741017e 0x18b207bc4490712 0x215228ec64108ca 0x10c45ef8a3f162a))) (q (q (w 0x1b442868ac08b83 0x4422fac853110a 0x87c2fa865d0b82 0x273414082e10436) (w 0x179c5be8311128e 0x20f440083ad0292 0xaf407985a30b92 0x192c28e8a7313b6)) (q (w 0x3ac46e8ab90dc2 0x1014211804705f2 0x28ac2cd86d5119a 0x87e1c4844700ae) (w 0x1da42dd857b0879 0x84c4a3899113c2 0x24fc4a18763056e 0x1d343b5801f0102)))) (q (q (q (w 0x87c3418b8f0eb2 0x256420a84470606 0xd2406980c701ae 0x1a6c46e86d7120a) (w 0x28ac07580530dbe 0x10141358423065e 0xbc2cd86d5119a 0x98c39e421f80ae)) (q (w 0x23342028423066a 0xbc135859b0daa 0x2fc25e4349843e 0x113c5be84e90b32) (w 0x24443e583ad12b2 0xbe446e86d70b3a 0x23342028423008e 0x15c515859b0daa))) (q (q (w 0x17ac156870e887b 0xc443a287230e76 0x98c00544bd84c6 0x1014211804705f2) (w 0x14a274c6d5119a 0x10f4274821f097a 0x166c1358a2b0692 0xdca25ecadb005e)) (q (w 0x13a619c89f10b46 0xc442e581390e75 0x20044a385e70e86 0xaf439c87450e7a) (w 0xbe446e84bd04c6 0x23342028423008e 0x87c515859b0daa 0x111c1358349087a))))) (q (q (q (q (w 0x15c01789590712 0x168c0d944bd95b6 0x132c3a1859902ce 0x61445041678e62) (w 0x59c40d873b0e86 0x1d1439e87330672 0x407680bf0e72 0x1ab436b840f097a)) (q (w 0xbe4075805311ba 0x23342028423008e 0x87c515859b0daa 0x9ac1a4843d0606) (w 0x2b6c02b89590712 0xb542bc87328003 0x23342028423065e 0x12c421a859b0daa))) (q (q (w 0x25640008263081e 0x87c1a48adb0606 0xd42000c02f04d6 0x2a8440540ed8f82) (w 0x24fc15b817b0b8a 0x1d4406880c50da6 0x59e3cc859d08ca 0x24b43da8aa90ff9)) (q (w 0xfc1aa83c9098a 0x1b7c32d86ad0312 0xc2c00087f90fde 0x23342138309060a) (w 0x101402b859b0daa 0x176429083e0807f 0x2ec10d82350ae2 0x14dc59783c90e16)))) (q (q (q (w 0xdc5c388030b7e 0x2fc36980770062 0x1f04213803f017a 0x20141b981210f86) (w 0x18ac4ac844702ce 0x1fcc31983050612 0x101420780ff0e0e 0x26cc36a88dd119a)) (q (w 0x1fbc017859b0dba 0x127424687990f9e 0x1dd424a87f90942 0xc0c0008057094a) (w 0x40178b8315b6 0x12a42558a048063 0x26641e48536807f 0x200c405835f0e62))) (q (q (w 0x2043f787a30862 0x129c07b40bf8ffa 0x179c40180f30a1e 0x192c36b83110e62) (w 0x2ae436f869b0dc2 0x186c0408109008e 0x2fc3fc87930c02 0xc0c1a3843d0712)) (q (w 0x1ab446e86dd1366 0x3ac19787fd0672 0x1f044ac87ef1456 0x1b5446684050846) (w 0xc456d87cf0b36 0x3de02b802f0002 0x1fe407b87190ff5 0xce44ac8389017e)))))))) (q (q (q (q (q (q (q (w 0x1ab408480810ffa 0x26cc36f869b11ba 0x11c19780eb0dba 0xd1c21e83031456) (w 0x233420284230f82 0x15c017859b0daa 0xc456d80010f9e 0x601780011706)) (q (w 0x44a017c86d1135 0xc640b88a50f76 0x2fe44789bb1119 0xc207bc8130f66) (w 0x5c45384167866a 0x20c4cbd70226 0x44c39641b384be 0x17444ef421f8e8a))) (q (q (w 0x5ec31881d484d7 0x1e743a9899f1542 0xb2c2e8896c860b 0xc1653083050693) (w 0xf864bb8b19027d 0x1f1440e87690596 0x25dc58c443594c2 0x10f45c28762887b)) (q (w 0x29c409f819302e2 0x24fa21eca610596 0x1a1c5c484a7856e 0x1d4c4bf80c5102e) (w 0x97c1828435087a 0x1b5448286ad11ba 0x1674232859b0dae 0xc0c0008057080a)))) (q (q (q (w 0x207a182c0ff0e0e 0x83a21ac5d10b96 0x1744aa87c302f6 0xf241f583ff06aa) (w 0x142c5508435098a 0x2072107c0ff14c2 0x83c45a87c50226 0x1712017c167005e)) (q (w 0x163c022819503fe 0xc42a687a509e2 0xba018c167084e 0xc2017c48d1536) (w 0x1b5446686ad11ba 0x4840d9802f0b36 0x103c184830506e6 0x1254000824d080a))) (q (q (w 0x187c30984470606 0x15c250849d0712 0xbe2468adb05ee 0x2504018c25f1019) (w 0x190406880c50cde 0x83e07f870708ca 0x83c32a81b30311 0x125400080ff005e)) (q (w 0x1a3c3c3402f80ae 0x1e3459287868313 0x624075842104d6 0x4202825f0eee) (w 0x1ab446684a50ee2 0x15c2cd86d511ba 0x344060877a841f 0x83c3be8707025a))))) (q (q (q (q (w 0x15c25284650e92 0x3ac4668188841f 0x173c2cd8be50daa 0x1dc420281b30eee) (w 0x15c252820f0f1e 0x2ac412f87768313 0x83c3c78189123a 0x12340008447005e)) (q (w 0x256402b84a5092a 0x2f344a08bce805f 0x1b5c48289f30ebe 0x1e0c00084050b36) (w 0x15c24a84a5005e 0x1dc20b80e88313 0x10cc40981110596 0x93420783470366))) (q (q (w 0x1e0c07f848d0002 0x48402b8495094a 0x13340108312841f 0x30c44386d10a9a) (w 0xb2c538813f0326 0x1ab412f80f71026 0x193c02b859b0daa 0x3fc3e182f70c3a)) (q (w 0x93420781210f06 0xe241b9820f0002 0xbdc250849d091a 0x256402b8495094a) (w 0xbe56d802f0312 0xbdc359824900bd 0x8fc346405f8612 0x29841f041898ba2)))) (q (q (q (w 0x1c9c390872d0596 0x109c07581a7041f 0x1234185805f04be 0x23342ce87cb093a) (w 0xbdc202890513e6 0x9261308000834f 0x9dc39e828d05d5 0x1c840c48743141a)) (q (w 0x924393872d0596 0x16743e588cf092a 0x166c36b890513e6 0x1b020c4c40500ae) (w 0xc4c010828d84c2 0x41408181b30312 0x16743e5861d0c9e 0x69c17b849d0942))) (q (q (w 0x42cd86d70daa 0x15542b8418980ae 0x624130820e834f 0x101448289f3091a) (w 0xbc2cd86d704be 0x1c8a0c4c00115b6 0xbc252818904c2 0x12545e2800100ae)) (q (w 0x256402b8001005e 0x83e393821e8313 0x83c391421f8e72 0x12540d982490e72) (w 0x6240178057094a 0x3143ac402f80a6 0x24fc5ee87070cde 0x25dc2e889a48313)))))) (q (q (q (q (q (w 0x1ce43908743129a 0x8445581890e4e 0x3cc2d685e70a62 0xb0c5e1828701de) (w 0x49419f825f0c46 0xdac02f86570c86 0x225c22b861f0c56 0x233c07582b7089e)) (q (w 0xcbc4f9859d0f96 0xeb420a83030406 0x108c02388dd1222 0x101431f8905119a) (w 0x1b5c36a89050826 0x1014519859b1456 0x17e017800100ae 0x1d8c40b81531149))) (q (q (w 0x1e9c5f2412582e2 0x12c43838bdf17ae 0x20343d1881c8313 0x4942d18008841f) (w 0x2625882f708d6 0x2f920b3c1670eed 0x2f6c07981670b9e 0xcd445287bb0012)) (q (w 0x3ac17b830b0612 0x6242e78bd68013 0x97c00484b117be 0x241446688dd0846) (w 0x28ac36b86d501d6 0x402b84050b36 0x2656d805f005e 0x54e4dd81530ed1)))) (q (q (q (w 0x59e4068a791039 0x205c2e787bb17c9 0x108c0758335114a 0x82c5ab4189880a) (w 0x121c547829b02ca 0x1ddc21b84a90956 0x203407784350a1e 0x1e74396881d0ea6)) (q (w 0x10d44ef4165903e 0x82e3b587c9116a 0x173c0a989e90e99 0x20a9c1650416) (w 0x75c3124165944a 0x20040ea85550b4a 0xb1416485c90b8e 0x59412e87bb056e))) (q (q (w 0x103c0a984e9024a 0xe2417b844700ae 0x237451580eb0962 0x166c36a88cd0846) (w 0xce40b64125880a 0x19d439e80f30a72 0x173c11f850f0e46 0x1d143a18733043e)) (q (w 0x54e02384b105ee 0x5c0b88a711729 0x2894130815282db 0x1cf20a9c4050846) (w 0x70c32182c301de 0x172455581dd0b4a 0xeb43cd85730b86 0x54c3b38b7d074a))))) (q (q (q (q (w 0x6cc0c4812508a2 0x23744d98423008e 0x1b7407588cd0d5a 0x10142cd8a2b0daa) (w 0x17c017800100ae 0x2456d838905ee 0x64c266873c8013 0x2dac0c881b0824b)) (q (w 0x44403786be82a7 0x42400580bd1422 0x112435980f301d6 0xc2c19a8433110e) (w 0x2b6c17b840f068e 0x233421180470012 0x28ac202859b0daa 0x26ec451400b805e))) (q (q (w 0x6263dd8817114a 0x21743ac85cd12e9 0x25220d9c80d10be 0x24fc3de8ac1059e) (w 0x3140a7837b0eee 0xfc43868a8f01a2 0x12e41b083fd07ce 0x20743a984630a1e)) (q (w 0x257419783031026 0x314345420b8102 0x2b044dd80370ed6 0x20411f850f0372) (w 0x7540eb89cc843f 0xb1416487e50b92 0x250449f878d056e 0x1da406880c50d3a)))) (q (q (q (w 0x87e040895d043e 0x82c10f8449017d 0x6240d9808112ba 0x3da05fc38905ee) (w 0x2fe20280bf0cfa 0x3142e484a70d7d 0x11245be83ad01a2 0x221a07bc8870ec6)) (q (w 0x2fc3b380f70cfa 0x108c023800b04be 0x233435688dd0d36 0x1b5436f80eb120a) (w 0x10142cd8a2b0dae 0x17c017800100ae 0x2456d838905ee 0x1124001873c8017))) (q (q (w 0x108c5b68335110e 0xe2417b830b080a 0x8fc2e682ec8007 0x1d9c36d888d017f) (w 0x1e0c1658887129a 0x1ecc447881301de 0x1d0a07bc0eb0e72 0x1d140c4c7271376)) (q (w 0x17c12f8a2504c2 0x174a105c0010016 0x253417882eb0db6 0x17242b982b70436) (w 0x2df43dd83a5075a 0x82c2b081650ece 0x17c12f80f70892 0x2374356838905ee))))))) (q (q (q (q (q (q (w 0x11c07586dd1366 0xc46084050846 0x42cd86d5119a 0xbc56d80090016) (w 0x1854330400180ae 0x44ac4003832a 0x2615b8a028003 0xd42000c00100a5)) (q (w 0x1e9444f400b870a 0x145c2cd86d50d5a 0x92a017c0010a32 0x225405e84d30622) (w 0x9dc06e870f0cce 0x145423285ad0eca 0x20ec28c81c10a36 0x13b444f40578ffe))) (q (q (w 0x6f41598617032a 0x17e35685190a2e 0x3c4213833b113d 0x206202fc8cd00be) (w 0x15c456811304c6 0x1cfc02f800512b2 0x22243c4838d1736 0x171424a84a5056e)) (q (w 0x233c2cc88dd0b86 0x166c36b86d5118e 0x145c28d87bf080a 0xbc42c87e30a32) (w 0x1600088b10002 0x2e6c3c484a51161 0x17e24a88b080af 0x222402b82610e7d)))) (q (q (q (w 0x216400287e300be 0x22c2002c001005e 0x237428b80050b86 0x428d859b0daa) (w 0x263411489768003 0xa242d8400593da 0x15ca017c9f308ca 0x2eac02040578d32)) (q (w 0x78c2d4405f80c2 0x2bb207bc203017b 0x596202868308b2 0x6f60be8b4704ad) (w 0x27f20e0c2550bf9 0x39a105c59d050a 0x87e060800d0202 0xd82124c98314e5))) (q (q (w 0x238c506424b868a 0xb3e03f8b968567 0x6661168199036d 0x282217bc3ff0991) (w 0x142c26f43058a9a 0x143c49d430b8a72 0x12ba189c0810f46 0xcb41df833f86e2)) (q (w 0x29e43d183f9097e 0x11f419643738b96 0x17b2196ca7906e6 0x8160da81b9040a) (w 0xdce0c280810a1a 0x1a2a1c2c06f0d21 0x16d21dfc07700de 0x8121f0c757148e))))) (q (q (q (q (w 0x69a102c18512aa 0x53412241a7954e 0x1056294852a848b 0x91207cc0f90da5) (w 0xa9c3f64245892e 0xdbc2a244178ea2 0xa8e151879c8843 0x281221ac1850615)) (q (w 0xd1221bc47108fa 0x10f61b18367076e 0xeba224c3350dd9 0x13821d7c4a10672) (w 0x114628681870642 0x118e0c3832109c5 0x1a2a1f1c16307c5 0x288a235c103020a))) (q (q (w 0x15944d7447d84ee 0x115c202859d169a 0x241446e8695096a 0x115c20284130ce2) (w 0x22ec2c7838e890f 0x121a1c7c987066a 0xf7c25d4487892a 0x110453c44a782be)) (q (w 0x1322220c3f90f46 0x40433544bd87ea 0x19ba269c1111702 0xac2274c0fb0202) (w 0x5c40d8451b8c2a 0xfac2af451d82de 0xcec19c8b608a57 0x24fc1738ac08a6f)))) (q (q (q (w 0x8d411581d485cf 0x8d611e89b88457 0x118a2a2c2bd128d 0x115417645558a1a) (w 0x1a422a0c23f0a82 0x15c3e3457981fa 0xe3a2ccc3df0446 0x1a6425c438f8a9a)) (q (w 0xc2c3e245a98ade 0x85436d45b182de 0xf2417982f10b16 0x3ac3b345bf896a) (w 0x233435688dd084a 0x176637985c88b83 0x2e9c2b3899916f9 0x237434a84b507aa))) (q (q (w 0x19c44828047119a 0x101433e89c911de 0x2c4a2f5c459092a 0x1e840db45ed8642) (w 0x21043f045f592aa 0x2044aa45fd8f76 0x18b639386018f4e 0xb9c06280d10d7d)) (q (w 0x221c45385eb0ec6 0x13cc003873d1146 0x173c2e6800100a6 0x17f42e682730bfa) (w 0x19222f5c89f0002 0x1f7a2fec6ad11ba 0x2102318c7e7146a 0x427986310c5a)))))) (q (q (q (q (q (w 0x46c23180e88c63 0x1e841198337039e 0xdcc04080ff16d2 0x314068869c81d3) (w 0x3a43c688370ed2 0x2264446849505ce 0x21743f387430f8a 0x18c42e685cf1576)) (q (w 0x427984fb09ee 0x17ac2d38405081e 0x73e07f8a6281d3 0x204231c1970be9) (w 0x17d410885848c63 0x1e8404086db0a72 0x1da43a681b30ec2 0xa9c14a85a70e9e))) (q (q (w 0x19f448385be8367 0x13cc202849508b2 0x2d9c3ee45bf8002 0x2212319c7d70fbe) (w 0x8445da85850a72 0x18ca2fac0810bea 0x13cc11885bf1082 0x18c43f345bf8002)) (q (w 0x1b6c2df863190ba 0x16fe00084f3052a 0x16fc319c6010f29 0x13cc07481890366) (w 0x17ac00084f709f6 0x4ac046808a8313 0x23ec38888590efa 0x22f4231807b0102)))) (q (q (q (w 0x19ec3388607119a 0x13cc20284590cfa 0x2182045c1f70002 0x1fac058808b0bea) (w 0x427b84f30462 0xa5413b86db0c62 0x427d84f3054e 0x6243a381b30c66)) (q (w 0x13ec27980e9000e 0x22e2f5800109ee 0x1f1404084630db5 0x173442e87e70e86) (w 0x427984fb0116 0x22e2f580e9052a 0x22c046c4ff0001 0xf3422a408b8bd6))) (q (q (w 0x3a611f82ed0163 0x9843e789271005 0x21602580848257 0x7400980190cdd) (w 0x3a607480528313 0x1f9c38788351131 0x4ae095800101d2 0x1f140d9c23f0a39)) (q (w 0x4279812b0f2a 0x13ec13087fc8257 0x1c3c44941f78002 0x140427d81f70fc2) (w 0x1e12095c12b0002 0x1e620fbc8850226 0x13dc45342a784c2 0x4ae095808a85db))))) (q (q (q (q (w 0x2bba0a9c19702a5 0x13ec3fe446388b2 0x16fe130851d9006 0xa844dd85eb8002) (w 0x22c09582a1054e 0x17342f5808a8257 0x20d4000408b8256 0x224a153c12b0b9a)) (q (w 0x1c3c2f5c89909f6 0x404582a71646 0x22c150812b0b9a 0x4ae27b88168117) (w 0x28d440a42a78002 0x17d6045881d054e 0x17d4303c4fb102d 0x205a2fac08b0002))) (q (q (w 0x22c153463189fe 0x8b40cb8588854f 0x160a14dc29b055e 0x203410783f912c6) (w 0x9042c642af8ac2 0x56425a870d0792 0x11644828aef0d2a 0xabc40984950cfa)) (q (w 0x114414d8753039a 0x13cc3ce84050a72 0x20415388150bea 0x203400087d10e5a) (w 0x181c40e41cd8116 0x22c00081cd055f 0x208404587ed04c2 0x73604580010c62)))) (q (q (q (w 0x14e43e8818509bd 0x427982a7102a 0x1cb20e6c1cd0116 0xdce3e8879d06e6) (w 0x22c00081cd055d 0x75404382fe839b 0x4cc4a6893f0eee 0x12dc27385c9056e)) (q (w 0x237434a899b1182 0x10443388905119a 0x43ce84050606 0x13cc26e86eb092a) (w 0x6044b444118002 0x2042dd84470822 0x2aec459800109e6 0x11442d381cd0ac2))) (q (q (w 0x1f4440a8539101a 0x104604582a7102e 0x2ec1b081ef1515 0x564386824107fa) (w 0x11644e48aef065e 0x204208829b0ea6 0x203422882610e5a 0x4279879d080a)) (q (w 0xa9c40a85390fda 0x158455d88b3092a 0x22c3e885a7039a 0xabc04580010c62) (w 0x20520f7c08b0002 0x22c000812b8256 0x12b44da8462854f 0x6141b98257055a))))))))) (q (q (q (q (q (q (q (q (w 0x7bc202880d054e 0x22cc24a808b0fa2 0x169c0e685611576 0xabc04580010c62) (w 0xfa045c08b0002 0x2c3421b84c31416 0x4de09b8110807f 0x27ba0e6c0351515)) (q (w 0x13ec52d41ef8816 0xab62188440854f 0x2df21b9c49b0d3d 0x54051441185f2) (w 0x105628a84148147 0x150217cc2f90a6d 0x1edc0fb44418b9a 0x118e27e898683ef))) (q (q (w 0x25a1c7c4fd071d 0x2abc4c54097828e 0xcb6218832c828f 0x28a27cc4f90f51) (w 0x3bc12240a386ee 0x221c0b28762848b 0x104c16e85d88a6f 0x12942a242dd95de)) (q (w 0x11c425484c28a83 0xbb6176889c88e3 0x15163fd84f70ff9 0x248444345d984be) (w 0x181e12f808a8beb 0x2318c25f0ff5 0x201a31fc08b0bb2 0x139c21146418c0e)))) (q (q (q (w 0xb7427385e28c93 0x1d4414d85bb088e 0x15842d8840502ca 0x1cac04087f9092a) (w 0x190429c845104c6 0x13fc3f9808b0c7e 0x14c30380010ffa 0xb7608286908537)) (q (w 0x10dc1e087a31705 0x1fcc1fc8583162a 0x172c30387fd09fe 0x13cc31f85390536) (w 0xa6e029808b0002 0xf0639d84f70e79 0x1d8221bc2ed0001 0xf04069853709ee))) (q (q (w 0x17d4045816504c6 0x10d421b829b0002 0x16e20b2c29b00a6 0x13dc3dd45379322) (w 0x98c1e045838f6e 0x18fe04580010c0f 0x19ac196850509d1 0xcb607d810101fe)) (q (w 0x190628284f710ad 0x190442a84ff1125 0x35c19687070c83 0x14c000840f0c7e) (w 0x18020b2c1650536 0xcb627987b70a0a 0x14c14d843502c9 0xa6e41a85ea82cb))))) (q (q (q (q (w 0x1eda2f5c00102ca 0x1472300c7c50a02 0x22c0b2800104be 0x3e607e80f88c7f) (w 0x217207ec18509c5 0x1cf232ac7430102 0x195427d88570102 0x13cc045820504c6)) (q (w 0x9cc31f85eb00a6 0x215a045c1650002 0x12e20b2c85d09f6 0x12543a3405780ae) (w 0x11b623684b88bd7 0x2e231fc2bb0b6d 0xee605081430772 0x6c45b581ed0321))) (q (q (w 0x195610381d483db 0x197611f84410b19 0x127420585a3087d 0x19ee01184d6887f) (w 0x1a0e4ed84a50d99 0x18f2036c06d10f9 0x334369469988f2 0x13243328b328d67)) (q (w 0x11e439184710376 0xcfe1b6833e88e3 0xdfc00c801d05fd 0xc52366c3250646) (w 0x3ac52b46d98c9e 0xd4e1c183528dd7 0x10921c1cb7f0fd9 0x3d43ea46f38816)))) (q (q (q (w 0x12943bb40f58bc2 0x1c1e2468ab11042 0x1c6606480d90da1 0x741bf82ff11e5) (w 0x7441fa80190026 0x11e43b784c90376 0x2b5a1bfc5cb085a 0x18b43ca47318c4a)) (q (w 0x14841818ab28c5b 0x1d3604089728e83 0x197628783e70cb9 0xee409d84430285) (w 0x16f40bd409f813e 0x110e3d988408773 0x1cca3b3c6db0b71 0x16223b7c73d09f2))) (q (q (w 0x25342878107010a 0x1cbc22a8153032e 0x2160e2823f0226 0x2eca083c16f1569) (w 0x36c5c6458984c2 0xdfc512478b9042 0xc4c18047938fda 0x1e8c06c81910192)) (q (w 0x17430188168627 0x5140cb8255035e 0x1a1a0a2c80d01de 0x38c301c17b071a) (w 0x1ddc2548445023a 0x12143a985b9028a 0x16f43ce8537045a 0x14fc4ea411d88f2)))))) (q (q (q (q (q (w 0x36c396811d151e 0x208208ec4790f26 0xf820a2c78b16f2 0x6ea1f0c479085a) (w 0x102c5b041bb885a 0x11163478797121e 0x201a0b2c27302c9 0xfbc25f4273922a)) (q (w 0x1cbc20144858856 0x14fe1bf873c897f 0x104226cc4d908fd 0x5543a444119522) (w 0x1c840ac86fe8b7b 0x105e25684168e5f 0x10bc06480d90ced 0xb0a256c77d0e46))) (q (q (w 0x9b64a389f104da 0x170233bc0ff14e1 0xe3a3c5c9f10b22 0x106a1c7c4630b22) (w 0x1e62231c31d085e 0x107c489479b942a 0x23342a686ed0b82 0x191220fc8dd0d5a)) (q (w 0x7fc13681950c2e 0x13344a389a10676 0x3d20ffc54d0dda 0x1db2079c7d501e6) (w 0xce447340f581aa 0x2334236426d8a9e 0x1b7c34d86d511ba 0x170c101855a88db)))) (q (q (q (w 0x156e2c888c5099b 0x10a22e0c5db0c9d 0x22ec19a859516de 0x123c22684b68b87) (w 0x5c43a687a68bb7 0x12dc2268a2c8c2f 0x3642bc46458972 0x1ea636d82ea8af3)) (q (w 0x1b6a3dac2c10b91 0x2e417982f10426 0x134a109c23d00f6 0x134e42a842f01b2) (w 0x8f403d809f0f51 0x1c6c07f82cb013f 0x52c0ac87a98f1a 0x1efe25887690f8a))) (q (q (w 0x1f1e3c2841f0f0d 0x17f438b816d013d 0x3fc1658a710326 0x12c40a581590f8e) (w 0x1f2e0ad80f48f8f 0x19340df47d19042 0x22ec2e1840b0c26 0x1a420dfc6ad119a)) (q (w 0x64c5d0464d8192 0x205c18788bb0dca 0x19823eac8dd119a 0x164420586151762) (w 0x1ab446688bb0b86 0x2b123efc8dd156e 0x108c47384d70816 0x205c19783030996))))) (q (q (q (q (w 0x204287836506ce 0x1c40a880d1216 0x233436b88c70212 0xf2454886d50d5a) (w 0x1f8636f869b0972 0x1a1a3f1c0db0fd9 0x2040388b8101b2 0x1d22400c80d1216)) (q (w 0x3543ac481b81aa 0x20d4217865e906b 0x107c410465f81fe 0x1b5440a881d102e) (w 0x20f606d88029077 0x2b2a423c0d50ea5 0x2842af486d8b9a 0x161c03d89cb02d6))) (q (q (w 0x5ae06a87688143 0x207243ec5cd1081 0x1f5441048978f7e 0x22ae1c787629143) (w 0xc7456748d58eda 0x14e4436880d1216 0x14341b348e38a16 0x23be18e842f0102)) (q (w 0x168240dc65f1035 0x23bc1f9847f07d2 0x1d64380831d085e 0x6bc0c0845487d3) (w 0x324337819b127e 0x1c4403d823d01b2 0x22c471880d1252 0xfce1e488ef0f4e)))) (q (q (q (w 0x3240b6809f0dc5 0xb2c07f894101b2 0x22c4008109095a 0x12b6258814b02b2) (w 0x206c0a780d507d1 0x2cb437143e9895a 0x4400b816f02e2 0x12b611f89bb0036)) (q (w 0xd3c211470187b6 0x5e4044855b004e 0x2ec55d85c3061a 0x84c30d86bb01e6) (w 0x187c330807b047a 0x1f14454871b06d6 0x36c38088991006 0x233408480070b4e))) (q (q (w 0xf2c1e488dd0d5a 0x1b5c22688a107b6 0x9e029859b0daa 0x6fc40b870102d5) (w 0x166c36a808b0b4e 0x1f143d4408980a6 0x3ce1ed84b10e02 0xdac30d85c3102d)) (q (w 0x113401380f31032 0x12dc54883cb0112 0x2334356869b0972 0x166c49986d50dbe) (w 0x9e084800700a6 0x36c40387df0ff9 0x9c12f8109000e 0x9e57e8b211522))))))) (q (q (q (q (q (q (w 0x36c044c0d50ea1 0x1f5455d88ae81e7 0x1b542d38561095a 0x53c0a580530b36) (w 0x22ac07a4179804e 0x5e40a580d50ed2 0x1f543e84179804e 0x6fe2cd86d5004e)) (q (w 0x173411f8bcb0ee1 0x5e402981bf10fa 0x1e441c78786837f 0x27c18787168427) (w 0x3fc1e8816d0326 0x27e10984b10596 0x14c2cd86d50f7e 0x56409081bf02f2))) (q (q (w 0x24f44104213804e 0x24fc03682b7065e 0x36406486870336 0x1b63bb870d01fe) (w 0x233401381590426 0x14c2cd86d511ba 0x23543df417982f2 0x6fc0bc884701aa)) (q (w 0x248a0bcc02700a6 0x5e40dfc15b04be 0x4e2013c08b004e 0x173443683c905d2) (w 0x1b5209cc5390a16 0x14c09c859b1142 0x1f7c4514179804e 0x1b7c34d8a91116e)))) (q (q (q (w 0x424003859b0daa 0x2c820bcc1791266 0x1ff440382bd16ee 0x24da109c25f086a) (w 0x97c10982e99266 0x9c029808b02f2 0x2ddc0c98b9c8427 0x904050434f861e)) (q (w 0xf241ed870b0143 0x201c1a786930972 0x14e421a87750ffa 0x97c174825f0a16) (w 0x14c045821302f2 0x12b44504179804e 0x5442cd86d5029e 0x225a109c05302f2))) (q (q (w 0x14c0bc815101aa 0x35446a42138426 0x5e40a5821305d3 0x211c0ac806c8427) (w 0x5aa036c8dd119a 0x16c443e87bf0242 0xba40ac809e8243 0x166c36a806d0242)) (q (w 0x84c013817900a6 0x9e0458179037e 0x1a72036c61710f9 0x10bc06c80c900e2) (w 0x215a090c85d013f 0x5ae42a8861083e 0x134c038841f0d7d 0x20406c80c90fe2))))) (q (q (q (q (w 0x1b4090816b085e 0x166c36a802700a6 0x20f432280f28243 0x1c06d806d0ffe) (w 0x1b7c34d87e30212 0x99431d80270b36 0x2b02036c10900a6 0x324133830117a2)) (q (w 0x208428787e106ca 0x20ec3ce808101b2 0x22c090880d1216 0x12e41e4802700a6) (w 0x1b42cd86df0d36 0x1b7c34d84b907e6 0x1b601380530b36 0x1b412f808b1261))) (q (q (w 0x97c09b40f3804e 0x36c06c8081085e 0x1b6036805301e6 0x1efc43087c70eb1) (w 0x3ce3d3887d01aa 0x1c400f814b0ef5 0x2e0406c80d501fe 0x48621780810222)) (q (w 0x5440ad865f0ef9 0x1b541f480f282d7 0x4840b588010b36 0x14c045802700da) (w 0x145c27c889e804f 0x145428b851e80db 0x187c1008af681e7 0x1b603684f914ce)))) (q (q (q (w 0xd541a880230629 0x64c53388a68243 0x208444e8a8307a2 0x166c36a86ad1186) (w 0x5ae0138497092a 0xd5455e851b0081 0x13e453384cb0aa2 0x2af20bcc3d9066a)) (q (w 0x1584453806d0996 0x229a0dfc109000e 0x1a6c0df88b702f2 0x1b7c46386ad0cb6) (w 0x22742cd86d70daa 0x125408480071162 0x5e6013848f0926 0xe2409086510561))) (q (q (w 0x1b7c32d81e906a2 0x28438f41bf8b36 0xcd40df83c907b6 0x22c2858539114e) (w 0x22c42678109000e 0x22da050c8c3092a 0x22c05081bf07b2 0x22c42678109000e)) (q (w 0x14c0bc849517d2 0xc0c0d440a1804e 0x29c436d835105d6 0x5ac4108be91506) (w 0x1b7c32d84b3092e 0x3fc53087cd0b36 0x9c24a88c3091a 0x12543e580a100a6)))))) (q (q (q (q (q (w 0x15e2050c0a1004e 0x20421781111702 0x125405088c310c2 0x54a013c053004e) (w 0x8fc287876712de 0x1d0a050c1390b9a 0x1cf446e89bb0f16 0x17ac3a3859b0daa)) (q (w 0x4e601387270e5a 0x54e286831d06c1 0x8120b5c25f0271 0x117457f41798a1a) (w 0x33c36041a98fbe 0x6fe071825d0336 0x1a0c391838d0a65 0x233407181bf01d6))) (q (q (w 0xa0417041bf91ba 0x12e45488ad5139a 0x1b8436f864b0d36 0x172445e85590b36) (w 0x6fc15b895b118a 0x233446e8ab90352 0x1c8409c873f000e 0x1cac3a3805301c2)) (q (w 0x1cf4590802702d6 0x107c59041a9804e 0x1bfc03f81790e76 0xe3c2a687330b32) (w 0x1cac3a381a90e7a 0x4e4013805302d6 0x165420e84ea82d7 0x9c5bf813882f3)))) (q (q (q (w 0x9c2f5816a8353 0x1c8407081a882d7 0x9c09c816b02b6 0x1fca09cc261004f) (w 0xf2422387df0142 0x1a6c25c84b71522 0x14c2cd86d50dbe 0x1e2a050c7990fde)) (q (w 0x6a6590816b91ba 0x201c3f680a11006 0x4e43fe40a18272 0x1e434e40a18142) (w 0x98c050413980e6 0x2f8c01340a1804e 0x2fa050c0a1092a 0x1dda05fc2a10162))) (q (q (w 0xa8c07580ef04ea 0x17408542058b4e 0x2034302850f036e 0x1762cd86e50dc2) (w 0xa644c88bd1032e 0x169c15180bf040a 0x16e42be85ba8427 0x33c343819b00ba)) (q (w 0x9c05f82050426 0x2842d382a301c6 0x17625b844700a6 0x16ec36b85210de9) (w 0x5cc44c84cb0b36 0x20741508ab50e1e 0x14c25b844700ba 0x1a202ecafd0142))))) (q (q (q (q (w 0x10a444e80430cf6 0x231c466816b0216 0x1b542ca840d0c0a 0x166c51486e10dae) (w 0x1082021c3df07b2 0x3ac12e85bb0336 0x1c3c06781730086 0xa841e680b1156a)) (q (w 0x2840718561004e 0x12dc22384b900a6 0x10c0d488208087 0x2842d382a300ba) (w 0x10e013826315fa 0x38c4a080cf0d21 0x125413188c31042 0x14c050804300bb))) (q (q (w 0x40c16e4043804e 0x2c60bd838c80d3 0x228a021c5ff0085 0x169c1518817017e) (w 0x81605080530086 0x1a6c21481ef0821 0x1b7c23680ef119a 0x166c49987870daa)) (q (w 0x33c35f803d1282 0x9c44f8817114e 0x284021820501c6 0x174013826300a6) (w 0x10e050802700a6 0x1c2a02ec261082d 0x1741308775046a 0x5540b080530b12)))) (q (q (q (w 0x9c021815f029a 0x1d244a08a1680bb 0x53402e80e1136a 0x14c013804302aa) (w 0x1cf427d8742804f 0xd1431780188087 0x23bc23f8363076e 0x17618e842f0102)) (q (w 0x13cc14d81650086 0x19742af85848143 0x17340cb86db0882 0x4ac0408973047e) (w 0x9c27986410b06 0x16c44dd420580a6 0x13fc40642138ac2 0x1741098235902e))) (q (q (w 0x9c2798053040a 0x2fc1308544840b 0x14c2c1812b0782 0x137213ac205004e) (w 0x7441dd82818d9a 0x8fc2e6886d0b0a 0x13cc21c82350a72 0x102c324899883a3)) (q (w 0x14e45b981d0846b 0x14c258820504ea 0x17640e8c02709e6 0x9c30380db004e) (w 0x13fc430420583a2 0x13fc3f94275914e 0x13fc39942a38ffa 0x97c15142b18e7a)))))))) (q (q (q (q (q (w 0x2dfa16ec1d1004e 0x9c27982dd00ba 0x746029820503a2 0x2f4416ec1970361) (w 0x61438782991322 0x14c10285b103a2 0x7462b0802709e6 0x28418e80fd0b7d)) (q (w 0x13cc029829b02ca 0x2c22013c1d1004e 0x237446689db094a 0xd4418188f281fb) (w 0x11e421684c90792 0x199425f41d1866a 0x11e40dd842d0992 0xfc3ba42058f76))) (q (q (w 0xfe403880b1342 0xa661b3804f06b9 0x110a170c9350e8d 0xba601388131166) (w 0x1b5435684491121 0x17d418ac8530b36 0xd3e013888d110a 0xd3c21780710e31)) (q (w 0x14c013873905d2 0x1c9c042876685d3 0x9c45980bf08f2 0x14c1bf872d0e4e) (w 0x173c1f0434f85d2 0x208447c8448876f 0xedc40e8815101a 0xeee174834f0536)))) (q (q (q (w 0xedc1a3808b1001 0xd3c17480530776 0xf8647c876e8777 0x10ac23c84810ead) (w 0x1d1c2a683e10b9e 0xeec39d87430e5a 0xba6174834f0536 0x1fe21a7c7b3017d)) (q (w 0x204c1a783bb84c2 0xd3e01382e900a6 0x2121f4c1070f31 0xfa43b38109017e) (w 0x11e402982e904c2 0x21601388b3069e 0x1ddc05282d10431 0x8b441089e3023a))) (q (q (w 0x152c0c987930a6e 0x14c40684f914ce 0xd3c23c80271166 0x1b5435688cd0f3a) (w 0x2054174812b0b36 0x1d043e940a5810a 0x14dc1168bb50b1a 0x10ac1fc82610fda)) (q (w 0x1b5c46380a50a1e 0x1e7440a812b0b36 0x22cc1a78479010a 0x2161748053004e) (w 0x9c44283151119 0x1fcc2248802814b 0x173c23c8272823b 0x864585811c8433))))) (q (q (q (q (w 0x166c36a86ad04c2 0x7da052c0a508f2 0x215444e838f094a 0x29601380a51132) (w 0x9843fc82a11099 0x47604282e9004e 0x29c414880e30775 0x294c4d081930f06)) (q (w 0x237408e88db0a9a 0x166c36a88cd0d5a 0xba40138885111a 0x245208ec0850536) (w 0xfa0fbc5cf08f2 0x1b5446688dd04c2 0x173c21581f70b36 0xba402980a5023a))) (q (q (w 0x1d5a01fc0850536 0x1124246880d090a 0x11e440e882103fe 0x1ab446680271026) (w 0x20542cd86d511ba 0x7e42928002814b 0x70410440038ade 0x1a1c039838d020a)) (q (w 0xc7c13087ed019e 0x1ddc21580030792 0x2034197833b0326 0x1bb452989a11332) (w 0x29446d854d0892 0x1ab446e89b304da 0x166c36a86dd119a 0x202440c881d102a)))) (q (q (w 0xa6c01f88130f3a 0x14c01382e9010a 0x21606d87f8807f 0x9c01f873904be) (w 0x1e44224877c814b 0x38c360411d8f1a 0x1ec458887a28383 0x5c06d831283ef)) (q (w 0x143c1fc81f712de 0xd720fbc5cb08f2 0xfe44ea832f0e82 0x1ccc211842b0a1e) (w 0xaf425280fd118a 0x7e646e88cd08f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,4103490942438518057210694806060773852794118150),(2,1153027618821652637),(3,548888),(4,106115489062961),(5,99135754550044025355288644),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(19,139102515896407),(20,7121289985950399873183),(23,37783433354946641343717405),(24,109964048269365),(29,108312969494662),(31,9335079439116974874688),(32,161631296610313),(33,131951596740632),(41,168),(43,279807698175895012607363776544),(45,8892344059559182409885),(46,76473118411316922678583449),(47,180759194708965270428504367108),(52,87421308928126),(54,487305287043602413890328299680920874065986),(56,118760745934983),(66,1008923424787791924),(67,855787295844065427),(68,959365686944497692),(69,16979255381),(70,56630687998025),(72,7674638254518985359493),(75,389300641935232441916208542080267184160785),(76,13134590746619634556964),(78,55531511914569),(79,1080981022047412336),(80,9335133482316932653080),(81,8191286701271551254663),(82,76472970814846328287977496),(83,927845987111796879),(85,626464762345755999774579040320),(88,774712055513211015),(89,12147204133),(91,4612122917624860639254),(94,269902967459890680502558244892),(95,9335137974922249576610),(116,77380587593311189900632226),(118,6653125580418961248447455465865268),(121,1657456611449176144),(122,117108257046556),(123,2251617368972795316747496375877660),(124,6641544022998964535348),(126,124826276812123779788972063),(131,139101174407331),(134,4685981954811332124701),(137,9335065917327406284959),(138,3121256),(142,886437611056918409434828038174),(143,7416383844085530919065),(144,6653432566578965862614287772098630),(146,13208620941484076343320),(147,14093884491595489370191),(148,1153054008711487650),(149,125357211328576),(150,123708548259975),(154,1044931881915711623),(155,7969804171897220399156),(156,8855342471824217809008),(158,14020097521897922011165),(162,14295761022),(163,484580867950477526198262923972349360717860),(169,69218862422772157221511304),(174,1711437685778645052),(178,16107765865),(179,557132262127893157295816245312),(180,1135039063399309484),(181,124826276857169123925016663),(182,106113812054046),(188,108202919607636519708975187),(189,105014904504479),(191,8560081978854747472005),(196,981897982156275784),(198,810742502202318980),(199,9445872501801958678696),(200,1026919682631049348),(202,161631296610310),(204,8892375574860163776647),(206,7464483874264993665980293779882032),(207,999905231423922329),(211,945897415875457571913424764975),(212,4685981958661636603991),(213,11140587543),(214,9335065917328211648674),(217,1085495066498506915),(221,9445746396616023728281),(222,815246651652620424),(223,68625715906113784801925520565335498776),(224,7859128210505505751064),(225,1769972931565568044),(228,68629144009654251201440942259461283910),(229,13208337187768711503919),(230,108313439338637),(231,1153027619224281241),(232,54503540750505755431442445282631671881),(233,8296352310013454361379438493581316),(234,102266259734690),(237,114861087508177387602190381),(239,108209708009455645226483718),(240,124825649627337670324174870),(244,468427693735149600),(246,71637415128336662732808358),(247,1540281106178498585),(251,626470506071762925145925427353),(252,20741726596706878740279671172419148050556701836751033977790488),(254,13208337187768912715823),(258,5192923328738557202037199812632678),(261,4686035991410395062301),(263,557132866590802964610403598400),(265,1139543212245393577),(268,9335065928324132880436),(271,116558702764167),(275,15237582624165011775561),(277,837766848812695697),(279,7121298999747663904913),(280,1085473625552068770),(282,945889557857553510131626106967),(284,851250156950847580),(290,3579082729299630088217),(292,38388006850641155940950047),(293,70125372311035192617795718),(309,1085491218207752349),(310,108203030288100962368938063),(314,13422805097),(320,8707908163813171175630),(326,684627416702812213),(327,9445818456959310536905),(331,851279847053607069),(332,8560262142083443753095),(333,16107995241),(337,109963243233332),(339,13577375657532561612848),(340,7084401004151520624668),(342,9445818456958035107993),(343,131954281095232),(344,109961364185112),(345,13614260143428863828028),(358,869299742987010207),(359,1085478022457639057),(361,14093884498192559104071),(364,38388006895679902000398401),(366,1044931882318635172),(368,69274870120472),(369,115465033918169381509677135),(371,9482671395114474217607),(374,15301853289),(378,80273342496835),(379,9445818456959310561425),(380,262474421489161483201370275844),(382,15302631621),(383,887298196832829572),(384,896305396087570564),(386,108203546882508916916019270),(389,1139543212245196964),(391,124825428261900238379884582),(403,954875284611965060),(404,1026932878649892996),(405,1026937276696404100),(406,1026913634713018473),(411,477901681024119832446497931414),(414,12027664488512367419431),(415,14966956190),(417,13826064583),(418,13826056326),(420,1085491218207809695),(421,972864940955279495),(425,99135754496000829826842632),(436,13208620915095327490118),(437,15053020595190753755202),(439,923326993851793540),(441,12987079847173117173777),(442,932334193106534532),(444,574467049787510328196177469576),(445,986377388634980484),(446,5192893613643810465444967877189801),(447,1139543211977121945),(449,105565197107252),(450,6235688627930359955582),(453,14020088496555383365692),(454,104464947339399),(455,4685981958111276752969),(456,129661279064764051601522700),(459,8892235973167319941255),(460,99516071067732),(461,981901280825409620),(464,1067447680156934276),(471,314470019275912684101796749334),(473,9445818439365111021737),(474,120960776314949),(475,76473413554725100279308441),(476,633901773564526866505185640607),(479,9297920205609078169724),(480,125354526973976),(486,1139516820744937641),(488,104464746012825),(496,60451899286383006833106968),(497,6815166954715201037145109479039009),(500,139101174259764),(516,841831266974935055394060419076),(522,309519165997544756919495245870),(524,1612345298226036774),(539,125352781996117),(542,8560262138234817020038),(543,15495837029652341907482),(546,267918644973839529901292241562628523247377052640264196),(548,108203546837467422882717769),(552,1062975419631083653),(554,106115691282594),(561,1031445275242733721),(565,1134994527406293116),(568,633901772974213053840651173912),(574,106114683756605),(575,1139531116745236676),(579,4686036006804564664405),(580,14020088513049668321325),(593,103366241132713),(595,12987016787981905371153),(606,9445818456959310561485),(614,7748786679091591283086777245089855),(616,69218419633349396719222920),(620,633901773269419509667948331221),(628,900804048248143944),(636,13208364209366677250121),(649,1139534415548391612),(654,131953475788852),(661,1085498916937015470),(666,13429788193594314162220),(667,9445872497403442348194),(671,9335137992516582555672),(672,115457101755155196991250463),(673,4686035998005518393373),(674,125356406022196),(675,1135039063399170220),(676,1135037413527748780),(681,113945944521174806136946767),(682,125907571646597),(686,13503584177088541343790),(687,16040706222),(689,138553766846531),(692,120960776315013),(705,15302156393),(708,12886376473),(719,126035128804232467466305562),(720,981897982155915292),(724,279807698323500492044639010848),(731,14093884496544566591535),(734,5829873742162616893465),(736,1463706163987136516),(749,12986944727088997072925),(750,1135013221788254238),(751,1135026966690889852),(752,1787965337157812228),(753,4685909894469455093830),(754,1823994134176776196),(755,1842008532686258180),(756,13134568226422340083780),(758,1044961021121699973),(759,1391681010508931132),(760,99135754595085519656919108),(761,633901471333153050184327233708),(762,125359358812256),(763,1711437685778645084),(764,3910970977696532979718),(765,1031445275444158665),(766,124826276857169123925016614),(768,131956697489513),(769,475420965131558622090211917888),(770,3547417),(772,3547423),(773,3252517),(774,12885934133),(775,1842000837849948164),(776,3186983),(778,3252519),(779,8892199931175758929992),(781,3350823),(782,14352044320389790793794),(783,14499618272979467206722),(784,1008926177124515936),(785,1819512527466643500),(786,1842030525603495980),(788,14794766178158820032578),(789,14942340130748496445506),(790,127554288156696),(792,125356405981249),(793,127554288820296),(794,125906699329709),(798,1031448024491663561),(799,14093884496544566616111),(800,15302459497),(804,103367253227169749989515346),(806,959350842263109758),(808,3252549),(809,63477898215838766420811390550945636414),(810,860289795288826018),(811,3252551),(812,314470925933311835585707712529),(813,3514697),(816,14610298737421724516418),(817,3318097),(819,80273342496875),(820,92368775725188),(821,1026900988382969956),(822,14020088513049668362285),(823,900800198816596040),(825,15053034108739421585474),(826,77380144848956865694474416),(827,106114013454489),(828,14020088513049064480837),(830,1531277205324840989),(832,1711437685778513980),(834,954843394345042004),(835,864771401797632064),(837,1134987379439861884),(838,9445602257235269116061),(839,12618036865013211799574),(840,80273342496894),(844,1139536614907355337),(845,3514721),(846,1080944183911415920),(847,12987016787982039638033),(848,80273342496854),(850,37782916796576829731733536),(851,37783433336941040001228877),(852,29319845718422569682706454),(854,3383655),(856,3449191),(857,7859123709653852127284),(860,2271899778577775274351287710793789),(863,80273342496870),(864,684627416702812184),(868,3088753),(869,3407976),(870,1031444175731146949),(871,1860053722890649650),(872,1008886589873487968),(873,810728206269186100),(876,14315123807345938309124),(877,1139516821281816738),(881,657604719426961424),(882,463922444504735766),(884,38388006895683748747452445),(885,4228177943),(886,13208440776058035019846),(888,1878069770868924493),(889,1540282755714834454),(898,106114617516182),(899,626465670073295998809543467072),(903,125906699329705),(908,1008923424788103264),(914,9445777906967457898660),(919,5756068777312087449624),(920,277332120402588641210264829996),(933,563012082607079492),(934,8892235973167320187033),(957,711649014467035166),(971,12618036865012607426579),(973,12617801780),(975,468427693869367328),(976,869296994543542434),(977,8892344063958369771673),(978,108202919607636519910301769),(982,1026940575633997924),(984,77380144799411771899814089),(986,14093884489946221633567),(988,12617996332616565071891),(990,1044928033289609351),(992,900818887359651892),(993,116560313417863),(1001,8818588621107931717828),(1010,1720444882952609823),(1029,1080962875139153972),(1042,574469467638996422422275620996),(1044,125357748371561),(1046,1026937276695650388),(1048,1080989269122424916),(1050,959376682060939292),(1051,3579091735399373201437),(1052,810733703222796349),(1054,1080981018825850932),(1055,1026930678283706420),(1056,1153060605781156002),(1058,4612154446119847567377),(1060,126035128867289459990429732),(1069,72846230253987597116801177),(1093,1720444882952626235),(1117,12618036868861838114889),(1119,1720444885033271358),(1120,1540282755446382614),(1121,10603995231),(1123,3416421),(1124,13171484234767120597040),(1125,12618009843414641926169),(1126,3383639),(1127,3416445),(1128,1540285504695230486),(1129,37783433354953239219109920),(1131,37782510954696409440813088),(1132,8302039248048467902494),(1133,1157564200911634496),(1134,3383679),(1135,3137917),(1136,38388006873161902319960095),(1138,314474553079800153585719410768),(1139,13208364209916567396422),(1140,8006697660041149349940),(1141,3137913),(1142,314474553079809160784370073648),(1143,8449568166842304110745),(1144,2271904730338006202848682145497134),(1145,1139534415280120004),(1146,38387896273767753061204000),(1147,314473646385412920766806753312),(1149,711654512695975969),(1150,977365238222061640),(1152,977365238222078024),(1153,1540285504695230534),(1154,3416405),(1158,1062975419631304873),(1159,13208377720165357969481),(1160,1720444885033402462),(1163,1013428677710029001),(1164,8006751703237483102272),(1167,8264880003536931782708),(1169,84118277095452),(1170,38388006945224996063715360),(1171,1153054008711545001),(1175,959376682060939316),(1176,900804043751358516),(1179,1080948030725324852),(1180,262470492037476332793191841836),(1183,104464947290247),(1184,106114214781063),(1185,7305671843998910709895),(1186,9298240004618901356740),(1187,14093884491596093440062),(1189,1080989265095893016),(1190,104465350074518),(1191,3514709),(1192,9297843613625530097688),(1193,8892375584755768656008),(1195,3449209),(1199,1153045214162190429),(1200,38388006967746293205024816),(1201,16040648878),(1202,2793576),(1203,869298644079460514),(1205,8560158544446727987336),(1206,1153054008711561385),(1208,84122774044798),(1209,8892235973167320187016),(1211,869298643609600157),(1212,12986944728737324982289),(1213,972888030699503761),(1214,108209708009455645025157126),(1216,1044961021927170212),(1218,38388006850641155605127190),(1220,25233858633),(1222,1153027619291414685),(1223,76171182140357687318487176),(1224,1139514621721690274),(1225,37783433305411993916112928),(1226,37783433305410893599178784),(1227,11990861078954968186946),(1228,1720444884026613847),(1230,38387896215219308503482400),(1232,115465033918161135172050969),(1233,14020088513050473668653),(1234,1153054008711544994),(1236,3121493),(1237,99136086640987943144570948),(1238,4612235508165166907452),(1241,3481969),(1242,864776896871931929),(1243,77380587593307341140115618),(1244,106115489988767),(1245,139104395731106),(1246,12987070831177568067609),(1247,7121298999746523095205),(1248,12618144956902162473030),(1249,1044961021926867077),(1250,756690507694612573),(1251,11275083871),(1253,8892267485169498333326),(1254,314470321470415540720478142508),(1255,14020088513050473963612),(1256,4686035998007800537158),(1257,14020088513050473570349),(1259,314474553079800153585719427120),(1260,127558718431396),(1261,14093884496542821785631),(1262,4612235505416387657757),(1263,1153054008711331997),(1265,103367843513964111937658905),(1266,13208364209916567248966),(1267,8191295734861366812822),(1269,1531292598621872157),(1270,1153027620096778402),(1272,14093884496544566927454),(1273,1531292598487629853),(1274,105565935476894),(1275,12617949317),(1277,1085491218207908002),(1279,4686035991410395021341),(1280,229254349103172),(1282,981897982156111924),(1283,104464746012807),(1286,14020088513050473963580),(1287,138549069316191),(1288,118757524684933),(1289,1153027620231045287),(1291,117110136160284),(1292,8781442908838572581009),(1294,563007134200651836),(1295,572025879132864572),(1296,3088727),(1299,3137640),(1300,468426044132179990),(1302,123314603042287727034376258),(1303,855787295844065437),(1304,1724930340168572950),(1305,572025879132880958),(1306,1153060609002873020),(1307,13134550210374361653293),(1308,1080980467325198420),(1309,4686036001856091045919),(1310,14227914835),(1312,123155503644737),(1313,636364051456599911014633447560),(1316,77380144857962415681773744),(1317,105565197107264),(1318,7822131125819338842196),(1319,108202919607636519171989542),(1320,14020088513048594579485),(1321,13208364209916567396390),(1324,1657386792460812336),(1326,815235104430587928),(1327,314474552120375782775898505247),(1329,140750441799830),(1330,123708548259990),(1331,13208332683068834390054),(1332,4686035992510107975709),(1333,12080840830),(1334,6641539505101927538740),(1335,12986944728738600050713),(1336,106114013454486),(1337,14093884498192089227295),(1339,72846082535908822301819039),(1342,14093884498192089202719),(1343,113260906021007),(1344,38388006895683750760792096),(1346,38386973864499874327953437),(1347,59545574077252983581696132),(1348,1026918033095172228),(1350,2576128491667288936085707345477676),(1351,981897982156210240),(1352,1585320401457225760),(1353,1085493417432490153),(1354,7121294492298605027490),(1355,3006791),(1358,14020097521898996146236),(1359,132506520494249),(1360,1085493417432424617),(1361,9298240000218438795440),(1362,1711436584052023325),(1363,1720444884831576111),(1364,13208337187768711176199),(1366,2271892346101135253292025345753104),(1368,9335065933273747882177),(1369,13134568226422474448964),(1370,139101174407332),(1371,210015244607582),(1373,1157494381789184064),(1375,633895426261130433643538620578),(1377,72846340826363998915141768),(1379,4686036001856762134559),(1380,9298118379385845235836),(1382,1004372544281444414),(1384,869292043318198288),(1385,1720444884026376251),(1388,119860593524822),(1390,99135754586070623149162501),(1391,4706043976286440924873786215661721),(1392,38388006895683750760775712),(1393,38388006895682649101434911),(1394,119688342092277903713206338),(1395,106115020120092),(1396,70125667467949770584162437),(1397,1711436585126035547),(1398,194069977014354),(1399,3579091739247865643040),(1400,25233776741),(1401,107599010100150317097787465),(1402,13208337187768711651407),(1404,881501563393400308432514744324),(1408,4686036001307006525513),(1409,3088737),(1410,14757530380152145592326),(1411,12986944728738130567197),(1413,1139534415548391605),(1415,38388006967746293205024828),(1416,14966907014),(1418,1139543212245655772),(1419,25233776713),(1423,140750441906335),(1424,3375208),(1427,27649679433),(1428,13423149161),(1429,38388006954232195318456352),(1432,38387453493361538668937248),(1434,12986944727638752886815),(1435,25233760329),(1437,72846340934460285912645768),(1439,13503584177088541343783),(1440,12027736547755672788998),(1441,37783433305411992103944221),(1442,8892402627796626940069),(1444,8597088060841141239860),(1445,4686022496006152446046),(1446,14093884498193632993367),(1448,995365345026703420),(1450,99135939067026007887781958),(1452,115457101809203891151839319),(1453,1531292599292977237),(1454,1031430430090764457),(1455,1044961021658767556),(1457,12986944727638752878617),(1458,3837359668178662449181),(1461,1044931881915957381),(1463,108209708009455645025157143),(1464,12618144951404268347417),(1465,1062977070777934025),(1466,8892235963819860525192),(1467,124826276812127629019258942),(1469,98966247579672),(1471,12080840769),(1472,118757524660360),(1476,14093884498193834369086),(1477,12618144960200965808201),(1480,13134550211474074664996),(1481,77380144848953015792959657),(1484,118757927362696),(1485,1013420428419653785),(1487,1711436585126027349),(1489,563005485268770889),(1494,7261360160768925103073702306693124),(1495,21104030009139818081447655068085469228),(1496,14093884496543895789647),(1498,77380144857960215047700649),(1499,12987079838376689066064),(1500,106390158108042179981795401),(1501,1531279404348096585),(1502,8276094665860639745236720700375072),(1504,1711436585125765173),(1505,14093884498193834369118),(1506,123155503644725),(1507,113945870734198511432958029),(1508,14905541226988472623148),(1509,140750441808031),(1510,1008892638462525536),(1512,1085469776657326242),(1513,105563317248024),(1521,12080627737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716365 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dec39383b9037d 0x1b5446381f90e46 0x172c23c859b0dae 0x14c0a2837f0e76) (w 0x516052803f05aa 0xe120fcc0db100d 0x7fe50881110192 0x1d1c01f825f03f1)) (q (w 0x150412f883c83f3 0x112434e420991ba 0x444064806f0cde 0x10b408e80ff1422) (w 0x36c12f8774823b 0x1ab4104811d1736 0x18c208ec59b0daa 0x1caa08ec11d01b6))) (q (q (w 0x6fc2fc814702ea 0x1c15b82b90576 0x123426041478e7e 0xc1e48147128e) (w 0x9b452989990676 0x1ab446e89b30dda 0x1b5c36a86dd118e 0x1cfc23c80070b36)) (q (w 0xf84215854d0996 0x47439d87430a9a 0xfc029814503f2 0x7dc1e04003814a) (w 0x294001829b0c82 0xfc4009400380a6 0x19456e40a587ce 0x3c419d8428823b)))) (q (q (q (w 0x51e20687b8828b 0x6fe19a87971759 0x3c6078833b03c1 0xe01f82630005) (w 0x16d201fc4791629 0x136423f872509b6 0x2ac428984af0db6 0x1f34089842d0376)) (q (w 0x224423c88210e8e 0x1720ddc02711b6 0x97c0dd41f78a1a 0x1e0a0ddc0530006) (w 0x1294075819314e2 0x15341c781e109e2 0x214c19a8213111a 0x166c36a86ad004e))) (q (q (w 0x9c409873903ee 0x7e60dd800300a6 0x20343d381130ef9 0x7462e781d08413) (w 0x13c4383819307a1 0x74440e854d02d6 0x1ab42168479066a 0x824252816a8427)) (q (w 0x1b7c32d821310ba 0xfc0fb859b0daa 0x6a2109c0530006 0x1d0c0898723094a) (w 0xadc10987270e5a 0xc0fc803f0376 0x74442e421380a6 0x1e9410441d1903a))))) (q (q (q (q (w 0x251c2e284a50b1e 0x237432d81d10a9a 0x166c36a86df0d5a 0x14c001803f03ee) (w 0x1e94215873283a3 0x1714252858f08e2 0x173c35688dd128e 0x1cb43a18b210a9a)) (q (w 0x7e401f821303a2 0xa9a0ddc1bb0006 0x184c110861f0a5a 0x13c402281950bf2) (w 0x1ab419a822703c2 0xae446e854d1332 0x97c0dd40458576 0x214c02e87388377))) (q (q (w 0x13cc05084ff007e 0x6ec042873880bb 0x9c029800300ba 0x28604582e0810b) (w 0x1f1440181ad1039 0x1e9c0d6880c83a3 0x2ac3f641ad8fe6 0xe3c24687071562)) (q (w 0x6ec05081d1035a 0xfc23c802700ba 0xc0fb8085085a 0x1b2402240a180a6) (w 0x1ab43d285190b36 0xb6c0ce40458a9a 0x12342a680450d8a 0x23743294045871e)))) (q (q (q (w 0x2c84055c54d0d5a 0xb844978937008a 0x22c21681f70142 0x9c02e81bb000e) (w 0xc042803f08f2 0x2c4391404580a6 0x1b043a3838f094a 0x38c38780cf0556)) (q (w 0x1d0c395863d0e66 0x11e401f80450e4e 0x9c02e81bb010a 0x247a022c00300a6) (w 0x169c13087f9030a 0x208202ec263004e 0x114130805d0432 0x29b2042c0530006))) (q (q (w 0x2c2c401838f0226 0x180c3bb40a187d2 0x1c3c25280cf0556 0x20743f6838f01c6) (w 0xfc23c80a10f3a 0x203201fc26100ba 0x1a643f940a18c7a 0x21401f80a11616)) (q (w 0x11402e847904c2 0x11413180530006 0x173c0fb82048007 0x14c40b853f076e) (w 0xc39e8027110e 0x36c3fe403f84be 0xfe001873d007e 0x11e41308b0b0ff9)))))) (q (q (q (q (q (w 0xfc0018027110e 0x9c1318816804f 0xbaa001c03f0006 0x41c3ce4027847a) (w 0x233435681be807f 0x22a41ec80f2808b 0x216285805280bb 0x264a050c50f00a5)) (q (w 0x1302058c45f0512 0x2a1a079c4ab13ce 0x4fc0a184030186 0x3cc36684a90982) (w 0x3ce1928323063a 0x44e57a83a71205 0x66c3e181bd02f5 0x8345094143927e))) (q (q (w 0x6b6131880e833b 0x20420ddc08b0e6d 0x1cda0e8c80f0006 0x22c3fb41f784c2) (w 0xc3ec41f98fea 0x22c34242058116 0x5c3d782098006 0x1f6a106c01b0022)) (q (w 0x84e2e787af1082 0xc3d588410409 0x8162e782130116 0x2b62109c2c10b6d) (w 0x14a10cc39b0116 0x6bc02942278a1a 0x9ce039805284db 0x19ba148c4fd0be1)))) (q (q (q (w 0x31c0c280d70f7a 0x2a3215dc4f30c82 0x248a13cc28304f2 0x21a15ec7f70002) (w 0x62c4e14087852a 0xa56225836a8317 0xe3a174c0011021 0xc4324313892a)) (q (w 0x1c421e43158116 0x1c6040850d063a 0x7e63fb800303f1 0x5c008801b0cd1) (w 0x2e1c4800a863f 0xc96291856d0241 0xcee12f80db0f31 0x1eaa1a7c0010d0a))) (q (q (w 0x18cc286832d0002 0x1a1c1a380530676 0xcb6008801b002e 0xcb433784ff069d) (w 0x5c008801b0d0e 0xd42196c7270f76 0x1e9a199caf50666 0x5bc27984ff1302)) (q (w 0xd3e1d589388677 0x4400d832d0d41 0xcec2c1432d802e 0x5bc28489808677) (w 0x13cc27f862c86ff 0x86c08f43858002 0x5bc29189d70f2a 0x3fc0b6411f82e2))))) (q (q (q (q (w 0x1f1408f84a50ee2 0x8243e4831f0c2e 0xe14342833b068e 0x5c00d80110f5e) (w 0x47e19687270f9a 0xc74231816909c9 0x71c08f87b706fe 0xe14342820902de)) (q (w 0x6c00887270f5e 0x6ac0f0411f802e 0x5a646e854d1712 0xadc1658a7d0ef5) (w 0x5b600b80110036 0x3fc37284a50ef5 0x23740b6825d01d6 0x47c337859b0daa))) (q (q (w 0xe143e486850676 0x6c3e687af0412 0x1c9c0b880170022 0x2874209411f865a) (w 0x6ae513891082db 0x137c2a3816f13b1 0xcee00b8a16863f 0xc7e0b781c7063d)) (q (w 0x8960e186270449 0x13aa1c2ca170f31 0x1e7219ec4ed067a 0xede131826107d2) (w 0x15c21dcc44b15d5 0x13d42a6859d0566 0xa141c242b38a46 0xcb213fc01704fe)))) (q (q (q (w 0xfe01f82d5076e 0xc7e279831f0c01 0x1afc3e6833502d1 0x1484272831d0cde) (w 0x5bc50685ad0f6e 0x233c36a827702e2 0x1f243d7859b0dae 0x4401f8561063e)) (q (w 0x1f321c2c0170036 0xfc3e483850b3a 0x93400086850f36 0x6c008803f063e) (w 0x443508561002e 0x1a1a01fc0170036 0x1eea18fc32d04c6 0x1b4c1308385823e))) (q (q (w 0x5c00d8011007e 0xede32b833c807f 0x13cc28089450f59 0x10bc14643bb8ac2) (w 0xdbc1ba837b0312 0xbfc20d83d1807e 0x35414643e1807e 0xdec56c82090916)) (q (w 0xf8401f836f06ea 0x148c472869087d3 0xf24279850d0cd6 0x394040835f06c6) (w 0xfa4479847b0d16 0x9340c4830105fe 0xdd41f084470cd2 0xd7e01f837b06de))))))) (q (q (q (q (q (q (w 0xd7a1f0c50d1289 0x1afa1afc6bf07a2 0x2b64342800109f6 0xdd41b7837b06be) (w 0x117c50b435f807e 0x212405985b287a3 0xfa633580b38a46 0x1b5c4678561128a)) (q (w 0x1a14215862107a2 0x1b4c1dd859b0002 0x82434582ff06be 0xdd41bd818915b2) (w 0xfa21f9c03f06de 0x233c1e883f30a1a 0x10ac2cd86210dae 0x4342868b0312))) (q (q (w 0x2b6417f82090776 0xfc1bd836f06ea 0x2ca1f4c35f0da6 0xf843d640b3919e) (w 0x111c2cd86d70166 0x434283e90836 0x158410483bb0d16 0xdec0c48ad905fe)) (q (w 0x1b4c01f836f06ea 0x11120c4c66906be 0x2e221afc8cd0d5a 0x5e434784f10dd6) (w 0x141c19a854d13e2 0x1b5446e86ad119a 0x1a2c2ce81891312 0xdbc1ba8ad90412)))) (q (q (q (w 0x24e20bcc03f06f6 0x114c13e828b034e 0x5e435f418988ce 0x123c25a41798d22) (w 0x12ac051420987b2 0xeee2c884268147 0x25121f0c19b035d 0x16b21f4c35d16be)) (q (w 0xfce31284150516 0x17dc2a981891419 0x1b5c46785230b3a 0x1b744d986d511ba) (w 0x34c542875c8313 0x5ec461878102a2 0x1bc49f82b7037a 0x218c43a87af0336))) (q (q (w 0x35c35041bd9106 0x98c39b8411818e 0x1fdc0de825f0fee 0x14c131873704be) (w 0x3ec08086a0837b 0x1fdc06d81bc8827 0x6f6131873704be 0x2f44103822b048d)) (q (w 0xf840a189f504de 0x1ebc06386a1127e 0x50e069825701b6 0x1bc115c0c70d41) (w 0x50e06b8143048f 0x218a123c183048d 0x12c421689010612 0x231c26b82470222))))) (q (q (q (q (w 0x13dc265859b0dae 0x60c43b841310f2 0xb540a18173030a 0x98c39b825f0fee) (w 0x2720a1c1bd00a6 0x1dc350409d88ca 0x165c4d641bd80de 0x91e2f782530b26)) (q (w 0x6fa129c4571171 0x212c4418335023a 0x1120dfc03d0996 0x12ea022c06500c2) (w 0x6143f543e188b6 0x2d1220bc261100e 0x12f20e2c1c512c6 0x186c339441d88ee))) (q (q (w 0x66c348441f92fa 0x6fc4304421819e 0x2334356865b12e6 0x1d2c35186ab116e) (w 0xeca0dfc4cb09ae 0xd7c36a44278ba2 0xc3421388b71312 0x9542158861060e)) (q (w 0x132c42588b10836 0x2cc36543078606 0x111c4fd88b9116e 0x11544538003060e) (w 0x2d8a059c7cd02fa 0x224422f859b1606 0xf402581bf0166 0xbb412d80c10d22)))) (q (q (q (w 0x1a43b68791114e 0x2274403818301c2 0x5cc20b82610fd6 0x3ac44180031172) (w 0x108412e40b390e6 0x1fac0be818308aa 0x21cc3e680b317c6 0x2cc13188208167)) (q (w 0x6fe0f581cc8167 0x736059825f05c1 0xf2438f807b0175 0x1b7c34d84b512f2) (w 0x20a40f281eb0b36 0x1b520f2c8610322 0x9d40c9859b061e 0x60422a825d114e))) (q (q (w 0x125c3e6897103ca 0x2ec38f41e590c2 0x12d44bc8ad10792 0x1b7c424869b0a46) (w 0x2274414859b0dae 0x7940168033030e 0xb6430849702e6 0x10bc016845f01e9)) (q (w 0x224400188b901b6 0x7fc01b8970805b 0x1932016c02d0067 0xb43c88941006e) (w 0xb42168032805b 0x734410888310e6 0xb63f580b30e8e 0x263a019c23f0361)))))) (q (q (q (q (q (w 0xc84228836707de 0x20fc3e088e68167 0x1ff419183170ff6 0x14ec285858c81eb) (w 0xdb41bb848a839b 0x20fc50f880683cb 0x2b820ffc45f068e 0xfb450242e1892a)) (q (w 0x1dc029430787ee 0xc3610a81d480ef 0x2812072c00d01c9 0x19621afc3eb07ea) (w 0x19c39543ed8446 0x196c2618355085a 0x166c51986df091a 0x1fcc3e0870b08de))) (q (q (w 0xf241fc83ff06be 0xc32033c1f9100a 0x9bc2c6858b03e2 0x403387f4861b) (w 0xadc18683f90546 0x1e6411f82f105e6 0x289c5c440678f9e 0x7e440287fd07ef)) (q (w 0x1441de80a887ff 0x12943ba8141027e 0x1e8413888ed091a 0xbbc10d8229047a) (w 0x1461e4879905e2 0x257a054cb510989 0x233c3f985af0856 0x244447686f707ba)))) (q (q (q (w 0x9dc38580a9091a 0xbbc028821b047a 0x1fd41ff82b705e2 0x200c405851d0002) (w 0x7e4402859d00ce 0x23bc3fd40518f9e 0xf241ee85230fe6 0x8f42b985710e16)) (q (w 0x3cc26e40678436 0x1fec223852101fe 0x9dc5068a1f0b5a 0x1e64216806705d6) (w 0x19e15b88030b3a 0xcbc3e0831d07d1 0x15cc553819509e2 0x202c2ce84c10792))) (q (q (w 0x20143fe8bc3091a 0x64c0b440a99006 0x10ac3e080f389e2 0x287c3fd84470152) (w 0x233c00087f5141a 0x1b744d986ad0dae 0x2f0c25086610c2a 0x1b5446e89990ffe)) (q (w 0x1ff42cd8bc70fde 0x167428e880b1006 0x1fea054c1f9100a 0x148429187f316e6) (w 0x86c38585710cb2 0x2a413b82eb004e 0x1dd4033872b01e2 0x17145e182b7094a))))) (q (q (q (q (w 0x1b7446788dd1366 0x1ff42cd86d70daa 0x200c0fc88050b3a 0x147400087f51016) (w 0x9e3e780510ba2 0x149c15381d90131 0x52c07c877480a3 0x19e3fa892301b2)) (q (w 0x2a622b840515dd 0x3c620284570489 0x17820a0c57f0371 0x1472032c06500c2) (w 0x200a0ecc2a307f2 0x1fd2122c7f30a0e 0x10b4153c7f70002 0xf7624a8806877b))) (q (q (w 0x101424a8aed0969 0x111c1e488070fee 0x20921f4c7f50ff2 0xfa2059ca650166) (w 0xf9412243e983b2 0xe542378a0506be 0x148426e424587d2 0x233c27988070bee)) (q (w 0x1fe418e84bb0d2a 0x14741fe870b02b2 0xf2423a87510a8a 0x1fe40fc8805088e) (w 0x91615183e9048a 0x91450283e70a39 0xd7a122c3950546 0x874546435f88de)))) (q (q (q (w 0x1c2c4f885290ae6 0xc1c401880b154a 0x11ec237835f0ea2 0x17dc0f18bb70ff2) (w 0x233c46e869b1366 0x1b5c36a86df0dba 0x201c2ce8a1f0b36 0x1ff43fb80010fea)) (q (w 0x1fbc0fc8805048a 0x87622383c90ffe 0x12c420084630705 0x15841b88377043a) (w 0x1ec2b48136848b 0x100c0298b7f085a 0xb5412287f90c7a 0x1fd410e85230ff6))) (q (q (w 0x9161b8856106ee 0x9141e488e5100d 0x88c464424589f6 0x1fec38585231566) (w 0x8741e4863d07f6 0x13ec10e842b076a 0xdac110860e8447 0x2bcc4878575004a)) (q (w 0x1ab44d980991566 0x1b5c36a86dd118e 0x1fec2cd84cb0a46 0x10ec1e487ff0fde) (w 0x9611187f309f6 0xf2418182910fed 0x166c36f865b0fe6 0x8863fa84fb0446)))))))) (q (q (q (q (q (q (q (w 0x48401180610b81 0x1e5c148800b06aa 0xef439587f70f82 0x233432d82210836) (w 0x133c2cd86d50dbe 0x1fbc11187f3004a 0x91427d821d0792 0x3545bf40258fea)) (q (w 0x943fc845f0ea2 0x2012012c7f5048a 0x5b2012c02503f2 0x126c5b2406192ca) (w 0x88603f805282db 0x171a122c0490bf1 0x3dc4884291899a 0x9a446788dd0b56))) (q (q (w 0x28cc50f86d70daa 0x24207bc59d0b36 0xa8c15e407580ea 0xd7e00087f68123) (w 0x2444b9851d0579 0x1472048c19b00de 0x1bc27981b7047e 0x211440242bd8336)) (q (w 0x160405d437183f2 0x64413b81eb05e6 0x7e4402851103fe 0x2ee440341eb868e) (w 0x6bc0f5850b1006 0xdc4385823d036e 0x117c0cd806f001a 0x166c36f869b0122)))) (q (q (q (w 0x1fdc0fc8805057a 0x19c59a8774835f 0x6bc474811101f2 0x117c2cd86df0d36) (w 0x1fdc0fc8001100a 0xaf4048806f001a 0x131c10e84c280cf 0x1fe41de81368123)) (q (w 0x1bc00682bd00ce 0x201c15b8a3280cf 0x18c08540f984ba 0x10a43ff87fd05f2) (w 0x1814466869b1522 0x1b8436a86df081a 0x9ac3fc859b1452 0x14a031c0ef0f32))) (q (q (w 0x90c05d410b80f6 0x6be06f86b2826f 0x3da0f5c50b0b0d 0x126c53741ff82aa) (w 0x12dc0b081fe843b 0x7fe2cd86df0d36 0x222c49c82830585 0x16742e389110406)) (q (w 0x166a141c62b0c8e 0x117c0ff42bd8312 0x5600a80e486e3 0x2c2072c97705d5) (w 0xe7419340b18b3a 0x17a45dd4035806a 0x231c48283090a46 0xac02586848613))))) (q (q (q (q (w 0xe9408943278182 0x40407d86848227 0xe0e578886686ef 0x79e13781e70ca9) (w 0x2dba1cec15b1685 0x233421484230b2a 0x5e434e43a58d5a 0xfe01f87c487d3)) (q (w 0xfee22a89670c69 0x167a0ddc1bb0e69 0x7021ffc407089e 0x9a405e41c1819e) (w 0x106459f88e6817b 0x100e131879c8803 0x2c2fb838716a9 0x1b7c32d86d7119e))) (q (q (w 0x80c488400b8b36 0xdfc01f4407917e 0x105e30b803e86ff 0x6ba0d9c1b3007d) (w 0x36c0e041af81c2 0x108614e84a28383 0x2fa156c5d10559 0x10ac48b40bf820e)) (q (w 0x21e1638086820f 0x28d2163c2c907f5 0x14042cd43fb8b9a 0xc360f3830c886b) (w 0x1cc205ec5150179 0x155c1d744398a2e 0x2ae27e80aa875f 0x622038c42f00e1)))) (q (q (q (w 0x15ac19241898a02 0xa0e55b8282864b 0x229215dc2bb0fe5 0x1afa21dc85f09fe) (w 0x31c06b81850f7a 0xaec27f87fd0c82 0x3ac532443d89e6 0x22c4028405130a)) (q (w 0x662220c775100e 0x66652e829700e6 0x97c21e82630561 0x1e1c27b8784852f) (w 0x229427b889a887b 0x110c12482ec8887 0xa6c3d1832f087a 0x14c14b8b9b080a))) (q (q (w 0xc02124c0010116 0x35c06381850f7a 0x1ef43d183e8888b 0x35c0638185088a) (w 0x13cc5cd82490882 0x98c16a832d04be 0x9260008053052e 0x1d1c4ff81990e41)) (q (w 0x13cc387804304ee 0x98c16a832d00a6 0x9243a283c116fe 0x10140458263052e) (w 0x24420ccc0530002 0x14842a585f711be 0x11942528b93176a 0x141439087230e66)))))) (q (q (q (q (q (w 0x16c2e8823f14ee 0x1c9c000894b0e76 0x1cca02dc08b0e8a 0x10c27f85d11492) (w 0x1e844b382110e7a 0x6c412b872716ba 0x16c5ae81850f42 0x427987270e5a)) (q (w 0x95a02dc19900a6 0x2d743d081b1152a 0x846029818509e6 0x2774154822d05b9) (w 0x167438782af04ee 0x4279808b103e 0x6cc1084249830a 0x14c00084f30492))) (q (q (w 0x13dc3b142498332 0x110a14bc29f0ec2 0x413b829714d2 0x28c453e42978116) (w 0x10f415b84a501de 0x110c14d8a77084e 0x13cc04581b3052e 0x16c124800100a6)) (q (w 0x66400082490256 0x6cc10882ec80b7 0x4279805b1042 0x29ac02dc19900a6) (w 0x2e4c290802e8423 0x8fc13587330e42 0x10c2ce84ff0ba2 0x9c13087450e7a)))) (q (q (q (w 0x6cc02d84050116 0x844029800109e6 0xbe0cc805b1496 0xc841ab88250221) (w 0x59c4068919041e 0xabc40b856109fe 0x427984b10256 0x6643ce802f00a6)) (q (w 0x14c156829a80b7 0x2b7c55041678c82 0xfd422a81998302 0x8fc17882f3061a) (w 0x14c27981b30ba2 0x2ca107c16502ce 0x83c15680810862 0xbc02d81b302ce))) (q (q (w 0x13cc045840f00a6 0x13ec452402f8002 0x1924488405b916a 0x59e24e82348167) (w 0x17da009c01307d1 0x167420a83f308d2 0x83e30e868906d6 0x12740ae863f0829)) (q (w 0x1b5c467859d0942 0x219a108c6d511ba 0xbc40842358116 0x16744e74249901e) (w 0x15941d48438852f 0x244425a89cd0406 0xc43442a99466 0xeac16942af8116))))) (q (q (q (q (w 0xea41d3891085a7 0xc360c389c285bb 0xc864a68a9f03a9 0xf7c0a784970f3d) (w 0xe9e237863c86af 0x6145ae87a10361 0x5342ee82ea8757 0x28642bb8b6a87e7)) (q (w 0xbc438e878f08d6 0x1c1411f815f029a 0x1a2a1fac2c9032e 0x25cc0398b6b0182) (w 0x1254372885f0a1e 0x3ac11f88a51102 0xb542b08abb04ba 0x105617885d1111e))) (q (q (w 0x110a0bfc07902fd 0x1dac402829f0e1e 0x207c22c826100a6 0x101424a826315de) (w 0x22e4000802f111e 0xfcc1fa8976884f 0x1c743e4824300a6 0x1dac0b0881f02be)) (q (w 0xbc447842702aa 0x174c00287e882bf 0x55440f876b02be 0x223c3e4842702c2) (w 0x16c000415f805e 0x6143de868a82c3 0x97c40280d7018e 0x427984430fd2)))) (q (q (q (w 0x1e3a1f9c15f0e8a 0x143b588371796 0x207c3f487c9047e 0x1254202816107e6) (w 0x586017888f1172 0x6e442f81bf06c1 0x1ec1e4834d026e 0x56434a871d176e)) (q (w 0xcbc33e8aef120a 0x427984051382 0x174c11f88b9092a 0x1d140b085d70fd2) (w 0x223c3b5845902be 0x241433e43f3805e 0x10143b583f30cfe 0x1a2a1f9c02f111e))) (q (q (w 0x34406283bf026a 0x174c11f800109e6 0xbc0b085d70fd2 0x4d61f9815f0e8a) (w 0x10a20afc1870371 0x23345bb830f0dd6 0x2c840b0c335092a 0x21c409a8880861f)) (q (w 0xf821f9c0db077f 0x124c247836b145a 0x28dc0ae43e1977a 0xfd646788c70a62) (w 0x12dc50f812301ed 0x1a6c4ab844b087e 0x101a091c4950dbe 0x14742cd4427892a))))))) (q (q (q (q (q (q (w 0x110622f8922887f 0x198436a86150749 0x1ffc0058557162e 0x102c0fc88050fde) (w 0x13fc2ca833509d6 0x1941a98354888b 0x157435d86bd0c3e 0xd54011805e80cb)) (q (w 0x111403283a90666 0x103420587ef0ffe 0xcd427784eb0402 0x201202fc4ff0b2a) (w 0x19607581f901f2 0x155c4ed86291609 0x164419a84ff0016 0x2ba207cc40d0816))) (q (q (w 0x139c595420180f2 0xa3a16cc49505b2 0x1294468428f8ba2 0xf2c25c433381de) (w 0x54416c880686a7 0xa9c01781350ff2 0x103c3fe87f703f2 0xea62b0843e82a3)) (q (w 0x103c3fe84fb054d 0x6fc062803a854f 0x26c05d81b906f2 0x2041fe89cb0482) (w 0x201c16c87f68177 0x1fe405d870b02c6 0x7e43e788051736 0x200c1af84f30546)))) (q (q (q (w 0x5443ba87fd054e 0x54629e81ea8177 0x1c2a05dc0bb16fd 0x1fcc183872b07da) (w 0x2441118025077a 0x20143fb847b098a 0x2aa012c7f503f2 0xe3c36a82110572)) (q (w 0x10ac04840ab962e 0x9441c80ab0fe6 0x7e440287f70fde 0x12345a540258fea) (w 0x20142ce87fd004a 0x7e42ea851d1006 0x23ac21f402585aa 0x1fe2048c80b169a))) (q (q (w 0x20143fb8091004a 0x7140c8402583f2 0x23bc06486d30f7a 0x14c06c850f0f46) (w 0x2dfc1fc80bb0fea 0x3e2048c59b0546 0x22ec2ca805f1552 0x17e3f787ff0dca)) (q (w 0x4841aa804114cd 0x1cac1de84c10792 0x186432784470b12 0x9e4315861d0d02) (w 0x2c02f848d093a 0x1ffc3f982a30f82 0x20142b082d50fde 0x156405d87f703f2))))) (q (q (q (q (w 0x248a020c7fd0aae 0x98c24a872b073a 0x7e4402859d0fee 0x248c5bf405f8176) (w 0xb542c440ab8176 0x3d4083804081f3 0x1b7c32d86ad119a 0x3e4395842d0836)) (q (w 0x111c3fb86d511ba 0x233c05582850d02 0x17c3fc80910dae 0x1fd40fc8805004a) (w 0x3b43f940418176 0x13041e483f903b2 0x106c181804111b2 0x111c07c872b085a))) (q (q (w 0x29cc05582850d02 0x1b7c46788dd0cb6 0x1fe404886d70daa 0x20143fb802500be) (w 0x201c05d87f503f2 0x2c5c510868e804b 0x12d41c385aa8083 0x52c491405f88b6)) (q (w 0x125c5b184b70e56 0x117c04487f48123 0x2260fc880508ae 0x19c03a80c50da5) (w 0x428e87cf047e 0x52c38587510122 0x12d425b83c9029e 0x125c01287ed0112)))) (q (q (q (w 0x65c1d180ac80cf 0xb3c55680b90336 0x15841e480af00fe 0x25cc02581ae80eb) (w 0xa4c4bb8321032e 0xc74550845505d6 0x1d438580630a8a 0x1fbc3ff8799047e)) (q (w 0x1fcc09780250fda 0x1ff439580ef0dca 0x9dc50687fa80c7 0x1fc1978aa302a6) (w 0x164446783a5047a 0x1b5c36a861b0e16 0x10fc1f083571452 0x1ffc03188030a3a))) (q (q (w 0x12c401287ed0fde 0x1fd405b8a9100a6 0x53425c83c901e2 0x1ff407786e50fe6) (w 0x2d8c22f8751092e 0x7e440280670e56 0x1014059880680c7 0x7e440280710fea)) (q (w 0x19e3fe87cf0a8a 0x1d61fe807f02a5 0x232c2738b4d100d 0x166c3f980670e56) (w 0x233446e8957162e 0x201403186930d2e 0x1fdc3fe849703f2 0x1b4c4a087ce80c7)))))) (q (q (q (q (q (w 0x33401287ed0042 0x117c22b87f50ea2 0x201a03fc1f9100a 0xdac21185911762) (w 0x51c03f85e705f2 0x1ff43f787ff028a 0x116c36a88dd119a 0x115c491872b0896)) (q (w 0x201422f80630eea 0x48a03fc3dd03f2 0x17c2d7828302ce 0x1fbc3ff82dd0b3a) (w 0x233c03180250ffa 0x1b5446e88cd0dae 0x1a6c25a81f9100a 0x1fc1ee88070dbe))) (q (q (w 0x1e40af407f8fee 0x2374033872a8113 0x264c3738155119a 0x25dc3a8845f0b5e) (w 0x2a7c08d833704ee 0x1b4c08187050642 0x8fc3fb84950112 0x1e641d488030b3a)) (q (w 0x13cc58b87f30596 0x166c3e789410a8a 0x1ff403f81f9100a 0x943f680630eea) (w 0x9c4034063900e 0x943f684f30fee 0x16541b4806480cf 0x19c25288bb0dca)))) (q (q (q (w 0x1ab446687c1100e 0x1fcc3fe8b170daa 0x1dd403187f90fee 0x9c3e783490a1e) (w 0x943f687f7100e 0x10a2032c0630ff2 0x202c079406781de 0x166c36a86ad100e)) (q (w 0x20143fe87f70f82 0x1fb403187f9040a 0x19428e8803004a 0x19428e835e80ff) (w 0x10ac1da874a8123 0x81440287fd0996 0x18f43fd80250fda 0x1fe404887f500fe))) (q (q (w 0x2ae032880300c6 0x201c01381891691 0x166c055847b0ea2 0x81440287ef0ffe) (w 0x943f680630ff2 0x1fc032851d1006 0x1f3c3fb80910fea 0x7d417281cc804b)) (q (w 0x2a840cc80350726 0x9e11f853d0302 0x89201ac1f30741 0x18e2b7857303ba) (w 0x26c05c823d0fb5 0xf2406380d70d42 0x290c4b3406580fa 0x196032878080ff))))) (q (q (q (q (w 0x1e0406b834b0455 0x24403284328123 0x5640a587370e2a 0x12dc25a881102aa) (w 0x1164207869b160e 0xbaa032c8750eba 0x1734074407f80fe 0x17ca048c7af0542)) (q (w 0x2ae14e823f157e 0x21dc04e80db10c5 0x1d3442880ab0a16 0x1d74178819d042a) (w 0x1ebc493829f12ce 0x27611f809107e6 0x9dc50f84f710f1 0x70c31c82648157))) (q (q (w 0x78c13e8203015b 0x24945958993133a 0x220c2ce887b0296 0x2be461878108ae) (w 0xa405780d30eb9 0x204287896b0156 0x9343d78ba310a2 0x220c11f810905aa)) (q (w 0xfcc06d886308ae 0x2742e888750122 0x142c0de81b88053 0xa443b80c7030a) (w 0x25b40294029847e 0x2ae4b38024813b 0x92057c3f906f9 0xe2433c40b78542)))) (q (q (q (w 0x11bc1f58ad88177 0x3b620e84c3098e 0x1052078c0cf1591 0x1f242108455047e) (w 0x22d402d81a881eb 0x9742358a0f01ea 0x38c21088b908aa 0x3d600188a50f92)) (q (w 0xc07a819b01e1 0x3d6001823481e3 0x265207cc30513e1 0x2414144867d0b22) (w 0x41e22b84bb0d2a 0x22da074c2a101d1 0x161208dc769027a 0x2a2097c58d0a56))) (q (q (w 0x22c43740a9892a 0xd041ae41458006 0x57e04084d082a7 0x14340b3ca950755) (w 0x64601f87e70e1e 0x67643f800110dd 0x150c3b4800500a5 0x22d4446803f0ba6)) (q (w 0x6be45b887f028a 0x298c4b389ed0fcd 0xfc43f81450ba6 0x27b45448aa2837f) (w 0x298c4b3825713ee 0x64443f81450ba6 0x26f445a41c5807e 0x1d0c43f8145092e))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c0ce80e10ed2 0x64414d859b0dbe 0x35c1f4419190ba 0x7140c8810101f6) (w 0x223442e81af004a 0x46e062811a8323 0x1bbc08d855507d1 0x22344a08b5b129e)) (q (w 0x6fc0128145116a 0x27c43780010536 0x46e02980ff10fe 0x920cec1451169) (w 0x26fc12b41af84c2 0x1c14130802512ce 0xb2c01f825d0fce 0x6fe3c6811b0e86))) (q (q (w 0x21bc0e2c29b0001 0xfc09c80e309a2 0x1d0c0d787e7039b 0x414081887f07d2) (w 0x46e3c6811b037e 0x4fe09f83c50275 0x46e42e81910235 0x21fc017809f10dd)) (q (w 0x1a9c0478390813f 0x179423380bb0a5e 0x188c0f7814706d6 0x233c1fa88cd0c4a) (w 0x1b7c1d782bf0582 0x132c51986d70daa 0xa6c2ce84a50b36 0x13443c688b71132)))) (q (q (q (w 0xfa409c803d1282 0x22d442188a9007e 0x3ac06088a30e86 0xfa2047c0e10ed2) (w 0x23c12e819b019e 0xbc437842108aa 0x21fc04f8205007e 0x3c0e6887e811f)) (q (w 0x14c1308025011e 0x217408d809f0e86 0x8040bf8548801f 0x8fc28786750112) (w 0x23e1fc85d100a6 0x27e3a388cf02b9 0x1f6209cc39f0a91 0x92a0a3c7db005e))) (q (q (w 0xdb4006850f00f2 0xbc39b400d8636 0x340a341918e6a 0x11dc147400d87f2) (w 0x23a006c00d037f 0x21ca047c2050856 0x15220e6c883005e 0x143c5c9817f0112)) (q (w 0x51c2e88205047e 0x36007800d011e 0x2263d5802f0f5d 0x23e3ae802f0eb5) (w 0x5fe56c802f0735 0x136026804b04b9 0x10842a4831d015d 0x174411f8b93040a))))) (q (q (q (q (w 0xc743e940af8856 0x27c35741d98856 0x7640f6873b024a 0x9843a287210512) (w 0xfe410280af004a 0x143c0d98005055a 0x2e4c2908bb50a96 0x162e88053047e)) (q (w 0x98401281b313f5 0x143c15680050322 0x6ca002c00f00a6 0x2be3ca809f8a1e) (w 0x49643c802f10d1 0x1540258973028d 0x174409481ae80ab 0x1541b780fb0322))) (q (q (w 0x1560df8089037e 0x8fc382855f1769 0x1540a3836d0ba2 0x3c0068005037e) (w 0x361308732800b 0x3c2e88129004a 0x1f5a02ac0050f4e 0x444064866f00de)) (q (w 0x1c4404b80eb1422 0x111c233860905ee 0x129445f88e10dfa 0xb2c0eb877d10c2) (w 0x216441182b708aa 0x103c47e820510be 0x9dc13587590962 0x2262e887a7134a)))) (q (q (q (w 0x154044896d0fad 0x1400785d110a2 0x213c017885080ab 0x662002c00500aa) (w 0x19042c68aa10726 0x217c029806109e6 0xbcc13b82a503e2 0x1d6422c840f0476)) (q (w 0x22422a809c8113 0x1c1402940898f4e 0x51e1448060812f 0xaec33e89a90279) (w 0x214400084051652 0x2242e6885f10c2 0x31433740898eb2 0x13cc59482e701a2))) (q (q (w 0xffa0ccc8510002 0x12dc02f82a90262 0x167424d8a331116 0x1b7c34d86d511ba) (w 0x1b5c46785f703c6 0x277a098c4570b36 0x1e9c42980890332 0xbe2044c005001e)) (q (w 0x230c2148425081a 0x13a407f802110a2 0x25da0ccc85901d6 0x23343ac81990e0a) (w 0x1b5422d845f0896 0x21843d3859b143e 0x13a4190419984ee 0x117c3ac8293061a)))))) (q (q (q (q (q (w 0x36404a41af8f4e 0x4ec053807b026e 0x1df44bb8271027e 0x4cc29d87050642) (w 0x10a42c3815101d6 0x2edc2a584e70792 0x237434d8b4d117e 0xb8437386ef119a)) (q (w 0x13cc32081af0b5e 0x9dc42884950332 0x167411f885705d6 0x1e9c4dd885f10c2) (w 0x29e5e0893880f7 0x255c2cd8a9f0c81 0x1df424d85c70df2 0x1ec15b84550596))) (q (q (w 0x217c3eb88610b3a 0x3c044884f1376 0x1ee00288530f4e 0x984044c0e10049) (w 0x115c22f884f0eb2 0x53415b859d133a 0x2184165877d0936 0x9844db80248267)) (q (w 0xb24099885f0b9a 0x92099c7a7058a 0x9843eb8151817e 0x1ec00641998e66) (w 0x6be11f82ea801b 0x214c09987d7053e 0x7fc38786408267 0x94170849504ee)))) (q (q (q (w 0x21843eb8851037f 0x4cc3ac815508be 0x66442f800d004a 0x2164429807b0e66) (w 0x14a006c005001e 0x267413b82b7035e 0x1ee0aa859d1326 0xeda099c1670e1d)) (q (w 0x273457281678d5a 0x1a9c145827d0daa 0x13dc0f48a1f0b36 0x20ac43c88770996) (w 0x126424884950b3a 0x554287809f0266 0x1ec4e3849510f6 0x1ee012800d001e))) (q (q (w 0x230c4dc829f0eb9 0x3c24a89c7047e 0x6be14f89b88333 0x1d943b084f703fd) (w 0x80c05e41d78ec6 0x2b8c47a88d3133a 0x3da05ec59d029a 0x75c0d7843d0f12)) (q (w 0x8fc287809f0266 0x27e16a80bd004a 0x3de0d78a2f0461 0x2b9c3a782cb053e) (w 0x2f43b981d7804a 0xb2c07b40bd85aa 0x66404f80bc81ef 0x94006800f00f6))))) (q (q (q (q (w 0x3da04fc9c500f7 0x27c070829f0f56 0x1ec22b8025001e 0x6bc50b875a813f) (w 0x117c04f823f1282 0x3c012807b08ae 0x2f638787d8813f 0xfd415f82c11271)) (q (w 0x13dc1d786d71466 0x219c43484cb0706 0x209c43580ef017a 0x38443140bd8936) (w 0x38414f877f017a 0x3de0398396817b 0x2f43ad83d10e9e 0x115c22f844b013e))) (q (q (w 0x34007807b08b6 0x3c43f4407b804a 0x1ec04fc881077e 0xfcc3a2407b804a) (w 0x1cd40008736817b 0x386012872101c2 0x3841e0870f0e51 0x3860128721053e)) (q (w 0xaa2078c4950e6d 0x237434d85f700be 0x1b5436f8123119e 0x166c145827d0dae) (w 0x48e22f859d143e 0x1c9c28481330e51 0x48c39b4199804a 0x38407881990782)))) (q (q (q (w 0x38600382d50e7e 0x2b2078c0d311f5 0x9a428b820303c6 0x267447a88d31326) (w 0x1102056c59d05aa 0x3c4056819988ae 0x9407088c312f6 0x117c069875a81e3)) (q (w 0x287a0d7c02508ae 0x157a0ecca3308fa 0x13cc2c38217078e 0x4dc05c803503b2) (w 0x43c47d824307fa 0x6bc05680d701a6 0x38446180f1085e 0x1f403f40b9804a))) (q (q (w 0x259a03ec24307fa 0xb2c12e8171012e 0x564384407f804a 0x1fc175823f03ae) (w 0x1f4056800f0596 0x9740b881990252 0x3c07080b90596 0x67a03ec00d004a)) (q (w 0x1f424684950052 0x3401280e10172 0x259c175407d801e 0x105c3a6819704b2) (w 0x38403e8053047e 0x34007807b017a 0x25cc3ee407b804a 0x1f606086d10096))))))) (q (q (q (q (q (q (w 0x1f203fc25b13ee 0x1d7c534886501c6 0x21d403f8277053e 0x1f7203ec02504b6) (w 0x1fe3d989670e0a 0x33c36880f70fb9 0x1f7409985f4812f 0x25c432800109e6)) (q (w 0x1fc4fb87b310ea 0x3c03d888f00fa 0x1ee012800d000a 0x5c44b381970fd5) (w 0x143c0c1803280fb 0x235a034c0690fd6 0x230c3c886a90296 0x974075888300d2))) (q (q (w 0x22e43b6845508be 0xa7c14e807d0f9a 0x95a034c89104ee 0x4cc3f5407d805a) (w 0x1fe27987cd05da 0x1fc04bc0011105 0x14006806900fa 0x1a6012807b001e)) (q (w 0x2fc15083fb031d 0x3c01280690b9a 0x1ee1d9805280d3 0x21d203ec2af10f1) (w 0x173403d407f862a 0x2bc4dd800e80f7 0x2eba006c00d001e 0x190c16140ad88b6)))) (q (q (q (w 0x61c02940af8386 0x2fe04588748173 0x3863ad808b0eb9 0x2c2078c2cb140d) (w 0xeb421c40f782b2 0x22c5ad8134821f 0x4de24786f28253 0x2192053c9d3014d)) (q (w 0x6400940bf817e 0x22c4084013803a 0x140c184401d901e 0x4e1f780128297) (w 0x2ca0c1c61d0db1 0x19c4059c8cd11ba 0x22c4f58134830f 0x66614f8024831f))) (q (q (w 0x48629185290241 0x287a0cfc9f70049 0xe92098c4570262 0x124c1a941af866a) (w 0x34e06980248387 0x75e456800310d5 0x22c43484fb02d5 0xa14547416b8006)) (q (w 0x920ecc5a10bbe 0x95c012417d82fa 0x78e14e802483bb 0x9206dc0db0049) (w 0x31c01240cb8196 0x33e0678024818f 0x9206bc0d70049 0x93415a40e381c6))))) (q (q (q (q (w 0x6160c2802483d3 0x920c6c24d0319 0xaac01241eb84aa 0x37606e802483db) (w 0x920f8c9910049 0xe6401241f3956a 0x7fe1e6802483f3 0x92100ca930049)) (q (w 0x27ec01242118e1e 0x85e2f68024842b 0x92111c24d16fd 0x62c01242258a6e) (w 0x8ae19d80248317 0x9211ac2c70049 0x93400a41c18382 0x8ee1f98024802b))) (q (q (w 0x92032c0650049 0x2f401241338266 0x3a60748024817b 0x92048c0910049) (w 0xa401242418822 0x27e04f80248053 0x8e2012c15f0049 0x4ce099821109e6)) (q (w 0x21dc14d8115052d 0x45643f87af0266 0x21e4265854d0679 0x52c35686610cae) (w 0x166c36b86d50aa6 0x84443b829b0a46 0x113c230808f0332 0x21fc2ce811508ca)))) (q (q (q (w 0x1ebc43d8215039a 0x8141df88631056 0x69c053411580a6 0x16742918553173e) (w 0x1b5446e86d7119e 0x182053c6dd1366 0x2694047827708ca 0x29c43f85d104d6)) (q (w 0x21ec2cd86d70de2 0xefc431882b0f5e 0x12030c1cd040a 0x18603085050a02) (w 0xab44b6802708a9 0x21e2013c0530ba2 0x13cc013887f09f6 0x29e08a81f70f5e))) (q (q (w 0x16544f980c5011d 0x974350819309da 0x15345c482b7127e 0x8141df841310f2) (w 0x24140e681f700a6 0x1b5446e86ad0dae 0x18443b80a70b36 0x51a099c863022a)) (q (w 0x344047814788ca 0x8141df81f70266 0x4540308877014e 0x142c01340a790c6) (w 0x18443b80a710fe 0x4540fb80530f5e 0x41408186a0804f 0xadc566888280c3)))))) (q (q (q (q (q (w 0x8fc21682f101da 0x1744013805303ee 0x29e43f82051102 0x15405384ff10f1) (w 0x21fc3d78215004e 0x21d406c802680ab 0x3240de87da814f 0x10b405384130222)) (q (w 0x1dfa053c875004e 0x4a076c0030116 0x9843a2401387ca 0x4ce1308720822b) (w 0x52e2e8823f1725 0x21ca0afc00f1039 0x219c21a86d502d6 0x2dc108849710de))) (q (q (w 0x814432416b90c6 0x30406183368333 0x7fc4a0819f07d2 0x6640b5877f016e) (w 0x4d2061c1510f56 0xa2452841358116 0x1f6c014887e82a3 0x14ec28484dc8053)) (q (w 0x614270416b8632 0x9c43a41998a1a 0xd9a0dec40f08ae 0x2042052c509014a) (w 0x56408341ff814e 0x8e606b8412820f 0x44421980250fb5 0x9c3d7824100d6)))) (q (q (q (w 0x8e40a1881101b6 0x17dc35c85ae8473 0x21fc04888810b3a 0x124425d83df07ae) (w 0x19422c81590932 0x21d4415887b0eba 0x1b7c34d86d7119e 0x2c5c27d80688123)) (q (w 0x21e444180910b36 0x9c43184cf01a6 0x1c5406d81431022 0x1c402940918472) (w 0x122c29c828080e3 0xa2439786a48473 0x2f14099811504c2 0xf24038890d0a42))) (q (q (w 0x20c18e83fd07f2 0xf9c11c84730056 0xd741ca83f907fa 0x1424038831d06c6) (w 0x7941a24083888e 0x45625880830006 0x45608a807103ed 0x454099c0711789)) (q (w 0xfe458884c6822b 0x4541308bd30ba2 0x1c400a808300e2 0x54a00ac31d0836) (w 0xa3200cc01907ce 0x11d400c8071019a 0x142400a85fb0906 0xac0524083863a))))) (q (q (q (q (w 0x542fd84750106 0xae0448015863a 0xd7420d83f90471 0xdfc180836f06ea) (w 0xc7400a80cf0a12 0xfc414c402b8056 0x85c18e802b0032 0x6da00cc509002a)) (q (w 0x16402981990afe 0x85c1bd8299009e 0x5400c80cf06fe 0xd8a015c31d0a12) (w 0x641bd802b04e6 0x54067837f042e 0x14a00ac31d0a12 0x11541784019830a))) (q (q (w 0x15ec130825f0e5a 0x2a84038837f0afe 0x13740298185063a 0x1382015c31d0a12) (w 0xd6c284802b0282 0xae00a831d00a6 0x13e00a842b0265 0xc74027818509c5)) (q (w 0x5421587dd0a12 0x16604f881e809f 0x1c82041c20100a5 0x1cba052c7450162) (w 0xf0c13080a5016a 0x7dc24a8359068a 0x23ec13080a48163 0x1d40d1825d02f6)))) (q (q (q (w 0xd424a80b106c2 0x1c406080cd03ee 0xb429c80150056 0x14f40c6804f081e) (w 0x260401b831d09ba 0x1c4146837f0a12 0x562848981006e 0x1c411189730e59)) (q (w 0x540cd807304c2 0x137401b853d031a 0x64284831d1302 0xae1088052802b) (w 0x142418e801509c5 0xd611f8052802b 0x14a01bc23504b9 0x8f4029404f80f2))) (q (q (w 0x1ab44f2842280e7 0x124c2a78339119a 0x1e624a812280eb 0x19c198820f11e1) (w 0x268425282c1057e 0x29653e81ef13c6 0x14a058c49b0fc9 0x1a043a340b58452)) (q (w 0x115c5ad894f0dde 0x45609a802f0e72 0x66c0d881e704b9 0x9dc08a87350382) (w 0x1c9c10881850a16 0x18640ef411584be 0x114c25086ad0c56 0x287c519800b0daa)))))))) (q (q (q (q (q (q (w 0x143c3998335166e 0x1d1c15b81e70362 0xf40cd872104ba 0x1c0e0808903d6) (w 0x1cec39e873f0e4e 0x439a80030e8a 0x97c02981150782 0x4ce13b872d0e6e)) (q (w 0xadc0bd8a3b0e45 0x7040cd874704ba 0x1d1409981dd02fa 0xf0400087350006) (w 0x14c3938737022a 0x208ac72d04be 0x4ce39681430782 0x166a0a0c0030285))) (q (q (w 0x54e37c89570782 0x1d140c6c74714e6 0x40c39187370282 0x4cc39a80e30d82) (w 0x66608a872d04be 0x664082818d0e45 0x1cd40a087450e6e 0x41608a872d0266)) (q (w 0x12e0cd804b0369 0x12c360803909c5 0x4140c2850b0182 0x1cb412f8053022a) (w 0x1cd400081428073 0x12e39680390086 0x18ac4d18bc91711 0x127425088cf11ba)))) (q (q (q (w 0x6a436b86d5178e 0x3062a6859d0b36 0xc3a2873d0e8e 0x1d0c021804b0e6e) (w 0x1cb439f80070072 0x155c25081c88097 0x41646e88cd05ba 0x14a08ac0030e6d)) (q (w 0x4540dd41338302 0x1d1c0a98a7c822b 0x1c8c15b87370e8a 0x4ba0a0c1150596) (w 0x8c429e80530a16 0xfda097c7270ba2 0x1cf409787430086 0x115408a87450282))) (q (q (w 0xadc16482c50e4e 0x10c563412f8e8e 0x54e3a387450e72 0x5439984ff158d) (w 0x1cf4097873902a6 0x1c8c3a382b70282 0x4be08a87450596 0x25dc0fa80930dfd)) (q (w 0x26743908181029e 0x8c429e86e900a6 0x115c24d859d0e4e 0x10c09840938e6a) (w 0x8d40498735000e 0x1c8c08a8745025e 0x1c9c22a87470596 0x24e15b82c9058a))))) (q (q (q (q (w 0x4bc04981910e71 0x1ce41e081308127 0x4bc39a80930322 0x1d1c39181150e8a) (w 0x12c049c0070596 0x4be5e08622822b 0x506439808b1105 0x4ea0a7c1590d49)) (q (w 0x1c5209dc13f14fe 0xa209fc7130116 0xa604888770a02 0x1d720a9c0db10c5) (w 0x1940a9415981a6 0x166c36f84b101a6 0xc4450041538052 0x218c01e84590812))) (q (q (w 0x241443d80db0482 0x21dc014859b0dae 0x220c0a984990122 0x14a014c0a702b2) (w 0x13fc35f41538372 0x5f60be805282b3 0x1db20c0c06f00a5 0x636430871f108a)) (q (w 0x28ca074c5cd01d1 0xd1c0344199892a 0x1b5435680f28373 0x3ce2a6859b066a) (w 0x21bc439893102ca 0x81410a812d0476 0x7e4084811f01b6 0x20ddc029005e)))) (q (q (q (w 0x6e401481c989f6 0x10d40c4887283cb 0x21ac06188670476 0x940dc81e51246) (w 0x47c06d800700a6 0x3a411d40c38212 0xc4c24a89370246 0x1c16a84ff10e6)) (q (w 0x21ac4918109023e 0x36c43280c31262 0x2074c0290376 0x6144a9411f84ea) (w 0x5943208b2900de 0xa4337800109e6 0x3a406180c701ae 0x23601480e9011a))) (q (q (w 0x2344a981851125 0x564029816500de 0x31c06b83470a0a 0x94449406f89e6) (w 0x46c280805302ca 0xa4017808d007e 0x1584034402580de 0xa4000806f004a)) (q (w 0x940468868804b 0x117c2d9402581b6 0x6d402940298512 0x1be0508362807f) (w 0x1cd2046c26915a5 0x52438140c3805e 0xbc3bf40e982ae 0x5243bd411b8f02)))))) (q (q (q (w 0x48e06b80c7003e 0x10b404781490235 0x1ac074808e8237 0x36c091821f0222) (w 0xbc38940e98236 0x23c0ab811b8e2a 0x82a035c06b01b6 0x250c0294123880a)) (q (w 0x23c0ab811b0136 0x4b41a1806b01b6 0x1ae07480ff0146 0x1ac0fc802f0481) (w 0x48c11d406b81a6 0x36c43280bf10ea 0x1ac44880d30ebe 0x26e0c3812880d7))) (q (q (w 0x1d740008405092a 0x8ec06987631246 0x34c06d876d01c2 0x12a035c06b02b6) (w 0xb5403580a384c6 0x3a60cd805280d7 0x77208dc38d00a5 0x6cc343412382fa)) (q (w 0x100a096c05304c6 0x12c405287710692 0x233436b88cf081e 0x14142cd86d511ba) (w 0xbd43338053070a 0xc345866b0702 0x1a8418b83230cde 0x52c3e905fe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,16980287575),(2,123708011053128),(3,548888),(4,106115489062961),(5,4686036001855420047430),(6,139101173841992),(7,131954348261448),(9,1080987620258488521),(10,132506520821961),(12,15369281588),(14,139102449565760),(15,702641815212294172),(18,12953264180),(19,123709286785110),(20,14020088505352818434077),(21,15369470004),(22,11073994836),(23,15100207189),(24,109964048269365),(25,8892375584755768672420),(26,16174817457),(27,8449478071757395116084),(28,132504037294104),(29,108312969494662),(31,127554490237064),(32,463918595878494230),(33,131951596740632),(34,8376892688969767052955846304800777),(37,12886147096),(38,12751806599),(39,13490004101),(40,111234310058345647269781549),(41,168),(42,123708011053142),(43,279807698175895012607363776544),(44,138546787123252),(45,138554572243049),(46,13577884560991651110985),(47,114860939934234693262360653),(48,87421308928086),(49,61146779990770191806619569453269368848),(50,129665558997627225554722868),(51,12617996332615759814681),(52,106110388863028),(53,4362502177),(54,487305287043602413890328299680920874065986),(55,8892303531561723658376),(56,125908377215129),(57,12953460881),(58,124825760307802113252712527),(59,10268778629),(60,21104029996760719920021728880931274781),(61,1139543209829449916),(62,2072678),(63,16980377696),(65,132506520682548),(66,16175145189),(67,1139516821147476115),(68,14295474228),(69,16979255381),(70,1720444884026368059),(71,123709286481948),(72,125904349741108),(73,106115691118616),(75,8456568917),(76,13134590746619634556964),(77,2576175536411686719974072438661202),(78,140753663172798),(79,138551418126388),(80,16175145161),(81,12886147137),(82,557137400542367962329009651839),(83,106113140523094),(84,4686035998007800537120),(85,869298643609600052),(86,2576175538225075449395465035399212),(87,32038895686787773401235486),(88,1720444883153936415),(89,1022576860456655824562393112658),(90,12953460911),(91,139101174472756),(92,15369281669),(93,1711436586065436741),(94,138546787024920),(95,139103255036000),(96,2576175538829649071197918239146049),(97,1013426474592165912),(99,10268860468),(101,10537295924),(103,14295392308),(105,10537345076),(107,10268745780),(109,14295441460),(110,10537181236),(112,139102449270812),(113,14295277620),(114,7121298993149788831901),(116,1368199),(118,139098824826910),(120,106114013454471),(121,38388006967746843095261257),(122,139103522553943),(123,38388006895683748143276049),(124,945894393560867997995703713862),(126,124826276812123779788972063),(130,124826276911211768623784006),(131,37782510914157413711192081),(133,10268844169),(134,4685981954811332124701),(135,33854018585800178959499308),(137,108211478896886720404004943),(138,12819038232),(141,12751986823),(142,99135754586070623149301765),(143,109959619207253),(144,54504919637412299927881258994663759942),(145,12617883700),(146,15101231206),(147,14093884491595489370191),(148,186923486994517),(149,125357211328576),(150,8560023417213835837465),(151,1000370404307623117354906796076),(152,38388006927210596950097951),(153,15369347237),(154,8322211925),(155,1540284404982276118),(156,1135037413527888044),(157,7010514936568910889104),(158,14020097521897922011165),(159,139102449172496),(160,16980279422),(161,704577),(162,139104327958615),(163,563007133730643997),(165,8892393616748611903657),(167,309517654397557389162361102353),(168,14020088513048594522141),(169,127555161325704),(174,1711437685778645052),(175,131948912115776),(176,124826276816636177120157769),(179,8377618123948629903122762037837896),(180,8377046200789189599088324385628230),(181,132506520756425),(182,4685941422415960858653),(188,80273342496881),(189,105014904504479),(191,1013429777154556108),(192,10268778631),(193,2150183033198864486649485104529412),(196,933445177628144475216412164125),(197,1044961021926613044),(198,60452047013470080078774369),(199,186922815889437),(200,123709286449176),(202,161631296610310),(204,4686036001856762339390),(206,131949717749847),(207,12617556020),(211,945897415875457571913424764975),(212,4685981958661636603991),(213,572025879535616094),(214,116561118134297),(215,124832438029156795909070921),(217,127556302217379),(222,869263453801070677),(223,272253976054337263832211570296559432368153),(224,117106981371928),(225,12986944724889437282336),(226,131956696866901),(228,62129319895125),(229,13208337187768711503919),(230,15101231230),(231,1153027619224281241),(232,139101106503744),(233,8296352310013454361379438493581316),(234,102266259734690),(235,68176902283348),(236,76170370343991461681528893),(237,114861087508177387602190381),(238,12617809972),(239,108209708009455645226483718),(240,124825649627337670324174870),(241,106115557072948),(243,105016045478050),(244,9298010295745312423989),(246,139100905906228),(247,1540281106178498585),(248,1139514621251829812),(249,139101174267956),(251,10201251893),(252,84121632800820),(254,13208337187768912715823),(255,84119082680384),(258,16980385985),(260,106389641527147773230243913),(261,4686035991410395062301),(262,2072739),(263,34712080154089011957989825642064308485680303390766),(265,14093884496544566468639),(268,1139530566720929996),(270,12987079838376688607257),(272,13490069641),(274,9445872497402972487732),(275,15638241481),(277,117108927528988),(279,7121298999747663904913),(280,1085473625552068770),(282,1031430430359044148),(290,3911029531088892821543),(291,4612100396326377136164),(292,123709286776896),(297,1134976381840236629),(309,1085491218207752349),(310,96768164659336),(313,13490004103),(314,13422805097),(319,959356339216719933),(320,8707908163813171175630),(321,63473212974262819592171896764212158494),(326,684627416702812213),(328,945896811412547764048678862926),(330,1010196854899879905402200621122),(331,14020097521898996146268),(332,8560262142083443753095),(333,16107995241),(344,109961364185112),(345,38388006967746293205008432),(350,314474553079791146386330239005),(358,869299742987010207),(361,1720444885033148487),(364,2576175536411686719970224013582368),(368,38388006895682650913603616),(369,115465033918169381509677135),(372,105560096284736),(374,15301853289),(378,80273342496835),(380,262474421489161483201370275844),(382,15302631621),(383,887298196832829572),(384,896305396087570564),(389,1139543212245196964),(391,4685941425714831745097),(394,139103254085719),(399,864780748451790980),(402,54504919637412299927791182603600052273),(403,116558367105108),(404,1026932878649892996),(405,1026937276696404100),(406,12886237208),(409,12618144958001673658393),(415,14966956190),(418,13826056326),(423,2150170653798176453410861072367660),(437,15053020595190753755202),(439,923326993851793540),(440,2576175536713955068365874802171929),(441,12987079847173117173777),(442,932334193106534532),(443,954847243776589908),(445,986377388634980484),(449,1693478818444795988),(450,1335320),(453,14020088496555383365692),(462,4612235510914549817373),(466,124832438029156795909070918),(467,1031448024424554697),(476,1711436585126076507),(477,1540298698364862486),(479,16913170556),(480,125354526973976),(497,6815166954715201037145109479039009),(500,131951194325124),(506,126035202730826948493983789),(512,7424248318089935564405844560429126),(515,1720444885033271343),(521,84122774044758),(524,1612345298226036774),(527,487302462271852093208375145450702344044550),(531,14093884498192760496175),(538,25233858661),(539,125352781996117),(540,33854018585804027250196524),(541,138551887888489),(545,138553766936681),(554,106115691282594),(579,4686036006804564664405),(580,14020088513049668321325),(595,12987016787981905371153),(636,13208364209366677250121),(666,13429788193594314162220),(673,4686035998005518393373),(676,1135037413527748780),(681,113945944521174806136946767),(689,138553766846531),(719,126035128804232467466305562),(724,279807698323500492044639010848),(734,5829873742162616893465),(749,12986944727088997072925),(753,4685909894469455093830),(755,1842008532686258180),(762,125359358812256),(763,1711437685778645084),(766,124826276857169123925016614),(773,3252517),(774,12885934133),(776,3186983),(778,3252519),(781,3350823),(782,14352044320389790793794),(789,14942340130748496445506),(808,3252549),(813,3514697),(816,14610298737421724516418),(817,3318097),(819,80273342496875),(821,1026900988382969956),(822,14020088513049668362285),(823,900800198816596040),(827,106114013454489),(834,954843394345042004),(835,864771401797632064),(837,1134987379439861884),(838,9445602257235269116061),(840,80273342496894),(845,3514721),(847,12987016787982039638033),(848,80273342496854),(854,3383655),(856,3449191),(863,80273342496870),(864,684627416702812184),(871,1860053722890649650),(872,1008886589873487968),(877,1139516821281816738),(881,657604719426961424),(882,463922444504735766),(908,1008923424788103264),(957,711649014467035166),(971,12618036865012607426579),(984,77380144799411771899814089),(986,14093884489946221633567),(1010,1720444882952609823),(1046,1026937276695650388),(1048,1080989269122424916),(1050,959376682060939292),(1069,72846230253987597116801177),(1093,1720444882952626235),(1117,12618036868861838114889),(1119,1720444885033271358),(1120,1540282755446382614),(1121,10603995231),(1123,3416421),(1125,12618009843414641926169),(1126,3383639),(1127,3416445),(1134,3383679),(1139,13208364209916567396422),(1144,2271904730338006202848682145497134),(1146,38387896273767753061204000),(1147,314473646385412920766806753312),(1150,977365238222061640),(1154,3416405),(1160,1720444885033402462),(1180,262470492037476332793191841836),(1186,9298240004618901356740),(1191,3514709),(1192,9297843613625530097688),(1200,38388006967746293205024816),(1211,869298643609600157),(1222,1153027619291414685),(1227,11990861078954968186946),(1232,115465033918161135172050969),(1237,99136086640987943144570948),(1241,3481969),(1242,864776896871931929),(1244,106115489988767),(1245,139104395731106),(1246,12987070831177568067609),(1254,314470321470415540720478142508),(1256,4686035998007800537158),(1265,103367843513964111937658905),(1272,14093884496544566927454),(1280,229254349103172),(1294,563007134200651836),(1295,572025879132864572),(1302,123314603042287727034376258),(1305,572025879132880958),(1308,1080980467325198420),(1309,4686036001856091045919),(1310,14227914835),(1312,123155503644737),(1318,7822131125819338842196),(1319,108202919607636519171989542),(1324,1657386792460812336),(1327,314474552120375782775898505247),(1331,13208332683068834390054),(1337,14093884498192089227295),(1342,14093884498192089202719),(1344,38388006895683750760792096),(1352,1585320401457225760),(1355,3006791),(1358,14020097521898996146236),(1369,13134568226422474448964),(1377,72846340826363998915141768),(1401,107599010100150317097787465),(1404,881501563393400308432514744324),(1408,4686036001307006525513),(1415,38388006967746293205024828),(1423,140750441906335),(1427,27649679433),(1432,38387453493361538668937248),(1435,25233760329),(1437,72846340934460285912645768),(1440,12027736547755672788998),(1446,14093884498193632993367),(1452,115457101809203891151839319),(1464,12618144951404268347417),(1466,8892235963819860525192),(1472,118757524660360),(1476,14093884498193834369086),(1477,12618144960200965808201),(1480,13134550211474074664996),(1484,118757927362696),(1489,563005485268770889),(1499,12987079838376689066064),(1505,14093884498193834369118),(1508,14905541226988472623148),(1510,1008892638462525536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716365 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f320a4c31f05fd 0x6ca052c2ff014a 0x2941a383290a16 0x55e1f482ff00a6) (w 0x1e9c00a85490295 0x71c1f4805302ae 0x52410280a505fe 0x2940178684814b)) (q (w 0x143c09640a58d42 0xfa41c280530293 0xbfa0a5c32b05fe 0x6fc3484157870a) (w 0x984115815508be 0x29436882ff0cce 0xc345805302ae 0xfa40a4814b0d42))) (q (q (w 0x526029815705fe 0x13cc17f812d0709 0x1b5c22b8a00825b 0xc2c029414b8b36) (w 0xec1f481578f92 0x1a140a582ff0292 0x4b405286d10606 0x56622f822a8297)) (q (w 0x1e74290827f0b65 0x5c4285803309be 0xfa4130815900a6 0x52417f814b0076) (w 0xe1446780a50da2 0xbfc096859b0dae 0xbfc01d83e902ae 0x83434540338292)))) (q (q (q (w 0x29608483848077 0x4b635080030d15 0x8620a4c25f0d0d 0xdbc345837b025a) (w 0x75a01dc03b06ea 0xfe4009412d826a 0x2a605481348027 0x4d204ec5d10139)) (q (w 0x145c478414b93a2 0x566130837082af 0x4120b2c4f70801 0x13ec0d441058672) (w 0x5f6294832482e3 0x14a0c2c23300a5 0x6840294187846e 0x68611680528337))) (q (q (w 0x14a040c08100a5 0x68c0294197832e 0x6960d280528347 0x14a0d4c1b100a5) (w 0x642714053836e 0x6ce01a80528363 0x98c13080690d0d 0x88456141b582f2)) (q (w 0x3a434341b78142 0x1be040806e8373 0x3920ddc08509c5 0x65c0a480e588aa) (w 0x1b8c0998107003e 0x54c02983c90da2 0x2041b0885b036e 0x13fc335866f0362))))) (q (q (q (q (w 0xcc01d84f309ee 0x1a141f480a50602 0x1b44580802c820f 0x10bc21686a10cde) (w 0x2c9a0dfc40f0076 0x19bc3508a670d5a 0xcc1f481bf00de 0x64c0b783010cd6)) (q (w 0x71e2178362837f 0x75e09981bf0d7d 0x1b5c467815d0059 0x39400f82890b36) (w 0x6c4290825f0d0e 0x1afc0df84ff0502 0xdec01d81d7032e 0x19bc0cd840f06ea))) (q (q (w 0xc040d181a5038e 0x1ba0aec03302de 0x9bc0f4406f885e 0x3542e882f305e2) (w 0xa2422f814e82df 0x53c06a801e829f 0x1b8c0b786d107b6 0x1a1c01a80530216)) (q (w 0x574099852104be 0x2140dd866f09ba 0x169c01983e9002a 0x2c04350401f8076) (w 0x53e01d86bf0d22 0x5261f480350291 0xadc01d8a3b0d21 0x574165877a82bb)))) (q (q (q (w 0x1a1c2e882f10d42 0x53c368814904be 0xc04037866f0a0a 0xfa400f866b014a) (w 0x76200fc0db0066 0xdec1b7837501a6 0x169c0848025065a 0x58c170406f8076)) (q (w 0x6dc37186910d42 0x1a1c01d803307d2 0x296084832d0602 0x1bc0528ba30cdd) (w 0x9400f86850da2 0xcc041866b0076 0xdbc00f817f07d2 0x94196837506f6))) (q (q (w 0x5fc368406f8212 0x7c342806f08ae 0xdd41bd836f0076 0x1be0848025065a) (w 0x1a1c01a81070d7d 0x1a14350800104be 0x7e1f4806f003e 0x74c361406f851a)) (q (w 0x1ab403681650816 0x2964668797066a 0x1dec083c2cb0139 0x29458089e30da2) (w 0x2bcc1aa811d0226 0x233435680450cb6 0x1b5c36a86df118e 0xfa401d817905ea)))))) (q (q (q (q (q (w 0x132c13186870a0a 0x6d435f83350cd6 0x2cdc350801f0d82 0x7c360866b036a) (w 0xfa4019806f0106 0x98413180588067 0x11612f881e8077 0x75202cc08100a5)) (q (w 0x972041c1870342 0x3e2052c197040e 0xd920a4c6fb0d6a 0xca0a7c0810142) (w 0x4065c081110202 0x36408081810065 0xc39a415d8192 0xc42741638e8a))) (q (q (w 0x5be12f81fe82cb 0x9120bcc25f01b5 0x13b45c481a7057e 0x1abc36386f709d6) (w 0x1c620bfc59d0a9a 0x2840d9818781d2 0x364080419b911a 0x40bc88648347)) (q (w 0x3fc0c3825c82f3 0x6bc25287830596 0x2e2c005836b0c36 0x2194444882f066a) (w 0x1b5408288cd0002 0x204c03f888f0b36 0x2f0c0cd418782f2 0x2045cc8783094a)))) (q (q (q (w 0x21940c3885311fa 0x166c36a88dd0002 0x5e4409807f111e 0x1bbc0a8802482f3) (w 0x63c105894f1026 0x101403f888f0b3a 0x13fc429807110ca 0x204a038c1790bea)) (q (w 0x2f3412f80e90366 0x204038875f01a6 0x13fc27d8853111a 0x1c6443817909e6) (w 0x5e652081519122 0x239c48881cb069d 0x167426589cd0b8a 0x14c40ba84d4830f))) (q (q (w 0x28407481b282eb 0x5421d418f84e6 0x814407419b8886 0x576216815c834b) (w 0x1ba0d8c04d04d9 0x12a037c18100ee 0x17442c404b84c2 0x1de0f6812280bb)) (q (w 0x21d2091c2e9101d 0x64c52741b582a2 0x2040688100836f 0x56c2ed41018862) (w 0x6ee03982ea82b7 0x1ce20dfc02f004d 0x97c12441c7836a 0x1d0c28387328397))))) (q (q (q (q (w 0x756051881283a7 0x1644206805f05f1 0x4dc21284290042 0x8643580eb06ee) (w 0x4de40a80250e75 0x6c00880170065 0x89c05c81528023 0x36400f4017809e)) (q (w 0x7e00889ba8037 0x4ea05cc13302a5 0x35439e40d98232 0x115c43741198ec6) (w 0x115c4344133916a 0x254439a413b914a 0x17f4122814883af 0x76612988728293))) (q (q (w 0x169429381fb0291 0x15c59886930d36 0x153425c88f70b52 0x44135405789ea) (w 0x26340c284548293 0x126c02b41e58022 0x7a600882cc80af 0x2aa0f5c0110d19)) (q (w 0x444bb40ab8022 0x7d600886da83db 0x8c20f8c01103e1 0x4411741fb8022) (w 0x806008845483ff 0x8920bdc01102f5 0x4411a42078022 0x79e00881e68417)))) (q (q (q (w 0x39201bc011006d 0x4404140e58022 0x20e064806e8023 0xbba05cc2270171) (w 0x31403741e983d2 0x6140f440c58222 0x6dc0b4418583d6 0x5a619a854d0d5a)) (q (w 0x7bc45f8407015d 0x2be24e88cd11ba 0x12220dbc1ed05d5 0x2d3405889cd050e) (w 0x2d40f641e98b3a 0x265a0c2c1eb030a 0x15d42b981210a9e 0x6162e981848243))) (q (q (w 0x73e58f81cf03d9 0x7962e981e505dd 0xbac12180d903f5 0x36616580ff04ba) (w 0x167a00dc0c90035 0x972064c49f022e 0x3ec03740ff81d2 0x3ee0bc881280df)) (q (w 0x33401980e901e1 0x13c1398032822f 0x22c0d280be809f 0x123c249806c8117) (w 0x1ccc00a873a80db 0x12dc1f184b4817f 0xd7414c834482f3 0x7be130873c83d7))))))) (q (q (q (q (q (q (w 0x82203ec07d1149 0x76c09741fb8896 0x60c32881fd02fa 0x8c330862b0242) (w 0x814408402386aa 0x4be0d288708243 0x5f6275824509d9 0x3ca090c1211101)) (q (w 0x7240b1834703a6 0x7dc13081ef0e86 0x2222079c2610e8e 0x223a0c1c517169a) (w 0x27439c41a5862a 0x1b54079809302c2 0x7bc27f81f70b36 0x9843a382610e5a))) (q (q (w 0x116c1c58350813b 0x97c04e40f387a6 0x74e24d87b4813b 0x2192090c12110e9) (w 0x4b443d41db825e 0x214409a884e825b 0xbc001812e83df 0x214203fc07f0242)) (q (w 0x65c029416582ca 0xb2c06681b7009e 0x16e0cd805a819b 0x12e20cdc45b0529) (w 0x2042089c4930226 0x203202ac87500aa 0x61c40a41b7800a 0x54002812b1012)))) (q (q (q (w 0x2aca0fec1b702be 0x204205dc0bb0a5e 0x49c1714027804e 0x24c17541278942) (w 0x58e09a81628127 0x27400285610085 0x1c8a102c2610096 0x231c08b874702fe)) (q (w 0xa1c39084d501be 0x64439f828904a2 0x148c39e84cb040a 0x58c025809d000a) (w 0x1d1a06fc26103ee 0x166c36b88cf153a 0x12c04e800501be 0x1ce410281f702c6))) (q (q (w 0xdb44a240df84c2 0xc741d3801303d6 0x158406f873b044e 0x1ce40c8842b000a) (w 0x12c2d3809d0e66 0x4e13081f702c6 0x1b9a06fc2610781 0x9dc2d7873d0166)) (q (w 0x101424a859d0126 0x5439a81d70e8e 0x1ccc00985a701be 0x58c0258035013a) (w 0x1c8a00ac26103ee 0x1c8422581e9019a 0x167409e8a1f00be 0x1ccc0508007092a))))) (q (q (q (q (w 0x2fc0b1804b006a 0x233c04e80010e6a 0x1a6c36a88dd0dae 0x4c00a859b0dbe) (w 0x12e130873d03ee 0x9ec367840b030d 0x1674025805f049e 0x132c0ba8747092a)) (q (w 0x1ab446e869b0e7a 0x1b7c05f88c7119e 0x166c39a86d70daa 0x1c04e80150002) (w 0x4c13081630e7e 0x984021401583ee 0x2d643a34043802a 0x58c39e86d511ba))) (q (q (w 0x543a180130b36 0x4e13081f70086 0x344209401582de 0x4a021c013018a) (w 0x20c088404b82ba 0x57409240838026 0x56009801502a2 0x24e085807302a5)) (q (w 0x2761df825f0039 0x20a059c9050251 0x1be00981a300de 0x2272041c0d50025) (w 0x287404288bb00da 0x117c144809301e6 0x424003876d031a 0x233436b88cf0026)))) (q (q (q (w 0x1b7c32d86d50d5a 0x218419a85610b36 0x103c0168083114e 0x4c306815d036a) (w 0x9dc0f2876c80db 0x8c29480f30052 0x7ec1ec80751356 0x229c43088b7066a)) (q (w 0x1a6c4d9806d00ba 0x231c46786ad0cb6 0x1b5c36a86df0dba 0x103c08480070b36) (w 0x18340ae81b50006 0xc45c82750026 0xa6217806e8047 0x8e44180130046))) (q (q (w 0xc202ec25f102d 0x12c0da40319602 0x4c011805d0062 0xc401480128063) (w 0x19dc074801a8063 0x65c0f6404b8026 0x462036c2eb04ba 0x42402587870a86)) (q (w 0x150c41a406f8026 0x1bc580804b0efa 0x63c00d406f8026 0x6d4014806e8037) (w 0x4c011803102ba 0x11600180450063 0x22d40b0801b10bd 0x12542cd81710daa)))))) (q (q (q (q (q (w 0x16c022815d036a 0x4c001803100fa 0x3543ae401b8046 0x166c36b88cf027a) (w 0x21e4011885109fe 0x4c12f8811014e 0xc600980290036 0x6c12f804b1021)) (q (w 0x21fc086875c808b 0x1143c0801f01aa 0x214412f88110242 0xc400d88810046) (w 0x6e00980290026 0x26a011c11f10e5 0xa241234029880a 0x3940b9876d0063))) (q (q (w 0xd40cb80b902a6 0x76412f88210366 0x20427982ed116e 0x409a81c9036a) (w 0x5040e688a70046 0x8e009801b10e6 0x125440780290245 0x8c00d805d04be)) (q (w 0xa40e581b48053 0x582014c0130036 0xa404e404589fe 0x2a5c14840298036) (w 0x11c1a68b410ace 0x23045db8b4d05c6 0x2cc33f86950dee 0x4ec0a584950002)))) (q (q (q (w 0x6c00a8869147a 0x56011859d0b4e 0x4f4010806d0eb5 0x1b7c46788cd0d36) (w 0x166c15b86d70daa 0x3c01a801b0332 0x4c580849502e2 0x8601480150046)) (q (w 0x3dc04a8b750e25 0x2e4072875b02d6 0x8427b8867002e 0x20405081b3032e) (w 0x3c01a801b109e 0x4c580849502e2 0x3e01480150046 0x3c202809b0001))) (q (q (w 0x3e00a8023092a 0xbc40d782cb1499 0x18ac2e880350c32 0x4140b48b8b10de) (w 0x166c00586d5119a 0x42400384ff066a 0x21ac00a80290046 0x4c00781b5005e)) (q (w 0x2e643bf400b8036 0x213c0b88081094a 0x6c00588fd000a 0xbc00a80290046) (w 0x2e009800f036a 0x5c400684ff061d 0x1f409a81db092a 0xa416a800b077e))))) (q (q (q (q (w 0x1d72005c01b0046 0x10cc27f8043028e 0x9c43c886310a2 0x3e00d800b04be) (w 0x9dc0e780d90ba5 0x51c50f87810eba 0x220c08480070262 0x6f400981b50b4e)) (q (w 0x394018875c802b 0x54c05c819702e6 0x21dc43f80350366 0x5427984f709f6) (w 0x20440de800f0102 0x218c009825f004e 0x3e00588790036 0x1cc2b983df027d))) (q (q (w 0x7d42a682eb0436 0x7c165819710fe 0x48443c88830cee 0x3c00983bf003a) (w 0x97c2cd86dd1366 0x21fa00ac01b0016 0x28b200bc01d003e 0x168c02481950c36)) (q (w 0x3e42fe81d300c6 0x5c2a6869f13e2 0x543c088c30162 0x1ab446e869b1366) (w 0x166c36a86df0dba 0x220c0098109000e 0x4841df887910f6 0x3c00d800b04be)))) (q (q (q (w 0x13fc27d800c8027 0xefc12f801d0026 0x6c0058879001e 0x13e45c589cc8017) (w 0x3e00580da801b 0x4e007803b0e89 0x6418e822709c5 0x640f940158016)) (q (w 0x4c001814303a2 0x1cda009c00b081e 0x1c8200bc00b0122 0x2c39f80790112) (w 0x102c22980c88037 0x8e00580ce8043 0x14a4014c4670bed 0x36c00a87328063))) (q (q (w 0x13fc0d740438016 0x66c225861b02ae 0x12dc0e184270306 0x12c424a8b4d00be) (w 0x1b5446e86d7119e 0x11e2ce86df0d36 0x45412e80e90381 0x107c2d640498016)) (q (w 0xeec2ca8a1d0762 0xcd4020803d03c2 0xac413b81c10dca 0x12401580eb0e7a) (w 0x233c46686ad001e 0x1c00986d70daa 0x2c00b8043068e 0x166c00782b08083)))))))) (q (q (q (q (q (q (q (w 0x10602183470082 0x6a401f81e70099 0xafc107403f81d2 0x167453e80210426) (w 0x9b2010c8cf0062 0x82c055804d016a 0x2c074802b0032 0x20740b488208063)) (q (w 0xc4408880d102e 0x54042859b0daa 0xac0718033007e 0x6401182630026) (w 0xaa009c00b0082 0x13cc0c58033007e 0x2c00c80230026 0x1cdc01288108027))) (q (q (w 0x2c0ee40158016 0x10600581e28063 0x38a021c00b0111 0x2c13240498016) (w 0x13600580b68097 0x2aa02dc00b01b9 0x2c0f8405d8016 0x1b600581f280c7)) (q (w 0x35a037c00b033d 0x2c06940738016 0x20e00580ca80eb 0x2be2044c00b040d) (w 0x2c03240918016 0x24e00580bc80cb 0x1a204ac00b013d 0x2c03c40698016)))) (q (q (q (w 0x26e00581f880f3 0x6201bc00b006d 0x2c01240198016 0x1ae005806a804b) (w 0xaa04ec00b018d 0x2c03b402b8016 0x2e005813680ef 0x1cd404d8085007d)) (q (w 0xac00c801310de 0x1cc04e8032813f 0x2a401f8747013b 0xbc00081c709e6) (w 0x5e00b802b0032 0x27e131806b013e 0x20e02d80830065 0xd402e81970351))) (q (q (w 0x21bc4078085014f 0x27c01580190026 0xefc03688108157 0x27c00c8013026a) (w 0x2c0403440b18156 0x1cb40e3873d0e8e 0x2a441040b3802a 0x2c405580b3136a)) (q (w 0x204401f8083013a 0xac04280a71026 0x22da01fc09f0032 0x4cc0af83350bc6) (w 0xfc44688a310fe 0x2c42d3809f0026 0x29c124403f8156 0xac00c8013010a))))) (q (q (q (q (w 0x21fa042c03f013e 0x2ac01f8085005e 0x604052826c807f 0x4c039809d06ee) (w 0x18c05181970032 0x302031c2d50056 0x209c435887309f6 0x18c438886910c6)) (q (w 0x5a031c013007e 0x5e031806b04c6 0x64009806d0039 0xc9c01b401d802e) (w 0x17405a819704da 0xac00c8013101e 0x13ec50f4019802e 0x21e44088883037a))) (q (q (w 0x221c24388a6806f 0xac13b80370392 0x741df8017007e 0x92200ec0190026) (w 0x5c009801d037e 0x13c02940138032 0x8c0378032802f 0x8c02480328033)) (q (w 0xae0a18810803b 0x20c0bd806101fd 0x1ea01bc07700b6 0xa5c3c7403f809a) (w 0x233c34d821d0f0a 0x13e00986d70dbe 0x26e2029c1890869 0x56450f88c304ee)))) (q (q (q (w 0x21fc03480350a0a 0xb5400a887b10ee 0x20ac029801308be 0x14e009887b10ee) (w 0x1b5422681670cc1 0x4340b683cf07aa 0x132c2a680570b36 0x21e414d887f0f02)) (q (w 0x804074803f01e2 0x220402680770032 0x10c3ae815500a6 0x5443b887b1056) (w 0x13a02bc01305aa 0x1d742b08435030a 0x6f45d1805300d2 0x15c4318877077e))) (q (q (w 0xac43a82d5002a 0xdcc38a404f8026 0x13401b81bb0f02 0x1dc100803f10fe) (w 0x129c0ff8714806f 0x39c22c88c3010e 0x1a6c01b875d00ca 0xfc43f84350dbe)) (q (w 0x13403b806f0402 0x21d402b8863009e 0x9416a801510ee 0x14d200ac0130056) (w 0x2445c88ab302ee 0xe9419783610606 0xf2430586150d6e 0x28404086610c3a)))))) (q (q (q (q (q (w 0x5940ad8a910972 0x1ab4022869b0226 0x1b5436f88c7119a 0x13dc1c184cb0dae) (w 0x5140968135092a 0x1d407080f500d6 0x74403e80130006 0x24c09a800702c6)) (q (w 0x28402c402b802a 0xfe0cb81a1006f 0x2b4006866302f1 0x1ab434d805f1792) (w 0x155c46783f5119a 0x1b5436f82b90a2e 0x166c51981ab0dae 0x167424a84f70996))) (q (q (w 0x11616c8000801b 0x1ac022804310cd 0xe74003800d0ec2 0x36009859d092a) (w 0x2cda022c0131125 0x10c3b14047808e 0x167424a839d009b 0x2a0416b82e0809f)) (q (w 0x1ac2d384950276 0x48a006c00d009e 0x4c40a84f7001e 0xac006872d102e) (w 0xb4412e400d802a 0xc01d402b832e 0x540068135035a 0x56402187528077)))) (q (q (q (w 0x206440a849509ee 0x13e00a88170026 0x98c027812b0245 0x36009803b001a) (w 0x25201dc003103d 0x54006804f8006 0x1a4282801a80a7 0x9416a80070016)) (q (w 0x1d54023401b8026 0x232a023c0130ec2 0x23743c3843905a6 0x80c134828b119a) (w 0x2a0417088f50d26 0x1254023845f137a 0x1a400a8b010b3a 0x5342de4047801a))) (q (q (w 0xcc07480f1008e 0x8c021800d0092 0x14c00a800d0036 0xefc00f819c8037) (w 0x7e00d8015001a 0x2c040228ba310d1 0x5400d801f00d2 0x5c403e400d801a)) (q (w 0x6e0068015092a 0x7e24a81710089 0x19b43a980d50e59 0x222c02f89390312) (w 0x80c28b8a9d0772 0x6ac46788dd0d36 0x1b5436f85531466 0x125421a85010dae))))) (q (q (q (q (w 0x7c29180070b3a 0x7e00d800d002a 0x11e00982631029 0x24e4141833307e9) (w 0x2a741dc888b00be 0x237434d82030a2e 0x28cc0d588cf119a 0x1b5c36a86df0aa6)) (q (w 0x12542b184350a02 0x4c291859d0b4e 0x5400f804700a7 0x11200fc01b001a) (w 0x11600988670392 0x14040008a390355 0x7c0228561092a 0x7e00680150036))) (q (q (w 0x11600f804f0029 0x140403c80430e41 0xb54003800b0e7e 0x1d82005c013004a) (w 0x225414d804300f2 0x14c00982d51066 0x342b080150016 0x1cd2005c045003e)) (q (w 0x219a022c025090e 0x15840298013038a 0x7c005801b008a 0x52005c015001a) (w 0x3ea006c00b034a 0x221a00dc0150016 0x3a4078878313c6 0x540e380490066)))) (q (q (q (w 0x1b5401188cd0016 0x2c4428069166e 0x1d7a00dc0130036 0x14042cd81890086) (w 0x3400d8889105e 0x36009800b110a 0x4282806903a9 0x344328071110a)) (q (w 0x6e009800b002a 0x6c000c5010001 0x2c442800d10ca 0x21da005c013002a) (w 0x3c39d400d8026 0x34005802f10ce 0x1b9444940158026 0x143c284a501de))) (q (q (w 0x541318815020e 0x4c00688990016 0x5627b80ba801b 0x2c258814300a9) (w 0x5ec08d809a8037 0x92200fc3bf00ee 0x1160058025001e 0x4bc03f80950075)) (q (w 0x1de201dc02f0962 0x1e22023c2fb16e2 0x43a027c5171342 0x268403387e5080e) (w 0xfd2029c01b094a 0x14e5b880530b2a 0x4401181b9002d 0x46050804904ce))))))) (q (q (q (q (q (w 0x6dc00880af03f9 0x2374356801b0016 0xcfc3d840119032 0x2842c681390a92) (w 0x5e009800b07f2 0x63c00b80410031 0xd400581070ba2 0x1c8c0128776802f)) (q (w 0xa62978028806b 0x10600d80530019 0x98c16a800f0071 0x172c17e808880a7) (w 0x21a202ac0130126 0x1ac401b81930832 0x29cc52f86f90436 0x6c006802f0efe))) (q (q (w 0xfe40a7832f00d6 0x2c21880811732 0x2cec01f8055050a 0x4042188081011e) (w 0xe4029800b0142 0x3f403e403785aa 0x7c3bf8b370daa 0x6c006813503de)) (q (w 0x77c01e809a807f 0x545c586610c2a 0xbc2ce8335020a 0x1b5c46788c70016) (w 0x166c36a86ad119a 0x213c092801b001a 0x6c017882d10d6 0xdc01f80130016)))) (q (q (q (w 0x14c16a80070072 0x3c396400784c6 0x12940d74037802e 0xe4083873d006a) (w 0x2cdc28286d5008a 0x18dc3088037036e 0x1c01d85a70096 0xd6006800b0036)) (q (w 0x233c1fa80150021 0x132c36b86d5118e 0x5c09588170b36 0x16742d38007068e) (w 0x72008c013001a 0x4741b585e7007a 0xcd40828b8b0f2e 0x196c36a88cd0a0a))) (q (q (w 0x1b5c46780290dbe 0x56006801b166e 0x20640218753102e 0x2c00881b71012) (w 0x278c0204017800e 0x237446686d70a0a 0x3400d8b370daa 0x1e1c00a8748803b)) (q (w 0x41c023804f003a 0x233446e80170292 0x440db8b370daa 0x1c005801b001a) (w 0x2c00d803b006a 0x94061400d800e 0x743bf40118492 0x6c005802f000a))))) (q (q (q (q (w 0x9241df81070022 0x6c258800d0116 0x21ba002c0070016 0x6c005802f001e) (w 0x1e16a80a3000a 0x10c3b480151145 0x20740af80250e86 0x674017886f000e)) (q (w 0x22a4421801b0016 0xb7c5874005800a 0xaca003c00512c2 0xb5c002800705b6) (w 0xaf43ae4007800e 0x21ec41580270086 0x48443b80050a02 0x4c00581430962))) (q (q (w 0x3b42528170801b 0x24c0b18003003e 0x34002800b005e 0x34005803b04c6) (w 0x242e2400380fa 0x1428b881914b2 0xaa004c0030b3a 0x64019805d0206)) (q (w 0x843c282cb0236 0x1b5446688dd024e 0x3c43340118dae 0x28c005800d005e) (w 0x28a00ac01305aa 0x1c09282d5001e 0x1e0058003002a 0x10c3b080110b35)))) (q (q (q (w 0x20cc44a88150536 0xbc00285610962 0x1240038003001a 0x132008c0130016) (w 0x240b981890132 0x26cc54e82770062 0x1b7446388cf11ba 0x158c2cd86d70daa)) (q (w 0x1400885230a02 0x4c00380030b4e 0x144046817c800f 0x231c435854d0996) (w 0x1b5c4678a9d0d5a 0x167436e89b3034e 0x1b5446e88670a46 0x1c41880030b36))) (q (q (w 0x2c01780050ac2 0x1c0928013001a 0x1644180038016 0x1e00780030e8d) (w 0x14003843710e5 0x1613180030026 0x3a405a82c90361 0xc4011803300ba)) (q (w 0x2084439802d0092 0x220a003c003000a 0xc003889d0002 0x141404b40018026) (w 0x208444e800100d2 0x4c0018007000a 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2716365 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4045,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),Z2058,Z3430⟩,⟨⟨Z187,(R Z4131 u107 107),Z187,Z187⟩,Z1514,Z2372,Z3719⟩,⟨(R u91 Z546 91),(R u101 (R u65 Z1698 65) 101),(R u60 Z2658 60),Z3896⟩,⟨Z922,Z1905,Z2902,(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4078 u127 127),Z35,Z35⟩,Z1197,Z2188,Z3521⟩,⟨⟨Z335,(R Z4149 u115 115),Z335,Z335⟩,Z1539,Z2399,Z3773⟩,⟨Z671,Z1754,Z2753,Z3918⟩,⟨Z1016,(R u101 Z1941 101),(R u57 Z3112 57),Z3991⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4094,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,(R u101 Z2304 101),Z3603⟩,⟨(R u74 (R u65 Z434 65) 74),Z1573,(R Z2483 u80 80),Z3823⟩,⟨(R Z774 u80 80),Z1798,Z2794,Z3935⟩,⟨(R u21 Z1057 21),(R u101 Z1996 101),Z3226,Z4008⟩⟩,⟨⟨⟨Z150,(R Z4113 u127 127),Z150,Z150⟩,(R u60 (R u28 Z1410 28) 60),Z2346,Z3665⟩,⟨(R u74 Z504 74),(R Z1630 u64 64),(R Z2590 u113 113),Z3864⟩,⟨Z796,Z1867,Z2859,Z3953⟩,⟨(R u21 Z1083 21),Z2033,Z3321,(R (R Z4027 u20 20) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4065,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1158 85),(R u57 Z2074 57),Z3467⟩,⟨⟨Z247,Z4135,Z247,Z247⟩,Z1519,Z2377,Z3742⟩,⟨Z565,Z1726,Z2685,(R Z3900 u20 20)⟩,⟨Z927,(R u37 Z1910 37),Z2909,Z3975⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4082,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1213,(R (R Z2195 u44 44) u59 59),Z3559⟩,⟨⟨(R Z349 u69 69),Z4154,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1543,Z2412,Z3780⟩,⟨(R Z694 u10 10),Z1761,Z2767,(R Z3922 u20 20)⟩,⟨Z1022,(R u37 Z1961 37),Z3166,Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),Z2330,Z3613⟩,⟨(R u74 Z489 74),(R u91 Z1584 91),(R Z2487 u80 80),Z3828⟩,⟨Z780,Z1819,Z2804,Z3940⟩,⟨(R u85 Z1062 85),Z2011,(R (R Z3236 u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4117 u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u21 Z1449 21),Z2351,Z3677⟩,⟨(R u74 Z510 74),Z1647,Z2606,Z3874⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1878 37),Z2871,Z3957⟩,⟨(R u85 Z1106 85),Z2044,Z3328,(R Z4032 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4069 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),Z3498⟩,⟨⟨Z284,(R Z4140 u127 127),Z284,Z284⟩,Z1527,Z2385,Z3756⟩,⟨(R (R Z616 u80 80) u92 92),Z1732,(R (R Z2694 u115 115) u124 124),Z3906⟩,⟨Z934,Z1931,(R u57 Z2924 57),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4086,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1217,Z2267,Z3566⟩,⟨⟨Z366,(R Z4160 u127 127),Z366,Z366⟩,Z1547,Z2435,Z3787⟩,⟨Z727,Z1770,Z2771,Z3927⟩,⟨(R Z1037 u92 92),(R u37 Z1972 37),(R Z3183 u58 58),Z3999⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4104 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u28 Z1299 28),Z2336,Z3635⟩,⟨(R u74 Z496 74),(R u91 Z1596 91),Z2547,Z3835⟩,⟨Z787,(R Z1839 u44 44),Z2813,Z3944⟩,⟨(R u85 Z1069 85),Z2020,Z3310,(R Z4019 u20 20)⟩⟩,⟨⟨⟨Z176,Z4122,Z176,Z176⟩,(R u85 Z1481 85),Z2358,Z3707⟩,⟨Z521,(R (R Z1657 u80 80) u92 92),(R Z2619 u59 59),Z3879⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R Z2881 u64 64),Z3962⟩,⟨(R u85 Z1111 85),Z2049,Z3335,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4073,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,(R u74 Z2161 74),Z3505⟩,⟨⟨Z309,Z4144,Z309,Z309⟩,Z1533,Z2390,Z3761⟩,⟨Z647,Z1750,(R u37 (R u21 Z2719 21) 37),Z3913⟩,⟨Z968,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3984⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4090 u115 115),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1222,(R (R Z2274 u107 107) u124 124),Z3582⟩,⟨⟨(R Z404 u80 80),(R Z4167 u127 127),(R Z404 u80 80),(R Z404 u80 80)⟩,Z1557,(R (R Z2460 u44 44) u64 64),Z3816⟩,⟨Z749,Z1782,Z2790,Z3931⟩,⟨(R Z1041 u92 92),(R u101 Z1986 101),(R (R Z3207 u122 122) u125 125),(R Z4003 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u91 Z1384 91),Z2342,Z3654⟩,⟨(R u74 Z500 74),Z1609,Z2579,Z3860⟩,⟨Z792,Z1853,Z2824,Z3949⟩,⟨(R u21 Z1077 21),Z2028,(R (R Z3315 u124 124) u127 127),(R Z4023 u20 20)⟩⟩,⟨⟨⟨Z183,(R (R Z4126 u107 107) u115 115),Z183,Z183⟩,Z1504,Z2367,Z3713⟩,⟨Z539,(R u37 (R u1 Z1672 1) 37),Z2650,Z3883⟩,⟨Z903,(R u101 Z1896 101),Z2896,Z3967⟩,⟨(R u21 Z1130 21),Z2054,Z3351,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4046,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1144 21),Z2060,Z3432⟩,⟨⟨Z188,(R (R Z4132 u107 107) u127 127),Z188,Z188⟩,Z1515,Z2373,Z3721⟩,⟨(R u91 Z550 91),Z1712,Z2659,Z3897⟩,⟨Z923,(R u37 Z1906 37),Z2906,Z3972⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4079,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,(R (R Z2191 u44 44) u59 59),Z3524⟩,⟨⟨Z344,(R Z4150 u115 115),Z344,Z344⟩,Z1540,Z2400,Z3775⟩,⟨Z674,Z1755,Z2764,Z3919⟩,⟨Z1018,Z1958,(R u57 Z3117 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4095,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,(R u101 Z2317 101),Z3608⟩,⟨(R u74 (R u65 Z437 65) 74),(R Z1574 u27 27),(R Z2484 u80 80),Z3825⟩,⟨(R Z775 u80 80),(R (R Z1812 u107 107) u115 115),Z2797,Z3936⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R (R Z3232 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨Z152,(R Z4114 u107 107),Z152,Z152⟩,(R u60 (R u28 Z1413 28) 60),Z2347,Z3666⟩,⟨(R u74 Z505 74),Z1634,(R (R Z2591 u113 113) u122 122),Z3866⟩,⟨Z797,Z1868,Z2860,(R Z3954 u115 115)⟩,⟨(R u21 Z1085 21),Z2034,Z3322,(R Z4028 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4066,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1159 85),(R u57 Z2076 57),Z3491⟩,⟨⟨Z261,Z4136,Z261,Z261⟩,Z1520,Z2379,Z3743⟩,⟨(R (R Z587 u10 10) u44 44),Z1727,Z2686,Z3901⟩,⟨Z929,(R u37 Z1911 37),Z2910,Z3976⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4083 u107 107),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1214,Z2260,Z3560⟩,⟨⟨(R Z350 u69 69),Z4155,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1544,Z2417,Z3782⟩,⟨(R Z697 u10 10),Z1762,Z2768,Z3923⟩,⟨Z1028,(R u37 Z1969 37),(R (R Z3179 u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4101 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1256 u27 27),Z2332,Z3619⟩,⟨(R u74 Z491 74),(R u91 Z1585 91),(R u57 Z2490 57),Z3829⟩,⟨Z781,Z1821,Z2806,Z3941⟩,⟨(R u85 Z1064 85),Z2016,Z3304,(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z172,Z4118,Z172,Z172⟩,(R u21 Z1458 21),Z2353,Z3680⟩,⟨Z512,(R (R Z1653 u80 80) u92 92),(R Z2615 u59 59),Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),Z2872,Z3959⟩,⟨(R u85 Z1108 85),Z2045,Z3330,(R (R Z4033 u20 20) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4070,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3500⟩,⟨⟨Z287,(R Z4141 u115 115),Z287,Z287⟩,Z1529,Z2387,Z3758⟩,⟨Z618,Z1735,Z2700,Z3907⟩,⟨Z936,(R u101 Z1932 101),(R u57 Z2925 57),(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4087,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R (R Z2270 u107 107) u124 124),Z3569⟩,⟨⟨Z377,(R Z4161 u127 127),Z377,Z377⟩,Z1550,Z2444,Z3789⟩,⟨Z730,Z1771,Z2776,Z3928⟩,⟨Z1038,(R u37 Z1974 37),(R (R Z3184 u58 58) u64 64),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4105,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1313 u10 10) u58 58),Z2339,Z3637⟩,⟨(R u74 Z497 74),(R Z1603 u127 127),(R Z2562 u58 58),Z3854⟩,⟨Z788,(R Z1842 u44 44),Z2814,Z3946⟩,⟨(R u85 Z1073 85),Z2022,(R (R Z3311 u124 124) u127 127),(R Z4020 u20 20)⟩⟩,⟨⟨⟨Z177,(R Z4123 u127 127),Z177,Z177⟩,(R u85 Z1487 85),Z2361,Z3708⟩,⟨Z525,(R (R Z1658 u80 80) u92 92),Z2647,Z3880⟩,⟨Z883,(R u101 Z1892 101),(R Z2884 u64 64),(R Z3963 u20 20)⟩,⟨(R u85 Z1112 85),Z2050,Z3337,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R (R Z2164 u105 105) u122 122),Z3506⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,Z1536,Z2392,Z3762⟩,⟨Z656,Z1751,(R u37 (R u21 Z2720 21) 37),Z3914⟩,⟨(R u91 Z970 91),(R u101 Z1937 101),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64),Z3987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4091,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1223,Z2276,Z3587⟩,⟨(R Z405 u80 80),Z1562,(R (R Z2461 u44 44) u64 64),Z3820⟩,⟨(R Z771 u80 80),Z1785,Z2791,Z3932⟩,⟨(R u21 Z1045 21),(R u101 Z1987 101),(R (R Z3209 u122 122) u125 125),(R Z4004 u115 115)⟩⟩,⟨⟨⟨Z139,Z4109,Z139,Z139⟩,(R u123 (R u91 Z1387 91) 123),Z2343,Z3658⟩,⟨(R u74 Z501 74),(R u28 Z1611 28),Z2586,Z3861⟩,⟨Z793,Z1862,Z2829,Z3950⟩,⟨(R u21 Z1078 21),Z2029,Z3317,(R (R Z4024 u20 20) u107 107)⟩⟩,⟨⟨⟨Z184,(R Z4127 u107 107),Z184,Z184⟩,Z1507,Z2368,Z3715⟩,⟨(R u91 Z541 91),(R u37 (R u1 Z1677 1) 37),(R u60 Z2652 60),Z3885⟩,⟨(R Z904 u20 20),(R u101 Z1898 101),Z2899,Z3968⟩,⟨(R u21 Z1131 21),Z2055,Z3399,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4048,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1156 85),(R u57 Z2067 57),Z3439⟩,⟨⟨Z189,Z4133,Z189,Z189⟩,Z1516,Z2374,Z3735⟩,⟨(R u91 Z555 91),Z1723,(R u60 Z2661 60),Z3898⟩,⟨Z924,(R u37 Z1907 37),Z2907,Z3973⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4080,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1203 u20 20),(R (R Z2193 u44 44) u59 59),Z3525⟩,⟨⟨Z346,(R Z4152 u115 115),Z346,Z346⟩,Z1541,Z2401,Z3776⟩,⟨(R Z692 u10 10),Z1758,Z2765,Z3920⟩,⟨Z1019,(R u37 Z1959 37),(R u57 Z3118 57),Z3993⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4096,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1231,(R (R Z2325 u105 105) u125 125),Z3610⟩,⟨(R u74 Z486 74),(R u91 Z1580 91),(R Z2485 u80 80),Z3826⟩,⟨Z778,(R (R Z1817 u107 107) u115 115),Z2802,Z3938⟩,⟨(R u85 Z1060 85),(R u101 Z1999 101),(R (R Z3233 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨Z156,Z4115,Z156,Z156⟩,(R u28 (R (R Z1415 u20 20) u27 27) 28),Z2348,Z3668⟩,⟨(R u74 Z506 74),Z1636,(R (R Z2592 u113 113) u122 122),Z3868⟩,⟨Z830,Z1869,Z2862,Z3955⟩,⟨(R u85 Z1103 85),Z2042,Z3325,(R Z4029 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4067,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u57 Z2080 57),Z3495⟩,⟨⟨Z262,Z4137,Z262,Z262⟩,Z1521,Z2382,Z3746⟩,⟨(R u74 Z595 74),Z1728,Z2689,Z3903⟩,⟨Z930,(R u37 Z1913 37),Z2911,Z3977⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4084 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,Z2262,Z3563⟩,⟨⟨(R Z352 u69 69),Z4158,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1545,(R (R Z2429 u107 107) u127 127),Z3784⟩,⟨(R Z721 u80 80),Z1763,Z2769,Z3925⟩,⟨Z1031,(R u37 Z1970 37),(R (R Z3180 u58 58) u64 64),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4102 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1288,Z2333,Z3620⟩,⟨(R u74 Z492 74),Z1587,Z2511,Z3830⟩,⟨Z784,Z1824,Z2811,Z3942⟩,⟨(R u85 Z1066 85),Z2017,Z3305,(R Z4016 u127 127)⟩⟩,⟨⟨⟨Z173,Z4119,Z173,Z173⟩,(R u21 Z1462 21),Z2354,Z3689⟩,⟨Z516,(R Z1654 u92 92),(R Z2616 u59 59),Z3876⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z2875,(R Z3960 u127 127)⟩,⟨(R u85 Z1109 85),Z2046,Z3331,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3501⟩,⟨⟨(R Z298 u69 69),Z4142,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1530,Z2388,Z3759⟩,⟨Z621,Z1737,(R u37 (R u21 Z2710 21) 37),(R Z3908 u107 107)⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1933 101),(R u57 Z2926 57),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1220,(R (R Z2272 u107 107) u124 124),Z3570⟩,⟨⟨(R Z401 u80 80),Z4163,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1551,(R (R Z2456 u44 44) u64 64),Z3791⟩,⟨Z738,Z1773,Z2777,Z3929⟩,⟨(R Z1039 u92 92),Z1983,(R (R Z3205 u122 122) u125 125),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4106,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u74 Z1331 74),Z2340,Z3644⟩,⟨(R u74 Z498 74),Z1606,(R Z2563 u58 58),Z3858⟩,⟨Z790,(R Z1843 u44 44),Z2815,Z3947⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2025,(R (R Z3312 u124 124) u127 127),(R Z4021 u20 20)⟩⟩,⟨⟨⟨Z179,(R Z4124 u107 107),Z179,Z179⟩,(R (R Z1496 u89 89) u125 125),Z2362,Z3710⟩,⟨Z530,Z1659,Z2648,Z3881⟩,⟨Z901,(R u101 Z1894 101),(R Z2885 u64 64),Z3964⟩,⟨Z1128,Z2051,Z3339,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4075,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1192,Z2181,Z3517⟩,⟨⟨Z332,(R Z4147 u127 127),Z332,Z332⟩,Z1537,Z2394,Z3763⟩,⟨Z657,Z1752,(R u101 (R u85 Z2736 85) 101),Z3916⟩,⟨(R u91 Z979 91),(R u101 Z1938 101),(R u57 Z3106 57),Z3988⟩⟩,⟨⟨⟨Z88,Z4092,Z88,Z88⟩,Z1225,(R u37 Z2278 37),Z3598⟩,⟨Z406,Z1563,Z2472,Z3821⟩,⟨(R Z772 u80 80),Z1787,Z2792,(R Z3933 u115 115)⟩,⟨(R u21 Z1052 21),(R u101 Z1988 101),(R Z3210 u122 122),Z4006⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2344,Z3661⟩,⟨(R u74 Z502 74),(R u28 Z1612 28),(R (R Z2588 u113 113) u122 122),Z3862⟩,⟨Z794,Z1865,Z2830,(R Z3951 u107 107)⟩,⟨(R u21 Z1080 21),Z2030,Z3318,(R Z4025 u20 20)⟩⟩,⟨⟨⟨Z185,(R Z4128 u107 107),Z185,Z185⟩,Z1510,Z2369,Z3716⟩,⟨Z543,(R u37 (R u1 Z1678 1) 37),Z2653,Z3886⟩,⟨Z920,(R u101 Z1901 101),Z2900,Z3969⟩,⟨(R u21 Z1133 21),Z2056,Z3424,(R Z4043 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4049 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1157 85),(R u57 Z2070 57),Z3458⟩,⟨⟨Z190,(R Z4134 u115 115),Z190,Z190⟩,Z1518,Z2375,Z3737⟩,⟨(R Z560 u107 107),Z1724,(R u60 Z2664 60),Z3899⟩,⟨Z925,(R u37 Z1908 37),Z2908,(R Z3974 u115 115)⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4081,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z1204 u20 20),(R (R Z2194 u44 44) u59 59),Z3546⟩,⟨⟨(R Z348 u69 69),(R (R Z4153 u115 115) u127 127),(R Z348 u69 69),(R Z348 u69 69)⟩,Z1542,Z2406,Z3778⟩,⟨(R Z693 u10 10),Z1760,Z2766,Z3921⟩,⟨Z1021,(R u37 Z1960 37),Z3158,Z3994⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1232,Z2329,Z3611⟩,⟨(R u74 Z488 74),Z1582,(R Z2486 u80 80),Z3827⟩,⟨Z779,Z1818,Z2803,(R Z3939 u127 127)⟩,⟨(R u85 Z1061 85),(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64),Z4013⟩⟩,⟨⟨⟨Z159,Z4116,Z159,Z159⟩,Z1447,Z2349,Z3670⟩,⟨(R u74 Z507 74),Z1641,Z2600,Z3873⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,Z2865,Z3956⟩,⟨(R u85 Z1104 85),Z2043,Z3327,(R Z4030 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2117,Z3496⟩,⟨⟨Z265,Z4139,Z265,Z265⟩,Z1524,Z2383,Z3752⟩,⟨(R u74 Z606 74),Z1729,Z2692,Z3905⟩,⟨Z932,(R u37 Z1915 37),(R u57 Z2923 57),Z3979⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4085,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1216,Z2264,Z3564⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,Z1546,(R (R Z2434 u107 107) u127 127),Z3786⟩,⟨Z724,Z1765,Z2770,Z3926⟩,⟨(R Z1036 u92 92),(R u37 Z1971 37),(R (R Z3181 u58 58) u64 64),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4103,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u28 Z1289 28),Z2335,Z3632⟩,⟨(R u74 Z495 74),(R u91 Z1591 91),Z2541,Z3833⟩,⟨Z786,Z1825,Z2812,(R Z3943 u20 20)⟩,⟨(R u85 Z1068 85),Z2019,Z3306,(R Z4017 u20 20)⟩⟩,⟨⟨⟨Z175,Z4120,Z175,Z175⟩,(R u85 Z1475 85),Z2356,Z3694⟩,⟨Z519,(R (R Z1655 u80 80) u92 92),(R Z2618 u59 59),Z3878⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R Z2880 u64 64),Z3961⟩,⟨(R u85 Z1110 85),Z2048,Z3333,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4072 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3503⟩,⟨⟨Z308,Z4143,Z308,Z308⟩,Z1532,Z2389,Z3760⟩,⟨Z622,Z1749,(R u37 (R u21 Z2716 21) 37),(R Z3911 u115 115)⟩,⟨(R u91 Z967 91),(R u101 Z1934 101),(R u57 Z2928 57),Z3983⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4089 u115 115),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1221,(R (R Z2273 u107 107) u124 124),Z3581⟩,⟨⟨(R Z403 u80 80),(R Z4164 u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3810⟩,⟨Z747,Z1774,Z2778,(R Z3930 u107 107)⟩,⟨(R Z1040 u92 92),(R u101 Z1985 101),(R (R Z3206 u122 122) u125 125),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4107 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2341,Z3645⟩,⟨(R u74 Z499 74),(R u28 Z1607 28),(R Z2565 u58 58),Z3859⟩,⟨Z791,Z1848,Z2823,Z3948⟩,⟨Z1076,Z2026,(R (R Z3313 u124 124) u127 127),(R Z4022 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z4125 u107 107),Z181,Z181⟩,Z1500,Z2366,Z3712⟩,⟨(R Z533 u27 27),(R u37 (R u1 Z1666 1) 37),(R u60 Z2649 60),Z3882⟩,⟨Z902,(R u101 Z1895 101),Z2890,Z3966⟩,⟨Z1129,Z2052,Z3341,(R Z4040 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4077,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1196,Z2185,Z3519⟩,⟨⟨Z334,(R Z4148 u115 115),Z334,Z334⟩,Z1538,Z2395,Z3764⟩,⟨(R Z669 u69 69),Z1753,(R u101 (R u85 Z2742 85) 101),(R Z3917 u127 127)⟩,⟨(R Z985 u115 115),(R u101 Z1939 101),(R u57 Z3111 57),Z3990⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4093,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1226,Z2299,Z3602⟩,⟨(R u1 Z420 1),Z1569,Z2482,Z3822⟩,⟨(R Z773 u80 80),Z1788,Z2793,Z3934⟩,⟨(R u21 Z1053 21),(R u101 Z1995 101),Z3225,Z4007⟩⟩,⟨⟨⟨Z146,Z4112,Z146,Z146⟩,(R u60 (R u28 Z1407 28) 60),Z2345,Z3663⟩,⟨(R u74 Z503 74),(R u28 Z1617 28),(R (R Z2589 u113 113) u122 122),Z3863⟩,⟨Z795,Z1866,(R (R Z2858 u115 115) u127 127),Z3952⟩,⟨(R u21 Z1081 21),Z2031,Z3319,(R Z4026 u20 20)⟩⟩,⟨⟨⟨Z186,(R Z4129 u107 107),Z186,Z186⟩,Z1513,Z2371,Z3718⟩,⟨(R u91 Z544 91),(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60),Z3895⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z2901,Z3970⟩,⟨(R u21 Z1140 21),Z2057,Z3427,Z4044⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
