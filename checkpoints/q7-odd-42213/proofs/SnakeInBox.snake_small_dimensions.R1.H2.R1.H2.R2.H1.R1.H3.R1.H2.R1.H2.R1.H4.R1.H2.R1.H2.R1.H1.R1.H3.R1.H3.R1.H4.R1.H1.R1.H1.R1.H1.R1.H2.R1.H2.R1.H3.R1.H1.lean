import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 101717107974297) (lf 136905372803241) (lf 141838207991812)) (node (lf 15944596496403) (lf 127008023044231) (lf 17114833147) (lf 15944596496403)) (node (lf 999886538786652302) (lf 1728709) (lf 3522857) (lf 999886538786652302)) (node (lf 15906250925) (lf 140202699612319) (lf 131951865233436) (lf 15906250925))) (node (node (lf 1105927) (lf 16845889723) (lf 1080994217999302828) (lf 1105927)) (node (lf 47830836387863) (lf 15638012101) (lf 1139548160517701820) (lf 47830836387863)) (node (lf 10773348923201055662084) (lf 122609976533143) (lf 3244363) (lf 10773348923201055662084)) (node (lf 16040452239) (lf 1062977070778040516) (lf 138550545711156) (lf 16040452239))) (node (node (lf 40134926082057) (lf 69823216672815) (lf 140203773255855) (lf 40134926082057)) (node (lf 118208171532423) (lf 15906480269) (lf 141304359002353) (lf 118208171532423)) (node (lf 10847144907794660253702) (lf 14832853203) (lf 3309933) (lf 10847144907794660253702)) (node (lf 12148170899) (lf 1071983720075411622) (lf 2080894) (lf 12148170899))) (node (node (lf 113810124972175) (lf 125907840344261) (lf 2056403) (lf 113810124972175)) (node (lf 981886983818403986) (lf 53331750363153) (lf 3326211) (lf 981886983818403986)) (node (lf 101716705222821) (lf 139103053652125) (lf 3383707) (lf 101716705222821)) (node (lf 1499191) (lf 62129453998121) (lf 136354743648356) (lf 1499191)))) (node (node (node (lf 9798992004) (lf 136901614297241) (lf 9150666052578913616040) (lf 9798992004)) (node (lf 29138736029701) (lf 1035945575865442438) (lf 17114816699) (lf 29138736029701)) (node (lf 2080612377) (lf 1810581) (lf 3522869) (lf 2080612377)) (node (lf 12684992653) (lf 140202699514015) (lf 123155906297886) (lf 12684992653))) (node (node (lf 13355786375) (lf 1548349) (lf 69826572574823) (lf 13355786375)) (node (lf 47830836371463) (lf 1695949) (lf 210015244632126) (lf 47830836371463)) (node (lf 99517145063557) (lf 2040023) (lf 3359063) (lf 99517145063557)) (node (lf 62125695672361) (lf 1062977070777794724) (lf 123157516910646) (lf 62125695672361))) (node (node (lf 92919001325701) (lf 140200551866527) (lf 13577312605488510992464) (lf 92919001325701)) (node (lf 1253401) (lf 14027448519) (lf 141304224751857) (lf 1253401)) (node (lf 127005338443943) (lf 9224371956933029675162) (lf 3375473) (lf 127005338443943)) (node (lf 1482805) (lf 57731273498697) (lf 131954818023496) (lf 1482805))) (node (node (lf 792713258540826760) (lf 13758931077) (lf 1728691) (lf 792713258540826760)) (node (lf 6241361941) (lf 114912724066449) (lf 3547567) (lf 6241361941)) (node (lf 8560118005452542083208) (lf 53332690001999) (lf 1179664) (lf 8560118005452542083208)) (node (lf 170427993604118) (lf 128108608659657) (lf 139653412798566) (lf 170427993604118)))) (node (node (node (lf 9463472261) (lf 1116994424628740264) (lf 139104396091621) (lf 9463472261)) (node (lf 12147925139) (lf 12101424440460528091144) (lf 141304224768237) (lf 12147925139)) (node (lf 6509797401) (lf 1761367) (lf 3350935) (lf 6509797401)) (node (lf 3288719399) (lf 6510338129) (lf 123156577386536) (lf 3288719399))) (node (node (lf 13356032135) (lf 103915996946589) (lf 132507192058063) (lf 13356032135)) (node (lf 100615582834835) (lf 1679437) (lf 140204578824415) (lf 100615582834835)) (node (lf 125906229436549) (lf 1843353) (lf 3539287) (lf 125906229436549)) (node (lf 132503030849681) (lf 131407277777095) (lf 1638472) (lf 132503030849681))) (node (node (lf 7379382255801213173892) (lf 140200551768223) (lf 141303419363537) (lf 7379382255801213173892)) (node (lf 10268893321) (lf 13893165199) (lf 1157564758855909600) (lf 10268893321)) (node (lf 127005875364007) (lf 68725987057741) (lf 3424633) (lf 127005875364007)) (node (lf 103916265447589) (lf 66527500755017) (lf 125358687682646) (lf 103916265447589))) (node (node (lf 936845489248239752) (lf 47834058006599) (lf 991285) (lf 936845489248239752)) (node (lf 990878240020267148) (lf 8855446076609906933904) (lf 3522841) (lf 990878240020267148)) (node (lf 163831125229612) (lf 69825364418639) (lf 126454038577176) (lf 163831125229612)) (node (lf 105015777091735) (lf 132506789404841) (lf 105015777091735) (lf 105015777091735)))) (node (node (node (lf 11074117765) (lf 12685107355) (lf 139104396091565) (lf 11074117765)) (node (lf 99516339626117) (lf 114912455614661) (lf 141304224522429) (lf 99516339626117)) (node (lf 1351717) (lf 1540282755446259734) (lf 3490121) (lf 1351717)) (node (lf 12819226791) (lf 15504023779) (lf 109963242962996) (lf 12819226791))) (node (node (lf 40134925950981) (lf 1135011022429913260) (lf 132507191861423) (lf 40134925950981)) (node (lf 100615985488019) (lf 14832738501) (lf 1153061709118423230) (lf 100615985488019)) (node (lf 1368103) (lf 16711950537) (lf 3490145) (lf 1368103)) (node (lf 132503030800529) (lf 1071984270166999238) (lf 1884262) (lf 132503030800529))) (node (node (lf 112711552966797) (lf 1144019321196232862) (lf 8892402629997261095088) (lf 112711552966797)) (node (lf 120407194837147) (lf 1712209) (lf 3195139) (lf 120407194837147)) (node (lf 1384489) (lf 16980386013) (lf 3539321) (lf 1384489)) (node (lf 846777897163571348) (lf 66527500738633) (lf 136354475212896) (lf 846777897163571348))) (node (node (lf 14161207443) (lf 127007083520135) (lf 2039929) (lf 14161207443)) (node (lf 990895282651824268) (lf 1728659) (lf 3178789) (lf 990895282651824268)) (node (lf 12483674284) (lf 140202833862871) (lf 1277980) (lf 12483674284)) (node (lf 828762948696850582) (lf 132506789388489) (lf 828762948696850582) (lf 828762948696850582))))) (node (node (node (node (lf 1106053) (lf 136901614297269) (lf 132506789159081) (lf 1106053)) (node (lf 29138736029715) (lf 1035945575865450695) (lf 16980599003) (lf 29138736029715)) (node (lf 999903581552459926) (lf 1728661) (lf 3244331) (lf 999903581552459926)) (node (lf 12684992677) (lf 140202699579599) (lf 139648446742556) (lf 12684992677))) (node (node (lf 4765048839) (lf 12550824091) (lf 1135039063399170220) (lf 4765048839)) (node (lf 47832447000599) (lf 13490495625) (lf 1153060608667254972) (lf 47832447000599)) (node (lf 99517413531813) (lf 999917328870719638) (lf 3293515) (lf 99517413531813)) (node (lf 8781505959783715618958) (lf 1062977070778040484) (lf 1490998) (lf 8781505959783715618958))) (node (node (lf 92919001325703) (lf 69823216672799) (lf 1080995317645164718) (lf 92919001325703)) (node (lf 118209782210711) (lf 8707854109071898083468) (lf 141304359002337) (lf 118209782210711)) (node (lf 10847144912193109417990) (lf 16846135515) (lf 3211631) (lf 10847144912193109417990)) (node (lf 12550856883) (lf 1908841) (lf 123158724870216) (lf 12550856883))) (node (node (lf 96217938911367) (lf 15369576645) (lf 2056371) (lf 96217938911367)) (node (lf 981886983952621714) (lf 132505178595529) (lf 3350935) (lf 981886983952621714)) (node (lf 128105521160357) (lf 9298167940976811278492) (lf 3441023) (lf 128105521160357)) (node (lf 34638307581975) (lf 66527500509225) (lf 138553766936676) (lf 34638307581975)))) (node (node (node (lf 1089541) (lf 101716973658265) (lf 1941613) (lf 1089541)) (node (lf 99516071190675) (lf 1646665) (lf 16846119099) (lf 99516071190675)) (node (lf 6509813789) (lf 1613973) (lf 3359031) (lf 6509813789)) (node (lf 15906349229) (lf 9371954918371161194702) (lf 98967321215016) (lf 15906349229))) (node (node (lf 13355835527) (lf 103916399665309) (lf 69826572574799) (lf 13355835527)) (node (lf 47832447049751) (lf 1794253) (lf 210015244501054) (lf 47832447049751)) (node (lf 125906229469349) (lf 1761433) (lf 3424599) (lf 125906229469349)) (node (lf 62125695639569) (lf 1892455) (lf 125356540198966) (lf 62125695639569))) (node (node (lf 92919001391241) (lf 105015642808479) (lf 13577312605488242360368) (lf 92919001391241)) (node (lf 1677910037) (lf 16040730831) (lf 141304224751841) (lf 1677910037)) (node (lf 100616656707719) (lf 1810525) (lf 3457393) (lf 100616656707719)) (node (lf 1387141674136010772) (lf 66528037642343) (lf 136352864600136) (lf 1387141674136010772))) (node (node (lf 936828446616682632) (lf 15369543813) (lf 137454121795762) (lf 936828446616682632)) (node (lf 6241624093) (lf 123709085556881) (lf 3383707) (lf 6241624093)) (node (lf 8560118009301034123400) (lf 69825498701911) (lf 98966247473176) (lf 8560118009301034123400)) (node (lf 101717107957927) (lf 128108608659625) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 10000343173) (lf 1116994424628641944) (lf 132507057823949) (lf 10000343173)) (node (lf 99516339658901) (lf 12101532526851584983048) (lf 141304224768189) (lf 99516339658901)) (node (lf 6509797393) (lf 188022797295686) (lf 3178821) (lf 6509797393)) (node (lf 11879702695) (lf 1585320401457348688) (lf 126455112319016) (lf 11879702695))) (node (node (lf 7305658333200028598407) (lf 139100905971885) (lf 132507192058031) (lf 7305658333200028598407)) (node (lf 87421443301511) (lf 6241755205) (lf 140204578824383) (lf 87421443301511)) (node (lf 810742502202318980) (lf 2040009) (lf 3440987) (lf 810742502202318980)) (node (lf 97318390276241) (lf 128108608413863) (lf 1753174) (lf 97318390276241))) (node (node (lf 95117487743109) (lf 860289795624386718) (lf 141303419347177) (lf 95117487743109)) (node (lf 828746454143238280) (lf 16040845519) (lf 1157563659344281824) (lf 828746454143238280)) (node (lf 127005338427527) (lf 53332555702301) (lf 3449251) (lf 127005338427527)) (node (lf 101716973625493) (lf 66527500754985) (lf 125359358771296) (lf 101716973625493))) (node (node (lf 10134659219) (lf 56630687899719) (lf 1024101) (lf 10134659219)) (node (lf 990895282651873428) (lf 8855446076609772716176) (lf 3211553) (lf 990895282651873428)) (node (lf 1433773) (lf 69825364418591) (lf 86871887822876) (lf 1433773)) (node (lf 101717107859607) (lf 136904835915945) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 13221601413) (lf 16845873339) (lf 139104127590605) (lf 13221601413)) (node (lf 12147990677) (lf 13490512069) (lf 1153060609606910172) (lf 12147990677)) (node (lf 29140078370853) (lf 1540282755446259734) (lf 3539273) (lf 29140078370853)) (node (lf 11745419407) (lf 1876069) (lf 123157382692916) (lf 11745419407))) (node (node (lf 22541666230281) (lf 1135011022429847708) (lf 140203773452495) (lf 22541666230281)) (node (lf 118208171532435) (lf 15906480325) (lf 1153061708313116862) (lf 118208171532435)) (node (lf 30239724216359) (lf 1117015867253129368) (lf 3514795) (lf 30239724216359)) (node (lf 1080961229026328720) (lf 1071984270166999206) (lf 1966192) (lf 1080961229026328720))) (node (node (lf 918828892453707908) (lf 1144019320927797406) (lf 9445818464107209818288) (lf 918828892453707908)) (node (lf 102815008776339) (lf 62127843434569) (lf 3227907) (lf 102815008776339)) (node (lf 26940786663433) (lf 16980353229) (lf 3187075) (lf 26940786663433)) (node (lf 828761849185206420) (lf 66527500738601) (lf 138553498501216) (lf 828761849185206420))) (node (node (lf 14161240211) (lf 127008023109831) (lf 25233924200) (lf 14161240211)) (node (lf 105014032031895) (lf 14698602707) (lf 3211559) (lf 105014032031895)) (node (lf 7315267629) (lf 140202833862863) (lf 109961632350236) (lf 7315267629)) (node (lf 855785096552431766) (lf 132506789388457) (lf 855785096552431766) (lf 855785096552431766))))) (node (node (node (node (lf 1204357) (lf 101717107875993) (lf 8855486620552901755048) (lf 1204357)) (node (lf 15944596496389) (lf 963883583378350214) (lf 16980598971) (lf 15944596496389)) (node (lf 999903581552459918) (lf 14161584277) (lf 3309867) (lf 999903581552459918)) (node (lf 11611185293) (lf 122609976598687) (lf 100066161770526) (lf 11611185293))) (node (node (lf 10134560903) (lf 16845856923) (lf 1135037413527748780) (lf 10134560903)) (node (lf 47830836371475) (lf 8560226109437932765320) (lf 2089087) (lf 47830836371475)) (node (lf 95119098552453) (lf 1843415) (lf 3342667) (lf 95119098552453)) (node (lf 1450033) (lf 1044961022799544484) (lf 109963377180726) (lf 1450033))) (node (node (lf 84122371432581) (lf 105015911309471) (lf 1144046262788145326) (lf 84122371432581)) (node (lf 118209782145159) (lf 5302181903) (lf 141304358969585) (lf 118209782145159)) (node (lf 100617059377319) (lf 14967070875) (lf 3244399) (lf 100617059377319)) (node (lf 12282388627) (lf 62129454243941) (lf 125357748158536) (lf 12282388627))) (node (node (lf 113810124955783) (lf 125907571875973) (lf 1859795) (lf 113810124955783)) (node (lf 1286173) (lf 123709085573265) (lf 3449251) (lf 1286173)) (node (lf 8560118009301034123428) (lf 1826911) (lf 3506559) (lf 8560118009301034123428)) (node (lf 170428463505446) (lf 132506789404901) (lf 131956831289446) (lf 170428463505446)))) (node (node (node (lf 4630585349) (lf 136901614280873) (lf 68727060930605) (lf 4630585349)) (node (lf 99516339626131) (lf 44535120453641) (lf 1144052860663316666) (lf 99516339626131)) (node (lf 6509813785) (lf 14832672917) (lf 3506487) (lf 6509813785)) (node (lf 15906218125) (lf 8265145767599913156766) (lf 1376296) (lf 15906218125))) (node (node (lf 11208417415) (lf 139100906021045) (lf 13503584176538181550126) (lf 11208417415)) (node (lf 47832446984199) (lf 1794255) (lf 1720444884026638398) (lf 47832446984199)) (node (lf 125905424130181) (lf 1843401) (lf 3473751) (lf 125905424130181)) (node (lf 97318524493969) (lf 1612349146718330950) (lf 136351656640566) (lf 97318524493969))) (node (node (lf 110512261177481) (lf 140200551833775) (lf 13577312604388730732592) (lf 110512261177481)) (node (lf 1677893641) (lf 14966972615) (lf 141304224686305) (lf 1677893641)) (node (lf 127005875314855) (lf 68725987057755) (lf 3482023) (lf 127005875314855)) (node (lf 103916265447603) (lf 62129454243913) (lf 139651399532616) (lf 103916265447603))) (node (node (lf 936845489248256140) (lf 1026932878649892996) (lf 1024121) (lf 936845489248256140)) (node (lf 103914386137229) (lf 132505178546321) (lf 3375385) (lf 103914386137229)) (node (lf 8560118009301034107016) (lf 53332690001951) (lf 1245208) (lf 8560118009301034107016)) (node (lf 101717107957911) (lf 136905372803303) (lf 101717107957911) (lf 101717107957911)))) (node (node (node (lf 11074084997) (lf 12819341499) (lf 132507057823917) (lf 11074084997)) (node (lf 10537345173) (lf 12101532530700077023240) (lf 139105067180253) (lf 10537345173)) (node (lf 6509764625) (lf 188022797295638) (lf 3375433) (lf 6509764625)) (node (lf 12819243183) (lf 17248821457) (lf 131952670539816) (lf 12819243183))) (node (node (lf 1122313) (lf 139100905971869) (lf 140203907735759) (lf 1122313)) (node (lf 100615985504407) (lf 7315497029) (lf 1153061709118554334) (lf 100615985504407)) (node (lf 1026915284316102788) (lf 1646745) (lf 3318163) (lf 1026915284316102788)) (node (lf 132503030833321) (lf 127008828350631) (lf 1835104) (lf 132503030833321))) (node (node (lf 95118293082253) (lf 1144019321196298414) (lf 9445818464107210014928) (lf 95118293082253)) (node (lf 87421711769747) (lf 16040714383) (lf 3162371) (lf 87421711769747)) (node (lf 127005875298439) (lf 16980353243) (lf 3473785) (lf 127005875298439)) (node (lf 103915996881045) (lf 57731273269289) (lf 126458870415456) (lf 103915996881045))) (node (node (lf 14161191059) (lf 47833655336967) (lf 1024053) (lf 14161191059)) (node (lf 990895282651873420) (lf 1761491) (lf 3244321) (lf 990895282651873420)) (node (lf 1532077) (lf 140202833862875) (lf 98966515908636) (lf 1532077)) (node (lf 855785096552530086) (lf 128108608430249) (lf 855785096552530086) (lf 855785096552530086)))) (node (node (node (lf 11074183301) (lf 12819325107) (lf 139104127590573) (lf 11074183301)) (node (lf 12147925125) (lf 13490512009) (lf 1153060609606910140) (lf 12147925125)) (node (lf 29139809902597) (lf 14967038151) (lf 3162443) (lf 29139809902597)) (node (lf 16040452263) (lf 130307766132901) (lf 125356405981236) (lf 16040452263))) (node (node (lf 40133852274697) (lf 1564735) (lf 140203773452463) (lf 40133852274697)) (node (lf 118209782145171) (lf 13758931085) (lf 1148555359906676926) (lf 118209782145171)) (node (lf 30239321546759) (lf 1558297154291458074) (lf 3359079) (lf 30239321546759)) (node (lf 12282405043) (lf 1044962122311188646) (lf 2031736) (lf 12282405043))) (node (node (lf 87420906365063) (lf 1613893) (lf 9445818464106941382832) (lf 87420906365063)) (node (lf 120409073901723) (lf 62128917192781) (lf 3252619) (lf 120409073901723)) (node (lf 10920940888539839889416) (lf 14832738461) (lf 3219847) (lf 10920940888539839889416)) (node (lf 846776247694688404) (lf 66528037642313) (lf 139653010145376) (lf 846776247694688404))) (node (node (lf 7748434236364146507923) (lf 118211393151111) (lf 17249018041) (lf 7748434236364146507923)) (node (lf 105014031999119) (lf 14430134419) (lf 3309863) (lf 105014031999119)) (node (lf 11879686309) (lf 140202833862815) (lf 123155772080156) (lf 11879686309)) (node (lf 855784546461073558) (lf 136904835899561) (lf 855784546461073558) (lf 855784546461073558))))) (node (node (node (node (lf 1204359) (lf 136901614297257) (lf 9150666052579047833768) (lf 1204359)) (node (lf 29139004497941) (lf 1035941177416278150) (lf 17114816731) (lf 29139004497941)) (node (lf 999903581552427150) (lf 1810629) (lf 3375413) (lf 999903581552427150)) (node (lf 15906218149) (lf 140202699579551) (lf 1294366) (lf 15906218149))) (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 1957999) (lf 11208302727)) (node (lf 47832446984211) (lf 181425459019852) (lf 210015244632158) (lf 47832446984211)) (node (lf 125905692598437) (lf 1761481) (lf 3359055) (lf 125905692598437)) (node (lf 62125695688745) (lf 1062975421309026468) (lf 117659958689846) (lf 62125695688745))) (node (node (lf 92918464454789) (lf 140200551866551) (lf 1974385) (lf 92918464454789)) (node (lf 7895918115861830975622) (lf 100949364644900102929432590) (lf 141304358969569) (lf 7895918115861830975622)) (node (lf 96218610196615) (lf 16846119067) (lf 3342703) (lf 96218610196615)) (node (lf 12550824083) (lf 66527500755045) (lf 126457259802696) (lf 12550824083))) (node (node (lf 113811198828687) (lf 15369609413) (lf 1859763) (lf 113811198828687)) (node (lf 1946378261) (lf 132505178595473) (lf 3482023) (lf 1946378261)) (node (lf 8560081976655523119240) (lf 53332690034775) (lf 3539327) (lf 8560081976655523119240)) (node (lf 170428463505430) (lf 136904835916005) (lf 136354877866086) (lf 170428463505430)))) (node (node (node (lf 4630814725) (lf 833265998702641304) (lf 13429788191944442740780) (lf 4630814725)) (node (lf 10537312403) (lf 12101532530700077023300) (lf 2072701) (lf 10537312403)) (node (lf 1946361873) (lf 120960373522580) (lf 3522871) (lf 1946361873)) (node (lf 1433647) (lf 1843297) (lf 109962437656616) (lf 1433647))) (node (node (lf 13355901063) (lf 139100906021021) (lf 140203907735783) (lf 13355901063)) (node (lf 87421443301523) (lf 14631420108) (lf 141304358887615) (lf 87421443301523)) (node (lf 125906229502117) (lf 2040033) (lf 3490135) (lf 125906229502117)) (node (lf 132503030849705) (lf 1612345848116068390) (lf 138550679928886) (lf 132503030849705))) (node (node (lf 110512261243017) (lf 140200551833759) (lf 132507192107241) (lf 110512261243017)) (node (lf 1261021641035644936) (lf 16040714439) (lf 1157564759124345056) (lf 1261021641035644936)) (node (lf 127004935774343) (lf 53332555816989) (lf 3375481) (lf 127004935774343)) (node (lf 103915996995749) (lf 62129454243881) (lf 123159664394326) (lf 103915996995749))) (node (node (lf 936845489248256136) (lf 1630279) (lf 991333) (lf 936845489248256136)) (node (lf 846763051944411276) (lf 8855446076609906966728) (lf 3473689) (lf 846763051944411276)) (node (lf 385069) (lf 69825364451415) (lf 109961363914776) (lf 385069)) (node (lf 105015777091751) (lf 132506789404873) (lf 105015777091751) (lf 105015777091751)))) (node (node (node (lf 13221568645) (lf 12685107379) (lf 139104396091597) (lf 13221568645)) (node (lf 12147957909) (lf 12101532530700077006856) (lf 141304224653501) (lf 12147957909)) (node (lf 1297053187236364304) (lf 188022327394326) (lf 3457353) (lf 1297053187236364304)) (node (lf 16040468655) (lf 1153045214564942032) (lf 1474612) (lf 16040468655))) (node (node (lf 40134925950983) (lf 139100905906333) (lf 140203907735727) (lf 40134925950983)) (node (lf 100615582834823) (lf 14027432077) (lf 1153061709118554302) (lf 100615582834823)) (node (lf 1026919682631049348) (lf 2039961) (lf 3375457) (lf 1026919682631049348)) (node (lf 132503030833297) (lf 131407143297191) (lf 1867876) (lf 132503030833297))) (node (node (lf 112710479126669) (lf 1144019321196298398) (lf 9445818464107210014896) (lf 112710479126669)) (node (lf 102815008792731) (lf 8781650092566125265038) (lf 3187075) (lf 102815008792731)) (node (lf 819750800968704134) (lf 14832853149) (lf 3506553) (lf 819750800968704134)) (node (lf 846777897163571364) (lf 66528037642341) (lf 131956428636256) (lf 846777897163571364))) (node (node (lf 10403111059) (lf 127007486189767) (lf 827445) (lf 10403111059)) (node (lf 8117414155484147122316) (lf 1794259) (lf 3326241) (lf 8117414155484147122316)) (node (lf 1532079) (lf 123710025195679) (lf 100066027552796) (lf 1532079)) (node (lf 855785096552530070) (lf 136905372803301) (lf 855785096552530070) (lf 855785096552530070)))) (node (node (node (lf 13221798021) (lf 12819325083) (lf 130307497500845) (lf 13221798021)) (node (lf 1237015) (lf 14027399365) (lf 1153060609606779068) (lf 1237015)) (node (lf 55528894308389) (lf 14430036119) (lf 3195211) (lf 55528894308389)) (node (lf 16040583343) (lf 130307497435301) (lf 126455917625396) (lf 16040583343))) (node (node (lf 40134926016521) (lf 69823216705591) (lf 131407143362735) (lf 40134926016521)) (node (lf 100615985488007) (lf 15906611405) (lf 141304359002361) (lf 100615985488007)) (node (lf 56628540153895) (lf 14967087323) (lf 3457383) (lf 56628540153895)) (node (lf 12550840499) (lf 1071984270166769830) (lf 2064508) (lf 12550840499))) (node (node (lf 96217938927759) (lf 1459221259950268420) (lf 2056419) (lf 96217938927759)) (node (lf 981886983952629915) (lf 62128917192777) (lf 3293443) (lf 981886983952629915)) (node (lf 10920940892388331913224) (lf 16980353181) (lf 3359103) (lf 10920940892388331913224)) (node (lf 846777897163456660) (lf 66528037642281) (lf 131956697071716) (lf 846777897163456660))) (node (node (lf 1220629) (lf 127007486173319) (lf 140754200363192) (lf 1220629)) (node (lf 855771350710796430) (lf 1810643) (lf 3375401) (lf 855771350710796430)) (node (lf 12685025453) (lf 122610245099679) (lf 126454307012636) (lf 12685025453)) (node (lf 101717107974313) (lf 128108474212521) (lf 101717107974313) (lf 101717107974313))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7da2f5c2730625 0x4a40ef45ed837a 0x61407740998132 0xdb418c45ef8306) (w 0x17ce2b085288be3 0x14b4273853f075d 0x142e2b0850a89cf 0x5c4120813b03c9)) (q (w 0x137427c85030242 0x426a84db09ae 0x4ee23383ba8243 0x77409581230841) (w 0x13e623483050576 0x12aa296c5f309d9 0x139629584e50ac6 0x126a29fc0ab03cd))) (q (q (w 0x15842af45f58902 0x17de27283148abf 0x17e60e281c301c1 0x17d22f8c0a10be1) (w 0x132c2da45fb897e 0x17fe105858c8bfb 0x16f4300c3330b61 0x181625f85be8c07)) (q (w 0x120424f46078b82 0x1204119849e8c13 0xf2c225460b8986 0x183e30385bc8c1b) (w 0x16c2308c24f03ed 0x5341de4613866a 0x14e629d85388c2b 0x127230bc5ff0ad9)))) (q (q (q (w 0x48c0bc46198902 0x15d604b85748c37 0x165a30ec4110945 0x14d429145ff8bfe) (w 0x14160b882a70a0a 0x2230fc1c103b1 0xb1418946218122 0x188e11a849e858b)) (q (w 0xefa2bac0950ae9 0x8d40ec4625829a 0x91c0bc4627837a 0x774234830e8c53) (w 0x11fa315c12b04c6 0x83423f462d897e 0x15462a985508c5f 0xc5229ec5610a79))) (q (q (w 0x1882318c4eb0a52 0xd141c54621813a 0xd1608380ff059a 0x143c18d84e90a61) (w 0x18ce13183a48717 0x14aa31ac48b08d5 0x14ae18985630aa6 0x154e27585290625)) (q (w 0x5e22b1c4810969 0x126418746378466 0x12660ed81df08d2 0x76431bc22d0c6d) (w 0x18ee30d81da8c73 0xc4a31ec1bd03b5 0x6fc0bc463f86d6 0x190e20d83a08c83))))) (q (q (q (q (w 0x1916117823702f1 0x1f2270c4e309c1 0x60c0bc44e38382 0x17b40ed81d9048a) (w 0x2340044647837a 0x192e0e1846a8c93 0x1434297c53b0a5d 0x236046861e8a1b)) (q (w 0x5e230fc23d0955 0xc7425d464d8386 0x87610e846a863b 0x1612327c48902f1) (w 0xc6404f80a3068a 0x145427585290be2 0xb7c02083e1052a 0x7a2275c38f04de))) (q (q (w 0x28c18c850d8a1a 0x161619985a48a53 0x14a22d2c36b09d5 0x11742dd45f186d6) (w 0x194619982850592 0x194430184eb0b19 0x55c0cd81990326 0x13ae1b5803108f2)) (q (w 0xe3c08683450b0d 0x1946199828505a2 0x1462329c3330509 0x14a42d145198a76) (w 0x13c229dc5c106d6 0x136c00044f189d2 0x35c08144db89ba 0x18d617d863489bb)))) (q (q (q (w 0x19360a8864d03ed 0x140232ac1bd03ad 0x13a4287450189d2 0x195e0e080088a1f) (w 0x5e204cc1d90132 0xf8414a46598292 0x1976020865b85be 0x1952274c4e90a11)) (q (w 0x140c0b84509825e 0x140e020829282e3 0x5e2290c521054d 0x26432fc2310456) (w 0x4a432b4099841a 0x15e232bc1df03b2 0x86c31d46618cbe 0x15342a5463b88c6))) (q (q (w 0xd2606c83488a97 0x572331c4870702 0xf8432d851b0a02 0x16c42c685bb0082) (w 0x199600e81d88a37 0x145a333c18303b1 0x153627785178a9a 0x17b2334c2030ca9)) (q (w 0x10741d1466b8406 0x19be08885788cdb 0x135626b84d50001 0x19a40ec801d0c91) (w 0x135e0de82030cbe 0x135a324c09f0631 0x2640ab44d782a2 0x47c1d285b68133)))))) (q (q (q (q (q (w 0x120425b46718232 0xca427585b28ce7 0xca432944eb8b82 0x54433984ea8ca7) (w 0x15b41db81990292 0x19442b646758766 0x7bc33981f30622 0x11fc018867502ae)) (q (w 0x146a328c3b70766 0x165c2db8333023e 0x158c29d46758b1a 0xc441378285059a) (w 0x4e4328814d0666 0x14ee2b683b70062 0x14ec328c3290b65 0x5e4248864a8a77))) (q (q (w 0x19c433683a30602 0x165c33a851b0232 0x9bc19984c90b1a 0x14ec1da83b30272) (w 0xc060a8814d0ada 0x16ca325c4770b6d 0xc0419485a30be2 0x181c2b6813904de)) (q (w 0x195a180c53b091e 0x17c60a4820d0c6e 0xa12303c48f0c0d 0x16942dd46718652) (w 0x18e22d2c19902a2 0x180a31cc157037a 0x16cc23e86390b4a 0xccc33882d104f6)))) (q (q (q (w 0x188426484bf08f2 0x14ec18086070062 0x163229dc1590ada 0xc04310853b0be2) (w 0x5c00443018062 0x5b423481c1061e 0x195c091817f03b6 0xbe4004453b8c42)) (q (w 0x18840ed846b0252 0x2641b1853b0c82 0xccc14282a9055a 0x83432b863b0652) (w 0xed41d9814d0292 0x12ea04cc0310c42 0xc041db848d08fa 0xc414282cd055a))) (q (q (w 0x169613583a48a77 0x109422c84cf09d5 0x12f417c80090b4a 0x7340e8853b08d6) (w 0x15b41da83b70766 0x5cc1c783010132 0x5440c9819902ee 0xa1416682c90552)) (q (w 0x133a0e6c0310666 0x169429dc42508b2 0x118c0e084bd0012 0xaa4310838f03b6) (w 0x11fc14282cd0592 0x181e08885828be3 0x14ee00481310a75 0xaa423584bd05f2))))) (q (q (q (q (w 0x11fc14282cd0592 0xccc0e685f1039e 0xe3c0b981990326 0xecc1db83b50602) (w 0x131428d41cf8062 0x17c408c81cf091a 0x4e413781cd08fe 0x15b41da83b70766)) (q (w 0x5cc1c783010132 0xab40c9819902ee 0xca40188333050a 0x11f425d84ea839b) (w 0xa1416683b70766 0x14ea0e7c56d0062 0x77c23181c1097a 0xecc0e7847f03b2))) (q (q (w 0xc0404c8621076e 0x64c0cc8173071e 0xb2415481cd02a2 0xccc1948285059a) (w 0x135c33741cd8062 0xe3c04c81cd02ae 0x266180856d0062 0x3ca0e6c24f0979)) (q (w 0x15403641cf81aa 0x131623a85be876b 0x131226bc1b700d9 0x11dc2f143018602) (w 0xbe40e2846a89d7 0x23c06a807c8a37 0x26418085968a77 0xc0612484bc8133)))) (q (q (q (w 0x1aa04cc3370131 0x132422e4045808a 0x36606c80f28be3 0x88e112822308d5) (w 0xc0210cc2190471 0xb3432942258912 0x55c0cc84bb0473 0x11d42cd43018062)) (q (w 0xcbc2ed4639865e 0x12d231cc4810c72 0x18bc01886390472 0xecc1db80990602) (w 0x166c23a85da8473 0x12ec16682850672 0x7bc1018673063a 0x2641db80310472))) (q (q (w 0x17720f7c3b308fe 0x2640f78239865e 0xc06101847e83df 0x16d211cc0990471) (w 0x2640f78239098e 0x8e621484a683df 0xc760b9817504b1 0xce61f383990779)) (q (w 0x12d60028003018d 0x5e231cc05501f1 0x85411d463b887a 0x6f433286688477) (w 0x195e17b80e08c83 0xc6017803103f1 0xeea332c2cf0889 0x9bc1e046718732))))))) (q (q (q (q (q (q (w 0x19de02f81a28ceb 0x153a33cc15103e9 0x35c113467b8be6 0xf8c1e985c6844f) (w 0x19fe208849c8cfb 0x12da340c0290779 0x119c0eb468388be 0x1a1e23381da8d0b)) (q (w 0xa5a270c4e10001 0x5540fc4689807e 0x1a3602f81068d17 0x18a212cc21504b1) (w 0x4c40ed4629849a 0x1a4621384b68d1f 0x93425b819d03e9 0x6640fc424d8902))) (q (q (w 0x9640ccc1bd0bda 0x199c0ed42598bda 0x17b631485ec8ccf 0x962349c273075d) (w 0x6f40ec81990c8e 0x6f4126863684b3 0x191e01681f4849b 0x1a5620982610741)) (q (w 0x172234bc3990771 0x184234cc3e307be 0xe9a308c1bd016a 0x12e234dc49b08be) (w 0x1a7632781790492 0x1902308c2010c21 0xf2434946418406 0xb161b882c48d27)))) (q (q (q (w 0x226fc4df0001 0x1474153400189b2 0x147628f82a689b3 0xa9a28fc523054d) (w 0x149c16342a78a4a 0xcf6299833c858f 0x1362163c561058d 0x157400044d98ab6)) (q (w 0x14762ae851c8003 0x147a26fc53509bd 0x144427b451f8a6a 0x144632681fa89ef) (w 0x148e2b3850f03cd 0x1084292c18b093d 0x6ee0ca81ba8a4f 0x7da299c2430a7d))) (q (q (w 0x67c12941f78c52 0x14d624085630972 0x1712094c12903b5 0x126a1ebc3d707ba) (w 0x11c42ce45278a4e 0xd7c251453f88de 0xf0421384a88ab7 0x740eb455d88be)) (q (w 0x158616f8296803b 0x89a2e2c4810971 0x2ec03e464d837e 0x1504207407d85fa) (w 0x121424f42fd8a3e 0x147e030806c881f 0x16da2a0c2bd00b5 0xafc24f446f88de))))) (q (q (q (q (w 0x1a8621483ac8d3f 0x84a351c0c30b0d 0x1a960ef81dd037a 0x158a33bc24b0ced) (w 0x93c2e246a78982 0x161c1c385c08d53 0x1ab627885588d57 0x1abe0ee8463093d)) (q (w 0x16fc2e084c10b75 0x1ab6356847a8d63 0xa52359c2f5061d 0x7c00446b58082) (w 0x1ae60a881fc8d6f 0x182235dc46d0b7d 0x5441dd46098982 0xbd419146bd8866))) (q (q (w 0x1b0621384a68d7f 0xef41dc819d02f1 0x127c20c845f090a 0x11bc2de46c38946) (w 0x1b1e242849c8d8b 0x4d2364c3290d89 0x1b2e10186550c82 0x1272366c433077d)) (q (w 0x1b3e0bc86370832 0x792368c25d0525 0x12fc30c41e58a1e 0x1b5623985be8da7) (w 0x6740ab46d78b6e 0x76236cc3bd0772 0x1a7c369401d803a 0x1b6e1a1848c8d3f)))) (q (q (q (w 0x1b7620b835b0be9 0x1b7e0d8805f00d9 0x12de21b8251096d 0x1b86101824d0d95) (w 0x76233cc24b0cf1 0x16ca371c09b0cbe 0x61c33446c98d92 0x120412686e1093a)) (q (w 0x77224ec203097e 0xb2c22246e1861a 0x1b9e0a281f48dcb 0xee40f7c1ef0775) (w 0xc8414246e9894a 0x38a166c02f059a 0xe7c187407780ee 0x1bc008805a81c7))) (q (q (w 0x5dc12d405b80da 0x104424d425784ae 0x76c00f813484b7 0x9c34043218cce) (w 0x163c1e885928d03 0x76c33381348dd7 0x1bbe20e84a08ddb 0x162a378c2f7061d)) (q (w 0x109c112458b88e2 0x105409783a2844b 0x1bd61ee85948de7 0xeea37bc3ed08fd) (w 0xe8a04cc3b90132 0xfdc23f46f98732 0x1bf61cc83a08df7 0x191c33546ff87ce)))))) (q (q (q (q (q (w 0x132437d4647837a 0xf9c1cc80988df7 0x9c416282c68e03 0xc5a162c5f30856) (w 0x145414a42c78be6 0x8c611885088857 0x11aa284c0a3062d 0x70435b47038732)) (q (w 0x1ade18781df03b2 0x11ea21bc4370975 0x12f233dc5090cf6 0x9dc1dc47058902) (w 0x82c09581de84ef 0x10d41c484ba8e0f 0x12de24084b68e13 0xc6a025c04b01a5))) (q (q (w 0x304191431b8146 0x1c3620883a28e17 0xc8a387c45f0dd1 0x1044363427d84fa) (w 0x1c460c684228d8f 0x14ca389c3990749 0x108a1c5c0ab0716 0x27c0f345338316)) (q (w 0x1c5e18581da8e2b 0x1bf225bc4c1096d 0x10e422b46fd84c6 0x1c6e0a681688e33) (w 0x11fa38ec4cd0c39 0x130c2fa471f8992 0x5340fc472186b2 0x1c961f6871e8e47)))) (q (q (q (w 0x22e095808b03b5 0x18f2393c1ff03b1 0xe9231ec1ff0256 0x924326430b8616) (w 0x19360bc864f0cbe 0x1ca609581bf03ad 0x191421981af08ad 0x6bc0b5472b8946)) (q (w 0x904282472d8292 0x7c0994241847e 0xe8c1d081830a0b 0x104430e849b08be) (w 0x8d42bc472f8992 0x1cce14586028e63 0x138a39ac3dd08f5 0x5e239bc2f90122))) (q (q (w 0x92c12286370dde 0x38610f80e08ddf 0x1ce61e883dd0bc9 0x79a39dc6290ce5) (w 0x8540bc41e78146 0x126e24f849b0316 0x59a070c0e10201 0x1cf602381250366)) (q (w 0x110e0d082d50885 0x4a239fc36b0629 0x199c2f64129813a 0x7fc0de81288bdb) (w 0x1d0e1b283148e83 0x19b2338c1510ce1 0x25c0254745825e 0x131e263847e8097))))) (q (q (q (q (w 0x35617c80d509c5 0xa12366c1490d99 0x1d261dd8747859e 0x1bfa3a5c4270891) (w 0x70c1134307860e 0x1c461608710844f 0x1cb2323c2030c8d 0x82c045472d87e2)) (q (w 0x1b361f886cc8117 0x1a7a1e2c3c50d41 0xdc4162469f8902 0x1a861f8872a858b) (w 0xbc617982a905e1 0x1a7a045c1c10115 0xfdc39742f3897e 0xb1616d82c48d3f))) (q (q (w 0x1cae15c82bd01e9 0x128c357846101c5 0x8d41af872f893e 0x10e4157474d8136) (w 0x58c0b0829f08ba 0xaec09a842104da 0xc3c0ec8179003e 0x118c2428483030e)) (q (w 0x188c35784a308c2 0x5861af809b046a 0x168a0b1c67d0dd5 0x81c23f429f8d46) (w 0x132430e81608873 0x128a22ec35f046a 0x19bc2da46238576 0xcdc2b6845d065e)))) (q (q (q (w 0x14b6296850888bb 0x153a1d6c2730759 0x28c06745538aa6 0x106411984a28cfb) (w 0x10c0a581688d47 0xc5e13983168d5f 0xa6e310829b061d 0x1722375c0a703d1)) (q (w 0xf5e1eb85df07b2 0x12f22efc43d077d 0xdcc18a474f887a 0xf023a9c0ab0ea3) (w 0x5ec17e463b8c76 0x1c9a0bdc4490896 0x2843a84727837a 0x1aa626186a88ea3))) (q (q (w 0x5023aac465061d 0x7e20a0c4df09fa 0xae431144df8276 0x5ac00a81648573) (w 0x6340c580f8802b 0x13f632c83be831b 0xc4a03dc07b0cad 0xdc61b8862384e2)) (q (w 0xef232bc1ff0ca9 0x12f20a7c14f0502 0x27418747578c52 0x55e0ab83c08eb3) (w 0xa123adc1390781 0xfac1d1475d8052 0x1c2e140870a8ebf 0xf040fe826f0c91)))))))) (q (q (q (q (q (q (q (w 0xe8c28283a08c93 0x1d8613583a68a0b 0x1562053c0a70629 0x17cc2f541e583ca) (w 0x1d9608c81ca8ec7 0x1d9e16f836b0725 0x14ae139852b0471 0xc6a3b4c02b050d)) (q (w 0x2e429d431b86d6 0xa5a29dc2f9038a 0xdf4354476b8082 0xb4402e828886fb) (w 0x170202ec2a500de 0x16d42d1858706fa 0x57c0c881428513 0xec0af414382ba))) (q (q (w 0x24c10086268077 0x8040de85ec8323 0x17042bc85a30126 0x6442d140938b2e) (w 0xef20c8c5bf0af2 0x46c09042a582aa 0x69c0b8411b823e 0x1d9434d41218352)) (q (w 0x5c6208861d0452 0x16d21bec4cd0b69 0x161a261c5c10986 0x17b624085a3039a) (w 0x161a313c45f0741 0x18462b685c10c22 0x1384007800d02b9 0x69c226400d8dd6)))) (q (q (q (w 0x168a007c449085a 0x27c18b41a78c22 0x184605f81fa862f 0x1284160818d0841) (w 0x19da354c0f90c12 0x19de0a881b10866 0x1aa611a84810d51 0x18dc21bc251086d)) (q (w 0x1db612881788dd7 0x41a3b7c6290971 0x196059806501c2 0xea2070c3eb0e25) (w 0x1712389c3fb0822 0x110c083477184a2 0x1dd612884ba8ee7 0x18223a7c2510e9d))) (q (q (w 0x382304c4c10dd6 0x18a437340e18256 0x6bc0da81788dcf 0x15406b81788dd7) (w 0x3ce32280f901e6 0x5e232bc12b0cad 0xaba3bbc24b048a 0xca1c0c3810712)) (q (w 0x128a019c14700c6 0x106c15747798306 0x1df616c82968ef7 0x1c8a019c0430065) (w 0x119c30a41c5838a 0x221fac3f50e46 0x1e0605f877f8172 0x5aa0a5c14b0c21))))) (q (q (q (q (w 0x2fc00446118dd6 0xa740e186108f07 0x100c0a683f50e46 0x1ddc26e8178853b) (w 0xfec208862687eb 0x1d241de440384b6 0x1d740b544dd87e6 0x5e40da829d0c23)) (q (w 0x18540cf8665059e 0x119c0fd83f30276 0x19b20dac1f90386 0x10cc1dd4127824e) (w 0x139e2738508853b 0x14260d7814702d5 0x10ae16282710855 0xe8a313c4cd04b5))) (q (q (w 0x5e23a4c41107f6 0x19b40bc4785883a 0x64c31b87290d0a 0xffc394c16902da) (w 0x18da1ffc12b009e 0x1ba23b8c1df0ee2 0x14d23c3c3f3087a 0x1dc60ef822d0ee2)) (q (w 0x12a625484270775 0x186a394c12b0e51 0x186e0ec81df037e 0x110425e47898cbe) (w 0x12402180088f17 0x10e04583fb0e52 0xa72394c3990e91 0xefa3a4c1790cb2)))) (q (q (q (w 0x9cc1e2478d884e 0x41c22184bc878b 0x1e460a684dc8f1f 0x1c8c0fd84af0275) (w 0xc40044793829a 0x1e561f987928063 0x7f23cbc36b0a55 0x9bc3c647998496)) (q (w 0x1e6e14283c08f1b 0x19ce21e82510ce5 0x223cec41d0c31 0x172057c0af0166) (w 0x1914361404d809a 0x191424f405d8d9a 0x46e08e811a8167 0xce208ec50d0629))) (q (q (w 0x1a22286c1a1068a 0x87425c42e185c2 0xabc0bc833f0682 0x1864179849f083a) (w 0x1d1c36c421d8902 0xa140ce8338867f 0x8e42dc419d888a 0x10f4322821c8683)) (q (w 0x8761cc87010876 0x94431b879d0d39 0xb4c1fa45c58b8a 0x14360a8850c8d3b) (w 0x1ddc286869d0889 0x1a7622e85968a1b 0xefa361c1a10689 0x4c41d247478326)))))) (q (q (q (q (q (w 0xb41de426584ca 0x1e7634c858e805b 0x1ca23cfc43d0775 0xddc2fc47298256) (w 0xef207fc10701fe 0x7ac09d81790d86 0x108425041eb8386 0x120c21882ae86ef)) (q (w 0x5f415c867f08ae 0xe8c28283a10306 0x16ec2dc84110732 0xf6c1ef83d30b6e) (w 0x1e7a0c1c3c302b2 0x190a15cc1790cb2 0xb8c22a43db84c2 0x120c0bc82af0866))) (q (q (w 0xb8e208867f0d8e 0x115422b82990e8d 0x98417186370866 0x16e41cc87450742) (w 0xf0c1f183d30b62 0x10fc1dd42998822 0x121415781790cb2 0x185c1ff42e38906)) (q (w 0x5e21ffc58d0ada 0x10c413b44558832 0x89e113817884ef 0xe8a227c44f0e75) (w 0x1e3222bc50502fa 0x106422745f98272 0x113e124876c8833 0x1be230bc777020d)))) (q (q (q (w 0x1ddc35c464387ca 0x1b0e21e873a8d73 0x7aa288c7770a21 0x7ae288877708ce) (w 0x89a288c4850f09 0x89e250841d0eee 0x1be624f86730c89 0x191424f85110945)) (q (w 0x1d160a887988a23 0x7f421f80bf0339 0xf9c0a8824b0ce2 0xee40aa82848e8f) (w 0x19b23b6c4450776 0x19c2336c41d0ef2 0x1dcc0e64779887a 0xb0a0e6c24f016a))) (q (q (w 0x9841b082e900ae 0x7ac35c42618836 0x7ae1cc866d0a22 0x19c03181a10f35) (w 0x68600d854080c7 0x9da161c2050d5d 0x81c3ca427787de 0x10e105804285d3)) (q (w 0x1921b0c4530831 0x66c0314065800e 0x66e16d842a80c7 0xb8a0c1c2990305) (w 0xfc402e429988be 0xb6e11a808c80bb 0xa8c15085090841 0x6fc0bc82bb04da))))) (q (q (q (q (w 0x1adc0018187026a 0x1284234830f073e 0x77c1af81d908c6 0x58209ac2350136) (w 0xf241d641618e9a 0x19615680648543 0x19f2113c645044d 0xf542f242a38082)) (q (w 0x121422a42bb87c2 0xb8e322849f0946 0xfd21e4c46303f9 0x1e2a1f7c7770d1a) (w 0x1ba21f8c38904a2 0xfd61cc83e70876 0x1e7220cc6370c35 0x12b2215c6990dea))) (q (q (w 0xdac31f81e50bf2 0x7962a7855f0be6 0x114e2ce83c70b3d 0x109c0fe823d0959) (w 0x27c1de83bf08ce 0x157c31f831504de 0x10621dfc36b0be6 0x5e2027c04f0e5a)) (q (w 0x13f2207c637081e 0x5dc219872d0eba 0x17241e585c688ab 0xd7c33b82e2895b) (w 0x178419785d289fb 0xc1c34f450988ee 0x7b43a343078822 0xf9c23f851103d6)))) (q (q (q (w 0x15a426484fc83d7 0x16ec2d1866f0b0e 0x165a0f6c115021a 0xcbc2da44fd8c96) (w 0xd7c10e81ea8a23 0xc44086866f0b0e 0x7ae28885a3065e 0x1db437284570a3d)) (q (w 0xe640b9841d00aa 0x89c21f819c843b 0x14142868491017e 0x19bc2c3835f043a) (w 0x181408a8569021a 0x123c18885a303d6 0x1c041cc8333065e 0x13f418383e70a22))) (q (q (w 0x17d20cec5bd0ada 0x165a0f5c4810a4a 0xa2c19d421d88e2 0x67610e819c860f) (w 0x15aa21fc15102f1 0xfa4319450588e2 0x99c1d3450d8732 0xfcc21c451f8836)) (q (w 0x81c17481b48a4b 0xbc30a41b5829a 0x4da174c3f30f22 0x15060b28015030e) (w 0x1ddc2b5c10d0b0d 0x12840fa85410302 0xba422f84670732 0xfcc10381b50666))))))) (q (q (q (q (q (q (w 0x16f20c0c14d0622 0xd7c33745418a4a 0x6742a085bd0302 0x6560ca81788303) (w 0x5fc23381f5042a 0x6d4199816505d2 0x16760a683f3040e 0x11dc2f083990ebd)) (q (w 0x4642a084970b3a 0xc440c082290396 0xefc3074181833a 0x15042de814d07e6) (w 0x67424781810a0e 0x220c0c5970b6a 0x2fc05c87770e7a 0x43408a85870ad2))) (q (q (w 0x6d4174846703ea 0x16f41f985250666 0x168a283c14d0622 0x132c29241818302) (w 0xcbc2d644cb8b7a 0x6060ce81810996 0x6761cc812d0b49 0x1c6a0c0c21d0301)) (q (w 0x240f88777024a 0xcf20f8c0bf0172 0x17cc39f433d86de 0x6060c0856c86df) (w 0x16f2047c08f039d 0x132e10e81cf865e 0xd12292c0a30c61 0x8f426e802f0056)))) (q (q (q (w 0x139409c83990672 0x11dc18a811d0b6e 0x16d41b5810d0b0e 0x28c25283110b7a) (w 0x60410e84cb0516 0xd7c37c85868057 0x1704240866f021a 0xac0e7860f0b6a)) (q (w 0x1492015c21d091e 0xac301411d86d6 0x159c255402b843a 0xac2cb41cf8a1e) (w 0xd1619985c28057 0x4e413783390c95 0x142c28b81e90cba 0x28c15184ed09de))) (q (q (w 0x16342da85bb0c06 0x83c2de8725065e 0xac10e818103c2 0x6060e781e68057) (w 0xc62015c02b0b2d 0x8e05681e90046 0x2ca015c02b0ad9 0x117c25440ad86be)) (q (w 0x73e23885d88167 0x117c23186c10c91 0x79e2f9855f0c3e 0xaba18cc4710b79) (w 0x99c15743398906 0x132e12e87548953 0x165a08fc11f0285 0x5440f341438632))))) (q (q (q (q (w 0x120c17b834883cf 0x28c39f434986be 0xfcc0da843889db 0xba41cc8508836b) (w 0x11e42d481b50666 0x81c28344ef865e 0x13bc2d1814308f2 0x194a277c1430622)) (q (w 0x1d54164826d0006 0xa7420b84110be2 0x14440a1429d835e 0x32e065836e882f) (w 0x144c27d811f04bd 0x9d415984d50002 0xf8432e85610ece 0x14dc28a84ff0082))) (q (q (w 0xeac2dd858d0c06 0x32c041808908f2 0x105c27781430056 0x32c22381ec8197) (w 0xa42065c143082e 0x8413a84dd0996 0x14c428781e90282 0x3cc0c7814909da)) (q (w 0x19bc08685690b0e 0xb7c3b3834b019a 0x1454051807f0622 0x47429b81150516) (w 0x2242dd83ab02b2 0x57a010c6010106 0x143c11f811b0242 0xc5426d853109ca)))) (q (q (q (w 0x1041f0865d04ea 0xdbc2c684ff0a2a 0xdac04180890b76 0x105c30080210146) (w 0x86065802b0286 0x1a8402e81490539 0xb8c219833307da 0x83c02ec4c906be)) (q (w 0x83c02e85788107 0x50c03f80210e4a 0x32c0f0802b010e 0x19cc05640218b2e) (w 0x1b0c056405d8902 0x226240835f03d6 0x1702065c311060d 0x20c39240218042))) (q (q (w 0x22404385788107 0x4342b94089897e 0x46e02e857c819b 0x12fc08d805d0cdd) (w 0x15f202ec087065e 0xaac1c640cd819a 0x10f4056411b8552 0x47e24084bf0e02)) (q (w 0x46c08f80830a4d 0x127c11785350b6a 0x22402e80cd06be 0xcbc0108481097e) (w 0xac043807f0622 0xae2cb80218632 0x17626d80a90629 0x73a041c02b0ad9)))))) (q (q (q (q (q (w 0x712044c0830662 0x12a2054c2050162 0x2cc2ae840904fe 0xcc404140b18906) (w 0x6ea044c0890b36 0x2ac2fb40b3863a 0x1d140bc40cd8486 0x20c19b80888237)) (q (w 0x128403187848113 0x7f41e481c301fe 0x121408d40ff8732 0x128c24f841d08c6) (w 0x47e3b185148237 0x161c0b0810b0af1 0x1b841d341218b2e 0x9243844141825e))) (q (q (w 0x11aa0a1c6cf055e 0x4442b8418f85ee 0x94424d41bb8afe 0x120c25441c58902) (w 0x5c20e7c25b0806 0x1a4a0b8c30f00fe 0xd6c15741ed827e 0x1c640bc420f86aa)) (q (w 0x117c24281270dd6 0xe2a11fc3fb0822 0x52c004424386e6 0x8fc0e7414b8eee) (w 0x8fe09f84e6839f 0x92609f827309cd 0x1d0a148c7390959 0x168c144876f0142)))) (q (q (q (w 0x2860f58481094a 0x1dea144c3370ad9 0x171a14ec72106f6 0xace15d85c9079e) (w 0x16542c783cd0b25 0xf342dc42bb8566 0x103a171c5bb0b62 0xf5412443078d46)) (q (w 0x5cc0d8805a8633 0xdee088857686df 0x72409083810c11 0x10dc0a1438b8dba) (w 0xe2c09083550702 0x17040e486dd0902 0xb9c2544121843a 0x25c0d8830f08b6))) (q (q (w 0x19bc089856d0ad2 0x165c0b083070e62 0x120c253842708e2 0x104412d861d08c2) (w 0x153c2af812106d6 0x5040bc414388f6 0x19fc363845f08c6 0x161c030836f0c6e)) (q (w 0xabc089810b0ad2 0xb6423885970af2 0xd7c1aa835b0726 0x155c29c81430696) (w 0x4841b5841108f6 0x486237858d0306 0x50634d81d5061d 0x1dd2090c1210b69))))) (q (q (q (q (w 0x110408585870702 0x60e09085ba8287 0x18da0d8c7310b2d 0x50e2cb82af0286) (w 0x16c425d82df0e95 0x161c19a8381038a 0x6c4088810b0ada 0x17d4205841b08e2)) (q (w 0xf7c23d85550a96 0x50c0d841c58b82 0x17041ad835508e2 0x16340c1846f038a) (w 0x161c1c085c48287 0x11c42cb85790216 0x186424f841b06be 0x17040a1846f0902))) (q (q (w 0xa5c3ad800c8287 0x16e426d83990072 0x9bc1398275084e 0x154c0bd8521054e) (w 0xd3c19a85b1058a 0x143c1cd839306a6 0x14e428c85590a02 0x29c2aa854b0aae)) (q (w 0x60e2a785f306d6 0x80413986790b71 0x60c2d18553037a 0x15b42c3861305be) (w 0x165c088810b0c6e 0x123c23d84710362 0x16342dd83df06d6 0x71623781430242)))) (q (q (q (w 0x15e430982df0305 0x168c238859702c2 0x8e40bc85b903ce 0x128c24f841d090a) (w 0x153c2af836b091e 0x184a0c1c3df08f6 0x14e40c1834b0ece 0x60e1ef847b0aae)) (q (w 0x19bc0b080830681 0x153c2af81830ada 0x16ec1ef836b08f6 0x4840a181c50b1a) (w 0x172090c5b508de 0x32a02ec315014a 0x72a052c38f08f2 0x1382065c0eb01d2))) (q (q (w 0x29c2ac850f0046 0xe4a011c54f0be6 0x1162075c2dd06a6 0xe6422b84a7084e) (w 0x97a0a1c41107ca 0xb7c32d828f0072 0x10b40b782fc8307 0x150c0c18273001e)) (q (w 0x5ec26c851d0a26 0x152c2ab851905be 0x16620b7c47b0aaa 0x1bf42dc417b88e2) (w 0x5ba0c1c4110b62 0x17cc075834f0c46 0x14e416f83930a9e 0x101a075c47b0aae))))))))) (q (q (q (q (q (q (q (q (w 0x4641d383a90732 0x11340af825d0816 0xa2c0d5803f0d12 0x151c1d7800e807f) (w 0x80406941c5801a 0x165c01180970b46 0x32c01a8039054e 0xe4c14b834f06a6)) (q (w 0x14e428c855909d2 0x792011c47b0aae 0x4e41df85a303c6 0x974011828d02ba) (w 0xe6432183a10232 0xc542dc809f07ca 0x14041b883130bd6 0x11ec2a785f30ab2))) (q (q (w 0x13d2011c5bb0d62 0x334053811709b6 0x50c22883b88197 0xf9424786b10322) (w 0x572066c3990b76 0x7940f180cb0072 0x46412e82e1019a 0xf941cc86430742)) (q (w 0xc5413782750b72 0x104401183130bd6 0x48424786b10b76 0x1564280846f071e) (w 0x14642a7855f0be6 0x1634064847b0aae 0x2c0a980088047 0x5cc0bb80010c76)))) (q (q (q (w 0x161c08b80f309e6 0x15e42b480ab014e 0x423880928003 0x158412e830f05f2) (w 0x154c13a826f0a32 0x14e416f83930696 0x27c2f585b90aae 0x3ac2bc8095062a)) (q (w 0x17cc24780c9094a 0x161a005c47b0a9e 0x2ac000821101aa 0x27c2bc847903c2) (w 0x13dc02e81168003 0x18ea02ec5470a8a 0x8dc117864502a2 0x174007840b0942))) (q (q (w 0xe406980010b46 0x27c1cc800b006a 0x9bc13882750b72 0x2542a985eb062a) (w 0x12041a580eb0af2 0x13441c9803f094a 0x123c011844705be 0xe6c1c7812108f2)) (q (w 0x17cc2ac850108de 0x155c29c85190a9e 0x32423d85550a96 0x4fc0e240018b1a) (w 0xa3c2d18037056a 0xeac13981cd0cb6 0x32005c4470b82 0x151c1e085ed0272))))) (q (q (q (q (w 0xad4224800f084e 0x5e2006c48f0d62 0x102c20e8449044a 0x55a007c4810e9e) (w 0xd5415780650876 0x11c42cb86370942 0x12043a780e503c2 0x5e2011c5870b82)) (q (w 0x37403884a10312 0xabc17781a506aa 0x109c21d81030896 0x168c2f680b5049e) (w 0x342b080350046 0xac4145826f04ea 0x11e4223803f0ad2 0x16e4007874f0732))) (q (q (w 0xd9c0b784810016 0x14642c683690736 0x14042a7853d0aae 0xdb42c385590a1e) (w 0x123c1b586b10b82 0xd941c8838f0242 0x11ec2aa854b0002 0x7142f6402388de)) (q (w 0xe8422683b102b6 0xdc12e82b5001a 0x3c011865b051e 0x143c00585b90732) (w 0x161c1b285590a02 0x5bc2e0848106da 0x11bc1cd836906ce 0x484247836b0d62)))) (q (q (q (w 0x16340008391071e 0x155c28c85550a96 0x2e23d854f0a7a 0x1d3c08383170b71) (w 0x3cc157825100ce 0x15e41af80950692 0xac401f85690016 0x5bc2c384470902)) (q (w 0xdb41c886b10b82 0xd941b5836906ce 0x11e4247858d0002 0x11bc1cd838f0242) (w 0x153c2f985590a02 0x15542a585570a32 0x167a000c0a508f6 0x4309400b88e2))) (q (q (w 0x17b42208226801b 0xabc24085870b46 0xd7c2c383810692 0x128407686de801f) (w 0xe8422f8755044e 0x134420883f905da 0x161c13185a3001e 0x872007c26106be)) (q (w 0x3c0f08213026a 0x43408a866f0ad2 0x400685b10ada 0x11bc1c7812108f2) (w 0xf8c0c185ba8003 0xf0c2c683df07a6 0x12a000c46f0002 0x17fc2cb8569015e)))))) (q (q (q (q (q (w 0x872006c1590b0e 0x3e23780010086 0x9ac09484690eb1 0x17fc2cb800d0696) (w 0x16ec16f84710726 0x5640858113001e 0x11ec2ab85390002 0x1c1c2cb400d88de)) (q (w 0x3423885750362 0x36309800108de 0xca007c1350af1 0x9ac0048283015e) (w 0x106424c874f07e2 0x25c04584810ee2 0x165c2e085870256 0x165a011c1590bfe))) (q (q (w 0x11c40114033834e 0xd94000831108de 0x34145836d06d6 0x11c4019402383c2) (w 0xdb41b580c90046 0xffc237400d801a 0x56423885b10b2e 0x3600680c90002)) (q (w 0x26c354862b0675 0x6c42bc859706be 0xc44238856d0222 0x34000838f08f2) (w 0x36006856c8047 0x3423d85250a9d 0xcc1b585c08067 0x1b9c31b40238046)))) (q (q (q (w 0xce0de81ff0466 0x3ca01bc1ff0269 0x168a01cc35f0136 0xdc33740238046) (w 0x40068023043a 0x8e1ee8612801b 0xde2db80430ad9 0x4ac38982630b61)) (q (w 0xf441e380010b6e 0x25c027403f801a 0xf2c2dd40438416 0x8e01185ba8097) (w 0x16c2025c04b0b71 0x4ac28685bb07ba 0x13e4235404f8096 0x120415c822d037e))) (q (q (w 0x34238845280bb 0x341e8817a80cb 0x19c19a856c80cf 0xbb402640678016) (w 0x98c2c385690372 0x4542dc83d10b62 0xc440328067021a 0x13600683c30002)) (q (w 0xfe026803f0b71 0xf642d880430ad9 0x4006821d006e 0x1ca42374037807e) (w 0xfc01b80c90056 0x12c006402b8002 0x8c04140378056 0x401b846f009e))))) (q (q (q (q (w 0x15b2000c02b001a 0x11aa006c5790222 0xdf40904023860a 0x974281402b8002) (w 0x1043688170806f 0x11842d8859704e6 0x14142c5853f0c4e 0x15642ab84e90a32)) (q (w 0x13341ac833108f6 0xda01fc1630056 0x16c42b6814104e6 0x1c74313858d08c2) (w 0x155c28c846f0822 0xd6401f833108f6 0x16e40b1802b099a 0xeb2015c02b065a))) (q (q (w 0x42da40378a7a 0x153c2148036807f 0x2842e0403788f6 0xcc42b68249006e) (w 0x16c423d854f0be6 0xd6421580010b76 0x162c01f802b0016 0x16ec01b85b08017)) (q (w 0x2c01bc4c30b72 0x2e015842b0002 0x168c213860b0e75 0xf140f682a10b82) (w 0x1dbc1ba829c8087 0x12e1ac84810c16 0x17042958365072d 0x1ad42d182d90096)))) (q (q (q (w 0x16dc198856d0492 0x155c29e85190086 0x16c4139847b0a9e 0x10ac2c685b90b76) (w 0x2c01f83590056 0xac2158001006e 0xae17b86628017 0x2c01bc32d007d)) (q (w 0xd640e786268017 0xcc401f4043899a 0x9cc33d404b8ada 0xce0198656809b) (w 0xcb42d1804d0b61 0xfc2cb85c10066 0x2c237804b08e2 0x8cc0a585868067))) (q (q (w 0x195c0ff83730122 0x168c295863d0e82 0x9cc33d85bb0b2e 0x136238803f0086) (w 0x134032c32d0b61 0x11bc025803f0066 0xcb414840338016 0x11bc01f80430066)) (q (w 0xea005c5b90016 0x7440b540338356 0x4044403b82ce 0x38c250404b8016) (w 0x772026c46308d2 0x1bc2033c4a1073e 0xb943b582af04ba 0xd941cb82d905d6))))))) (q (q (q (q (q (q (w 0x14640878569062a 0x11ec2a785570be6 0x16342b683e30146 0x22601f833106b2) (w 0x64c0cb86750525 0x147c1d3805b04ba 0xac4290408b8732 0x69409e805b09b6)) (q (w 0x22c08c815f02ba 0x8cc24b863700be 0x1a9402681d88117 0x39c2b4833d0116) (w 0x204042858701d2 0xa8c084810f072a 0x154427885010a32 0x11ec0cd85590aae))) (q (q (w 0x84c21585bb0082 0x1334261858d0ada 0x423c80e50112 0xfc025833106b2) (w 0x1360f0800b08de 0x11e40268213001d 0x78401f804b0662 0xf8c35682a2801f)) (q (w 0x3c03f858d0ada 0x412007c03f0662 0xc3c03d831506ca 0x2e405f800904d6) (w 0x18c3a2824b013e 0x153c2f981090b0e 0x168c1f181bd08f6 0x8b431b87310b1a)))) (q (q (q (w 0xe6418881610e5e 0x11bc198856d06b2 0xfc025800f0016 0x7443b08008809b) (w 0x161c3a28679017e 0x18dc398851b0212 0x11bc1cc84970926 0x3fa031c1bd0016)) (q (w 0x4242c387770f02 0x1d1203dc31101ca 0x161c01c808f0f06 0x4e403d85790ea2) (w 0x4c4019815d0ad2 0x18c0ee8119025e 0x15642a785010be6 0x16ec02081bd08f6))) (q (q (w 0x130c2c685a30856 0x42b6804d099a 0xfc025833106b2 0xce007800b08de) (w 0x27c3a286370235 0x6f408480cf0b0e 0x15b42d185790082 0xf8c23d855909e2)) (q (w 0xe9a01cc07f0b1a 0x8f437780b10922 0x157c0fc81fd03a6 0x11ec2c3854f017e) (w 0x10ac0de81550212 0x15b42d180090af2 0x26c01c84cd0986 0x11e40198091013a))))) (q (q (q (q (w 0xcc41ac83990002 0x2c237803f0096 0x1d82000c5b1001e 0xd43be400f8262) (w 0x6b402f803b00da 0x19640d0810f0ad2 0x8b411a87310c6e 0x65c0b3403384ba)) (q (w 0x19640bc86810276 0xe60e081bf0012 0x14643a980330b0d 0x1cd42a785570be6) (w 0x49c31e80670b46 0x8c070839907d6 0x15b402e85c10072 0x10c2dd804f0532))) (q (q (w 0xd640708127033a 0xe6409583a30a3e 0x4025833107d6 0x194005846f007e) (w 0x16f2000c037007e 0x14ac2dd400b8992 0x8e1b585b90b62 0x123c30785bd0bfa)) (q (w 0x42de40338016 0xe627e845d006f 0x168a01dc66f0b21 0xc04144803b047e) (w 0xe415d8405006e 0xcc13984fd02c2 0xcdc0dd40398002 0x42f384fd02c2)))) (q (q (q (w 0x401980390baa 0xee088857a8073 0x172c19b856f02c2 0xe427e85c30002) (w 0xda019c0010066 0xda019c033065e 0xcdc0414039866e 0x11f409a403f82c2)) (q (w 0xe4041856d0cde 0x3201cc0370066 0xcc01b8039007e 0xcbc2da8037066e) (w 0x1a3a019c0010b7a 0xd842104037813a 0x1b4c179839d030e 0xe6180824d0cd2))) (q (q (w 0x16ca01fc4310d2d 0x67c12a40438002 0x13623b85d08097 0x13e00a805102d5) (w 0x1761cc843f0781 0xee2015c3570055 0x1342031c43b04f6 0x19625184a10902)) (q (w 0x19e1cc83e70771 0x1ee09886870b49 0x1c6a040c3e70749 0x22042c20707e6) (w 0x5340b482c30092 0x1162024c0a9040a 0xb241434089884a 0x12ec38284d28117)))))) (q (q (q (q (q (w 0x24e06183ee811f 0x25628785670471 0xaba04bc5230955 0xe6413d846b068e) (w 0x1cdc17c82228143 0x29e243818e814b 0xe82055c27b007d 0x2c61fb80af8826)) (q (w 0x3e2016c02d0db1 0x202065c0f10432 0x7bc03340818732 0xab41b140678732) (w 0xccc01940cd8552 0x4fc04a81e881a7 0x3563418098812b 0x3761f081a90899))) (q (q (w 0xc8a071c36b0301 0xe0c35340e78186 0xf9405540e9886a 0x3ae26086dc8157) (w 0x1aca03ec0db00f9 0x67c2b140db84d6 0x3b624084b90936 0x67c22240f18982)) (q (w 0x8540bf819481ff 0x4161f1847a8207 0x115415482c90111 0x119c37181af0d9a) (w 0xccc20083290132 0x9e41524089841a 0xd0c13b82ae8213 0x4bc18782bf0846)))) (q (q (q (w 0xbe4048851b0742 0x99400482630a1a 0x4261f483990212 0x6f40ec81f309c5) (w 0x19c40cf81fc8217 0x1a54142411382a2 0xb3c33280bd055e 0x1c1de83bb03fa)) (q (w 0x11ac32782210916 0x5dc1cc81bd05f2 0x244085411782ea 0x11ac111821b022e) (w 0x42e0de839905f2 0x62c08bc09103b9 0x5440bc812f0746 0x46608581bd0732))) (q (q (w 0x12cc1d1841501fd 0x7e4235817903a6 0x1cc03a811303fa 0xef4167810b037a) (w 0x1d61cc81190776 0x4bc1d1818b03b9 0x4861ed83388237 0x11ac09086db0535)) (q (w 0x44c05e8079050a 0x1d408d81790ef2 0x4641de83bb059e 0x6f41cc80070216) (w 0x12a405782ae800f 0x7f4110846b05ee 0x6f41db8285005e 0xe6435e86f302f2))))) (q (q (q (q (w 0x4c400440758862 0x1694004407982aa 0x1e60aa8079015f 0xe640038075077a) (w 0x2409880ae80eb 0xe6403c83ba815f 0xc141d24079800e 0x18a4235812f0236)) (q (w 0x44c0fe86650966 0x2bc0aa83bd005e 0x1e400381bd0732 0xe8420881088217) (w 0x1e4085807504c6 0x1c05740758732 0xa0415240078732 0x1e1cc8075000e))) (q (q (w 0x107c20d86290919 0x16f203ac2ab0442 0xbc3bf407987ce 0x4c4097877703fa) (w 0x10c35d40af837a 0x1c1f385bd0213 0xd0c15f82ae8217 0x37a089c0db001e)) (q (w 0xc3c1d3835d015e 0x2841a3826700ea 0x2f439b80a503fa 0x188423581130012) (w 0x42c140827b05ea 0x1c0de83990766 0x12341c380de80eb 0x99c187835b06ba)))) (q (q (q (w 0x192050c34705ea 0x37c11b841d06be 0xe0c1c2805d091a 0xc9405082af05a6) (w 0x1cdc0528323068e 0x1c1f383e5017a 0x6f417a846b00ea 0xafc299405d8732)) (q (w 0x4c400781dd092a 0x12c407f400f81b6 0xc8c1e081fd05a6 0x3a050c0c502aa) (w 0x24402e400f813a 0x11ac050800f0012 0xf940de839905ea 0x1e40848075000e))) (q (q (w 0x29c1574007800e 0x7dc12c400f8876 0xe8202ec1bd0cce 0x1e620f80758952) (w 0x28616082bd0dfd 0x29622f84890571 0x1f2033c3e700cd 0x27403d407d838e)) (q (w 0xfe1f2803e80f7 0x32a01cc4bf0071 0xfa053c711031a 0xe6405882af04fe) (w 0x2be23985aa807f 0x1682065c54d019d 0xdac04a40db89d6 0x15426b40958146)))))))) (q (q (q (q (q (q (q (w 0x37620680dc81bf 0x165a085c2d10ed1 0xf94379411388ea 0xc2c0ef41198732) (w 0x11d42f1411b8d0a 0x3661ab80d88243 0x19a093c4730b6d 0x2f40044067885e)) (q (w 0xca42d340bd818a 0x4a617481b4818b 0x16fa098c2cb05dd 0x1c06480830226) (w 0x121c03c82ae8227 0x44c14440798c9e 0x4a2089c5a30ca2 0x4a62338615063e))) (q (q (w 0x81c3c984af03ea 0x4f61f98439029a 0x81c0fa812903f5 0x16ca094c3f3029a) (w 0xdda09fc4cf0106 0x10640eb830902fa 0x40c19784cf027e 0x3fc1548439040e)) (q (w 0x199430a846708be 0xccc09e8129033e 0x4fe19483f30226 0x186a036c18500d9) (w 0x1b40bc8137042a 0x94028800900e6 0x4fc00a816502d6 0x3fc16a86e5029a)))) (q (q (q (w 0x199430a84670e46 0xccc09e8129033e 0x9610383f30226 0x2405980190089) (w 0x2d406880b702d6 0x1c8c01280490152 0x1b9416a861508ce 0x4f40cf80ff0cca)) (q (w 0x4a41f9814d040e 0x1ac05940258666 0x344018816b0032 0x53402480a9016a) (w 0x11619784ce8033 0x1cc39385b30106 0x40c1f98439018e 0x15a2035c3330252))) (q (q (w 0x3bc2b68579021e 0xc400980470022 0x1ac05c80fb03e2 0xb2416880190206) (w 0x4a4017831f050a 0x461f982070666 0x81c02d82db0089 0x13c004806d026e)) (q (w 0x64008801502ca 0x4a421c814d040e 0xa1416882c90552 0xbc19983f3063e) (w 0x5940d980508023 0x53410383f3010a 0x2a418780cd0bde 0xa14154800904da))))) (q (q (q (q (w 0x49402440138666 0x1cc0094015896a 0x93c03b80150012 0x1d5c31684c7048e) (w 0x119414282ad0022 0xb34017831f08be 0x18941dd84df0276 0x5341998129004a)) (q (w 0x461f98113040e 0x2ba009c1490bbd 0x442d140158226 0x6615b81308023) (w 0xca419980330b4d 0x4408980150b5e 0xc7411d86ca804b 0x80c323868b017e))) (q (q (w 0x2fc345402f837a 0x197c320808d0012 0xc60de82030cf2 0x44c012820309f9) (w 0x17440198120808b 0xca4008811308ee 0xbc00440498666 0x6f4376809b0122)) (q (w 0x31c018800c805f 0x14001809d00ba 0xccc0198337005e 0x1b5a001c5970d92) (w 0x1242cb8003093a 0x4408980450652 0x11cc2e94003804a 0x1406985da800b)))) (q (q (q (w 0x44c00883290b9e 0x222001c003065e 0x83404140058866 0x1c7c0898033066e) (w 0x16bc001833307da 0x132008c0c5002a 0xc042cb81130106 0xc37b820907da)) (q (w 0x44c06d40158022 0xca41f68301002a 0x165c23a80110006 0xc1f680110602) (w 0x16fc08981268023 0xe00180110992 0x1e1a008c1c1022d 0x5604d87890d0e))) (q (q (w 0x4c1f881ad0c21 0x48c3c480a50292 0x4e1f980150136 0x3d200ac70f0979) (w 0xc0c06b846b042e 0xd740c380a702f2 0x1d404080e10142 0x1e1c03c84a9055e)) (q (w 0xfcc1cc806707ea 0x4a012c5c10056 0x940934013841a 0x15a400980830b7e) (w 0x43433781150b0e 0x1ccc06483110b82 0xe2400a401388f2 0x16407c40158876)))))) (q (q (q (q (q (w 0x4ac08d402586ba 0xc625f80ec805f 0xce21884a9007d 0x4ac3a482170e2d) (w 0xe6408c802f01c2 0x1d5423e8320805f 0x1c0404c80d508ce 0x15c07c8661087a)) (q (w 0x5401582af06ba 0x165c04d80e50a22 0xd441a68240802b 0x14dc2a4876701ba) (w 0xdac08e819b012e 0xc05180150b82 0x4342c381150ad2 0x16341f082df0082))) (q (q (w 0x49a00ac2890a22 0x562dd801507ce 0xfe09a847d02c1 0x10cc019865f01b1) (w 0x16dc1cc8701067e 0x78400a83ed08e6 0x4342c3809b0006 0xa2c188803f0b7e)) (q (w 0x5614485110b2e 0x5cc267802f0009 0x18bc0098789094a 0xfc04d83f3041a) (w 0x165c288838f0512 0x165a009c015000b 0x4c3284015807e 0xbe04d85968027)))) (q (q (q (w 0x1b5a002c0050ca1 0x165c3808033807e 0x94157403f8a22 0x165a012c44f0056) (w 0x28407b402b8066 0x87c381800f05fe 0x26c0128253037e 0x67c32f800303c2)) (q (w 0x10ec01583990b2e 0x3e01f80130966 0xb54169802d0201 0x12c07f8665043e) (w 0xac1cc800f04ae 0x14009803f033e 0xaa002c00303c2 0x2c2002c00507ce))) (q (q (w 0x87c31a82af0e56 0x10cc025865f037e 0x16cc1cc87010156 0x14442cb80e30d92) (w 0xc0f08289047a 0x4c002800f0b82 0x180c28882890cde 0x842d9400388f2)) (q (w 0xa2406480030392 0x11d400140058652 0x165a001c0050b7e 0x3040044005841a) (w 0x742cb400f8176 0x1a4014808a8027 0x760858055076a 0x165a010c66b0b2d))))) (q (q (q (q (w 0x48c2cb40258382 0xae0ed85968053 0x165a016c2030b2d 0x2442cb403383ba) (w 0x1060ff8596807f 0x165a022c1bd0b2d 0x4ac2cb40498456 0x13609785968097)) (q (w 0x165a027c1c90265 0x19542cb40518466 0x15e334859680ab 0x165a02cc65f0b2d) (w 0x6642cb405b8c6e 0x19e343859680bb 0x165a035c6470b2d 0x5842cb406d8462))) (q (q (w 0x1d63ac859680e7 0x165a03bc64d0b2d 0x1ec2cb4079826a 0xe601c859680f7) (w 0x165a003c0070b2d 0x46c2cb4037806e 0x4600885968103 0x1de02c863900ed)) (q (w 0xaba041c0670749 0xc9c084408586aa 0xb401c40898e66 0x5e402680568073) (w 0x136016805d00b6 0x163202bc14f0b19 0x12c2c6405d82da 0x22e0b4858c8097)))) (q (q (q (w 0x23a046c0030b71 0x10042c6408f8006 0x25e0d9858c8123 0x1632014c0290b19) (w 0xfec2c6409987fa 0x2761f5858c8137 0x1632050c2070b19 0x6bc2c640a58372)) (q (w 0x11e023858c814f 0x1632020c0410b19 0x51c2c640a9828a 0x2be096858c8157) (w 0x1632002c0050b19 0x59c2c640b182ca 0x13e0ac804e8167 0x23a05ac1590425))) (q (q (w 0x187205bc251087a 0x2bc2d2400b8016 0x5e204ec09d0732 0x18a40e181fb0152) (w 0xa402e40af83ee 0x9e055802702f2 0x176254835d0d65 0xea200fc01f009d)) (q (w 0x2c2027c09b0096 0x640344027804e 0x110c30681a500de 0xa402a4019884e) (w 0x3a028c04100a2 0x1e3c00c800f808e 0x1562dd85b9097a 0x7d400980a900b5))))))) (q (q (q (q (q (q (w 0x1440fb8629017a 0x3ca009c0450082 0x4342b6404186be 0x94403b40518d56) (w 0x1de060827c80df 0xd7c2c3806f00a9 0x4340288569005e 0x15542a581150cde)) (q (w 0x16c42b682df08f6 0x120423885bb0b6a 0xcac252847909a6 0x1c5435f40558522) (w 0x64007810680df 0xb7c2dc84bb0886 0x3e2da85b10b76 0x113c04b801d00dd))) (q (q (w 0x15a42c3800f047a 0x454337810d00a2 0x15642aa850f0a96 0x16d42d1856d08f6) (w 0xcac252829100aa 0x11c4009400f864e 0x3c2007c6bb001e 0x4e07580e9010a)) (q (w 0x15b2007c325001d 0xa40bc40198656 0x4601f807d0022 0x69417780710ad1) (w 0x9a400d8017022a 0x102c004844d00ea 0x1c2c02d80650022 0xb7c0868587016e)))) (q (q (q (w 0x83c2d885bb0b6a 0x3c19382f508f2 0x11ec2aa854b08e2 0x1a2008c6bb0032) (w 0xbc40238053012e 0x113c05d82d70012 0xc8c21d807701fa 0x4342da401784f6)) (q (w 0x10ec04780170b0e 0x3c19382f50022 0x15c00440118032 0x12a42438703004a) (w 0x12c1cc8063074a 0x441e183d7013a 0x3c1938471064a 0x4c2df400f85ea))) (q (q (w 0x3e236800f0023 0x9bc086829f0645 0x4e2ab85190cba 0x19ba00bc01d01cd) (w 0x2d42df801b80f2 0x3c23880190192 0x4c2dd401988f2 0x78417a856d020a)) (q (w 0x16c4008800f0656 0x16d423683270032 0x1442da400f864a 0x3c1bc84a50656) (w 0x37c1c28616801f 0x4606182e700c2 0xe82009c09908fd 0x96c22f870d003e))))) (q (q (q (q (w 0x6626483f70822 0xbec1bf80170125 0x7602e82ae802f 0xfba00fc3290b79) (w 0x5e1bf8017036e 0x15fc2c187970af5 0xcdc2de40298b02 0x8e01185c0808f)) (q (w 0x362da80470019 0x32028c01f0b65 0x16d2006c5bd065e 0x14e2d980030046) (w 0x161c224844f0d21 0xb7c163810d0a92 0x2ba02ac48104e6 0x27c05185a30142))) (q (q (w 0x7ac205828900aa 0x16fc171835f0bf6 0x14c30285b50b62 0x16cc0068003011a) (w 0x16f4199801f0b7a 0x9cc08f86b480a7 0xd7c01883650512 0x16e42df802305be)) (q (w 0xc15985b50b62 0x7c2de85b3001a 0x362dd873300a6 0x3200fc3330b8d) (w 0x3623a85bd065e 0x16f2018c0cb0529 0x14b40674053811a 0x2ca02ac0a304e6)))) (q (q (q (w 0x14c409c84e90eca 0x16d41b5831b0a52 0xd401e8569014a 0x16f4006809100aa) (w 0x168c028805304e6 0x156050847e807b 0x15e2da81150ad1 0x159411e86c10345)) (q (w 0x14bc272805f0272 0xdac18d80410a52 0x9cc2da85bf0af2 0x161c00680a500a2) (w 0x144139824300ae 0xf42d1808700fe 0x16f4006809100aa 0x13242df403d80a6))) (q (q (w 0x11dc00585b68083 0x16d42df866f06be 0x34020803d0452 0x12dc2b5400b8b7a) (w 0x1204006866f015a 0x1042da85bf0b82 0x2e2de800d0016 0xcbc00580890b61)) (q (w 0xd12005c4750b7a 0x8dc00c403d865e 0x16f4264835f0ab6 0x2c337800d0822) (w 0x16f2005c4c50c96 0x16f2005c00b0a22 0x2e238800b0512 0x11c19580430b7d)))))) (q (w 0x4400b801c801b 0x1e00580c3000e 0xca008c00d0ad9 0x5e00584a1061a) (w 0xc940d881110b69 0x1c3422f8467002e 0x12c208804f0136 0x178016))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,2040039),(2,136901613223976),(3,4888627756005187602499146840440977),(5,53),(6,1253500),(7,17114521721),(8,1015832),(9,1153058409173942312),(10,139104932306996),(11,9335137994715739521049),(13,1139511867304476697),(15,136904633532488),(16,1121500773102043188),(17,9372026979812280901719),(18,12013690932),(19,574460400068223070638363279400),(20,628946083992553136999522557980),(21,828760198978109492),(22,136901614297140),(23,10537312308),(24,257515709381291290243394338824),(27,1031425481684066356),(28,1148557009911996468),(29,900805693891215385),(30,16710893640),(31,10000425012),(33,16980295801),(34,12282388532),(36,103916399468596),(37,125905154768936),(38,76473745600600584188248116),(44,103915527053364),(51,1022418281489924148),(53,1121500773101920308),(54,8449437548707335872564),(57,140754468184116),(60,139100570230836),(61,1044961019980455988),(64,8560320677882342178868),(65,70126147029240944149037108),(68,201),(69,8560118003803140194344),(70,2039910),(74,314470925933356879279032705049),(76,136904835899432),(83,132503030849576),(90,1116994424628510761),(221,1035913686403563617),(324,2039832),(396,3800421132487614603289),(418,136904230830152),(445,819740900598399001),(627,31435871731111196889497625),(648,2039904),(661,4685981958111276752969),(665,1135039063399170237),(669,100615985537171),(706,136901412061238),(768,2039880),(771,1144000075715584025),(790,1148557009912398008),(808,2039894),(823,10469777433),(846,139104932995124),(866,2031844),(874,2064485),(893,1139547611097505976),(955,105015642783903),(960,100615985488004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x11e426880730cdd 0x3e007800b071e 0x3c00cc3250b69 0x10c00885bf002e) (w 0xc9c2d840178b7e 0x11e405a801a803b 0x1a019c00b03c2 0x161c337800b005e)) (q (w 0x168c08a8569021a 0x4400680330516 0x3c2df801d002e 0x16cc00c80110b7e) (w 0x62de85bf0002 0xd404540078652 0x1437d400f8272 0x44401440178016))) (q (q (w 0x1e419985b5094a 0x440018005002e 0x419780070b66 0x1a7200bc00b0b7e) (w 0x2542dd40198016 0x1614016801a803b 0xc00f800b003a 0x8a00dc32f068a)) (q (w 0x7625280030516 0x1e0401082450099 0x1624022802d006e 0x14ac18c83730b52) (w 0x6c00e85d70baa 0x4400180170032 0x419780070b66 0xea00bc00b0b7e)))) (q (q (q (w 0xccc2e684bf00e6 0x181a00cc03d0016 0x1404c80790c5a 0xdea00dc00b0632) (w 0x170425f803900e6 0x4400b80190036 0x400385b30b7e 0x14009401b8016)) (q (w 0x12fc01c85a90632 0x64197801b0bba 0x16cc2df8011002e 0x1e0058001000e) (w 0x175425f80730375 0xcbc00b80070bd2 0x3400080030b7e 0x11b42de40018016))) (q (q (w 0xfc01540078002 0xe8a006c00b004a 0x20c03382670a66 0x60058001091e) (w 0x9a008c651000d 0x2c02c8049014e 0x5e14480068027 0x2404080130cdd)) (q (w 0x12c002800d00f6 0x2c00383f7002e 0x16c418c85b8801b 0x1c0018089001a) (w 0x1a006c011002e 0x3c01840138c02 0x16ec1e682df09ce 0x5c051801304e6))))) (q (q (q (w 0x204000807f0022 0x12c04c8005001a 0x1c046800b000e 0x5c18c80128003) (w 0xc2dc80010022 0x14440034001800e 0x1aa000c5a30002 0x14ec03680090eee)) (q (w 0x43408885870af2 0x11401b83370ada 0x2c0038001005a 0x52000c0070a22) (w 0x436240038016 0x1b52003c337000b 0x142db85790006 0x1c2b681110002))) (q (w 0xcbc00240018b6a 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h16 h28 h32 h44 h58 h59 h64 h81 h96 h106 h108 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1423,Z2691,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z460,Z1811,(R u121 Z3132 121),Z460⟩,⟨(R Z772 u80 80),(R u108 (R u106 Z2145 106) 108),Z3515,(R Z772 u80 80)⟩,⟨(R u85 Z1106 85),Z2424,Z3957,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,(R u85 Z1488 85),(R Z2802 u117 117),Z88⟩,⟨Z519,(R u108 Z1858 108),(R Z3209 u122 122),Z519⟩,⟨(R Z906 u17 17),Z2214,Z3665,(R Z906 u17 17)⟩,⟨(R u85 Z1171 85),(R Z2588 u122 122),Z4048,(R u85 Z1171 85)⟩⟩,⟨⟨Z161,Z1571,Z2852,Z161⟩,⟨Z556,(R u101 Z1941 101),Z3292,Z556⟩,⟨(R Z959 u17 17),(R u101 Z2307 101),Z3816,(R Z959 u17 17)⟩,⟨(R u121 Z1271 121),(R Z2646 u123 123),(R (R Z4078 u32 32) u96 96),(R u121 Z1271 121)⟩⟩,⟨⟨Z335,Z1750,(R u121 Z2940 121),Z335⟩,⟨(R Z669 u69 69),Z2029,Z3327,(R Z669 u69 69)⟩,⟨Z1026,Z2375,Z3881,Z1026⟩,⟨Z1341,Z2666,Z4145,Z1341⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1430,Z2699,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z473,(R Z1817 u97 97),(R u121 Z3144 121),Z473⟩,⟨(R u16 Z778 16),(R u108 (R u106 Z2156 106) 108),Z3570,(R u16 Z778 16)⟩,⟨(R u85 Z1110 85),Z2428,Z3972,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1500,Z2811,(R u65 Z118 65)⟩,⟨Z530,(R u101 Z1889 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z530⟩,⟨Z923,(R u108 (R u106 Z2252 106) 108),Z3716,Z923⟩,⟨Z1195,(R Z2593 u122 122),Z4056,Z1195⟩⟩,⟨⟨Z181,Z1595,(R Z2880 u64 64),Z181⟩,⟨Z565,(R u101 Z1985 101),Z3301,Z565⟩,⟨Z969,Z2325,Z3826,Z969⟩,⟨Z1288,Z2650,Z4110,Z1288⟩⟩,⟨⟨(R Z400 u80 80),(R u106 Z1756 106),(R u121 Z2944 121),(R Z400 u80 80)⟩,⟨(R u16 Z684 16),Z2050,Z3339,(R u16 Z684 16)⟩,⟨Z1039,Z2387,(R (R Z3903 u32 32) u96 96),Z1039⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z2676,Z4153,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1442 u96 96),Z2790,(R u65 Z62 65)⟩,⟨(R u106 Z495 106),(R Z1840 u44 44),Z3186,(R u106 Z495 106)⟩,⟨(R u16 Z790 16),Z2170,Z3613,(R u16 Z790 16)⟩,⟨(R u21 Z1130 21),(R u16 Z2444 16),Z4025,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1543,Z2838,(R u65 Z130 65)⟩,⟨Z541,Z1905,Z3251,Z541⟩,⟨Z929,(R u108 (R u106 Z2262 106) 108),Z3724,Z929⟩,⟨Z1218,Z2626,(R (R Z4067 u32 32) u96 96),Z1218⟩⟩,⟨⟨Z189,Z1599,Z2893,Z189⟩,⟨(R u108 Z600 108),(R u101 Z1997 101),(R Z3315 u96 96),(R u108 Z600 108)⟩,⟨Z980,Z2343,Z3860,Z980⟩,⟨Z1325,Z2655,Z4125,Z1325⟩⟩,⟨⟨(R Z405 u80 80),Z1770,(R u58 (R u57 Z2950 57) 58),(R Z405 u80 80)⟩,⟨(R Z719 u80 80),Z2062,Z3439,(R Z719 u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2399,Z3933,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1373,Z2680,Z1373,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1481 85),Z2794,(R u65 Z67 65)⟩,⟨Z502,Z1845,Z3200,Z502⟩,⟨Z883,(R (R Z2195 u44 44) u59 59),Z3658,Z883⟩,⟨(R u85 Z1166 85),(R u121 Z2516 121),Z4038,(R u85 Z1166 85)⟩⟩,⟨⟨Z157,(R Z1548 u96 96),Z2842,Z157⟩,⟨Z550,(R u101 Z1936 101),(R Z3260 u123 123),Z550⟩,⟨Z936,(R u108 Z2266 108),Z3762,Z936⟩,⟨Z1227,(R Z2641 u123 123),(R (R Z4072 u32 32) u96 96),Z1227⟩⟩,⟨⟨Z293,(R Z1603 u96 96),Z2908,Z293⟩,⟨Z648,Z2011,Z3319,Z648⟩,⟨Z989,(R u106 Z2367 106),Z3864,Z989⟩,⟨(R Z1337 u122 122),Z2661,Z4138,(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z447 65),Z1801,Z3052,(R u65 Z447 65)⟩,⟨(R Z723 u80 80),(R u121 (R u106 Z2100 106) 121),Z3488,(R Z723 u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2414,(R (R Z3946 u32 32) u96 96),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1391 u123 123),Z2685,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1424,Z2692,(R u65 Z19 65)⟩,⟨Z462,(R Z1812 u97 97),(R u121 Z3137 121),Z462⟩,⟨(R Z773 u80 80),(R u108 (R u106 Z2147 106) 108),Z3521,(R Z773 u80 80)⟩,⟨(R u85 Z1107 85),Z2425,Z3960,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R Z2803 u117 117),(R u1 Z104 1)⟩,⟨Z522,(R u108 Z1859 108),(R Z3210 u122 122),Z522⟩,⟨Z920,(R Z2222 u123 123),Z3668,Z920⟩,⟨Z1180,(R Z2589 u122 122),(R (R Z4050 u32 32) u96 96),Z1180⟩⟩,⟨⟨Z175,Z1572,(R Z2855 u117 117),Z175⟩,⟨Z557,Z1957,Z3293,Z557⟩,⟨(R Z962 u17 17),(R u101 Z2310 101),Z3820,(R Z962 u17 17)⟩,⟨(R u121 Z1274 121),Z2647,Z4105,(R u121 Z1274 121)⟩⟩,⟨⟨Z343,(R u106 Z1752 106),(R u121 Z2941 121),Z343⟩,⟨(R Z670 u69 69),Z2043,Z3328,(R Z670 u69 69)⟩,⟨Z1030,Z2379,Z3883,Z1030⟩,⟨Z1358,Z2667,Z4146,Z1358⟩⟩⟩,⟨⟨⟨Z35,Z1434,Z2753,Z35⟩,⟨Z488,Z1818,(R u121 Z3150 121),Z488⟩,⟨(R u16 Z781 16),(R u108 (R u106 Z2158 106) 108),Z3572,(R u16 Z781 16)⟩,⟨(R u85 Z1111 85),Z2429,Z4017,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1532,Z2814,(R u65 Z127 65)⟩,⟨Z531,(R u101 Z1891 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z531⟩,⟨Z924,(R u108 (R u106 Z2253 106) 108),Z3719,Z924⟩,⟨Z1201,Z2594,Z4057,Z1201⟩⟩,⟨⟨Z184,Z1596,(R Z2884 u64 64),Z184⟩,⟨(R u16 Z566 16),(R u101 Z1987 101),Z3302,(R u16 Z566 16)⟩,⟨Z970,Z2329,Z3829,Z970⟩,⟨(R (R Z1309 u25 25) u28 28),Z2652,Z4111,(R (R Z1309 u25 25) u28 28)⟩⟩,⟨⟨(R Z401 u80 80),(R u106 Z1758 106),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z401 u80 80)⟩,⟨(R u16 Z687 16),Z2052,Z3341,(R u16 Z687 16)⟩,⟨Z1040,Z2388,Z3923,Z1040⟩,⟨Z1369,Z2677,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1445 u96 96),Z2791,(R u65 Z63 65)⟩,⟨Z497,(R Z1842 u44 44),Z3188,Z497⟩,⟨(R u16 Z792 16),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3632,(R u16 Z792 16)⟩,⟨(R u85 Z1156 85),(R (R Z2456 u44 44) u64 64),Z4027,(R u85 Z1156 85)⟩⟩,⟨⟨Z139,Z1544,Z2839,Z139⟩,⟨Z543,(R u37 Z1910 37),Z3252,Z543⟩,⟨(R Z930 u81 81),(R u108 (R u106 Z2263 106) 108),Z3737,(R Z930 u81 81)⟩,⟨Z1220,Z2630,(R (R Z4069 u32 32) u96 96),Z1220⟩⟩,⟨⟨Z285,(R Z1600 u96 96),Z2896,Z285⟩,⟨(R Z612 u80 80),(R u101 Z1998 101),(R Z3316 u96 96),(R Z612 u80 80)⟩,⟨Z981,Z2344,Z3861,Z981⟩,⟨Z1328,Z2656,Z4133,Z1328⟩⟩,⟨⟨(R u65 Z434 65),Z1773,(R u58 (R u57 Z2951 57) 58),(R u65 Z434 65)⟩,⟨(R Z720 u80 80),Z2063,Z3470,(R Z720 u80 80)⟩,⟨(R u85 Z1060 85),Z2401,Z3940,(R u85 Z1060 85)⟩,⟨Z1375,Z2682,Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1482 85),Z2796,(R u65 Z68 65)⟩,⟨(R u106 Z504 106),(R u108 Z1846 108),(R Z3205 u122 122),(R u106 Z504 106)⟩,⟨Z894,(R (R Z2196 u41 41) u59 59),Z3660,Z894⟩,⟨(R u85 Z1167 85),Z2541,Z4041,(R u85 Z1167 85)⟩⟩,⟨⟨Z158,(R Z1550 u96 96),Z2849,Z158⟩,⟨Z551,(R u101 Z1937 101),(R Z3262 u123 123),Z551⟩,⟨Z941,(R u108 Z2274 108),Z3763,Z941⟩,⟨(R Z1232 u96 96),(R Z2642 u123 123),(R (R Z4075 u32 32) u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1604 u96 96),Z2909,(R Z298 u69 69)⟩,⟨Z656,Z2017,Z3321,Z656⟩,⟨Z995,(R u106 Z2372 106),Z3866,Z995⟩,⟨(R Z1338 u122 122),Z2662,Z4139,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),Z1808,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R u65 Z450 65)⟩,⟨Z762,(R u121 Z2102 121),Z3500,Z762⟩,⟨(R u21 Z1080 21),Z2416,Z3949,(R u21 Z1080 21)⟩,⟨(R Z1392 u123 123),Z2686,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1428,Z2696,(R u65 Z21 65)⟩,⟨Z470,(R Z1813 u97 97),(R u121 Z3138 121),Z470⟩,⟨(R Z774 u80 80),(R u106 Z2152 106),Z3524,(R Z774 u80 80)⟩,⟨(R u85 Z1108 85),Z2426,Z3965,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1493 85),(R Z2804 u117 117),(R u65 Z116 65)⟩,⟨Z525,Z1867,Z3211,Z525⟩,⟨Z921,(R u108 (R u106 Z2250 106) 108),Z3670,Z921⟩,⟨Z1182,(R Z2591 u122 122),Z4053,Z1182⟩⟩,⟨⟨Z178,Z1591,(R Z2856 u117 117),Z178⟩,⟨Z558,(R u37 Z1971 37),Z3295,Z558⟩,⟨Z967,(R u101 Z2317 101),Z3821,Z967⟩,⟨(R u121 Z1277 121),Z2648,Z4106,(R u121 Z1277 121)⟩⟩,⟨⟨Z344,Z1754,(R u121 Z2942 121),Z344⟩,⟨Z671,Z2046,Z3333,Z671⟩,⟨Z1037,Z2382,Z3885,Z1037⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z2674,Z4150,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1435,Z2768,(R u1 Z39 1)⟩,⟨Z491,Z1825,(R Z3155 u117 117),Z491⟩,⟨(R u16 Z784 16),(R u106 Z2161 106),Z3578,(R u16 Z784 16)⟩,⟨(R u85 Z1112 85),Z2430,(R (R Z4019 u32 32) u96 96),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1533,(R Z2832 u53 53),(R u65 Z128 65)⟩,⟨Z532,(R u101 Z1895 101),(R (R Z3236 u59 59) u64 64),Z532⟩,⟨Z925,(R u108 (R u106 Z2260 106) 108),Z3721,Z925⟩,⟨Z1214,(R (R Z2615 u49 49) u59 59),Z4062,Z1214⟩⟩,⟨⟨Z186,Z1597,(R Z2885 u64 64),Z186⟩,⟨(R u16 Z576 16),(R u101 Z1995 101),Z3304,(R u16 Z576 16)⟩,⟨Z971,Z2332,Z3830,Z971⟩,⟨Z1315,Z2653,Z4113,Z1315⟩⟩,⟨⟨(R Z403 u80 80),(R Z1761 u97 97),(R u58 (R u57 Z2947 57) 58),(R Z403 u80 80)⟩,⟨Z714,Z2056,Z3432,Z714⟩,⟨Z1041,Z2389,(R (R Z3925 u32 32) u96 96),Z1041⟩,⟨Z1370,Z2678,Z1370,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1475 85),Z2792,(R u65 Z64 65)⟩,⟨(R u106 Z498 106),(R Z1843 u44 44),Z3192,(R u106 Z498 106)⟩,⟨(R u16 Z795 16),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3652,(R u16 Z795 16)⟩,⟨(R u85 Z1157 85),(R u108 Z2478 108),Z4030,(R u85 Z1157 85)⟩⟩,⟨⟨Z141,Z1545,Z2840,Z141⟩,⟨Z544,(R u37 Z1911 37),(R Z3258 u123 123),Z544⟩,⟨(R Z932 u81 81),(R u108 (R u106 Z2264 106) 108),Z3756,(R Z932 u81 81)⟩,⟨Z1221,Z2636,(R (R Z4070 u32 32) u96 96),Z1221⟩⟩,⟨⟨Z287,(R Z1601 u96 96),Z2906,Z287⟩,⟨Z645,(R u101 Z2000 101),Z3317,Z645⟩,⟨Z982,(R u106 Z2361 106),Z3862,Z982⟩,⟨Z1331,Z2657,Z4134,Z1331⟩⟩,⟨⟨(R u65 Z441 65),Z1774,(R u58 (R u57 Z2953 57) 58),(R u65 Z441 65)⟩,⟨(R Z721 u80 80),(R u121 (R u106 Z2093 106) 121),Z3471,(R Z721 u80 80)⟩,⟨(R u85 Z1062 85),Z2411,Z3944,(R u85 Z1062 85)⟩,⟨(R Z1389 u123 123),Z2683,(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1484 85),Z2797,(R u65 Z69 65)⟩,⟨(R u106 Z505 106),(R u108 Z1853 108),(R Z3206 u122 122),(R u106 Z505 106)⟩,⟨Z897,(R u108 Z2201 108),Z3661,Z897⟩,⟨(R u85 Z1168 85),Z2580,Z4042,(R u85 Z1168 85)⟩⟩,⟨⟨Z159,Z1553,Z2850,Z159⟩,⟨Z554,(R u101 Z1938 101),(R Z3263 u123 123),Z554⟩,⟨Z944,(R (R Z2299 u41 41) u61 61),Z3784,Z944⟩,⟨(R u121 Z1265 121),(R Z2644 u123 123),(R (R Z4076 u32 32) u96 96),(R u121 Z1265 121)⟩⟩,⟨⟨Z331,Z1712,Z2910,Z331⟩,⟨Z660,Z2025,Z3322,Z660⟩,⟨(R Z1013 u28 28),(R u106 Z2373 106),Z3868,(R Z1013 u28 28)⟩,⟨(R Z1339 u122 122),Z2664,Z4140,(R Z1339 u122 122)⟩⟩,⟨⟨Z455,Z1809,(R u108 Z3097 108),Z455⟩,⟨Z767,(R u121 Z2106 121),Z3505,Z767⟩,⟨(R u85 Z1103 85),Z2418,Z3952,(R u85 Z1103 85)⟩,⟨(R Z1393 u123 123),Z2688,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1429,Z2698,(R u65 Z25 65)⟩,⟨Z471,(R Z1814 u97 97),(R u121 Z3143 121),Z471⟩,⟨(R Z775 u80 80),(R u108 (R u106 Z2154 106) 108),Z3563,(R Z775 u80 80)⟩,⟨(R u85 Z1109 85),Z2427,(R (R Z3966 u32 32) u96 96),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1496,Z2806,(R u65 Z117 65)⟩,⟨Z528,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3232 u59 59) u61 61) u64 64),Z528⟩,⟨Z922,(R u108 (R u106 Z2251 106) 108),Z3680,Z922⟩,⟨Z1189,(R Z2592 u122 122),Z4055,Z1189⟩⟩,⟨⟨Z179,Z1592,Z2859,Z179⟩,⟨Z560,Z1983,Z3296,Z560⟩,⟨Z968,(R u101 Z2322 101),Z3825,Z968⟩,⟨(R u121 Z1280 121),Z2649,Z4107,(R u121 Z1280 121)⟩⟩,⟨⟨Z346,(R u106 Z1755 106),(R u121 Z2943 121),Z346⟩,⟨(R u16 Z672 16),Z2047,Z3335,(R u16 Z672 16)⟩,⟨Z1038,Z2383,Z3886,Z1038⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z2675,Z4151,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1441 u96 96),(R Z2778 u53 53),(R u1 Z45 1)⟩,⟨(R u106 Z492 106),(R Z1839 u44 44),Z3158,(R u106 Z492 106)⟩,⟨(R u16 Z788 16),(R (R u106 Z2168 106) u122 122),Z3579,(R u16 Z788 16)⟩,⟨Z1129,Z2435,Z4022,Z1129⟩⟩,⟨⟨(R u65 Z129 65),Z1536,Z2837,(R u65 Z129 65)⟩,⟨Z539,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3246,Z539⟩,⟨Z927,(R u108 (R u106 Z2261 106) 108),Z3722,Z927⟩,⟨Z1215,(R (R Z2618 u49 49) u59 59),Z4063,Z1215⟩⟩,⟨⟨Z187,Z1598,Z2886,Z187⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1996 101),(R Z3314 u96 96),(R (R Z589 u28 28) u44 44)⟩,⟨Z972,Z2333,Z3858,Z972⟩,⟨Z1319,Z2654,Z4124,Z1319⟩⟩,⟨⟨(R Z404 u80 80),Z1765,(R u58 (R u57 Z2948 57) 58),(R Z404 u80 80)⟩,⟨(R Z718 u80 80),Z2058,Z3436,(R Z718 u80 80)⟩,⟨(R u21 Z1044 21),Z2394,Z3928,(R u21 Z1044 21)⟩,⟨Z1372,Z2679,Z1372,Z1372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u85 Z1478 85),Z2793,(R u65 Z65 65)⟩,⟨(R u106 Z501 106),(R Z1844 u44 44),Z3199,(R u106 Z501 106)⟩,⟨(R (R u16 Z798 16) u32 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3656,(R (R u16 Z798 16) u32 32)⟩,⟨(R u85 Z1159 85),(R Z2485 u80 80),(R (R Z4035 u32 32) u96 96),(R u85 Z1159 85)⟩⟩,⟨⟨Z151,Z1546,Z2841,Z151⟩,⟨Z546,(R u101 Z1935 101),(R Z3259 u123 123),Z546⟩,⟨(R Z934 u81 81),(R u108 (R u106 Z2265 106) 108),Z3758,(R Z934 u81 81)⟩,⟨Z1224,Z2639,(R (R Z4071 u32 32) u96 96),Z1224⟩⟩,⟨⟨Z288,(R Z1602 u96 96),Z2907,Z288⟩,⟨Z647,Z2009,Z3318,Z647⟩,⟨(R Z983 u81 81),(R u106 Z2362 106),Z3863,(R Z983 u81 81)⟩,⟨(R Z1336 u122 122),Z2658,Z4137,(R Z1336 u122 122)⟩⟩,⟨⟨(R u65 Z443 65),Z1797,(R u58 (R u57 Z2955 57) 58),(R u65 Z443 65)⟩,⟨Z722,(R u121 (R u106 Z2096 106) 121),Z3475,Z722⟩,⟨(R u85 Z1066 85),Z2412,Z3945,(R u85 Z1066 85)⟩,⟨(R Z1390 u123 123),Z2684,(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u85 Z1487 85),Z2798,(R u65 Z71 65)⟩,⟨Z512,(R u108 Z1855 108),(R Z3207 u122 122),Z512⟩,⟨Z898,(R u108 Z2205 108),Z3663,Z898⟩,⟨(R u85 Z1170 85),Z2586,Z4043,(R u85 Z1170 85)⟩⟩,⟨⟨Z160,Z1566,Z2851,Z160⟩,⟨Z555,(R u101 Z1939 101),Z3291,Z555⟩,⟨Z945,(R u101 Z2304 101),Z3789,Z945⟩,⟨(R u121 Z1268 121),(R Z2645 u123 123),(R (R Z4077 u32 32) u96 96),(R u121 Z1268 121)⟩⟩,⟨⟨Z334,(R (R Z1737 u33 33) u42 42),(R u121 Z2939 121),Z334⟩,⟨(R Z668 u69 69),Z2028,Z3325,(R Z668 u69 69)⟩,⟨(R Z1015 u28 28),(R u106 Z2374 106),Z3880,(R Z1015 u28 28)⟩,⟨(R Z1340 u122 122),Z2665,Z4144,(R Z1340 u122 122)⟩⟩,⟨⟨Z459,Z1810,(R (R Z3100 u122 122) u123 123),Z459⟩,⟨(R Z771 u80 80),(R u108 (R u106 Z2144 106) 108),Z3508,(R Z771 u80 80)⟩,⟨(R u85 Z1104 85),Z2421,Z3954,(R u85 Z1104 85)⟩,⟨Z1422,Z2689,Z1422,Z1422⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
