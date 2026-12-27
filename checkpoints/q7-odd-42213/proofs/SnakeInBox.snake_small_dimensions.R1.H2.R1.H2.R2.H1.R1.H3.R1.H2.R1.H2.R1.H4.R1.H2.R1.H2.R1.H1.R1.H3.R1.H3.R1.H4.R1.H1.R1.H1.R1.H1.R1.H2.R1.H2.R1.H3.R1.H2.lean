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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (lf 1026915284316102788) (lf 12101532530700077023240) (lf 136905372803241)) (node (node (lf 92919001325701) (lf 13087506460) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 53331750363153) (lf 141303419363505)) (node (node (lf 12147957909) (lf 138550545711156) (lf 12147957909) (lf 12147957909)) (lf 846777897163456660) (lf 14832853203) (lf 141304358756543)) (node (node (lf 103914386186389) (lf 131956831289446) (lf 103914386186389) (lf 103914386186389)) (lf 4228309023) (lf 17248821457) (lf 3244331))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 1695939) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 13087522846) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 132505178546321) (lf 1859795)) (node (node (lf 84022336846697872777953286) (lf 14362894422) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 855785096552431766) (lf 123709890977949) (lf 141304224751841)) (node (node (lf 122606218076303) (lf 139654889193596) (lf 122606218076303) (lf 122606218076303)) (lf 1144019321196232862) (lf 61029808136231) (lf 3473729))) (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 101716168335525) (lf 15906513101) (lf 62129856897103)) (node (node (lf 7674638247921714299016) (lf 15033172003) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849681) (lf 1810581) (lf 16980599003)) (node (node (lf 118209782145159) (lf 117661166649416) (lf 118209782145159) (lf 118209782145159)) (lf 1116994424494424216) (lf 53332690034775) (lf 3449251)) (node (lf 6509813777) (lf 13758963909) (lf 66527500755045) (lf 3293515))) (node (node (node (lf 22541666164741) (lf 117657945423896) (lf 22541666164741) (lf 22541666164741)) (lf 1532079) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 29138736029715) (lf 126455112319016) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 1761481) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 139652339056726) (lf 87421711769747) (lf 87421711769747)) (lf 4094009373) (lf 140202699612319) (lf 3490073)) (node (lf 29140078370853) (lf 127007486189767) (lf 66527500509225) (lf 3440993)))) (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 13490512009) (lf 9150666052579047833768)) (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 3288719399) (lf 132505178595529) (lf 141303419314385)) (node (node (lf 12147925125) (lf 109963377180726) (lf 12147925125) (lf 12147925125)) (lf 170428463505430) (lf 14967070875) (lf 1153061709118554334)) (node (node (lf 121508719730829) (lf 16107044971) (lf 121508719730829) (lf 121508719730829)) (lf 69823216705591) (lf 1876069) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3506559) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 1053962173398220994) (lf 132507057823917)) (node (node (lf 87420906365063) (lf 125354929586206) (lf 87420906365063) (lf 87420906365063)) (lf 3288719401) (lf 8855446076609906933904) (lf 1024121)) (node (node (lf 87421443301511) (lf 15302418532) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297269) (lf 15101305037) (lf 1157564759124345056)) (node (lf 855771350710796430) (lf 175926021685296) (lf 13208364209916567142438) (lf 3227973))) (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 13758931085) (lf 110621361578709332567638062)) (node (node (lf 1204243) (lf 16107044899) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 1761367) (lf 16846119099)) (node (node (lf 1677910037) (lf 13422649416) (lf 1677910037) (lf 1677910037)) (lf 12685107355) (lf 69825498701855) (lf 3547567)) (node (lf 6509797401) (lf 15369609413) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 10201423896) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 14966972615) (lf 62129856913457)) (node (node (lf 10182836931262867980292) (lf 139649252048936) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 101716973740197) (lf 16711868569) (lf 1153060609606779068)) (node (node (lf 120409073885339) (lf 15772418144) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021021) (lf 140202699514015) (lf 3326241)) (node (lf 55528894308389) (lf 127008023109831) (lf 128108608659657) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 1941739)) (node (node (lf 7379454317793767399556) (lf 136349911810076) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11879702695) (lf 132505178595473) (lf 9445818464107210014896)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 101717107957911) (lf 68725987057755) (lf 1148555359906676926)) (node (node (lf 990895282651873420) (lf 16913358972) (lf 990895282651873420) (lf 990895282651873420)) (lf 140200551866551) (lf 128108474179749) (lf 3424567))) (node (node (node (lf 11074117765) (lf 86871082516496) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 7315529805) (lf 139104127590573)) (node (node (lf 96217938911367) (lf 138549069316126) (lf 96217938911367) (lf 96217938911367)) (lf 62125695672361) (lf 1728659) (lf 1024053)) (node (node (lf 118207768879239) (lf 16107044931) (lf 118207768879239) (lf 118207768879239)) (lf 101716973658265) (lf 123709890863261) (lf 3187075)) (node (lf 999903581552427150) (lf 1614019) (lf 131407143297191) (lf 3375433))) (node (node (node (lf 13355835527) (lf 86871619387416) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 10403094675) (lf 98967321215016) (lf 10403094675) (lf 10403094675)) (lf 1080961228892078224) (lf 188022327394326) (lf 1711436585126035516)) (node (node (lf 1261021641035644936) (lf 139651399532616) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824091) (lf 140202833862875) (lf 3326217)) (node (lf 204817) (lf 8412634141899923931268) (lf 66528037642341) (lf 3490135))) (node (node (node (lf 79791760533807327459983364) (lf 138548666662936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 16040714383) (lf 13577312605488242360368)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 103916265447589) (lf 2040009) (lf 69826438225983)) (node (node (lf 981886983952629915) (lf 139653010145376) (lf 981886983952629915) (lf 981886983952629915)) (lf 139100905906333) (lf 6510338129) (lf 3309863)) (node (lf 125905692598437) (lf 8486466157489772093634) (lf 132506789404841) (lf 3342697)))) (node (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 95118293082253) (lf 92369580261406) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 123709085556881) (lf 9445818463007429755056)) (node (node (lf 47832447000599) (lf 139650191573046) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 12839366271999406604316) (lf 141304358969585)) (node (node (lf 87421577519247) (lf 138554572243056) (lf 87421577519247) (lf 87421577519247)) (lf 140200551833759) (lf 1044961022799544484) (lf 3326271))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 6241755149) (lf 9298240007368015970476)) (node (node (lf 5435957257) (lf 12214255651) (lf 5435957257) (lf 5435957257)) (lf 62125695639569) (lf 1810643) (lf 17249018041)) (node (node (lf 118209782145171) (lf 16912449603) (lf 118209782145171) (lf 118209782145171)) (lf 833265998702641304) (lf 16980353181) (lf 3252619)) (node (lf 6509813789) (lf 1613893) (lf 1071984270166769830) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 100065759117336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385059) (lf 7449747535) (lf 140203773452495)) (node (node (lf 12013756563) (lf 109962437656616) (lf 12013756563) (lf 12013756563)) (lf 12550856883) (lf 14430036119) (lf 139105067180253)) (node (node (lf 12416393353) (lf 15772336214) (lf 12416393353) (lf 12416393353)) (lf 4094124085) (lf 123710025097375) (lf 3326231)) (node (lf 10625756948515482959888) (lf 47833655336967) (lf 57731139051561) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 92369446043676) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 62127843434569) (lf 132507192107217)) (node (node (lf 99516339658901) (lf 126455917625396) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571364) (lf 1117015867253129368) (lf 1720444884026638398)) (node (node (lf 4093878299) (lf 136354743648356) (lf 4093878299) (lf 4093878299)) (lf 1564735) (lf 141302345490641) (lf 3424553)) (node (lf 99517413499013) (lf 44535120453641) (lf 132506789388489) (lf 3244399))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (lf 1026919682631049348) (lf 12101532530700077006856) (lf 132506789159081)) (node (node (lf 92919001391241) (lf 109961632350236) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 62127843385361) (lf 141303419347177)) (node (node (lf 99516339626117) (lf 139650057355316) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 16846135515) (lf 140204578824415)) (node (node (lf 103914386186381) (lf 136354877866086) (lf 103914386186381) (lf 103914386186381)) (lf 8523341879) (lf 1153045214564942032) (lf 3309867))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 1794255) (lf 110016824868412175078228012)) (node (node (lf 112711552966797) (lf 109961766567966) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 132506252353681) (lf 1859763)) (node (node (lf 87421443301523) (lf 15033172035) (lf 87421443301523) (lf 87421443301523)) (lf 855784546461073558) (lf 16980353243) (lf 141304224686305)) (node (lf 122608365592731) (lf 516157) (lf 1612349146718330950) (lf 3522881))) (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 14027432077) (lf 69826572574799)) (node (node (lf 936845489248256140) (lf 15301640227) (lf 936845489248256140) (lf 936845489248256140)) (lf 97318390276241) (lf 1613973) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 123158724870216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228358203) (lf 53332690001999) (lf 3482023)) (node (lf 794655) (lf 125907840344261) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 40133852209157) (lf 123155503644696) (lf 40133852209157) (lf 40133852209157)) (lf 128655344124076) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 29139004497941) (lf 131952670539816) (lf 29139004497941) (lf 29139004497941)) (lf 33538661720085) (lf 2040023) (lf 139104127525053)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 8389107741) (lf 140202699579599) (lf 3522841)) (node (lf 24741763391493) (lf 113812943986823) (lf 108807751488355205487820840) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 14027399365) (lf 9150666052578913616040)) (node (node (lf 7379382255801213173892) (lf 126454307012636) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449485359) (lf 114912858284177) (lf 141303419314353)) (node (node (lf 6641530511650192507012) (lf 117659958689846) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170427993604118) (lf 16846119067) (lf 1153061709118554302)) (node (node (lf 846763051944411276) (lf 16643981419) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823216672799) (lf 59930162274341) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (lf 819750800968704134) (lf 1679437) (lf 139104396091597)) (node (node (lf 96217938927759) (lf 126454441230366) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688745) (lf 8855446076609772716176) (lf 991333)) (node (node (lf 100615985504407) (lf 15435874371) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 16980386013) (lf 1157564758855909600)) (node (lf 999886538786652302) (lf 1597507) (lf 131407277777063) (lf 3342661))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 15906611405) (lf 110621361574202983892762670)) (node (node (lf 1543675923) (lf 16643981347) (lf 1543675923) (lf 1543675923)) (lf 1080961229026328744) (lf 52232641372183) (lf 9372081034554964132026)) (node (node (lf 13745439023113) (lf 131954818023496) (lf 13745439023113) (lf 13745439023113)) (lf 16845873339) (lf 69825364451415) (lf 3383707)) (node (lf 237585) (lf 13758931077) (lf 66527500755017) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 15771828248) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 16040714439) (lf 62129856716849)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (lf 103915996995749) (lf 1843401) (lf 1139548160517701820)) (node (node (lf 102815008776339) (lf 131956428636256) (lf 102815008776339) (lf 102815008776339)) (lf 103915996946589) (lf 9371954918371161194702) (lf 3162407)) (node (lf 55528088969221) (lf 118211393151111) (lf 128108608659625) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 647245) (lf 1958123)) (node (node (lf 86321394720901) (lf 138548935098396) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 132505178579145) (lf 8892402629997261095088)) (node (node (lf 30238650343447) (lf 131953610063926) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091751) (lf 68725987057741) (lf 141304359002361)) (node (node (lf 990895282651824268) (lf 17046683755) (lf 990895282651824268) (lf 990895282651824268)) (lf 140200551866527) (lf 130307497435301) (lf 3473719))) (node (node (node (lf 13221601413) (lf 9663963152) (lf 13221601413) (lf 13221601413)) (lf 57727649128457) (lf 6241755205) (lf 130307497500845)) (node (node (lf 113810124955783) (lf 139648580960286) (lf 113810124955783) (lf 113810124955783)) (lf 7583703085) (lf 14698602707) (lf 827445)) (node (node (lf 118209782161559) (lf 16107724912) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280873) (lf 139103322218653) (lf 3195139)) (node (lf 8191210140077751713934) (lf 1630403) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 11208417415) (lf 10200834072) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 1695823) (lf 140203907735759)) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 1540282755446259734) (lf 141304224768237)) (node (node (lf 10268893333) (lf 123159664394326) (lf 10268893333) (lf 10268893333)) (lf 16845856923) (lf 123710025195679) (lf 3178773)) (node (lf 6509764625) (lf 1630279) (lf 62129454227529) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 139648178307096) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 8781650092566125265038) (lf 13577312604388730732592)) (node (node (lf 10537312403) (lf 117659824472116) (lf 10537312403) (lf 10537312403)) (lf 103916265447573) (lf 1646745) (lf 210015244632158)) (node (node (lf 981886983818403986) (lf 126459138850916) (lf 981886983818403986) (lf 981886983818403986)) (lf 851282596235411612) (lf 1585320401457348688) (lf 3326247)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 136904835915945) (lf 3195245)))) (node (node (node (node (lf 2483101701) (lf 3375485) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 1695949) (lf 68727060930661)) (node (node (lf 112710479126669) (lf 98966650126366) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 132505178579089) (lf 2056419)) (node (node (lf 47832446984211) (lf 13422362691) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552530086) (lf 12839492372788972978204) (lf 141304358969569)) (node (node (lf 105014032031895) (lf 139654083887216) (lf 105014032031895) (lf 105014032031895)) (lf 140200551768223) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 9664225296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 100344827939109294114897932) (lf 9298226494919463764140)) (node (node (lf 114910844559501) (lf 1597475) (lf 114910844559501) (lf 114910844559501)) (lf 7583703057) (lf 1728709) (lf 16712016057)) (node (node (lf 100615985488007) (lf 16913031292) (lf 100615985488007) (lf 100615985488007)) (lf 1116994424628740264) (lf 139103053652125) (lf 3293443)) (node (lf 253977) (lf 55530505183301) (lf 1071983720075411622) (lf 3195211))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 7449731143) (lf 140203773452463)) (node (node (lf 14161240211) (lf 117659019165736) (lf 14161240211) (lf 14161240211)) (lf 12282388627) (lf 122609976533143) (lf 139105067180221)) (node (node (lf 828746454143238280) (lf 131955757547606) (lf 828746454143238280) (lf 828746454143238280)) (lf 4094124061) (lf 140202833862815) (lf 3375385)) (node (lf 303139) (lf 56630687948871) (lf 66528037642313) (lf 3293533))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 53331750395977) (lf 132507192107185)) (node (node (lf 10537345173) (lf 15772057652) (lf 10537345173) (lf 10537345173)) (lf 846777897163571348) (lf 1794139) (lf 141304358985967)) (node (node (lf 4093878285) (lf 138553766936676) (lf 4093878285) (lf 4093878285)) (lf 4228341815) (lf 15101305041) (lf 3457321)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 132506789388457) (lf 3285391))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (lf 1368103) (lf 13490512069) (lf 136904835670185)) (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 101553310987325458780586000) (lf 132507057856721)) (node (node (lf 10537312389) (lf 12214362166) (lf 10537312389) (lf 10537312389)) (lf 34638307581975) (lf 14832853147) (lf 140204578824383)) (node (node (lf 121508719730843) (lf 138553901154406) (lf 121508719730843) (lf 121508719730843)) (lf 8523341871) (lf 15504023779) (lf 3326251))) (node (node (node (lf 78582687194285503361908741) (lf 3441023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875364007) (lf 1925327) (lf 139104396091621)) (node (node (lf 918828891648401540) (lf 117658348077086) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 8855446076609906966728) (lf 1728691)) (node (node (lf 100615582834835) (lf 15033983072) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974313) (lf 14832853149) (lf 1157564759124410608)) (node (lf 105014031999119) (lf 516145) (lf 1612349146718330918) (lf 3547567))) (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 101716705222821) (lf 14832738501) (lf 69826572574767)) (node (node (lf 936845489248256136) (lf 15435874339) (lf 936845489248256136) (lf 936845489248256136)) (lf 132503030833321) (lf 14832672917) (lf 17114816731)) (node (node (lf 7896026202252887867526) (lf 125357748158536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12819341499) (lf 69825498701911) (lf 3514795)) (node (lf 1946361873) (lf 15369576645) (lf 66528037642343) (lf 3490125))) (node (node (node (lf 40134925950981) (lf 125354526933016) (lf 40134925950981) (lf 40134925950981)) (lf 1417261) (lf 16040730831) (lf 9372022478413690945710)) (node (node (lf 29138736029701) (lf 136350717116456) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 1761433) (lf 1153060609606910172)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 103916399665309) (lf 122609976598687) (lf 3293467)) (node (lf 55528357437477) (lf 127008023060679) (lf 132506789404901) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 15638012101) (lf 893035)) (node (node (lf 7379454317793297612932) (lf 15771861020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449468967) (lf 132506252353743) (lf 141303419117745)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 1396149973036613654) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (node (lf 990878240020267148) (lf 16644923512) (lf 990878240020267148) (lf 990878240020267148)) (lf 96114251522628260181950494) (lf 130307766132933) (lf 3522869))) (node (node (node (lf 13221568645) (lf 83572547584016) (lf 13221568645) (lf 13221568645)) (lf 1035927981531660455) (lf 5436448837) (lf 139104396091565)) (node (node (lf 113810124972175) (lf 131951999451166) (lf 113810124972175) (lf 113810124972175)) (lf 7583703087) (lf 1761491) (lf 991285)) (node (node (lf 118208171548823) (lf 15436636262) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 15101304989) (lf 1157563659344281824)) (node (lf 999903581552459926) (lf 565315) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 10134610055) (lf 139647641436176) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 14832738445) (lf 140203907735783)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 1080961229026328720) (lf 188022797295686) (lf 2072701)) (node (node (lf 1677910025) (lf 136352864600136) (lf 1677910025) (lf 1677910025)) (lf 12819325083) (lf 69825364418639) (lf 3178761)) (node (lf 6509797393) (lf 125907840311429) (lf 66527500754985) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 7315234829) (lf 13893165199) (lf 13577312605488510992464)) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (lf 103915996995733) (lf 2040033) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971885) (lf 8265145767599913156766) (lf 3211559)) (node (lf 99517413531813) (lf 127007486173319) (lf 136905372803303) (lf 3506535)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 88859811120685952352403462) (lf 647235) (lf 1925347)) (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (lf 11879702671) (lf 114912724066449) (lf 9445818464107209818288)) (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091735) (lf 68725987057693) (lf 141304359002353)) (node (node (lf 1302559) (lf 17047576702) (lf 1302559) (lf 1302559)) (lf 105015642808479) (lf 1062977070778040516) (lf 3506487))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 7315497029) (lf 9298240007368016167084)) (node (node (lf 113811198828687) (lf 11274616867) (lf 113811198828687) (lf 113811198828687)) (lf 3288670225) (lf 14430134419) (lf 2039929)) (node (node (lf 100615985488019) (lf 16643981379) (lf 100615985488019) (lf 100615985488019)) (lf 136901614280857) (lf 16980353229) (lf 3219847)) (node (lf 2080612377) (lf 1728707) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 13355901063) (lf 92369177608216) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 5436465223) (lf 140203907735727)) (node (node (lf 10403111059) (lf 11274838056) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 1540282755446259734) (lf 141304224768221)) (node (node (lf 10268893321) (lf 125358687682646) (lf 10268893321) (lf 10268893321)) (lf 9224227824150620029082) (lf 140202833862871) (lf 3326229)) (node (lf 794649) (lf 47834058006599) (lf 66527500738633) (lf 3440987))) (node (node (node (lf 92918464454791) (lf 86871887822876) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 1712209) (lf 132507192107241)) (node (node (lf 12147925139) (lf 123157382692916) (lf 12147925139) (lf 12147925139)) (lf 101716973625493) (lf 2039961) (lf 210015244632126)) (node (node (lf 981886983952621714) (lf 15772450916) (lf 981886983952621714) (lf 981886983952621714)) (lf 1135011022429913260) (lf 15101321437) (lf 3375401)) (node (lf 125906229469349) (lf 8486466154191170060422) (lf 128108608430249) (lf 3309933)))) (node (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 1679555) (lf 62129722662989)) (node (node (lf 112711552868493) (lf 100066161770526) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 132506252353737) (lf 2056403)) (node (node (lf 47832447049751) (lf 13423370312) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530070) (lf 12839492374438441746460) (lf 141304358904033)) (node (node (lf 122606218076311) (lf 138555109113976) (lf 122606218076311) (lf 122606218076311)) (lf 860289795624386718) (lf 1062977070777794724) (lf 3375425))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (lf 10920940892388331913224) (lf 14027432133) (lf 1957999)) (node (node (lf 792713258540826760) (lf 13422362659) (lf 792713258540826760) (lf 792713258540826760)) (lf 97318524493969) (lf 14161584277) (lf 140754200363192)) (node (node (lf 118208171532423) (lf 17046683715) (lf 118208171532423) (lf 118208171532423)) (lf 1116994424628740248) (lf 9298167940976811278492) (lf 3326211)) (node (lf 6509813785) (lf 55530236715013) (lf 1908841) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 13087473688) (lf 22541666164743) (lf 22541666164743)) (lf 1433773) (lf 5302181903) (lf 131407143362735)) (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 999917328870719638) (lf 141304224653533)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 4094074925) (lf 140202699612375) (lf 3408153)) (node (lf 319523) (lf 56630687883271) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 62127843418185) (lf 132507192074417)) (node (node (lf 99516071190661) (lf 131953475846196) (lf 99516071190661) (lf 99516071190661)) (lf 828761849185206420) (lf 1558297154291458074) (lf 141304358985919)) (node (node (lf 6241624093) (lf 139653278580836) (lf 6241624093) (lf 6241624093)) (lf 8523341883) (lf 17248821469) (lf 3506473)) (node (lf 125906229436549) (lf 12101424440460528091144) (lf 136904835899561) (lf 3309935))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (lf 30239724216359) (lf 15638012103) (lf 9150634525732254580904)) (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 1433647) (lf 101553901350691461298487312) (lf 132507057660081)) (node (node (lf 12147990677) (lf 13087719478) (lf 12147990677) (lf 12147990677)) (lf 170428463505446) (lf 16846151899) (lf 140203773386943)) (node (node (lf 103914386137229) (lf 139653412798566) (lf 103914386137229) (lf 103914386137229)) (lf 8523341855) (lf 1053968771944571074) (lf 3440941))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 1794243) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 123155906297886) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 8855378520966094717072) (lf 137454121795762)) (node (node (lf 118207768879251) (lf 15301640259) (lf 118207768879251) (lf 118207768879251)) (lf 101717107974297) (lf 139103053766813) (lf 1157564759124410592)) (node (lf 122606218043535) (lf 499761) (lf 1612345848116068390) (lf 3178821))) (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (lf 128105521160357) (lf 15906480325) (lf 110620845065368920025317422)) (node (node (lf 936845489248239752) (lf 1925155) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030833297) (lf 120960373522580) (lf 17114816699)) (node (node (lf 1253401) (lf 126457259802696) (lf 1253401) (lf 1253401)) (lf 12685107379) (lf 53332690001951) (lf 3522821)) (node (lf 237593) (lf 125907571875973) (lf 62129454243913) (lf 3359055))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 7315267629) (lf 14027448463) (lf 1974385)) (node (node (lf 10182728842672787832836) (lf 138549740404776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 103916265447603) (lf 15101255881) (lf 1153060609606910140)) (node (node (lf 102814874558611) (lf 15033262176) (lf 102814874558611) (lf 102814874558611)) (lf 139100906021045) (lf 140202699579551) (lf 3522845)) (node (lf 29139809902597) (lf 127007083520135) (lf 136904835916005) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 13490495625) (lf 909419)) (node (node (lf 7379454317793767399558) (lf 131951865233436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7449600047) (lf 123709085573265) (lf 9445818464107210014928)) (node (node (lf 30238247673875) (lf 125356540198966) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 990895282651873428) (lf 16912449643) (lf 990895282651873428) (lf 990895282651873428)) (lf 105015911309471) (lf 130307766132901) (lf 3359031))) (node (node (node (lf 10000375941) (lf 85771570872336) (lf 10000375941) (lf 10000375941)) (lf 1035923583082487942) (lf 6241787981) (lf 139104127590605)) (node (node (lf 113811198713999) (lf 136350046027806) (lf 113811198713999) (lf 113811198713999)) (lf 3288703017) (lf 1794259) (lf 1024101)) (node (node (lf 100615582834823) (lf 1925187) (lf 100615582834823) (lf 100615582834823)) (lf 136901614297241) (lf 139103322218701) (lf 3162371)) (node (lf 999903581552459918) (lf 581699) (lf 127008828350631) (lf 3342663))) (node (node (node (lf 11208351879) (lf 85772107743256) (lf 11208351879) (lf 11208351879)) (lf 8560118005452542083208) (lf 15906480269) (lf 132507192058063)) (node (node (lf 10134659219) (lf 17046683683) (lf 10134659219) (lf 10134659219)) (lf 1080961229026295952) (lf 188022797295638) (lf 68726792364093)) (node (node (lf 1677893641) (lf 138551887888456) (lf 1677893641) (lf 1677893641)) (lf 16845889723) (lf 69825364418591) (lf 3211529)) (node (lf 794653) (lf 15369543813) (lf 57731273269289) (lf 3473751))) (node (node (node (lf 79790579942186610048679940) (lf 136349643374616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 90673421238059478307602444) (lf 16040845519) (lf 13577312605488510992432)) (node (node (lf 10268876947) (lf 13087703092) (lf 10268876947) (lf 10268876947)) (lf 99517816152213) (lf 1843353) (lf 2089087)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971869) (lf 1843297) (lf 3227943)) (node (lf 95119098552453) (lf 127008023044231) (lf 132506789404873) (lf 3539303)))) (node (node (node (node (lf 106662426886276) (lf 3187075) (lf 106662426886276) (lf 106662426886276)) (lf 100617059377319) (lf 745551) (lf 2056427)) (node (node (lf 112709673787525) (lf 10603487262) (lf 112709673787525) (lf 112709673787525)) (lf 16040468655) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 47830433718279) (lf 138550679928886) (lf 47830433718279) (lf 47830433718279)) (lf 101717107859607) (lf 12839492374438441861196) (lf 141304359002337)) (node (node (lf 6375596055) (lf 136355548954736) (lf 6375596055) (lf 6375596055)) (lf 140200551833775) (lf 1062977070778040484) (lf 3522871))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 12080021539) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703081) (lf 14698569875) (lf 25233924200)) (node (node (lf 118208171532435) (lf 16644595832) (lf 118208171532435) (lf 118208171532435)) (lf 136901614182553) (lf 14832738461) (lf 3227907)) (node (lf 253981) (lf 1859779) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 13356032135) (lf 98966247473176) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 6376005711) (lf 132507191861423)) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 14967038151) (lf 141304224768189)) (node (node (lf 12416393367) (lf 126458199326806) (lf 12416393367) (lf 12416393367)) (lf 1548349) (lf 140202833862863) (lf 3211543)) (node (lf 794641) (lf 56630687899719) (lf 66527500738601) (lf 3178845))) (node (node (node (lf 110510650499207) (lf 10469269532) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 53331750412361) (lf 141303419363565)) (node (node (lf 86321931657349) (lf 125356405981236) (lf 86321931657349) (lf 86321931657349)) (lf 103915996881045) (lf 16711950537) (lf 210015244501054)) (node (node (lf 1286173) (lf 131956697071716) (lf 1286173) (lf 1286173)) (lf 1135011022429847708) (lf 17248821471) (lf 3408169)) (node (lf 125905424130181) (lf 1646665) (lf 136905372803301) (lf 3211631)))) (node (node (node (node (lf 2483200005) (lf 3473789) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 1794253) (lf 62129722662957)) (node (node (lf 95118293049477) (lf 10603749406) (lf 95118293049477) (lf 95118293049477)) (lf 12819226767) (lf 123709085524113) (lf 2056371)) (node (node (lf 47832446984199) (lf 14362001475) (lf 47832446984199) (lf 47832446984199)) (lf 828762948696850582) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 105014032031887) (lf 139654620758136) (lf 105014032031887) (lf 105014032031887)) (lf 1144019321196298414) (lf 1892455) (lf 3440961))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 14832771277) (lf 69826572574823)) (node (node (lf 936828446616682632) (lf 14362001443) (lf 936828446616682632) (lf 936828446616682632)) (lf 132503030849705) (lf 1810629) (lf 17114833147)) (node (node (lf 118209782210711) (lf 17047249022) (lf 118209782210711) (lf 118209782210711)) (lf 1116994424628641944) (lf 1826911) (lf 3350935)) (node (lf 253969) (lf 11953940561512599404548) (lf 62129454243941) (lf 3260747))) (node (node (node (lf 40134925950983) (lf 109961363914776) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 100949364644900102929432590) (lf 140203773255855)) (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 837769598330101906) (lf 1843415) (lf 141304224653501)) (node (node (lf 10404224882845128286226) (lf 138552827412566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094074909) (lf 122610245099679) (lf 3473689)) (node (lf 1351717) (lf 98531217785703672605851654) (lf 62129453998121) (lf 3375457))) (node (node (node (lf 110510650499205) (lf 10469531676) (lf 110510650499205) (lf 110510650499205)) (lf 12684992653) (lf 62128917192777) (lf 141303419363537)) (node (node (lf 10268876933) (lf 136351522422836) (lf 10268876933) (lf 10268876933)) (lf 846776247694688404) (lf 14967087323) (lf 141304358887615)) (node (node (lf 85837127663780156267462668) (lf 15435915366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4228309039) (lf 141302345474257) (lf 3522857)) (node (lf 810742502202318980) (lf 12101532526851584983048) (lf 128108474212521) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc024d1c3d70999 0x269608181f906d6 0xc024d3c2d30639 0x1bda4d4c10303e6) (w 0x9ec0c549ab8716 0x15423949ad84f2 0xa5c0ba85590362 0x1f2a4d7c2610526)) (q (w 0x26ce3d889b19046 0x1fac2d349b589a6 0x1e3a3a1c7cf0e86 0x1a8c2da49b79046) (w 0x26ee31f86f49373 0xbfc0fa81ed0c6d 0x26f635284bd088e 0x6340c9834902e9))) (q (q (w 0x1d0441286f6937f 0x154c21449c18f9a 0x47418449c38ab2 0x271e35f86e4938b) (w 0x62a4e4c8231041 0x5a4e5c16101e2 0x133a4e6c1230252 0xb640b949cf9382)) (q (w 0x1c4c4e349d185b6 0x240431288f693a7 0x13cc4a649d591fa 0x217a4ecc4f513af) (w 0x276e4ec886f09e2 0x27761e281f50b39 0x1ba24efc4f311e1 0x208c3ef49e18d7e)))) (q (q (q (w 0x1afc1b686e893c7 0x13cc4a149e58e2e 0x201c3e749e789de 0xe6419049e98fd6) (w 0x27b61cc831c93d7 0x27be1e286250b29 0x16da4f1c9e30f95 0x1f943f149f1843e)) (q (w 0x27ce35f86e68fc7 0x1bda4fac4f31211 0x1c5c4f049f78706 0x27ee2e0896293f3) (w 0x98a3abc7570241 0x40443d49fd83da 0x280622786ea93ff 0x1f9c501c8231001))) (q (q (w 0x281e31286ec940b 0x1f02504c1011205 0x96c20c87830fba 0x283632a82629417) (w 0xbea507c21d063d 0x284e07a8a1185ae 0x133250ac0f5002d 0x7b4180445d88ba)) (q (w 0x96c39f8784942f 0x286610e83208f0b 0x27fa50dc36f0dd1 0xcac47549ff81f6) (w 0xc9c4694a1d91a2 0x21f250eca1d0662 0x1d6250fc8790656 0x9c413147598e7e))))) (q (q (q (q (w 0x1e2e40e878a9443 0x219240ec937002d 0x5a49bc86d0ba2 0x1afc4394a2382c2) (w 0x14e435f8a1a944b 0x28a616d8016944f 0xbea515c21f0b71 0x28be0838a2d86de)) (q (w 0x28b2518c2170641 0xe441314a2d85a6 0x28d635284c69467 0x28de0fa83c505fe) (w 0x1af251cc7130d79 0x203c4064a3b8666 0x1f9a51ec79f101b 0x18943474a3f9046))) (q (q (w 0x290e360850c9483 0x20823c1c78304b5 0x14cc50d48219406 0x29160b281aa9407) (w 0x87c1f38a29063d 0x1d2c3e584ce9453 0x22864508016948f 0x49e0968131024e)) (q (w 0x49c49089cd1149 0x4c63578944824f 0x27363a5878f0615 0x219250ac1091429) (w 0xca442c4a498d5e 0xcd44754a4b90ae 0x21c2525ca4b065e 0xe0c1834a4d8d62)))) (q (q (q (w 0x2946284856a949f 0x294e0d881a908d2 0x215a52ac3c50b31 0x1c444394a578d62) (w 0x1acc4324a598a8a 0x13341bc8a5894b7 0x29663c787cb060e 0x133252ec1c310a1)) (q (w 0xc1c3ca87450fa2 0x1f3252fc3830a8a 0x298e4128a61901e 0x6c452e4a65899a) (w 0x1d2c3e584cc94cf 0x29ae40787b294d3 0x216418b831314cd 0x295a533c20514be))) (q (q (w 0xa64438822b0666 0x1c2438786bf0626 0x1c22533ca6710e6 0x203c3c84a6d8d7e) (w 0x1bdc1838791904a 0x299e35c8a6694df 0x1cda538c06b1059 0x29ce00487811012)) (q (w 0x16542cc827d0c71 0x9dc13e825294eb 0xdb41314a778c72 0x1a9437084c694f3) (w 0x216253dc2fd0602 0x8141e9821f14be 0x29fe01a81fe94fb 0x21942ca85990c62)))))) (q (q (q (q (q (w 0xecc50a88570d66 0x1de640787789503 0x77c33982371006 0x2a0e2ca85990c32) (w 0x2a162a28a690ee9 0x77c0f48a7b10ad 0x29ee541823710ca 0x29ea53cc36714f1)) (q (w 0x8141e98a81150a 0x1ca42d785ad00ae 0xadc2b786670dde 0x29a43d84a7b90aa) (w 0x29ec1dc8a8187f6 0x11fc53e88550bbe 0x11b42348a670d7a 0x13c442f83b307e6))) (q (q (w 0x16b41e980570b62 0x29ee27188610a8a 0x144427e815d035d 0x1fdc39a87bb0832) (w 0xe1c1c2864710a2 0x209437b86f306f2 0x151442d88690faa 0x1d043e684cc82bb)) (q (w 0x1d0623d815d0e6b 0x1f840ae85130ae5 0x15141e987350a8a 0x217c1e9874110e2) (w 0xfcc234846d08a6 0x21842a280570766 0x29ec436871f10e2 0x11a453386bd0b3e)))) (q (q (q (w 0x21841d983f308da 0x15c2d884f109c6 0xc720aec5ad07a6 0x1bf616d86a70dfa) (w 0x29d239ac9fd05f9 0x26d41fd4741879e 0x43442885df0a8e 0x87c37e813510aa)) (q (w 0x7d452b47cd88fe 0x16c42a8a770b2e 0x1ec41fd83fd0bbe 0x29d41dc886d10e2) (w 0x1b1c52c47e190d6 0x26d643581f104c6 0x18e4140830114ad 0x81410d89b50b2e))) (q (q (w 0x1f843a5886b10e2 0x8da3a5c86d08fe 0x165c3a281df0efa 0x9741fd86390f6e) (w 0x215411585df056e 0x5c3e688590e96 0x1d041dc84c30976 0x8141e983b314ea)) (q (w 0x16bc2d885ad00ae 0x1d06436847f10d6 0x29223a2c2d305f9 0x1c4c38c88710e82) (w 0x299c35e815d10e6 0xfcc20d846d08d2 0x13c442f84e310c2 0x16b402b83d30766))))) (q (q (q (q (w 0x1514266415d8b62 0x594293850c8e83 0x1f3616a82628e97 0x165a3f0c62f0b29) (w 0x26c05f49b58c5e 0xda41b8826293fb 0x6ac1a6839e94af 0x1cfc39e4a598362)) (q (w 0x1cfe16b80dc8e7b 0xbec1c7827904c5 0x299e16989a705fa 0x1a9a53ac0f1002d) (w 0x29ee3648a7785b2 0x1e543e8c7e50fa1 0x28460788a1094fb 0x98a541c3790ded))) (q (q (w 0x292c4d34a8585b2 0x29ba543c85910ae 0x1b043534a898706 0x1a5c13b868e9517) (w 0x135e26b870e951b 0x90e14882430455 0x98a0aec1d502b9 0x29f41854a8f8d8e)) (q (w 0x2a4e27883f29523 0x1df43dbc7e50f6d 0x2a5e11d8401152b 0x2a6615b85df08fe) (w 0x223b1c7490ec5 0x18ea39bc7390e6e 0x1ce634886970882 0x1ffa54dc1630359)))) (q (q (q (w 0x2a1418e4a9d8f0a 0xb4c17c4a9f844a 0xb641a786a69543 0x2a8e1128263153e) (w 0x1e5a3bfc7490efd 0xb5c00b47978e92 0x2a9e17d89a9154b 0x1002554c21b04c5)) (q (w 0x1e32555c47f0bbe 0x29cc12d47498e92 0x29ce0fd8aa08f1b 0xfea556c3290e89) (w 0x1e0412d4aaf88fe 0x1e0603683fe84b7 0x98a3dec7bd0831 0x2a9c558c36b06ca))) (q (q (w 0x7cc5524aa78666 0x1cd2552c30105f6 0x1cd630b869f0696 0xbfa402c8071009) (w 0x5942864ab38d3e 0x2ade3628561156b 0x23255cc03505f5 0x9e417d4abb8056)) (q (w 0x1ed640387b4957b 0x2f255fc0d905bd 0x24c0c94ac18342 0x2b161948aa09587) (w 0x165a563c329134d 0x1cbc0044ac98c62 0xd453a472f8e62 0xca45588ac505f6))))))) (q (q (q (q (q (q (w 0x201c3bd473185a6 0x2b2e54884d094eb 0x1bf2566c10d09a5 0xd400b80d3019e) (w 0xb4c1948ac505f6 0x2a3e30b8a8e8dfb 0x2b3e36285610e21 0x8aa398c2250e61)) (q (w 0x5942144aa7954e 0x2b4e35f870a95a3 0x2a4a56ac3790619 0x2a72549c4e30766) (w 0x1bdc147864706fa 0x1acc4544a9d8de6 0x131c016801695af 0xbf412986a505ae))) (q (q (w 0x285455281ed04e6 0x7cc258801695b3 0x1f3450a82fd0d4e 0x1094553853d15b2) (w 0x13c41f9841b0846 0xccc552873509c6 0x16bc2d6821f0436 0x10961d98057142a)) (q (w 0x225239ac3cf0b31 0x1f2c26847cd8392 0xd2c1bb47cb8232 0xe643884aa58502) (w 0x7a42ec8238954f 0x2b6e0b0818e95b3 0x288a56ec0990185 0x12fc0c9818f0126)))) (q (q (q (w 0xb1c0614a238986 0x2b86359897a95bf 0x2b8e46d854511d1 0x2b9625882db0d4d) (w 0x3cc573c16101b9 0x2bae25882db15d3 0x223a576c3930e21 0x13d40ae4aef856e)) (q (w 0x31404d84a482bb 0x1ec05f4af1817a 0x2f422184a495e7 0x208c3ba4af5818a) (w 0x1a5a3c7c78f15ef 0x5940c74af98e3e 0x2bf60b081a895f7 0x2bfe1a983510d4d))) (q (q (w 0x2f24f1c9e30ae5 0x24c5794b018536 0xdd61a483749607 0x1b1c11583910e21) (w 0x1b1c5764b0584c2 0x2c1e08684d095db 0x2c14584c27906ed 0x1cc410f8aad0dfa)) (q (w 0x16c42d780570766 0x1bcc410866e8b5f 0x1cc62348a928dfb 0x15c11582990e1e) (w 0x2c2e35888f4960b 0x13b44b74b0d89da 0x1afc586cb0d161f 0x2c4439887089623))))) (q (q (q (q (w 0x5745828a3b00ae 0x25ba398c5ad0b62 0xfcc27b88f50d62 0x2b4c26b870f08d2) (w 0xecc39883130652 0x1af40ae85b100ae 0x13b44b843138b5a 0xc4e0ae831309af)) (q (w 0x2b4227bc3290d79 0x270c0d881ad08da 0x111c2cb47318766 0x135e0ae84d69387) (w 0x54406f85af1615 0x11a4389896f12d2 0x24343bd88070ebe 0x8ec3ba88230f96))) (q (q (w 0x25ac2ef82b700da 0x254c1f089430e32 0xf4c27a886307d2 0x135c38d815d040a) (w 0xe640d845af8626 0x16bc0868115114e 0x1dd441187cb121a 0x250c03685df0476)) (q (w 0x11b41f483e112a6 0xadc1e9820508d2 0x13d4431871912d6 0x57418984d70e36) (w 0x2c2a2d7c0571526 0x2374389896f084a 0xc4c26b871b0b5e 0xe1c37b431382ba)))) (q (q (q (w 0x1b411d44258a9e 0x134a2d7c5df09af 0x10023afc3d70a9e 0x2d40d7477b8906) (w 0x2b4605580c48f97 0x19c2582c63f0de5 0x209437948219042 0xe823f4c7e9101e)) (q (w 0x16da585c25d04be 0x50a588c5e70b0a 0x64a589c00d0016 0x196c1314b158132) (w 0x2c661a28376962f 0x2ae61698ab91589 0x20fa58dc4af02e5 0x1c3258ec06d00ce))) (q (q (w 0x80417c4b1f8ab6 0xc7a590c25f05aa 0x198a591c05500ae 0xecc50a4b2588d6) (w 0x19bc50285a2942b 0x2ca64d983fe964f 0x200a595c5850b69 0x2004338480f901e)) (q (w 0x26ae2a789aa965b 0x1faa597c10105f9 0x2bdc3f347eb900e 0xa44097822e8fcf) (w 0x16ea403c31b063a 0xd145844af787a6 0xbea584c2fd05f6 0x3e41804b318202)))))) (q (q (q (q (q (w 0x1ece40787b29667 0xc6a407c0ab0549 0x26c44054b35844a 0x2ce60b18354966f) (w 0xc0259dc52b0dd9 0x63a59ec0290056 0x17344a34b3f82c6 0x18943734b418bc2)) (q (w 0x256c1eb894a9687 0x28861498a20968b 0x16ea5a3c04b0b6d 0x1a6c3854b498b0a) (w 0x2d3635182f89697 0x225a7c6a305f9 0x17942db473d8e7a 0x1ac2014b518b0a))) (q (q (w 0x17742eb897696a7 0x2d5e114831e96ab 0xe825acc0ab0361 0xe5c51943a1868a) (w 0x2d6e0fe82fc9467 0x1c2c5aec29d0635 0xc7a5afc6bf072e 0x2d8616989a70532)) (q (w 0x18fc33887b30801 0x2d841d047b38906 0x2af417e43a1934e 0x20a43e884d4957b) (w 0x2d9631f866e96c7 0x2d9e1bc863d0e21 0x2da615b82b5108d 0x6c23d1c7a50f45)))) (q (q (q (w 0x2dae1ca83210536 0x269a5b6c4830ce5 0xc40c94b6f9466 0x2dce1eb85a696e3) (w 0x153c2128a63099d 0x2d8453383a094c7 0x29e21d0c2d305f6 0x2f25bac2d316be)) (q (w 0xc6a5bbc049009e 0x179c4324b7980a6 0x189c1e1859496f7 0x2dfe2c285b296fb) (w 0x1c3c3868655151d 0x253c1b188829703 0x17842ee894a9707 0xb4c09589ec970b))) (q (q (w 0x1b9434d859a970f 0x98c1c9870c9713 0x153c37b4b8b951e 0xc413d8200971b) (w 0x1b2e30b86ca971f 0x1982332c6130cc9 0xecc1f846618c26 0x161e1db858687e3)) (q (w 0xf421f9c3b307e5 0xecc1fa43d18762 0x198e309866287eb 0x18e231bc6110c6d) (w 0x184431a46398c22 0x18ee308863a8c6b 0x2a921a8c351157d 0xc9c5c34aa58db6))))) (q (q (q (q (w 0x2c963098b24957f 0x842311c60d0c45 0x77410a421183ba 0x84e0ee8212842b) (w 0xf7a1dfc3ad077d 0x183c32443df875e 0x192e307864a8c93 0x2ae2323c60f0c8d)) (q (w 0x170c5b94ab98652 0x1d7e08a875e970f 0x28a24dec6111379 0x153422e4a298766) (w 0x26be14a89ae88bb 0x288a533cb6114cd 0x171c3d94a238762 0x1cee39d80088f67))) (q (q (w 0x92004c7330011 0x1e1c13740258e8e 0x1cce3dc841884df 0x10623a3c7bb0831) (w 0x1f0420c47878f7e 0x10663e184188f73 0x117a21dc7c50875 0x1f5427e445f8f8e)) (q (w 0x117e411845e89fb 0x10ea3b0c7e50ec1 0x1e943b3443b8fca 0x963d280248ecf) (w 0x1cca3b5c8170ed5 0x20643f94733902e 0x2640c80088f4b 0x1dba3a3c8190e8d)))) (q (q (q (w 0x20243d4476f9012 0x1eb640487ac8f53 0x1d923c3c7fb0f0d 0x1f743ed47658fba) (w 0x1cee3ee873a8f77 0x1e623dcc7dd0f71 0x1e6c3b947998f36 0x1d463cd87508ee7)) (q (w 0x1da23aac79b0ea9 0x108400b47698f36 0xed61da80168843 0x5a1d8c3b1002d) (w 0xeac00b479b9176 0xece1d980168757 0x5a1dbc3b7002d 0x109c00b441d883a))) (q (q (w 0x1efe46b8016884f 0x5a3e0c929002d 0x24ec00b47c3923a 0x1f1e49f80168f8b) (w 0x5a3eac933002d 0x241c00b47db9242 0x1f9649680168fbb 0x5a3f9c85d002d)) (q (w 0x23bc00b47fb924a 0x205e41e80169013 0x10a200bc881002d 0x3c2144015802a) (w 0x4e0098428801f 0x26ba214ca9f0641 0x175c4a248198022 0xac10048238bc2)))))))) (q (q (q (q (q (q (q (w 0x207241ec2fd157a 0x26340078013002a 0x4bc09283b090bb 0x22ee1c089c49103) (w 0x20ac46bc7970611 0x4741c589ab11df 0x1b0c1628372920f 0x189437686e50d32)) (q (w 0x125c347491d8bf6 0x155c00949218c4e 0xa0437449258aa2 0xb32496c6371253) (w 0x28cc18e42cd8526 0xaec30d8b6c9267 0x23c41eb88f89277 0x17c43268690927f))) (q (q (w 0x1c34150839c9357 0x23e21cec6bf14da 0xbf24d7c8fd0c7e 0x2db61698a9f83e6) (w 0x2e462e885db1289 0x2e4e2e085d11301 0x25ea496c92d0dc9 0x23da5cac6a90d56)) (q (w 0x2e663558b978d5a 0x2e6e47885d511ed 0x1ba25cec5390dd9 0x2ddc18f4b9f8a72) (w 0x16ec31e86f49743 0xa7c05e4ba38d36 0xd417c4ba58526 0x2c8659082d5174f)))) (q (q (q (w 0xc045d4cb8f0325 0x2eb623f84029757 0x826104820f0f19 0x19ba3c6c6bf0e19) (w 0x2c8417d4baf8c7a 0x1a7c3754b2185aa 0x26c17f86371763 0x2ece0c98b8f0132)) (q (w 0x2ce2335c66b0de9 0x183c3374bb585aa 0x76c11b4bb78c1a 0x12cc3a54bb983ba) (w 0x3723a5c6c10abe 0x188a5ddc4b5026e 0xc223fac7b90fea 0x29d4408410f821e))) (q (q (w 0x2efe2b3878c977b 0x1ba25e0c55d10b9 0x9c41004bc38d86 0x2f1e22480a6978b) (w 0x243a5e4c6ab12f9 0x18fc2d24bcb8d56 0x2f3e10685a6979b 0x2f4607a81090755)) (q (w 0x25525e9c6ab124d 0x112c3744bd58d56 0x2f6631f85a297af 0x265400780130f8d) (w 0x2a404c80bc97b7 0x3a6074815097bb 0xc225efc4e11179 0x272437b4be18226))))) (q (q (q (q (w 0x2f9601983d097c7 0x41c0c984c70892 0x2fa6357897897cf 0xc0417f82d3067d) (w 0x203e1ca880e97d7 0x1e325f6c71514d9 0x1c543c64bef8732 0x26842b388b097e3)) (q (w 0x2fd6326869697e7 0x1ba25fbc06d0471 0x1bca5fcc2ff0d3e 0xdf437b4bfb8c1e) (w 0x2ffe40886b697fb 0xf942d94c0194ea 0x131a601c64d0bde 0x1b42004c05895a))) (q (q (w 0x302601c83b0980f 0xc8a605c4810805 0x3d43e04c0d844a 0x5400987c0981f) (w 0x19343964c11801e 0x8f2609c70d0e22 0x1f1260ac1eb00c2 0x2ef411e4c178212)) (q (w 0x1edc4094bbd8d6e 0x306e11483229833 0x30762568107098d 0x1ada60fcba917d5) (w 0x4fc1914c21947a 0x3096089830a9847 0x27ca613c65314d9 0x30ae1b68c298c5a)))) (q (q (q (w 0x98a616c4450075 0x12440614b219642 0x14e44254c2f815a 0x1c544f04c31905e) (w 0x30ce102832293c3 0xaa615482af0f05 0x30d6083836f17d5 0x30de32882250b69)) (q (w 0x1f6a61cc7151855 0x256400a800f0026 0x30ee34d871092b3 0x1baa590ca791641) (w 0x26dc1844c3d8d86 0x310629a885c987f 0x98a621c63d0de5 0x1b0c2db85b3053a))) (q (q (w 0x1bb4374862d0d36 0x19ee33d86e6988b 0x311e0568491017d 0x2e2a624c6c30dcd) (w 0x30ac3c68a6d0542 0x2a8455c82009897 0x19442dc4c4d8652 0x31462f684d9189f)) (q (w 0x98c53c862d0dcd 0x31561dc83fe98a7 0xf4262bc0131811 0xe0c1844c59801e) (w 0x31763cb830698b7 0x26564ca801517b5 0x1c425edc71313e5 0x11842524c5f88d6)))))) (q (q (q (q (q (w 0x318e34f82fc98c3 0x31960838109002d 0x319e17f8b8f0315 0x1e72634c2c10185) (w 0x1abc4b9479d987e 0x319607a8c6498d7 0x8aa636c383187d 0x31be2db85b3053a)) (q (w 0xbea2c3c6150b0d 0xa843304615974e 0x31c65eb8bda974f 0x64a639c5030d95) (w 0x14d44e34c758136 0x2ac0614c778c56 0x1c2a63dc2c118f3 0x31fe32a8c7d8736))) (q (q (w 0x32061948b751899 0xbea641c3951669 0x2f2642c1071562 0x9f45624c878152) (w 0x1afc5ba8c810dce 0xbfa640c3290e26 0xbfa644cb8f0d4a 0x119433144c5898a)) (q (w 0x302e0348c0a9917 0x323646f8325121d 0x44e08983810611 0x168a647c3d307f9) (w 0xfea22cc45908aa 0xfec48d4c9187a6 0x30a649c3af075a 0xc6a64ac0c5004e)))) (q (q (q (w 0x18f42d24c97842e 0xc4e18985b49933 0xfca64dc6ef0b66 0x136e02a846909b6) (w 0x84a64ec0d502e9 0x164c2634c9f823e 0x31401380a69943 0x1c8c3724ca38186)) (q (w 0x329e31286e4994b 0x1eca654c46107e5 0x18642ce47b387ae 0x2d1e0248b469957) (w 0x32b646f85d111c5 0x2382657c0ab0351 0x1662658c8d90b96 0x2af41004cb3969e))) (q (q (w 0x2640634cb585fa 0x32e631886ea996f 0x16a265dc4af098d 0x1ab44684a05940a) (w 0x18a40fd8596997b 0x33062ed88e2997f 0x16d2661c5ed0d79 0x165a0aec5b302ba)) (q (w 0x17dc35e4cc58b0a 0x56a664c719198f 0x1652665c0f700f6 0x333e2f38ccd8b0a) (w 0x334605582910179 0xa845ae4cd38456 0x4d409d87be96bb 0xb4c5bc8ac699ab))))) (q (q (q (q (w 0x335e38f8cc696f3 0x57266cc053045d 0x1af266dc5e70b0a 0x117422f4cdd8bce) (w 0x11764d8864307aa 0x117e26989e90b45 0x1c3c3868b5d151d 0x1a43d94cdf9466)) (q (w 0x338e4d884d099c3 0x1002672c291045d 0xdac5394ce78f62 0x33a60818b5a94e7) (w 0xc1a0cec19d0319 0x4642684ceb83ba 0xff4034883a99db 0xeb41d784750946))) (q (q (w 0x33c64db880a99df 0x24f2679c5850d4d 0xb5c6044cf58706 0x227a67bc30105f6) (w 0x72467cc87f02ca 0x33dc2634cfb837a 0x33ec276892299ef 0x33f606883aa99f7)) (q (w 0x151467fc3831381 0x33ec27a885a9a03 0x235e46b87d299f7 0x1c3a681c11919da) (w 0xa8c0d84d058caa 0x33f2684c70f1a0f 0x1ab449a4cfd81fe 0x3436275891a9a17)))) (q (q (q (w 0x2aba687c6ad11d9 0x2abe1d683af0bb6 0x2f4a688cbd11a1d 0x73c67c4d138c4a) (w 0x344c3724cf98386 0x3456282850b0e46 0x1ada68bc5db1a19 0x34666768b37966e)) (q (w 0x246c42d891f0bb6 0x24c427584ef09be 0x248c49c83af1a2a 0x345c35b4cf999f2) (w 0x346e25185829a2f 0x127448d4d1d8e46 0x24d467c89049a3f 0x33ec49a86a919f6))) (q (q (w 0x33ee35f871099f3 0x1aac17f81fd124d 0x314a690c6ad11da 0x1afc49787151a0a) (w 0x34961f085b29a47 0x2b0c1d54d278cb2 0x20ec0b0853906de 0x34a60e781d710fe)) (q (w 0xc02695c0b50361 0x1c22696c33103ea 0xdbc0b94d2f8c9a 0x15144e04d318692) (w 0x343a699c3af0e82 0x24e267eccfd1a52 0x33f667e8d298d52 0x33f469ac1c3113d))))))) (q (q (q (q (q (q (w 0x34de272891e99fb 0x26fa67eccfd1245 0x30641ff4d398142 0x33f62778cfc9a77) (w 0x194c69ec5570e1d 0x350629589389a7f 0x350e00a800f0755 0xffa6a0c6a91a81)) (q (w 0x35161d683af0bc2 0x1ada6a3c3af179d 0x17846a28c199832 0x15646954d4580da) (w 0x35262ad870e9a57 0x352e32985690e1d 0x33b26a6c5390dd5 0x1ba26a7c80b1362))) (q (q (w 0x347a6a8c3490a6a 0x1afc5014cef99de 0xcfc0fa8bd29a3f 0x1ad41b782fb05fe) (w 0x348a06cc0d901a2 0x1afc4978c530736 0x26c44058d169a47 0x247a68bc3af19da)) (q (w 0x161452a4d5389be 0x71c43f4d5583ea 0x34a467e885b01b2 0xf3c5e940d99a1e) (w 0x356668884c71aaf 0x23b26adc6251261 0x34443568d211a62 0xeac2958d590d4a)))) (q (q (q (w 0x36606c8d2919f2 0x36467cc1d51245 0x23b206cccfd10b6 0x1afc63f4cfd8d66) (w 0x1f4c3cb89c49a23 0x20c0ad44d589aa 0x34c6389878c938b 0x1a4a6acc1bb113d)) (q (w 0x13d449a4d5d8ca2 0x216a6b0c0d91abf 0x248c6b08d6383aa 0x359631e85a29ac3) (w 0xd4e1a9834d0e19 0x13561c0811d09a9 0x3646b3c4ed1269 0xe2c5f040d99ac2))) (q (q (w 0x2f8622386368717 0x165a6b0c13d09b9 0x18cc0ff4d698c4a 0x35b634d8c9a9ad7) (w 0x13b467c4d6f8e16 0x1d026b8c4f510b6 0xebc2a28cff99fe 0x35d617885969ae7)) (q (w 0x2e9e3848ba70e19 0x20ec49882c90d2d 0x11d4240847f0c7a 0xeb41d783fb0b46) (w 0x35e62a289f69aef 0x35ee55785db1831 0x35ec49887151a51 0x35cc49e4d7d9236))))) (q (q (q (q (w 0x13cc6b14d7d9afa 0x24146b889351afa 0xfae1f584dc9afb 0x35fe361850b02e5) (w 0x35f66be8d371ac5 0x15a40b98d510025 0x354635f80110a12 0x354437383491a45)) (q (w 0x24c435f8a270c4a 0x24bc6b98d7b127a 0x1ab449c892711da 0x13cc48d86a90d56) (w 0x364272891f1a6a 0x35f44828d71126a 0x34d640586b69a47 0x358a6a8cd291269))) (q (q (w 0x345c4984d239a46 0x5cc277885b1a2a 0x14ac6bf86e90692 0x340e1d78d028693) (w 0x348c68ac4ef1245 0xe0c681885b1a2f 0x441a48717127a 0x24146b8893501b2)) (q (w 0x340a06ccd231246 0x24f21a4c71719ea 0x1ab41c188ed144e 0x345c42d83491a06) (w 0x24146b8893501b2 0x248c6a98d231246 0x176c49840d99a46 0x246c23a8cef1926)))) (q (q (q (w 0x35c406c8d5099eb 0x340e296858281b3 0xd2449e855b0b05 0xc2449c889f0706) (w 0x4643548d410226 0xebc67687d30f2e 0x33b43e787b519ea 0x24141d784df123e)) (q (w 0x13bc42d434989d6 0x12c41da43498692 0x33d60098d428fa7 0x33d2624c6251891) (w 0xa4c34a4cf5925e 0x348e14186389a2f 0xea26a0c5850b31 0x1b142864d438706))) (q (q (w 0x1194387450d8aa2 0x46462d4d5388c6 0xaec24186709ae3 0x35f614086389ae7) (w 0x1e7a6bfc0ef0755 0xd246b3479f94d6 0x359e15b86708693 0x1bd26c0ca3f0b4d)) (q (w 0x3fc6bf4d838706 0x297e1068a5e9aff 0x31a6c2c4c305f9 0x358a6c3c49b0136) (w 0x358e1a4892309ea 0x17e446a8d451235 0x1c546884d898bf6 0x362e2de86b69a23)))))) (q (q (q (q (q (w 0x3332625c7151895 0xd2467c4ccd878a 0x3636355893499f3 0x139442d4d8f9ac6) (w 0x195c3484d9199f2 0x202c51f8d469b27 0x179435b88d51256 0x24d448285bd0bf6)) (q (w 0x358c49a8bd31ac6 0x1c54329868e920b 0x1d041fd893d08ea 0x202c40989b10f6e) (w 0x248c1d683af0d6e 0x18946b189350692 0x343a6a3cd8f124e 0x24ac2c2859703ea))) (q (q (w 0x351c2f085cb11aa 0x24d46c789270c4a 0x241649889051ac6 0x24146a3c4f31235) (w 0x351a482ccf910b6 0x364448f89051af6 0x248c29a852319ea 0x216c6b189350692)) (q (w 0x358c49a8d2919f2 0x34a60fa8cc4920b 0x342a6a8cd631aa1 0x73c4914d0b9ac6) (w 0x3e40c743498692 0x33e442d80d906de 0x241468588ed1aa2 0x3641a4887e81b3)))) (q (q (q (w 0xd261938d0e81b3 0xeb41d78c1907fd 0x24f455f889e875b 0x21fe06c85450a8e) (w 0x2d6a482c21f049d 0x1ab447680ff05a6 0x18643394c1981b2 0x55c60c4cf98dd6)) (q (w 0x36409781250756 0x28cc2144c199abe 0x3452685c0d9125e 0x17a4498891b1af6) (w 0x7c42cc4d518bca 0x363e23a85829ac7 0x8941314d918a7e 0x16542da8aed0c52))) (q (q (w 0x24bc6bd89310c9a 0x34546a8858501b2 0x34542a3889f1a8e 0x356c49c4d958a7e) (w 0x1adc35485dd0b2a 0x365426689b11016 0x16141d784e5123e 0x358c6854d5b9aa2)) (q (w 0x161406c8c190656 0x358c6ad88d49ac7 0x9f42cc4d519aa2 0xcbc2f38ccf1a16) (w 0x306406c8d51126a 0x34cc69b4d0b8b0a 0xde468a8d0b127a 0x36460c892f0852))))) (q (q (q (q (w 0x16142ca859904fa 0x13d449a80d90692 0x1d044d98aae8693 0x13bc2728923123e) (w 0x17a4498891b075e 0x13d449a83490bca 0x281a1a4cd0b127a 0x1c5437249b38e46)) (q (w 0x343a557c6bf0c4a 0xebc59b84cd10fe 0x1394491891f0b96 0xd244958d4709de) (w 0x13d46c643499abe 0x1af21a4c349124e 0x1c5c4e3487f8e3e 0xc7a60cc52b166f))) (q (q (w 0x2dbc1d04d0b843e 0xb4c1938101157a 0x36449786ad11da 0x355c4404d0f9abe) (w 0x34561a480d91a1e 0x345449a8aad19f9 0x30246bf83cf124e 0x343c09781251102)) (q (w 0x21fa1a4c34901b2 0x26c45834cfd8bda 0x7d407682fc9a1f 0x309e2ab8c269a2b) (w 0x277269bc3af17b1 0x24c448d88d50c4a 0x16f42e285cb0b9a 0x35461cc83229a8f)))) (q (q (q (w 0x33bc3918d891481 0x151469b89231262 0x81444f8d51127a 0x169c08681150c7a) (w 0x1edc26884cd0b46 0x202c40989b1147e 0x24e44938d470d6e 0x216c1d786a90d56)) (q (w 0x23b4169891f0692 0x248a44fc0d90d5a 0x23546998d451a1a 0xc7c191832506f2) (w 0xb4c48f834910b6 0x43406c86ad11da 0x24e42c289ee9483 0x177435489271262))) (q (q (w 0x202c35b85bd0bae 0x13ac49187411362 0x87c46a8d451236 0x216c06c83af1482) (w 0x227c495891f0692 0x348457283aa9483 0x249c53c86bf0b0a 0x24bc35486ab1272)) (q (w 0x8a45e880d905a6 0x290449e8d51044a 0x1ab447682d3021a 0xeae44f892b01b2) (w 0x177448d89ef1261 0x16f41a4885b1a8a 0x2a846418a78927b 0x24f446a832503ea))))))))) (q (q (q (q (q (q (q (q (w 0x1aac49c89270b0a 0x26c440586b70d52 0x24bc1d783ab09a2 0x1ab447682d3123e) (w 0xeae06c889f1256 0x356244fc32505f5 0xeae1a4885b0756 0x98c67a86c915c9)) (q (w 0x16540f883c91812 0x23b606c892f0b2e 0x189c1318a7b19e9 0xfbc32888ed0c52) (w 0x16145a885b507d2 0x87c2f884ad125e 0x351446a8bd301b2 0x1c9a476c34910b6))) (q (q (w 0x36246bb86931a26 0x192437786ab124e 0x11d410887730ffe 0x324c164863d051a) (w 0x1edc41d85a30b4e 0x202c4098069147e 0x24ac2e586b7075a 0x351449888d511da)) (q (w 0x1384491891b1af6 0x1c20a83af09be 0x216c35a80d90606 0x1d12003c3ab0692) (w 0x216a108c32503ea 0x16621d5c3491a8a 0xe4c5da43ad8986 0x98c5478ab1082b)))) (q (q (q (w 0x63241dc2c70582 0x198a46ac5310136 0xb5417c48ed852e 0xafc348491f83ea) (w 0x249e3768a570ca2 0x24be10d82bf04a1 0x9e4498c03903fd 0x1a6c2cb893d8b2a)) (q (w 0x1c7c3128a070dca 0x94c148824e9483 0x27c253dca7905ee 0x41c17e4bb58b0a) (w 0x20c25e8c2d30652 0x29725e9c1d70386 0x295c61e4c9383aa 0x176c35b4c3d84c6))) (q (q (w 0x4c00a87f299df 0x30a67ac86b001e 0x1cfa686c2770506 0x98a689c4b101ea) (w 0xe541c78a791972 0x34861a681729973 0x34ce2e585db1301 0xc2269bca3315a5)) (q (w 0x351e4db8d458232 0xa046abc34504c5 0x9226acc6e90dca 0x6aa6adc031004e) (w 0xb0c1264d5f9a42 0x166a6b1c07d03de 0x17ac5da4d778c66 0xa8c2388660976b))))) (q (q (q (q (w 0x35fe2a284ce9af7 0x134a6c4c9c90849 0x27a61eb8b8713d2 0x23126c6c4f11179) (w 0x18142f988bd13d2 0x3f45ad460583ba 0xb4c09781250f36 0x75427688c09b2b)) (q (w 0x366627188be9b2f 0x365c6cdc4f510a5 0x2dce0ee8b729b2f 0x2f364648bcd1189) (w 0x16f40ee85f90bd2 0x76c0ee8bf69b3b 0x17ac2fd8bcc97ef 0x367445e8bf7116a))) (q (q (w 0x20543bf85bd03ba 0x2a7a5e6c80b147e 0x5045074a9f8212 0x365c35488ca941f) (w 0x367e35588c29b3b 0x28bc6d0c1cf10ed 0x28be6ce88cd05a6 0xc9c5174da3864a)) (q (w 0x2d0c5904a2f90a6 0x1c545ba8b5f1856 0x2c8635f82d3118e 0x30ac69b8c991189) (w 0xadc46487150bde 0x28fc5fb8bb9117a 0x1adc40a880b0efe 0x23342de88c703ba)))) (q (q (q (w 0x28bc6d188b51b3a 0x367a5afcd971196 0x233c35b8c99979a 0x365c4658a2f16be) (w 0x13bc4294a2f8b7a 0x2c844678d8b1932 0x36744668d971196 0x2c861188a2f1182)) (q (w 0x232415b8c011771 0x16f46cb88cb1642 0x365c35b88ca9643 0x18f469b4b5f8b7a) (w 0x231446785a51856 0x23242f787231932 0x2ee45fb82b7117a 0x2054405877f147e))) (q (q (w 0x2c84193885316be 0x365c46588c703ba 0x23046ce88cd0b7a 0x1c5c5ba4b21945e) (w 0x7d45e682f9119e 0x367446682d3118e 0x367c1928a2f1182 0x22d46cb88cb16be)) (q (w 0x4044294a2f9642 0x8446cf4a2f945e 0x2c8445a8a2f16bf 0x1e6a517cd971196) (w 0x87407a8b21953e 0x2f3619282d3063e 0x30ae0f98029049d 0x7b45198a63119d)))))) (q (q (q (q (q (w 0x4ec45f824f112e 0x30ac3cd8141008e 0xc9451788c70632 0x2c8218cc0cf021a) (w 0x33c18c831b00a6 0xc6619282d3179a 0x92a590c6a91199 0x4545314bcd8526)) (q (w 0x232c18c8b5e94c7 0xb4c54f43199b2e 0x36546cf4b5f864a 0x362e29f84ce9933) (w 0x232a595c2251655 0x1eb43fc4d958d56 0x2fde6008bf68f5b 0x104435583c51185))) (q (q (w 0xf4c46488330942 0x169c15b82b500b6 0x1dfc51f8bb90472 0x76c0ee88151016) (w 0x27bc4664c019196 0x2a2c00a49ef8d52 0x165460483c3096a 0x27ba25ac6250b2e)) (q (w 0x175c4618585145e 0x178445e85cd118a 0xc6445a85dd1192 0x56a6d1cd971196) (w 0x1dfc11c805b0202 0x365c46586b7102a 0x22d46d181db03ba 0x230a6d2c3270632)))) (q (q (q (w 0x32646d24da78c4a 0x32666cb88cb064e 0x1bca590c7231641 0x202c4e488c10a8a) (w 0x1a4c32688cf0c7a 0x8e403388330942 0x232415381db03ba 0x20543bf8bb9056e)) (q (w 0x22f435b8c01118a 0x232c6d1885317ee 0x28bc18c88b51932 0x128434c8b211b2e) (w 0xa9c51782b71192 0x20cc5fb88bd1772 0x8e464c885300ce 0x77435b88150efe))) (q (q (w 0xc6445a8da303b6 0x2332590cd971196 0x300635486ab1b4e 0x2c846d2c2b71192) (w 0x1adc40a877f1772 0x22d46d18d971196 0x36945dc4b218632 0x232c35b88150efe)) (q (w 0xc6445a8da31b2e 0x8a425a87269b4b 0x300c3278b5109ce 0x23121f2c3e50b0a) (w 0x1a4c31e83e50b4a 0xadc46484a10d32 0xb4c15388c703ba 0xc6445a8a2f1b2e))))) (q (q (q (q (w 0x22fc6d28d9f1b46 0x19c45e88331642 0x8e464c885317ee 0x202c3bf8a3f1772) (w 0x76c0ee86b7102a 0xc6445a8d971196 0x1e3c52743199b46 0x12d615b8bb887cb)) (q (w 0x189466244e78bba 0x172c46188c503ea 0x1e32517c5bd0baa 0x33ac46783790aaa) (w 0x1692590c1dd149e 0xbf25a8c7930fd6 0x22453d4bf78d4a 0x165c45e8b4f169a))) (q (q (w 0x7d44638625145e 0x233c1f284e6918f 0x77439187171192 0x176c51788c887cb) (w 0x293c4db8d34945f 0x230a601c1dd14f7 0x22f464cc8c51aaa 0x176c6aac5c50ba2)) (q (w 0xf9445a8c030b7a 0x1c5c46588c9119e 0xc6445c87210e46 0xc2c08c88be87cb) (w 0x22d2590c1dd1642 0x178445a4c039932 0x13ac45e8a2f945e 0x2c844db880b0d6e)))) (q (q (q (w 0x22e4277885307ca 0x13b446543e58632 0x1e5c56a43e587ca 0x2e1c46787ef1a62) (w 0x1814462853f0a8a 0x18160ee86bd0be6 0x181446185fd0d79 0xccc18c88b90232)) (q (w 0x36346cc83e51182 0x7ec56446059b36 0x32660368d8c9643 0xcd46c6c1d510a5) (w 0xcd61f288c10d7a 0x1e4c53a8c990471 0x76c0ee81190616 0xcd42de8605116a))) (q (q (w 0xcd66cd83191172 0xf9446084e91b19 0x22e219ac335117e 0x2f7a274c3190706) (w 0x26dc40586b7145e 0x22e42748ceb0c0b 0xcd446588bf0632 0x225c1bc8bbe97bf)) (q (w 0x30960ee8c2519d6 0x22fc5ef88cf0c0a 0x232c42983191172 0x72443b4605866a) (w 0x214c1f288c1144e 0x21dc6bf88ce90ef 0x46418587950fa2 0x23040ee88530c0a))))))) (q (q (q (q (q (q (w 0x181618c88b907ca 0x21de461858513dd 0x17342eb88bd118a 0x27be35b85bd145e) (w 0x29d440584e71192 0x2322513c793136e 0x27be35b89ef0bba 0x1c25efc64d15a5)) (q (w 0x192415a87ff0ea2 0x169c1ed82391772 0xf6e2e68b730b4a 0x139c4648bdf118a) (w 0x2054405877f147e 0x225c5df88bf13de 0x293c1bc8381119e 0xcc445a8a2719d6))) (q (q (w 0x40ee8605028e 0x232c12c81db000a 0x181618c88b9066a 0x1400081dd07b5) (w 0x20543bf825903b6 0x20ca000c80b147e 0x1a3a002c4a103ae 0x22f430180051802)) (q (w 0x7742d28b730c7a 0x230a002c80b147e 0x142de85c1118e 0x4644298001116a) (w 0xe0444b8bbf117e 0x199c30283e51182 0x1e5c1858379119e 0x22e419a88cb102a)))) (q (q (q (w 0x230a000c1dd0632 0x300445a88bd13ba 0x27bc2de8a2f0b82 0x232c00080058d6e) (w 0x33c46754001866a 0xcd44658001000a 0x22f2000c3191172 0x16f451786ab10ee)) (q (w 0x26dc40581db8d6e 0x23145ef837919d6 0xcd446588cf0002 0x232a000c3191172) (w 0x293a12cc33503b6 0x20543cb83db83ba 0x418c88b904b2 0x26dc405800484b3))) (q (q (w 0x412c88c507b6 0xcd446583191172 0x174460188bc8003 0x28bc2ee82598b8a) (w 0x446486b70b7a 0x23221edc3351196 0x20543bf800109ce 0xf6e19a88cb07b6)) (q (w 0x36822e8c3351b29 0xf94460860586de 0x19240808d2c8c93 0x174446183db116a) (w 0x46461288be8ba3 0x774527830b119e 0x16f45178d548c93 0x19244db880b0d6e))))) (q (q (q (q (w 0x174442983db116a 0x446483191172 0x22d2000c3351196 0x1c7c19988c9096a) (w 0x29d440586b71196 0xcd60008793136e 0x77453785451b31 0xf9446083191172)) (q (w 0x233c39583db8706 0x41f283191172 0x159c0d844b58cce 0x1e6c08c80a9117e) (w 0x40408480f510a6 0x20cc44b81f50602 0xde41c0810d116a 0x33ac18584e703ae))) (q (q (w 0x230c40a87970efe 0x1c4c46586ab0d6e 0xc6445c81dd096a 0x181400083e51182) (w 0x363225ac3e51182 0x1dfc27388b50662 0x1c4c46586b7102a 0xcd467584e9119e)) (q (w 0x230418c88b9096a 0x233a19ac00107ca 0x1c7c38a88cb14f6 0x22e40ee83351192) (w 0x231219ac0010632 0x232c395800503b6 0x22e2002c00107ca 0x202c002831907b6)))) (q (q (q (w 0x22e40ee8a4f136e 0x962002c8cf0632 0x232446585dd0bb6 0x16f400287150e26) (w 0x1bd2000c001066a 0x1af2002c3830f22 0x86c62741db8e36 0x46ce88cc83bb)) (q (w 0x96623583f28003 0xf1426343198b6a 0xf6e18c89f0866b 0x2c1a1f2c6ad1195) (w 0x193464d44b587a6 0x113c141863689cf 0x174625f8cce89d3 0x1d02302c69d098d))) (q (q (w 0x34046bf464987a6 0x2b423a8c1190e37 0x1e6e0418791857a 0xf92419c2d91671) (w 0x600088b71b2e 0x330a1f2c10d099d 0xee466748538e32 0x139e2f684e690ef)) (q (w 0x225e31584970d31 0x216a45ac05b0805 0x113c69143498692 0x22de1948b7890b7) (w 0x2db245cc71517bd 0x17042d348bd864a 0x23062f8892e917f 0x772461c3311a29)))))) (q (q (q (q (q (w 0x16fc5ec41dd8be2 0x23162e9893a8b7f 0x2062463c6bf18e1 0x18343fa48198846) (w 0x11762a6845c8feb 0x242464c5f1124d 0xb42047c08f0016 0x12a2048c2cf04ba)) (q (w 0x230a167c4ab0836 0x1c4c46342d185ae 0x12ae2fb8a408953 0x25ca22ec47908b9) (w 0x3282461c5cd0bae 0x1ba43768bf90d3a 0x41c1b78539118f 0x233600a8c569197))) (q (q (w 0x91420586970cae 0x80431b83d1048e 0xbec1318039088e 0x1b0c360827d098e) (w 0x1bb430b869d0d3e 0x41c1b78a1b17f2 0x2d0465842458a72 0x2c74538885e848f)) (q (w 0x13a627481928817 0x1c5c53648cf8dda 0x24be38e8d1a924f 0x1bb249dc32d0d79) (w 0x44426849dd888e 0x180449d49ef87ae 0x28be1eb85a2944f 0x542520ca691015)))) (q (q (q (w 0x25d46084a698232 0x18b41b686ec94e3 0x147c2978a7094f7 0xa046ac8b808a3f) (w 0x29c42a88a6d0caa 0x147c4fc86e50c56 0x147e35f8975184e 0x14be03c821d049d)) (q (w 0x13424bac6ab133d 0x10142634b0787ae 0x46c1854b41942a 0x2dce08689e896db) (w 0x2de63578b9512f1 0x25825dcc3d1098d 0x22ca2a4c5490a8e 0x15262a488a50a8a))) (q (q (w 0x2e444bb85d51295 0x195c1f880589723 0x196c2dc4bbf8546 0x2f7e32d871097b3) (w 0x258a600c11d099d 0x153c2674c038d56 0x25b2612c11d1823 0x1aa44b74c279806)) (q (w 0x315e31e82a4989f 0x21d2638c6a912bd 0x20ba64cc831039a 0x6e664c81b90382) (w 0x7062dd8613162d 0x1baa309c71314d9 0x14c42c14b178a66 0x99c3fa4c99892e))))) (q (q (q (q (w 0x227a658c66d0ce2 0xe6c3e5489f85a6 0xe0c3ce83a88f97 0xa7c13f8d568f3b) (w 0x6b40d5818d031e 0x208641086f8853f 0x3042675c54b0de5 0x1ebc1ef4c11822a)) (q (w 0x152c2a68a0a8f5f 0x123c0074cf18002 0x1c5c5f74d158932 0x355635084c69a47) (w 0x82254ec0011539 0x439742098002 0x2600080088e5f 0x1cda39ec0010e79))) (q (q (w 0x439d47378002 0x1e0e00087828e77 0x96a3c2c0010f09 0x4505425b8002) (w 0x600082a89417 0xaa643784e512b9 0x355e27184f510c1 0x13d443642a98552)) (q (w 0x289e38f8a269b1b 0x365607580f71039 0x365e39d87710425 0xc7a6ccc7870fb1) (w 0x17ac2da4d9b9372 0x1d326cec585043e 0x11fc338474d8e5e 0x3c00987fa9b3f)))) (q (q (q (w 0x10626d0c969002a 0x149c67a4da38e7a 0x203435b4da58a76 0x155c67a4da79006) (w 0x111622289dc9b53 0x2776128802b0495 0x64a6d5c69f0dc9 0x16e2141c2830502)) (q (w 0xc9c5b04dad9552 0x36e06d8b1a9b5f 0x146639987d70a31 0x15343ebc3d50999) (w 0x1d5e00487569637 0xdce12e826106e5 0x16da6d8c3251541 0x1ef26d9c22107de))) (q (q (w 0x191a6dac5430a82 0x85c542428b8516 0x2d6a542c3211266 0x1c426dbc0fd064e) (w 0x4242634db99466 0x2bde1028af69b77 0x16d2025c04b07e5 0x7a411e4dbd8bca)) (q (w 0x370635489909b7f 0x370e2da80570b65 0x35826e2cb230b75 0x1ab447d4d6187de) (w 0x372627689689b8f 0xc726e5c20d0475 0xfea66cc31b19b2 0xf4c2dc4dcd87ae)))))))) (q (q (q (q (q (q (q (w 0x273608c89cc9b9f 0x2b323d7c73d0f5d 0x2b362dd832307a6 0x16ca538c6ab14e1) (w 0x24c42ca4dd187a6 0x3dc0ad49318b2e 0x24c1e7803a9ba7 0x375e1e7859a9bab)) (q (w 0x34062a28d0109a5 0xc8262ecc5d1029 0xc6a6ecc32b0256 0x7544354ddb85a6) (w 0x26c44d14ddd89ea 0x1e5c1068a4e9bbf 0x79c11e4de1902a 0x1c63a680709bc7))) (q (q (w 0x1d361ee811f09a1 0x1ada6f2c06d0479 0x36044054de79bc2 0x37a63c287fe9b03) (w 0x4641c188ef0df1 0x16845374deb8a8a 0xe0c6f585451a02 0x77c1724d018232)) (q (w 0x11fc2a285729bd7 0x37266ee8dc89bdb 0x377630f861d1415 0x27da6f7cddf1001) (w 0x37c608c88ef91de 0x29945824df38706 0x1eac1df4a6587ae 0xabc11e4df58e7a)))) (q (q (q (w 0x4d457441e583ca 0x22fa574c4b105b6 0x35321eec20f07ba 0x1bd245fc88d06de) (w 0x11542664df786fa 0x185c1b78b1688ab 0x1b42014df98c22 0x37f615b83a89bf7)) (q (w 0x37fe08881170e79 0x71c4468df91b8d 0x371e322825a911b 0x269a6fcc3d30999) (w 0x2f8c4054e01864a 0x381602a83f29c07 0x2642701ce030d6d 0x26344358969111a))) (q (q (w 0x1aa443581d51b92 0x1e0a435cdc9131a 0x21aa446c38506fa 0x56a435c96909de) (w 0x27245824969907a 0x374e0408dd29323 0x184430b81cf117d 0x26346e088fb10d6)) (q (w 0x47c39b46119b92 0x1cbc3a980e68c2f 0x2634356861081cf 0x45c0a846119b92) (w 0x30cc11b405d80ba 0x21ae2ad8d228ea7 0x6c4027829b045d 0x261a45fcd510732))))) (q (q (q (q (w 0x259444589851a3e 0x22546a8887491f7 0x147c4be498d90fa 0x2ff228fc96312f6) (w 0x22fa619c4190a96 0x156c49748bf8ab6 0xe6438e870e9a47 0xdbc2998c1e9b83)) (q (w 0x8f414482149b93 0x19c11e4e078472 0x382615b823a80cf 0x2252705c36f13f1) (w 0x281c653836f0d7e 0x383e0b181a89c1b 0x384637a85a10619 0x240a709c2bb0ce5))) (q (q (w 0x226c48088f510d6 0x1c5c68f4e1591d6 0x218c439884f10e2 0x2afc4534d1f90ae) (w 0x3e41938a2c9c2f 0x385e70b890c945b 0x2eda70cc327063d 0x8a42db4e1b856e)) (q (w 0x387e541831c9c3b 0x7e00c801f0479 0x38864388327122d 0x243443e87171405) (w 0xb4c70c4e238d7e 0x7841ae82e49c4b 0x99e133823c9c4f 0x2dfa714c0a900b1)))) (q (q (q (w 0x22a2715c5e50c9a 0x243c4b1897d10d6 0x34de3088d369c5b 0x96a519c6111465) (w 0x188a158c2b10556 0x17e42ce4623886e 0x1dcc10a4e2f8c4a 0xf561ea83d70832)) (q (w 0x38c638b871512d5 0x2e22719c04f045d 0x189450383571bd6 0x29b41a28a0c9bd7) (w 0x2d0c71782791702 0x1c42506c6110d7e 0x13425c0c1b108e2 0x19346de4e358236))) (q (q (w 0x17c1ff4dbd8b0a 0x385c4314e3787b2 0x38e634d85949c2f 0x165271dc65b124d) (w 0x46c1844e3d8bca 0x8c00e82389c7f 0x7fa720cb6d0e7a 0x161471e4e438c62)) (q (w 0x23e44ea88fd1c7b 0x184413149d591ee 0x10a6308842884c7 0x299a551c6111545) (w 0x184439c4a678c22 0x295e3088a568e73 0x1cc2558c6111561 0x184451047318c22)))))) (q (q (q (q (q (w 0x29e63088a789443 0xe825c5c6111715 0x18445ba43a18c22 0x2dbe3088b6e96eb) (w 0x3a499c6111265 0x1844009400f8c22 0x5630880148027 0x312a492c6111249)) (q (w 0x18446224c4b8c22 0x314e3088c52988b 0x321262cc61118b1 0x18446404c858c22) (w 0x337e3088cde9903 0x356265cc6111971 0x18444644d598c22 0x20ee308883a9193))) (q (q (w 0x345261ec6111879 0x184414f4d158c22 0x233630888cc853f 0x36b26dcc6111b71) (w 0x18445544dad8c22 0x18463088a849553 0x2a161a480cb0ead 0x19b432582ab0ce5)) (q (w 0x391609187c48557 0x25c2723c10d160d 0x202270bc8f51c2e 0x4ec1904e49801e) (w 0x21d455f88949c97 0xc9c17d4e4d90fa 0x19ca727c90d05a6 0xc1411b4e51856e)))) (q (q (q (w 0xdfe1bf8782860b 0x1bac22782830c6d 0x1f72729c19313c2 0x203a72ac00f002a) (w 0x395e11282c10ca2 0x394a72cc0150f89 0x1f92729c36f0d7e 0x396e00780150026)) (q (w 0x32ca72ec0f91ca5 0x3922659c1f50bf6 0x1842724c0150026 0x1efa308c12b0732) (w 0x19b272fc00f002a 0xe6c6824e61886a 0x98a732ca791cc7 0xb541ce4e678736))) (q (q (w 0x2cc6af81b09cd3 0x24c01d4d5f8252 0x35062f58d409cd7 0x396600780131cb1) (w 0x39b61ac835d0f05 0x16723e0c1350f81 0x3422737c5fb0c4a 0xe6c3874d098736)) (q (w 0x283638a8a0c9ce3 0x1bac04c809b0c6d 0xe6c5ef4e738326 0x98c04f87dc97bf) (w 0x64c0c7816302c2 0x1c441cd8a569ceb 0x18f43874e778d7e 0x39944f04e798cda))))) (q (q (q (q (w 0x7d46a04e658e2a 0x325e5198c969cf7 0xe5c5198ab1142d 0x39f60df882c942f) (w 0x2f270cc21d1c31 0x64c0cc8a57057a 0x2f273fc093031a 0x87c6bd4e818156)) (q (w 0x28660978a189d07 0x3a1615f82c504c5 0x98a73aca571ce9 0x63c04c8e8782c6) (w 0x1c42744ca570326 0x1c544f581b11d06 0x1afc5f7812b0732 0x21ac44c4e838656))) (q (q (w 0x36c2745c8e711a6 0xe3c1314e8d83ea 0x7d47394e8f872a 0xdbc17d83010d3e) (w 0x21e451688d09d23 0x1c046574e9391a6 0x1c060c7829f14ae 0x32be10c80b100b1)) (q (w 0x5a74ac2830dd5 0x3a5e00780150026 0xa7a74cc2790dd9 0x29e43744e9b82c2) (w 0x3c408187f29d3b 0x11d42014e9f909e 0x38661698e189d43 0x3a8e2b085691b41)))) (q (q (q (w 0x127624e86030d2d 0x1afc4b58e31194d 0x3a9616d8d0a9c63 0x17c432682c50d21) (w 0x397e0098e5e9d4f 0x342a72ac0131ca9 0x2cfc1314ea985a6 0x1a8c4f84b3f94ae)) (q (w 0x3ab62fa8eab9a16 0x7b4052869f1401 0xc040c982fb1d22 0x8747254a019352) (w 0x3a461bc81b09c97 0x56a757ce8504a1 0x3a6a758c0790252 0x1e41244e9b8246))) (q (q (w 0x4ec3fd4eb38432 0x4d43f94eb5826a 0x29e47478e4b1462 0x21c445e889f157a) (w 0x1bd245ec85105a6 0x3a3c6ec4eb78c8a 0x36c40f68e8e9bb3 0x3aee1ca8a309d73)) (q (w 0x3af653c82930491 0x367275cca791d71 0x392275fcbb5164a 0x39d2760c5530ab2) (w 0x16e273ac21b0442 0xb647574ec38cf2 0x87c7568d0b0812 0x12342c146038c06))))))) (q (q (q (q (q (q (w 0x98a762c7231d5f 0x19ba763ce8f1536 0x295c74a4ec98c8a 0x1a8c19183951d1e) (w 0xe546834e958d36 0x341e4f885b5164a 0x2ca61eb8b290999 0x38e2755c5f11d55)) (q (w 0x38e665385fb0c4a 0x3ab2765c2690ce5 0x1e43e14a299452 0x4ec09a881c9d5b) (w 0x17cc18c85b69d9b 0x3b3e49f84cc8633 0x6ba75ec2f71d79 0x12c1284ed19af6))) (q (q (w 0x98c16286031da7 0x27c41508b2508d6 0x1a8c19085f31372 0x1af2162c31f05b2) (w 0x7c456446038be6 0x48c094881c9dab 0x3b6632885b49daf 0x217276dc52110b9)) (q (w 0x105276ec48f0932 0x33b220ac263151e 0x86412847438e86 0x156442e4edf857e) (w 0x3b8e2ac8ec49dc3 0x24b437284410b05 0x1afc38b855b1dcb 0x3ba62b0885c9dcf)))) (q (q (q (w 0x329a5eec07517b9 0x17ec2cb4eeb8e46 0xdbc5994eed8c4a 0x3bbe31882629667) (w 0x98a778c2930361 0x18645d84ef39592 0x2d347794bb185f2 0x94c1488a79123e)) (q (w 0x48c3ee4253849e 0x17cc32d8c9a8fbb 0x20403c87c4923f 0x165c22386389de7) (w 0x3e455883009deb 0x1bd431e85b49def 0x94e0fa82529df3 0x1bd403186451b2d))) (q (q (w 0x230420481dc8c8b 0xb540f682629b2f 0x2ac477dc2fb0602 0x1fec01e873a9dfb) (w 0x2f761618bdc9dff 0xc62780c00b0405 0x14c400a4f03968e 0x16e44c14f058a42)) (q (w 0x3c2632f87109e0f 0xeda648c4751921 0x94c776808100f2 0x3c2e0fa82d10bf6) (w 0x3bb276dc5311db5 0x15a47744f0d8b0a 0x98c5548ed89dd3 0x235e46b8b069e1f))))) (q (q (q (q (w 0x26e42358e851da5 0x87c6858eab05b2 0x3c4603c87d49d57 0x16d2764c2ad1d91) (w 0x4a47224f13975e 0x3c5631e85b89c8b 0x32aa78bc3d70b7d 0x7444244cab8772)) (q (w 0x3c6e0b0881c9e33 0xc626d1c3d91b45 0x4a43ee4f1d843e 0x3c7e57682628fbb) (w 0x342c19086ff1371 0x2c8c1d94f21843e 0x3c962f98f209e47 0x339e1eb8ce319cd))) (q (q (w 0x268a793c85b0325 0x29924f1c47f13c6 0xe4c54d4f298a8a 0x3cae1ca83229537) (w 0x3cb602d83d30821 0x632797c125063d 0x10241284f3182ca 0x3c52799c21f13e2)) (q (w 0xb0c1244f1587a6 0x37660418dd903e2 0x3cd6375862f10b9 0x16ea79bca57119d) (w 0xdec1bf4f3987e6 0x196c1cd8ad286ff 0x3bac34d8eec9e77 0xb6476c82629ddb)))) (q (q (q (w 0x3cf674783230d46 0x1b0424684971199 0x3bac776891d1c72 0x1f7407b8e7e919b) (w 0x295c622491d8106 0xaec3d94c4583ba 0x15842b48e548577 0x3bb652b86e89cff)) (q (w 0x369431885691715 0x1afc52b86e90dce 0x3696621815c9717 0x258a548ca91099d) (w 0x2b2a79fc96519ba 0x16d42d9820507a6 0x98c32e8cf49e83 0x3d1602883f29e87))) (q (q (w 0x1974237847114b1 0xa8c5298b109e8f 0x198c14e82a11e93 0x1c2c237878c9e97) (w 0x3d1c7a54f4d8d7e 0x96612c8c6e9e97 0x198c1f9829d1621 0xf4c1028b109e9f)) (q (w 0x8f43b782b09ea3 0x122c2084e079c0e 0x2ace5c78ab29ea7 0x98a7aac64f0b71) (w 0x11bc7634b399672 0x3d261128f489eaf 0x3a3c7a48f570cc5 0x3d5e04387909e93)))))) (q (q (q (q (q (w 0x98a7acc27903fd 0xa8c5294f5b8162 0x1e3e3c783089ebb 0x390e2ca8e430b31) (w 0xf1e1e381fd0b31 0x258a029c0530b6d 0x32b27afc8dd0bae 0x2e1446c4b5596aa)) (q (w 0x23a42ee899a995b 0x3d8e32d85b49ec3 0x23427b2c5d710c9 0x3c327b3c8fd0bba) (w 0x17744c04f0d83ea 0x154c4e84f6991c2 0x2ce24e8c1b10352 0x16da59cc323044a))) (q (q (w 0xc3c4dc82631eba 0x1b4c59c830f85b2 0x1baa59cc5851262 0x2d441854f5d8c6e) (w 0x3c00987c296a3 0x17144b94f6b802a 0xf847aa4f6d92ee 0x3dbe08681b29eab)) (q (w 0x3d8a753c62d1d4d 0x1f827b1c2631552 0x18ac34c47e18786 0x3dce31682629ee3) (w 0x1a6c3618c370dda 0xe4c1314f758dd2 0x3de61608ad09eef 0x16e479e813b07e5)))) (q (q (q (w 0x3dee52b82251dc6 0x1a42692c64f1a49 0x3dfe76c8f7d8522 0x34da419c83304c5) (w 0x3e0652b83710caa 0x21ca7bec29d1ef9 0x34da7c1c3391472 0x71c44346758cea)) (q (w 0x3e1e00581fe9f0b 0x3e2636085270dd5 0x19d27c5c2051e29 0xe4c73346758c5a) (w 0x3e361eb8a5e9ccf 0x1a6c3618c3704c5 0xdc43288f7a9f1f 0x17946624f7b94ae))) (q (q (w 0x3e467478c0c998b 0x1bf26d2c69b1b49 0x34da37ec6ed0c32 0xa541654f938cb6) (w 0x10a214ac0c7017e 0x1a8c1874f959d1e 0x39b2187cf951d1e 0x3bba7cbc2070e76)) (q (w 0x3a8c5f74f998d86 0x18c4747883297df 0x15a47b548338dd6 0x336c4334f9b8ac2) (w 0x336a7cec63d0c7e 0x3cec52b4f4b9e96 0x3e862b08e5a9f3f 0x24b27cfcf9f0dd1))))) (q (q (q (q (w 0x3e643764fa38882 0x1b927ccca570dd2 0x8947954fa39f46 0x197409d8f4e9f4b) (w 0x8941ca8b2b0646 0x8a41f94f4f8bce 0x3e9e33185b50b66 0x3a663188e991591)) (q (w 0x2cb27d4c2790b35 0x2cb623c845d0c86 0x2eb27d5c3b91c85 0x2a5600c801f152a) (w 0x2caa5d6c5331f31 0x26c2284fad8cb6 0x18bc1e1853b092a 0x3e641878f90892b))) (q (q (w 0x30f2187c5851d32 0x2b0a606ce8f181a 0x1cc40e40f781ee 0x2c41518f389587) (w 0xcc5e34f91816a 0x36de1698db6978f 0x3aa250cc32b1431 0x4ac3ee4ea9864a)) (q (w 0x3d562f78f548fbb 0x1f2a297c32b0a5d 0x1c8c44b47cb8ad2 0x386e2ee8e1a912f) (w 0x312a692c5ef1a49 0x17145b24c4b8ace 0x372e2e68dca9f5f 0x1d5a038c34900e1)))) (q (q (q (w 0x1b344ea47578692 0x1ebe1d787ae93ab 0x1052308c32b0c21 0xcb479244159562) (w 0x3c2e1988f0a9e4b 0x19d27c0c7151f01 0x21ac5f746758d06 0x2fbe1698e688d07)) (q (w 0x22f26afc0111abd 0xc9450b48bd864a 0x39a632c8f46942f 0x3cca6ecc32b1bb1) (w 0x18346ee45f58bea 0x377614d8f908c1b 0x387a5dfc651177d 0xbcc75e4e1f8d3e))) (q (q (w 0x28061b78a009d7b 0xf52755c5f11d55 0x115c22a43d587b2 0x115e10f8e7488ab) (w 0x311254ecbfb1539 0xdbc5084c458be2 0x103476f86369ceb 0x98c22383d1081e)) (q (w 0x2c13e820105aa 0x1a94263859319ee 0x14e417d869f0dd6 0x10361b781070602) (w 0x28ba122c8cb0489 0x108c6af440f8b86 0x3ae0758e9a8b87 0xf52465c29d177d)))))))))) (q (q (q (q (q (q (w 0x4ac48e43af875e 0x20ce52b883287ab 0x1e363c68e3b1ab1 0x314a48ec06d14d1) (w 0x1cc3e14bbf8726 0x173c4c04cf780f6 0x1b0c7b94d5f8bbe 0x38ee52b86e90dda)) (q (w 0x216274dc3e30821 0x217276fc337065a 0x87c6834f338cbe 0x3d1e34f83229a0f) (w 0x30a2770c5531dc1 0x2a6c684826314ae 0x398c71d4c298e2a 0x3e4634d86ea9ee7))) (q (q (w 0x2ed4755846b1c09 0x18fc3d74e059b3a 0x2d6476347af8c86 0x1eb43234b599d1e) (w 0x3aae2ad8e648f5b 0x29e25ebcbd713e5 0x3ec64fc89e51f26 0x213a7d9c1650359)) (q (w 0x2c427dac1cf03aa 0x2eca7dbc3e7044e 0x3ba47384bb386de 0xe6c7844fb9882a) (w 0x196464d4f098ad2 0x2fe27ddc5850bce 0x123c2c14ba99752 0xdbc2998ba897f3)))) (q (q (q (w 0x64c5598b169753 0x1c8c1b7853309d2 0x4ac4b44ab39752 0x29624b4c32705a6) (w 0x3b842c14a599de2 0x3bc6149870e9753 0x9427abc4a11ead 0xd9c53c8e85042e)) (q (w 0xab43c24fbd913e 0xe0c37c42ad8566 0x1e1653c8efa8567 0x23627dfc65d07e5) (w 0x17044704fc19046 0x2592461c8c311be 0x21527e1c8dd0b9a 0x17344714f659eca))) (q (q (w 0x17744b54fc58b8a 0x175446f4fc791ba 0x32b27e0c8231f82 0x1be25c2cb851982) (w 0x15143a08c5d1f16 0x32b640589c91362 0x24f46624cc18706 0x3a9c519493d8b0a)) (q (w 0x2592753c7151172 0xde437c49fb93f6 0x16e4351863d0646 0x133c1e9810d0b6e) (w 0x15144d889c90e82 0x133c02187569f17 0x26c42a28cc10e82 0x8fc4d547579016))))) (q (q (q (q (w 0x189466287151b7a 0x22045148e04847f 0x14cc46448818656 0x219a4d5c7230c4a) (w 0x1e12514c8650b82 0x98a044c0891182 0x251a5e1ca791786 0x25ca7e4c5d50b82)) (q (w 0x3f267e489450b96 0x22827e5c1c71129 0x15446d44fcd802a 0x23040258dac9b53) (w 0xeda460c2610ca2 0x3f3e0098015001e 0x1ba25c9cb931ed9 0xa8475f4f6d8d36))) (q (q (w 0x23f42e288f89fa3 0x85c5e6831a9fa7 0x167436f86e31786 0xdb419282d303ea) (w 0x17144a34bcd9d1a 0x1acc4bc4fd59296 0x267a7ecc8ff1faf 0x13b44a14fdb89da)) (q (w 0x1acc4b14fdd929a 0x23fc27688f49fbf 0x14e472b8e3a9fc3 0x395e4538843110e) (w 0x2b9a7f1ca5b10ad 0x1acc4bb4ae78962 0x265c276896a9fcb 0x3ade75b8cf09fcf)))) (q (q (q (w 0x25e47f4c4ed12c5 0x23727f6c6b31fd7 0x3f827f7c8e509da 0x12a27f0c1d51fda) (w 0x221c79d868314ae 0x3fa27f8c713114e 0x4d44044fe98d66 0xfe01f82149fe7)) (q (w 0x3e7e35f87131f3d 0x12aa7f0cfe11fc5 0x31527f1c6250ba2 0xc447a74c5587a6) (w 0x179c35e8f99061e 0x16d45648f48861f 0x8f4086820503be 0x1d743bb81510b5e))) (q (q (w 0x177c03685e70b0a 0x1d765f187748623 0x2d641ff863110ed 0x4343ae853f0996) (w 0x1df43b087b702a2 0x10a243bc06d047a 0x2ce67478eb51672 0x21dc0ef8ac90e6a)) (q (w 0x161426483570746 0x210c0dd88a70bce 0x25c40e3888703a2 0x1cd436f8b3890ef) (w 0xb940ef85971592 0xc3c188878b10ee 0x243445388870a72 0x71c2ef85e70b0a)))))) (q (q (q (q (q (w 0x3fc426482b70376 0x6ec0e384ed121a 0x13c47ee8fe31fce 0x26ca188cfe103aa) (w 0x21de2f28625127a 0x132c200847d1d6d 0x5441ac83a30eba 0x1d843db8e2705ca)) (q (w 0x1dd43be878b1392 0xadc036823d0eee 0x1a94641475d8bbe 0xf3c08284c7167e) (w 0x64a3bbcf951d9a 0xdc404c859b0986 0x1d740ef87770c62 0x2124448886b133e))) (q (q (w 0x6ec0e881c7115e 0x13ac4a68877132e 0x16140ea896d0a56 0xd0448a89351316) (w 0x397a188cfe10622 0x3fba3aec5230a6a 0x23d2188c31103aa 0x1e2e276877d83aa)) (q (w 0xc461888b3991fe 0x434419825d1e91 0x21cc2a284cf1b4a 0x13b44318cdb0992) (w 0x2e2a5f1c5390bce 0x213c5f18fad0e26 0x27240e18851039e 0x18f433888011362)))) (q (q (q (w 0x336c15b85df08fe 0x217c7f1886310da 0x21642f384f109da 0x3f84188886f10aa) (w 0x2e2e03b8e288623 0x2dc25f1c6510d2d 0xf1452a8e43006a 0x36962c285390bd2)) (q (w 0x253243bc8771fad 0x310c4074e4389d6 0x3ade35688ea9cbf 0x24a635f8929138d) (w 0x2e644ea83c511e1 0x17744eac6ab0d5a 0x3f9447e4f498d6e 0x3f8635689029e9f))) (q (q (w 0x3d2635b85e11e91 0x2e2e11483e71715 0x13e27f2c6ad11f9 0x2e7c4274fef87ee) (w 0x3fd61128262973f 0x7547fbc6ad10ad 0x1c544b84ff98622 0x1ab41884ffb8e46)) (q (w 0x3ffe27588f09ffb 0x3d3a7a4cf491979 0x18c423a8b551ca2 0x14fc55185830c5a) (w 0x1a7434f8e1f063e 0x2cec7b686e90c32 0x2044402880b1392 0x2d1c05e4aa38a56))))) (q (q (w 0x1bac41982770c16 0x2a418f869f0d46 0x41440482291716 0x26455181930e46) (w 0x21ec12e8aeb06e2 0x71c2958f95106e 0x23d444d8e1503a2 0x1b3408681151ffa)) (w 0xd042cf8f491ff2 0x551c3110d6a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1819512527466668073),(2,170982581846071),(3,991299),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,10920940892388331790341),(18,130868728892618215167950853),(31,10847144912193109417993),(37,963883583378350217),(41,8560329705973257265287),(46,10330568516986596392967),(51,89464347790445215033270289),(56,21761550277852453192908804),(68,5132046386645690673175470613405844),(71,900812294652559497),(72,131953274978448),(108,1491011),(109,116010960257179),(115,19948309149407446254534660),(116,5679758047641222033877368202919940),(117,8191345248066774179987),(123,8117414155484079988869),(135,1396149973036507155),(137,170427993546777),(147,689133764974657566),(152,125357748363336),(174,9187550532977523703905),(206,67405731727066671241920652),(220,86871888756833),(224,77077544414117043620905126),(237,1148554809748234424),(238,1085494517078286505),(242,10920940921525658525704),(260,2150190453584585897409895756611588),(264,1031424932129874068),(265,10847144907794660253702),(266,10847144912193109417990),(287,9408979020804251230377),(289,833265998501306502),(290,140754468380829),(291,1035937876733272169),(297,76473118411300978417803400),(300,4848070369274782622717381442863238),(301,1783483730447679532),(305,12483674284),(307,89464532510089730620424200),(311,126941195826498353548787724),(321,1067474069576982676),(325,13503521126143398363185),(330,72543223797123918272233608),(335,67103500272163014149587092),(340,8053768216),(341,61151911480016112704235382378603331625),(342,1842034377115516977),(344,14610330271413866733609),(345,1720444884026638391),(349,38387564200843729929641992),(354,5152348603290450525030832210755734),(358,1080968925809049744),(359,1080987069898621072),(360,1031423831812808851),(386,732891937652792580756763607063),(391,191585146768111964111722621214551580660300676792049821),(392,5132021612429883136225857138769940),(393,75264413966151874183225470),(396,616563963369094323334083297414),(410,1031445275041407124),(420,548888),(424,100067639189659),(425,1153061707239088283),(441,103915929854108),(442,1135011022027194523),(447,1819512527802261548),(453,1396185707164459033),(462,77380661434346623051677854),(464,9371774752393350267028),(469,66525352976425),(470,1044961022799282325),(471,2150158273491089243907087965470759),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(479,1459221259950268420),(483,8560320698774204096645),(488,1026932878649892996),(490,5131994374424140835062396730089526),(493,4706091024657542299553403883536518),(494,108203325431501441642864647),(495,12027736546106405347334),(498,188026622558295),(501,8191322758109539254407),(504,1035945575865450695),(505,963883583378350214),(506,1035945575462789254),(517,900803498021822473),(518,139100570427549),(519,13208364209366677250121),(522,9408654724793481027741),(524,15053020595190753755202),(526,112709740839044),(528,113809252466820),(530,210015244443679),(531,120406322233476),(532,8523251547150365327510),(541,129661279064764051601522700),(546,1153060606586691772),(554,188022327484495),(555,5132021624519178293435735890624566),(556,1612345848116158543),(558,15237582624165011775561),(559,33249297426092078395867158),(586,9335083938325132976273),(590,77380144857960215047700649),(596,1148557009912176828),(597,76473745654667421699965096),(602,188029844250711),(610,8154348193072454975652),(618,423386198426705951),(619,89464347903039054343880729),(621,122608969900183),(627,1148554810352263394),(628,72544293960510362747117716),(635,1153058409375260853),(638,1891563526716874778),(646,9408852908469007302810),(652,262472305979671133941301526556),(655,77380144812869787780415584),(663,8560113501852780404871),(676,1144031963700273247),(707,15436906723),(727,89464679944432381115809817),(735,13208440776058035019846),(737,8191286701271551254663),(744,1121526065091354845),(762,69823804916390844010201257),(769,1153058409308160169),(770,138003474841748),(774,279807395833728110513388732462),(776,9408663730893022814361),(777,1148557009912447198),(778,846777897163571333),(779,119989097627488584571437060),(785,13429788191944442880044),(794,1135039063399366828),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(802,34894767842419992852672233953620146715634396372998),(803,13503521126143398363182),(804,1540340482491293783),(805,13503584176538181550126),(816,1080995317645164718),(817,1144046262788145326),(818,1144045712428351662),(821,14093884491594616782897),(826,9408979020804653916343),(829,77380587633869978248642737),(833,77380661434336727245512800),(869,1144052860663316666),(894,42540427859497473290610255070610833456),(896,42706622005503510258245897317747163281),(909,572010484828921878),(919,1751936540138848260),(920,68009604521225754697244822),(921,14352044320389790793794),(922,1044961022799282309),(923,1787965337157812228),(924,633901471333153050184327233708),(925,1823994134176776196),(926,1842008532686258180),(927,7748447747163028619411),(928,1540300898059345990),(929,31435871731111196889497625),(930,828762948898160788),(931,14499618272979467206722),(932,3547445),(933,1139531116677685405),(934,1540287703248461831),(936,572010484828921881),(937,6004063715210746853849495322828836),(938,3350805),(939,62644575392358892821808894919221329924),(940,3350807),(942,1139532215585407016),(943,103367843513964111937658905),(944,3514649),(945,3547417),(946,3318043),(947,3547421),(948,3350817),(949,3186983),(951,3252519),(953,3350823),(955,344406966077662718896232997714567170859128),(956,3449129),(957,99136086640974748803276808),(958,123157382332441),(959,3547433),(960,99135754459968184181399577),(961,1819512527466643500),(962,9334881263145949929620),(963,14794766178158820032578),(965,136901277679641),(966,633902378470293661570809184476),(967,163281637924886),(968,7674633757517367353480),(971,3547447),(972,3350847),(973,7674633757517367419025),(974,571990141716267030),(975,2695489),(977,3547457),(978,3219821),(980,3252549),(982,12064675088394053337134),(983,314470926228392185669124931588),(985,314470925933311835585707646984),(986,3481929),(987,3514697),(988,14942340130748496445506),(989,3318109),(990,14610298737421724516418),(991,756685010740740136),(992,68915523942520203527618660),(993,900800198816596040),(994,1134987379439861884),(995,1143994578694602878),(997,1148531716178305178),(998,1144000075715584025),(1000,3514711),(1001,14161068164),(1002,1080944183911415920),(1003,1540282755446333513),(1005,963850593599782998),(1006,716156463525953590),(1008,9335097462319832735945),(1009,3514721),(1010,1035908187637710950),(1011,2941225),(1012,197370860912734),(1013,3481959),(1017,684627416702812184),(1018,307042076661112988414421516332),(1021,1008886589873487968),(1026,3481969),(1027,569509848836932697064733999257),(1028,810728206269186100),(1030,3449209),(1031,71937838568131166416920721),(1035,657604719426961424),(1036,68009752131199995640766599),(1038,1116972980930379896),(1040,314470926191642825358326612016),(1041,1026930674324283433),(1049,626473226191728011716364329117),(1053,77077913146324987896111249),(1054,68915560935102388437680265),(1065,1148554810352263352),(1069,138554573168781),(1070,1117012568181407864),(1077,1148557008301383839),(1083,42041866001036592798509798590543495221),(1087,1139547611097530552),(1088,4888632711997101684569102143922308),(1094,1819524075560099884),(1099,9335137996365679403184),(1103,846777347407683732),(1104,711649014467035166),(1114,12101681162682389569604),(1115,1121500773102297223),(1116,1148557009375518910),(1117,170430141227039),(1118,453140764507470868012605882392),(1119,631418941572030871145016451222),(1120,40047699464041621140919992578110488745),(1121,1035953269896061033),(1122,13577366650332836864017),(1123,77380587539282837779161236),(1124,633901773564598946092073427101),(1125,596759340149382546285063635079),(1126,5192923329040936284947636555161756),(1127,633901773527669423098173825172),(1130,8301958157414907936913),(1131,3800421132488084480022),(1142,1144046262788145329),(1143,572008833883758614),(1149,633894820027031418338370387996),(1154,70126220762173494038659208),(1155,69824827285535),(1166,84628017435285879810891796),(1167,9408961000907847622825),(1168,77380144857964065217847501),(1170,1148541615004549255),(1171,1148557009174143198),(1172,1153061709319733421),(1174,77380587633869427754893516),(1175,9408924968812025708689),(1176,71335183677961894102401192),(1177,9408668240540568223894),(1179,8855464059666629992472),(1181,1153058409375260841),(1182,596758434119240263244606505128),(1183,8486403092793753395252),(1196,981902380337037398),(1204,68915524041608742856499348),(1210,139654620758117),(1222,440756830163169145189180882972),(1224,1860056472676524126),(1226,1144034165945630846),(1233,1540287703718486089),(1234,828761848849604741),(1235,855785096552554646),(1236,6936804533563372576901),(1237,76473450461726246408888477),(1238,779213455781740692),(1239,8855473082259450224692),(1240,3383639),(1241,9335137994716412084412),(1242,9335097462319832735908),(1243,3383607),(1244,1071984270166614182),(1245,1720444884228038718),(1246,72544293883936524698296489),(1247,66498963570875804693971084),(1248,188574767759422),(1249,8560320698774472663204),(1250,6789163011584847675537),(1251,1153061709319864540),(1252,3383679),(1253,6936791010669057171596),(1254,1860034478551121945),(1255,572008835561537558),(1256,557130448407167381323044274318),(1257,1148557009912430812),(1258,9334863215757930315848),(1259,136349710483528),(1260,10268639304),(1261,8053653528),(1262,8560118009301034123397),(1263,98966314745908),(1264,1148557009375428796),(1265,34155954870293305429254217),(1266,9408979012007419617453),(1267,10268442696),(1268,31133566520765789206003734),(1269,9408668240539762811030),(1270,9408668240540568117398),(1271,12618036865012607426579),(1272,8560329705973257527465),(1273,1153061709319864508),(1274,100065826373686),(1275,210015244501047),(1276,1148557008301686972),(1277,8486529217774857560160),(1278,7674768858908179153032),(1279,84122639171612),(1280,626470203544975451130223108244),(1281,9445872513899069612189),(1282,13614192579538177277990),(1283,9445872508951536042172),(1284,1143998427991883828),(1285,262470492037476332793191841836),(1286,77078356138427326098120900),(1287,7932928714643804070023),(1288,846777897163399315),(1289,103366442524819),(1290,109413554888838),(1291,77076068480927015890034836),(1292,855784545856987271),(1293,9445872513898734067869),(1294,833250047327371304),(1295,6825997952930667626524),(1296,105015844151461),(1297,7268863929193220677766),(1298,1139548704635600920),(1299,1139547611097129129),(1300,8486529178192438960152),(1301,8781695141206178586793),(1302,1139511323186667673),(1303,13208364209916567281737),(1304,7010591510958125162646),(1305,140200551833772),(1306,120959433859220),(1307,69219120645656843797209236),(1308,1148557009912398008),(1309,1153058409375244457),(1310,3088705),(1311,3383655),(1312,207264250781766),(1313,9335052421375286984858),(1314,8191340744467146784910),(1315,227055460081686),(1316,125354527137816),(1317,1121498015665127448),(1318,138548666081304),(1319,170432825581606),(1320,9371954918370892693659),(1321,628941247698974383220349649038),(1322,1044961022799585444),(1323,139100905914525),(1324,76774980719650129266786446),(1325,125354526547992),(1326,86871619936280),(1327,38387195238940657773371433),(1328,3449175),(1329,69824827088921),(1330,4685981958111276752969),(1331,6789226077373397647508),(1332,10330568524683177787400),(1333,3449161),(1334,1153061709319880926),(1335,572008833883758630),(1336,1026940575633997945),(1337,8449437548707872874653),(1338,3481897),(1339,1126024165750956215),(1340,139100905971886),(1341,9445872508950931742893),(1342,2810167),(1343,810742502202318997),(1344,31435539689723368883929156),(1345,210019539738718),(1346,16321605477540953281576964),(1347,75262642718388286111776792),(1348,69825297047590),(1349,1139534965237235890),(1350,9445818464106941382829),(1351,140204578291884),(1352,423386197419933718),(1353,136903023714438),(1354,2292169806059954773563903186214917),(1355,257515709381291302889053274120),(1356,34155733401264832295256072),(1357,9408839379524156366998),(1358,115457101750651048077934636),(1359,828761849185247365),(1360,846777897297813668),(1361,2821358718930900427846912003987995715229114388),(1362,138004615635100),(1363,9408965508355497320607),(1364,1040433780048076967),(1365,99136086609449551411879944),(1366,1121496924677243028),(1367,1148557009375502556),(1368,103915996954781),(1369,76472970819332340091953300),(1370,75566055071195379098968221),(1371,9408830389920510238877),(1372,1121499673590669445),(1373,7379454324941129851014),(1374,828761849185280148),(1375,1148518522441425049),(1376,67404108413587084887031944),(1377,74959046177398833338679416),(1378,1121499673590669476),(1379,1121500773102297238),(1380,9335097462319832473764),(1381,391851654179504150),(1382,56829324605287432133439569433671221335),(1383,1148548761561579679),(1384,7674638264415529607304),(1385,1153061709319880894),(1386,1396220891536605206),(1387,125354929201182),(1388,89464237222577360865640456),(1389,8117414156583860076691),(1390,7674638263315883761806),(1391,8892267487367984693388),(1392,138553766936629),(1393,9371909852130196578344),(1394,137454121574547),(1395,6567757048903082606739),(1396,100615985537171),(1397,824246153520529555),(1398,1148548761762881695),(1399,1080949675764555804),(1400,4868332964281059952613237246247048),(1401,7674534665130284777605),(1402,594278926303840326245927731336),(1403,1071983720074371111),(1404,76473745654672370307825840),(1405,8117553784115361456276),(1406,7010478906672111837326),(1407,124258908332187),(1408,6494042135699504857224),(1409,7674552683927042113669),(1410,1720444884228038750),(1411,1540287703248609302),(1412,76169374120719644240347284),(1413,139650795937950),(1414,138555176681568),(1415,138555176222816),(1416,1121523316177813670),(1417,963857191877664901),(1418,8117414164280441471121),(1419,9335178530961348853917),(1420,1135012122142802076),(1421,1540300897388191817),(1422,900799093062967305),(1423,9445881521098324426911),(1424,9335097462319832539309),(1425,896317493198864519),(1426,1144046262788087982),(1427,34156213174255431560249392),(1428,31435871762645741338132488),(1429,8781695141208258961583),(1430,38387564205347329960124464),(1431,828761849185206425),(1432,846777897163571353),(1433,9334881263145278742681),(1434,8523251547150365376687),(1435,1148557009039925468),(1436,98964099989529),(1437,1153060608667295932),(1438,846777897163235461),(1439,76472675441738631336927380),(1440,8117513258868225253510),(1441,9445872513900143747260),(1442,8855401035659521876039),(1443,1044962122310688903),(1444,1071983720276738214),(1445,1153061708313157822),(1446,1022420481855627428),(1447,1022418282630906004),(1448,4058752127205888016406),(1449,99135754491495030840434705),(1450,1080989266169765993),(1451,8523224525002509566087),(1452,67102135271649454511538321),(1453,8449437547608159715461),(1454,1076461478293684399),(1455,100617462030469),(1456,828762948898250902),(1457,1724930340168450070),(1458,111225861386506744800010288),(1459,1148555358832025663),(1460,131951059410985),(1461,8191183131675536384150),(1462,1396163716931960851),(1463,9408668240540769550486),(1464,8117414159882394960005),(1465,45640750174646680762785830),(1466,77380661434328480975610037),(1467,792725353370058887),(1468,138555109965949),(1469,9187528014424328405016),(1470,8892375604550803497161),(1471,1071984270167023814),(1472,77078245372382394145038486),(1473,1135017067729715261),(1474,1080973873006977129),(1475,13208332683068834390054),(1476,77380587570812985120686244),(1478,1720444882482872351),(1479,125355601207437),(1480,1080989268317249641),(1481,1080990369707925609),(1482,16913301625),(1483,125356406153316),(1484,15302295673),(1485,8412616116501197168692),(1486,1153060608666992797),(1487,77380587633840835350724632),(1488,455617249381100916695742120071),(1489,115461677079162465094197310),(1490,860283745827127432),(1491,77380661420845722727334094),(1492,633900261816956547207403921528),(1493,564567155771016743521914953876),(1494,9445872502354197463197),(1495,13577880060690827116592),(1496,76472675504795624666333293),(1497,5132043909859618700460803384049809),(1498,1040457421293019305),(1499,1657386792460812336),(1500,68916889231294380517785732),(1501,7932901679850289528979),(1502,4464580466589988847624),(1503,5192928284428645720605370663420063),(1504,77078171589914098054824056),(1505,9445872497403442348204),(1506,1026918033095172228),(1507,108313439338637),(1508,139653278580857),(1509,125356540370998),(1510,76473118411307575621886121),(1511,13208337187766832390185),(1512,1121496924677243037),(1513,10604380257),(1514,125358687854678),(1515,9445881522749269713084),(1516,9408884439712303276198),(1517,1148557009912430780),(1518,6383334645262242160775),(1519,9408965504507206557855),(1520,1080994217999245484),(1521,77380144830941916288123055),(1522,1026932878649893005),(1523,68916889231292180689494173),(1524,136354743689336),(1525,74960337607122626161082516),(1526,1148557009375576286),(1527,77380661434346622716108958),(1528,1148557009375445182),(1529,9298163434072474353694),(1530,77380661380308928101482672),(1531,950360688592978068),(1532,9445746397716005118097),(1533,210015244607582),(1534,210015244501051),(1535,28455149672),(1536,1540282755446136863),(1537,125359358943328),(1538,120960709066900),(1539,99135754491495030974652441),(1540,108312969494662),(1541,99135754568056224505602065),(1542,42041622587359222097037507720713052310),(1543,8412530531066719535204),(1544,1540300897387798553),(1545,631425591586668718407550746814),(1546,89464348029139843910148101),(1547,9297974246605583335548),(1548,140204713017569),(1549,8523251546600273789063),(1550,990910128676315293),(1551,5030602148861385268364493787955348),(1552,21542936680),(1553,7932955736241568268447),(1554,1540300897387995167),(1555,136354744500320),(1556,77078356138423473579204758),(1557,70124486754712069675851909),(1558,66800715437450194964250757),(1559,8892262985418564313228),(1560,995374690807808016),(1561,8276168942867201437864657812996155),(1562,76473708490929757775700120),(1563,8892375605650314944687),(1564,1148557009375109293),(1565,1148548762098712766),(1566,9335115471767049961629),(1567,227053312335894),(1568,9335169515515287289976),(1569,210022760964190),(1570,633901773564576422045146226845),(1571,8892262976071775912072),(1572,9445872508951535780027),(1573,9408979020803177095327),(1574,75264044833085625088704680),(1575,138553498476640),(1576,75264524642103917297320087),(1577,77380587633869974691815598),(1578,12101960436988187844616),(1579,7010555477762455486575),(1580,8412697195593711812805),(1581,170432825581590),(1582,207262103035942),(1583,9408965499558397796542),(1584,8855446076609772716231),(1585,1130504673687797908),(1586,99515802632220),(1587,564557484106178380711255556244),(1588,8892267488467496321164),(1589,126459139039334),(1590,227057674412054),(1591,70126220951332925597876358),(1592,138552827387990),(1593,1144052860663341242),(1594,8117490733720443977873),(1595,1153061709319905485),(1596,7674638264415529607308),(1597,8892267488468435869836),(1598,9445881521099196719263),(1599,9445881521099398045855),(1600,77078356174455570743861416),(1601,8523224525002509770911),(1602,828761849185288349),(1603,6493970066010503446663),(1604,68916557090809215412502669),(1605,1144046262788169902),(1606,8412548563055132721192),(1607,12101960372664677203976),(1608,12102005474083973177412),(1609,10604445793),(1610,936845489248256133),(1611,77075810226508335091646633),(1612,9445818456959444689053),(1613,9408961004756541432034),(1614,981886983952621719),(1615,727939573918184966781059522583),(1616,8744788136213368578196),(1617,62871669684270893469147278),(1618,9335178533710866424028),(1619,9445872513900143747292),(1620,963885232645791878),(1621,1044961018638082117),(1622,933476915841682148304714448951),(1623,59848285192545700758487175),(1624,500916249433740747871160036878566971506754),(1625,72846230123373860933148820),(1626,68915560935102388437680260),(1627,7674638263315883761800),(1628,626473226191728016115015000223),(1629,120960977502356),(1630,98967321780264),(1631,8892375604550803300525),(1632,113949818828330340369227831),(1633,1153058409979633848),(1634,1085497268072390820),(1635,1153058409979617464),(1636,1148554810352246968),(1637,6789108968389319204997),(1638,1062977070912282825),(1639,1121526065091354820),(1640,6457112614357020278920),(1641,450660955346230907172350394502),(1642,6752265023136403062824),(1643,1139547611097505976),(1644,69520245219352135872135336),(1645,1121527164602982497),(1646,1153058409308528824),(1647,77380661294714143680905388),(1648,314470925933311835585707712529),(1649,227054990180374),(1650,1035925232349929606),(1651,31435871731116695655464968),(1652,8449437547608159789189),(1653,1720444884026613847),(1654,1540278906014588953),(1655,206716307120201),(1656,2576128491667288936085707345477676),(1657,1126026915805282482),(1658,981897982155882520),(1659,7379386760500889067592),(1660,7464553207369674258477302384558128),(1661,1148557009174118590),(1662,1139547611097522360),(1663,4685909895568966598711),(1664,4685936918815998140441),(1665,1153045214564843677),(1666,9445881516150320775343),(1667,42207857218949957399025034942892728470),(1668,9445881505701805940886),(1669,8523224525002509721750),(1670,1067467472507117710),(1671,227059285286982),(1672,1148557009375060127),(1673,99516138307731),(1674,1013429776952729733),(1675,77380144857966262831538351),(1676,4464580488032411901977),(1677,9445818456959444811921),(1678,9335137992517187502225),(1679,45943830283361617287807000),(1680,981889732597473426),(1681,9408924968811890991249),(1682,1085494518957596873),(1683,9408884439714182586569),(1684,8707908164913420738729),(1685,8301967182757513912470),(1686,8449455562006065258644),(1687,9445881521099398504670),(1688,1148557009912316094),(1689,1080990362527146057),(1690,27649843304),(1691,9445881522748464226476),(1692,544759511306613043529272934533),(1693,13909313446075121041416),(1694,9445881514501254799550),(1695,9445881516150522241214),(1696,1040457421158686884),(1697,1441221703773904944),(1698,1396163717401862169),(1699,1860034479021023257),(1700,9445881514501254660255),(1701,9445881516149314142367),(1702,1139548160517439645),(1703,1697904892972556313),(1704,9408663734191356371094),(1705,1153061706366836926),(1706,124809335308436),(1707,16710811672),(1708,9445872513898734149806),(1709,6789194545579405975685),(1710,72846488539946319787458735),(1711,1080990361453142057),(1712,8523395679382683246727),(1713,8560068465856640852101),(1714,1612420065218322502),(1715,13577312605488242360361),(1716,9335137996365948010660),(1717,71637304344289428509073540),(1718,9408970018003512787175),(1719,77380661416341023722627262),(1720,1396185709312139289),(1721,13577312605488242302993),(1722,71335183677961894706487477),(1723,8449626711987856973988),(1724,1720444883154165815),(1725,131957436235919),(1726,1135039063399170237),(1727,1540300898059345942),(1728,1697914241036107814),(1729,210015244632119),(1730,887310293809905828),(1731,8892253978219175354504),(1732,227057674674207),(1733,188031454339094),(1734,136905304703000),(1735,1153045214564941905),(1736,1153045214429700177),(1737,77380144848956864486310063),(1738,9150292209824074612856),(1739,8892371085555194519721),(1740,12876304794493026664514),(1741,71939646596753318401589398),(1742,1071983720276615337),(1743,111225344864159682557190192),(1744,1008926177124515936),(1745,17614096576439607659686152916426702852),(1746,626467483793999276584046231709),(1747,24764162152),(1748,9408852910117267636248),(1749,1153060608667254963),(1750,71939646596761015184359593),(1751,824258249356419222),(1752,846777347407683748),(1753,8560329705974398263431),(1754,119687567288493311217205314),(1755,1031424932129742981),(1756,9408965508355497320620),(1757,990907379897245829),(1758,1148550411634647206),(1759,89464348029142593159110664),(1760,77077913403056559163367583),(1761,1071984270166999175),(1762,589329282504680839952236593287),(1763,119688342123810798424244268),(1764,5132063716900431733985938865586324),(1765,89464975227449398050234376),(1766,99135754595085519656919108),(1767,1071984270166507591),(1768,1071984270166999111),(1769,6789163013784072274053),(1770,69217054412140212074381445),(1771,1062975421308764293),(1772,69217755442468105110102161),(1773,855785096552554662),(1774,69823804974946434722029711),(1775,1860043277261791305),(1776,1697926885419704361),(1777,89464347812967061796225029),(1778,89464347903039054343864345),(1779,4686017987458655248425),(1780,1652879341253935148),(1781,6247616059698279057990599152410644),(1782,106390158108042179981795401),(1783,1661884893657489481),(1784,4685896380920115945497),(1785,572008835561480217),(1786,30225949706249592599789572),(1787,210015244632123),(1788,188029843783767),(1789,99135754491495030840434713),(1790,1441214007326769193),(1791,15089828501747556081668),(1792,855784546662424726),(1793,572023680109625406),(1794,596756922851208703378961391785),(1795,402913099930024543022337191212044221743110),(1796,10920981455571303841800),(1797,9408979012007419617437),(1798,633901773564567414844750282780),(1799,7010605008561659625614),(1800,945879886450987568304639893526),(1801,13577312604388730732561),(1802,54406311020664021645164574),(1803,67704494910301063121977368),(1804,6752323575429251383431),(1805,1657391190910001193),(1806,8560329705973257527431),(1807,115461676867485035196833886),(1808,9297992278594801811480),(1809,77078355872688551347273756),(1810,824258248752439446),(1811,1387137825308483604),(1812,59847953106111429574983815),(1813,1148550411634647238),(1814,76472970373431441928667166),(1815,9335137994714801275044),(1816,77078356084381381655658592),(1817,1035923583082487951),(1818,1540278906014588947),(1819,99135754523020228232028167),(1820,77380587593330983257538729),(1821,9445872508950931685533),(1822,1085497268072390852),(1823,1396163717401862163),(1824,556753465871342752221904209435695251767302),(1825,136354542321736),(1826,9297875169613139968124),(1827,1540314092601532489),(1828,981897982156111924),(1829,7010591510957722427527),(1830,54709649410832983379918876),(1831,67706782689426603701436470),(1832,13577312604388730732585),(1833,77078356079875580388155540),(1834,981897982156128310),(1835,42540427911503954472140678452023099408),(1836,1135026966690889852),(1837,1035947774888738918),(1838,77078356079875580388155545),(1839,7748333607848509722282904150597726),(1840,111225344864159681416372293),(1841,9445881516150320652447),(1842,77078356138423477673042079),(1843,140200551743647),(1844,8818584112558756847766),(1845,59243416400319521383055493),(1846,1819512527668027438),(1847,9335137994714465509540),(1848,9445881514501053210783),(1849,5132068672287477190466748827205777),(1850,1139511872942481555),(1851,77078356124912676710375581),(1852,7464560636521141041260732609265744),(1853,1040457421158785193),(1854,83572547641368),(1855,9408843892471176093750),(1856,6494042131301458346120),(1857,77078356052833640853528729),(1858,132503634845865),(1859,783720903834050715),(1860,76472675441731484377055377),(1861,77077322791938689929117726),(1862,1031427681043259561),(1863,105015642783903),(1864,999886538518151231),(1865,76470756885714495001133084),(1866,5132011720999380514724000937722004),(1867,981897982155915292),(1868,77380587552798587014054061),(1869,70125372315538792245166215),(1870,9445872513898734067886),(1871,6678405983748827086872),(1872,12102005421855090442248),(1873,9408848406517640323168),(1874,8523224525001905586323),(1875,9408979020804250853545),(1876,1040432131384615062),(1877,77078356138425126940483743),(1878,60452526669359389095264328),(1879,9445818456959444811983),(1880,6789163014883583885447),(1881,55617081744409742328144007),(1882,8264965591174996852832),(1883,100067638714422),(1884,76471605571119701638324383),(1885,6789226074075533926550),(1886,626455393059973521956687487112),(1887,76775645023141753464930473),(1888,8302039248048468779060),(1889,72846525433434467273851046),(1890,9335137992517187502287),(1891,67102135280663800726134934),(1892,13577375657532561621039),(1893,111225344837124887364870181),(1894,9150409306713055330424),(1895,103371643980143588660666420),(1896,72544367756494956485927066),(1897,4706048928651060985213798170566822),(1898,9335097462319832473769),(1899,9150301217023463555192),(1900,8892375605650314879142),(1901,9150598491985956544632),(1902,9150598490336890331256),(1903,1121498023382663192),(1904,9150598493085333971064),(1905,9335137992517053178015),(1906,633901773896658352168423375068),(1907,77078356133923176916418719),(1908,9408956492908697215096),(1909,9335178533710396661980),(1910,9445872513898734010525),(1911,1139541013222080686),(1912,9445881514501053227183),(1913,9297920205609078169724),(1914,623994323909329235073576566948),(1915,6789217066326187810969),(1916,115460976102903057294024766),(1917,6936804533563708219540),(1918,6789217066326523355284),(1919,1002799137054100239357063610372),(1920,1026919682631049351),(1921,5050894465311299326956853083291785),(1922,1013431426018943123),(1923,74962182511230070920511590),(1924,1148555357825917087),(1925,9335137994713458876569),(1926,9335137995816191828137),(1927,72846340961487380228178089),(1928,72541784865505680842326128),(1929,7464501208145847891185961022586928),(1930,1044962118283944007),(1931,108203546837467422882717769),(1932,136349106503705),(1933,74959267587872811111186552),(1934,616563963369094323335022846086),(1935,9408911456360654536863),(1936,636378257774015576790543966358),(1937,7342632904285098229892),(1938,77682892871240829436764310),(1939,76171182140351089174880404),(1940,4685981958111478079561),(1941,6752310067929776644246),(1942,8560226109437797523465),(1943,6789226075724599992467),(1944,8117553768172308562060),(1945,77078171661973341225738360),(1946,5132068674705365723200650558799992),(1947,633901773527669423097234301076),(1948,589329282504815960586917822598),(1949,9445881522747994398879),(1950,596757225156310956348273844374),(1951,77380439942792452984569952),(1952,71939646596776401702412310),(1953,591805162288193768964094099480),(1954,963883583378350223),(1955,1130507972356915350),(1956,13873091053102629331046),(1957,345768261881392586779151757732700050604129),(1958,1153061709319626942),(1960,1121523316176773159),(1961,70125335395027397794472072),(1962,1085494517682479270),(1963,8892235963271715479697),(1964,851279296895164548),(1965,837764099362381959),(1966,626473226597592430477972045996),(1967,8412724196295184293984),(1968,9372026945722454581353),(1969,77077581330138582339649705),(1970,8412471985919958523928),(1971,8855247895680609230900),(1972,8855473075661977755750),(1973,981897982156275784),(1974,1153060608063275196),(1975,8191210140077751648279),(1976,77380587593332631719747760),(1977,633902378470253124226024464541),(1978,633901773564580931693564100791),(1979,1148522920018280607),(1980,8892267488468435869832),(1981,2821372338368133283603567399297134216747409565),(1982,9445818463007429484711),(1983,633898146676459638312786477231),(1984,9408979020801432281245),(1985,5132066193987849699867178853974040),(1986,123155772080153),(1987,810742502202318983),(1988,1139540462795194525),(1989,1022608598670481767612419940439),(1990,38387195238940657974698025),(1991,76473819441645366543835308),(1992,1139540463332327612),(1993,77380661434351570652618924),(1994,8523224525002106986646),(1995,17613609734229285804599059595764219908),(1996,9445872502353861918877),(1997,9408843892472384053320),(1998,616563356175674532110252384280),(1999,77078356174457222494150813),(2000,77077507507122496574054502),(2001,77380587633869427754893521),(2002,8523220018653901873302),(2003,42207857218949957398989018792338055342),(2004,8707894651363545030829),(2005,626467786025566765833172058181),(2006,9408884439714383716527),(2007,111225861422538290866479152),(2008,633902378470208089879018397877),(2009,8191340761509711290518),(2010,10470228065),(2011,9187519006128850985095),(2012,42540468493656437207782447438632296568),(2013,1148554809681158351),(2014,5132046386947294934277022154915976),(2015,72241841081616431777702022),(2016,1026930677478531177),(2017,8486511172590022500448),(2018,1080956277666685031),(2019,8855446054064213532768),(2020,1035953272043544681),(2021,139648446742553),(2022,65894058146376852752597022),(2023,124809201172684),(2024,628946084324734182053226406057),(2025,8855473082259047522356),(2026,8855473093254163800136),(2027,136354743648309),(2028,136354744139896),(2029,139653077254264),(2030,109959216627784),(2031,125359358738485),(2032,139650057355385),(2033,76473745654668521815572648),(2034,131953475919984),(2035,131949449314400),(2036,136904499265589),(2037,125352379449440),(2038,125352379416629),(2039,1117015867252736073),(2040,5172640921855210036205296260726812),(2041,55314997791391183054864436),(2042,1040433780786299047),(2043,98966248038424),(2044,5132021612429883136213212755050516),(2045,1157564208629399648),(2046,5132021612429883136207712982310932),(2047,123707138310196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2e04981050325 0x23d27a7c4eb1105 0x5440368ffd1ffe 0x20543b18ff91546) (w 0x2a8e2cf83111e92 0x5940cc8d15017d 0xc445518cbc9ff3 0x6c2551c3111d6e)) (q (w 0x3ffe2ac8ffd815a 0x40062c285e914a9 0x2b40d884630189 0x18bc1e4859aa007) (w 0x7a48008962a00b 0x1ab447a500783be 0xc445518ff6a013 0x2a8e2f9893a8623))) (q (q (w 0x87c1968f250589 0x3c7402a89f0a017 0x9f41014f1d8be6 0x3102806c24b13ba) (w 0xa4c1314c418a46 0x3ad46b18e8ea01f 0x404e0dd88a6a023 0xc6c0e888432022)) (q (w 0x13c41628f1d0d46 0x25b42f9832d1472 0xc4410f84c903aa 0x40460ea890c858b) (w 0x1c8455142c5858a 0x27c47d28b24a02b 0x1ba47b6869f0b6a 0x12644965017843e)))) (q (q (q (w 0x341c2c1869b0b0a 0xaf463c501990d6 0x71c4488a570136 0x212480c8ee10932) (w 0x3f5a80cd01703a2 0x23347eb501b8bd6 0x13247ba84eb1ef6 0x233680a88ff0a56)) (q (w 0x4054435852b2031 0xf6e10f83daa033 0x41480ec1c71121 0x161449683cb098e) (w 0x3b341ed869b0d42 0x233427590190276 0x233680a852b0992 0x233280cc47d0cd9))) (q (q (w 0x23fc0dd88af2036 0x3a541ed48cda02a 0x407e10f800b020a 0x15e435187911f4d) (w 0x3a3c5ac83231ffe 0x407c40e8bdd00ea 0x1c5c295821f15d6 0x132480e8fa78e46)) (q (w 0x407e80a81d11092 0x1e4433183f30b71 0x1bac31b85810836 0x358c03e869b0b0a) (w 0x407c09d8ecd07b6 0x132427581d11092 0x1c8c38b852b043e 0x3afc7eb4d63a02a))))) (q (q (q (q (w 0x21242648fa706e6 0x1c8c38b84eb03a2 0x3e9e80a8d6311fe 0x16043c88a572039) (w 0x21247d38ecd00fa 0x358e80a8d6303a2 0x18127d3d0152035 0x13a40c986eb0066)) (q (w 0x358a80fc52b020a 0x358e80a88ff1f4e 0x358c7d3c1bb115d 0x2452466d015119a) (w 0xb144668d6389da 0x14d474b42c58622 0x75444348cd8a46 0x1ab43be50218a72))) (q (q (w 0x16140fb8734a047 0x1aac40488f7204b 0xb12813c13b026a 0xecc4f85023a046) (w 0x7bc4825029876e 0x4d481483151d1e 0x3f446ce502b8276 0x71c7bd887a9fa3)) (q (w 0x14ac3918f7509d6 0x111c0c084c69ef7 0x27c415187310352 0x1a8c35289b91b56) (w 0xdc452b8e8f1f4a 0x21ea0c0c52b043e 0x405c0c08731838e 0x341a80bc86b0a56)))) (q (q (q (w 0x20dc3c890170af2 0x3afc275804b03a2 0x16144358f7b204e 0x2e646ce8bb508d6) (w 0x226a2bcc6ad0992 0x1ab42bc8f7b8376 0xb242518be28af3 0xb1280bc7231c76)) (q (w 0x15e681183110af2 0x1e0a7fcc0931ff1 0x10ea3c1c35b06c2 0x10ee30e83bb08fa) (w 0x4062811c54b09f9 0x187667584190c3a 0x2e6280cc43d07a1 0xb1418885790bd6))) (q (q (w 0x1c5c2ad878c8af3 0x57c27e478d8d7e 0x1eec3dc8cf10a3a 0x19cc736847d0eca) (w 0xe9c37586191d92 0x1b341ab835d06b2 0xb142bc8eb682bf 0xd6609d8fa4858b)) (q (w 0x33e21aec0751c51 0x3fda1d3c357074e 0x1f43f944fd858a 0x40ac09d8135105a) (w 0x70c18d885103ae 0x402c4318f1d0d46 0x3b7c551901509e2 0x87c27e886f0be6)))))) (q (q (q (q (q (w 0x132418882c510b2 0x38fc3228a68858b 0x1d8c4e483d9061a 0x20544058d4f0f2e) (w 0x46418180d919de 0x21ec80b88368623 0x14ac2f881c703a2 0xc4447e81d511ea)) (q (w 0x8c42cf86ad0706 0x1476295878c89fb 0x7540dd88f51136 0x13f435689030af3) (w 0x75427588f489fb 0x13f4356864591e2 0x31b448144fd858a 0x202c35681190af2))) (q (q (w 0xb142cf84fd1e92 0x15e60798ada89fb 0x20723b2c5f32035 0x86c1108b3f01e6) (w 0x161476a90250b72 0x13444bc863d07a6 0x13b429586b30dea 0x1d942768891115e)) (q (w 0x1e543cb87d11056 0x316c0dd81c70706 0x1d96162811909fa 0x3fac31e85851e81) (w 0x20ac2f986b30dea 0x7541c1879712da 0x291a3ddc11918b6 0x1d943dd4aa38232)))) (q (q (q (w 0x267a3b2c2c509fa 0x13b43ddc8af0f1a 0x3e7a56dc1bb0a56 0x25b445389710a72) (w 0x6ec0e381d5110e 0x3d060ea896c99f3 0x13f43b28adb19f1 0x25c46c58d308ecb)) (q (w 0x13f43b28b3895b7 0x1d8448e8e428ecb 0x1eea3b0c8e50f2a 0x1d842958c5b1176) (w 0x2b6a3b0cf410232 0x26c46a28c5b06f2 0x2b6e08c875b136e 0x247459cc4f11285))) (q (q (w 0x13b40ea88dd15b6 0x13f43b282c50ec2 0xffc0058faa89fb 0xf4c23583f30bbe) (w 0x3f8c5888fe70b6a 0xfdc4b185850bce 0x1d966bc88728ec3 0x2b6e42b86ad10dd)) (q (w 0xd7c5cf4cf989fa 0x19245884b9f86ae 0x298435988650c93 0x1e5c5278205104a) (w 0x13b44318d791056 0xb1427e885719f2 0x316c64f8a4e9a63 0x1ba41a38cf2993f))))) (q (q (q (q (w 0x35047b184bf0976 0x1acc43285851592 0x1c4c5cf82e503be 0x3bb25cfc5f30d7e) (w 0x73c4274d458a72 0x214479d8d451b17 0x1afc3c489b71176 0x1acc5bd8f829c87)) (q (w 0x215c1818e43173e 0x218c69888730e26 0x13f467c82c509da 0x129c68a83d0858b) (w 0x16ea27ec43d08c2 0x38ec43e4b7b8cba 0x3be25cfc21f0436 0x12c2dc4cf98d36))) (q (q (w 0x3b143438679049a 0x225a33cc5f10b06 0x131c3278c591d0a 0x1a7436186c10b6a) (w 0x1a1e2f8852b0d36 0x2aa462c84650b75 0x160c1b8843d09fa 0x3c041f944fd919e)) (q (w 0x160c7618ec50cf2 0x13f426346798be2 0xda434d869d0d82 0x14ac2c188cf1f46) (w 0x34c6275888309fb 0x3afa721c01307e5 0x6021b9c87d06e6 0x22bc2f590251d9a)))) (q (q (q (w 0x1546834ebf922a 0x17ac2c28bb507b6 0x341e3568ebe87b7 0x16dc2da846b1c85) (w 0x1b042638aa90792 0x17ac2c2869d0d86 0x24241ed88a29c87 0x32a2698cd3109d6)) (q (w 0x355434b813b080a 0x30dc15f86511e7a 0x3dd46228e3b06e2 0x101629c821f0be2) (w 0x2b32654c6ad12d9 0x2a0c34d869f1886 0x25e2541c9b11392 0x390c3744acd8d5a))) (q (q (w 0x161474c837309d6 0x2ed21b9c5eb0a56 0x341c3744c439bf2 0x161474c83f71c86) (w 0x2b341b985eb0a56 0x37c37780e30d66 0x390a683c4c9058a 0x60275fc52b09d6)) (q (w 0x24244518bb509b6 0xdcc6838d310bd6 0x3afc37486ef01c6 0x13242f585851d32) (w 0x14ac3598acd09d6 0x60653182c501be 0x1a1a1b9c6ad1121 0x101472a468789d6))))))) (q (q (q (q (q (q (w 0xdc477186790aa6 0x1a1c372862b0dd2 0x298c2648ad70a56 0x2e7c1b989ab09d6) (w 0x38c06f852b0302 0xdca0c0cca9058a 0x320c79b467981c6 0x1a7c359890f1152)) (q (w 0x1dda343c52b1dca 0x24544578bad04ba 0x37c33c86870d5a 0x19e62a7853f0a56) (w 0x1a743608c59098d 0x36ac34289b8959b 0x8943288c830b06 0x1ab448a88af1c76))) (q (q (w 0x14fc2a7867906e6 0x14ac1a082c501c6 0x202c0a48a468cf3 0x38c2cf88911e92) (w 0x3e540868a468d0b 0x243a56bc37111a6 0x1124359819d181a 0x1a7c56686db098e)) (q (w 0x233c1b884eb0d3a 0x381a566c5590a56 0x45c0a58bfd03d2 0x3e542678913121e) (w 0x1b94496844f033a 0x2d542cf8ad7159a 0xdc44e48bfb1362 0x45e06f852b119e)))) (q (q (q (w 0x228c15b81e91bc9 0x45c44c88ad1152 0x2d5427586850d0e 0x3d2440a877f1016) (w 0x26c4608859f01be 0x3f5c2cf8f491016 0x4c00a83b0822f 0x1dda0a5c3cf0792)) (q (w 0x2eb412e8fa70a56 0x1a1408b86ad122a 0x1a161da84c6822f 0x4c0078c59002a) (w 0x1a8c09d8f388d0f 0x9746418f951dc6 0x3e9c3bbc651044a 0x1ab448a8e3b09d6))) (q (q (w 0x45c1b9852b0992 0xb1407183410cf2 0x53c803823c822f 0x25ac7e382b709f2) (w 0x395a33cc8dd12da 0x20543bf867903a2 0x24344b68f4914c6 0x167c2648181022e)) (q (w 0x3e2a08bc2c501c6 0xafc8064181843e 0x45e0ea81168cf3 0x3e52566c2251f31) (w 0x291c374810d06e2 0x17c40c04a479506 0x10041dd8da295af 0xf4430243bb8806))))) (q (q (q (q (w 0x64c0518b17173f 0x295c59f901f09d2 0x3f5c2bb83da962f 0x3e9c27586ef0992) (w 0x1bbc39586ad122a 0x3efc2db4c0d822e 0x2dac35189b90276 0x162608c2251906)) (q (w 0xfb405982290276 0x2640a583b1011e 0x64c2bc84c7013e 0x295c59f869d0d82) (w 0xf3c1d840599066 0x1a9416d813b098e 0x16602c8c8316d6 0x1643058c11162d))) (q (q (w 0x3e9c059c57700b3 0x224429580df0992 0x1ab448a84eb01c6 0x1bbc3958c0d0682) (w 0x32a2606c2c5022e 0x45e08b8c0d0e46 0x45a606c56f09f1 0x524162411783aa)) (q (w 0x1cc608b87308293 0x3e9227ec3db09f9 0x113c263819d0d4a 0x2a0c58b86e5088e) (w 0x13f429f8ec11886 0x23c4677880b1362 0x1bbc264821f09d6 0x135a27ec8fd0a56)))) (q (q (q (w 0x14fc3bf8a47040a 0x23c415b88151016 0x23447a48f6700b2 0x23f427e834109d6) (w 0xb1406f859f0992 0x23fc531889b11d6 0x16639881170a56 0x101427583410eed)) (q (w 0x14ac39880591c76 0x23ac16280df0992 0x1df408b8a631136 0x1d47f94059822e) (w 0x2ac3c88b59192a 0x7442c08837057a 0x14ac1ed8b1704ba 0x13242bb80df09d6))) (q (q (w 0x21ec531889b0dde 0x13ac05943db838e 0x71c43d83db0682 0x37c264872b0a56) (w 0x226c47586ef058a 0x2ce02c811714c6 0x167c2648fef13a9 0x16405987230cce)) (q (w 0x2ad202cc11711fe 0x2ce29c86c1095e 0x217432e8dcf19d9 0xaf405580c30136) (w 0x16142f58ed5167e 0x2cc76e85391fae 0x1f4421288af0a7e 0x316c3cb882b0f2a)))))) (q (q (q (q (q (w 0x4640e888491122 0x2124744821b12da 0x20ac21288af03a2 0x14e408c8c5b0f2e) (w 0x1e543e884cf1122 0x1f446bf811918b6 0x4643568c5b0f2a 0x8d41058f96822f)) (q (w 0x1e7453a82e3029e 0x239462d82b70f26 0x45c356898b132e 0xc0c06c811901be) (w 0x45e07080e501c6 0x38ec464821b0cf1 0x82e2f887231356 0x21da11ac1191afd))) (q (q (w 0x1f4411a896d0416 0x224429c8c5b0f2a 0x46407181170d5a 0x82e636880a822f) (w 0x23f4322811919de 0x14ac75f8eea87b7 0x1e543e8823511ea 0x2e6418485851daa)) (q (w 0xe0c08c84c90be2 0x10141058f48880b 0xcf408b88ff07b6 0xc0c16280df0b3e) (w 0x24ea02cc0590232 0x3fb208bc5f32016 0x45c2788f1d0b0a 0x75427686b5121a)))) (q (q (q (w 0x2a4a105c0590992 0x355423083d10016 0x3b64315862515f2 0x179c7ef433d857e) (w 0x1ad41878fec87b7 0x3a2435c8c10861f 0x13240e8830f1086 0x13b407188870a72)) (q (w 0x1bbc29f84f101be 0x229c26784ed07b6 0x27244d884ed084a 0x8140f48760861f) (w 0x1ad42ef85af047a 0x13c47ee43db91ba 0x1dd43d8814f07b6 0x237415b8149061e))) (q (q (w 0x1324276890d12d6 0x82c02c86b5058a 0x5247f18fec8293 0x75410580590d6a) (w 0x258c1e98b108293 0x82e4b383bb0802 0x82a187c6690de9 0x15342a5830f0cd6)) (q (w 0x2e2c2bc8efe8417 0xc3e4b383571cda 0xc3c3ce814f0415 0x210c74482870436) (w 0x38407280df03a2 0x221c29c830301b2 0x229c3c987b501c6 0x1e5c41584cf184a))))) (q (q (q (q (w 0xe0c62d87950fa2 0xf6a070cb390232 0xadc3c98a750f6a 0x132446e806d18b6) (w 0x1640a480e10232 0x13b44b58b39058a 0x52408c871b00b2 0x311410d833c81c3)) (q (w 0x194427885ed1192 0xce438f85391c76 0x13b467e8887029f 0x16406f80e10e36) (w 0x46418182c501c6 0x177c6fd40e18292 0x3843c580588293 0x221c435887480b3))) (q (q (w 0x1ab43dd40e1912a 0x39cc04d8b9e8417 0xc3e29c81931716 0x21d2070c0e110f9) (w 0x6ec105433d8f1a 0x1641b98ca90a72 0x3512105c2c501c6 0x35121b9c6bf1e76)) (q (w 0x1afc29c89291f26 0xf6e2648fee8777 0xaf4055839b0549 0x1016744865b0436) (w 0x3a2227ec6590295 0xf0426346459906 0x82e0ea820a8783 0x13b4334c1d512e1)))) (q (q (q (w 0x19e602c820b0cd7 0x3fc20a7c14f19f9 0x13b4071819503aa 0x1d861dd88868e63) (w 0xeec0dec1bd10e9 0x38c398876101c6 0x221a398c71309da 0x15a4309476186e6)) (q (w 0x1c4c0ea87608eef 0x221a3b0c0e309da 0x107c2b641bd837a 0x196c6a2456d8836) (w 0x1e2e35f871319b6 0x15b43c5814f1259 0x1ba41b4839d2026 0x1cc43b081bd0a72))) (q (q (w 0x13b433c86bf0e26 0xb1407180df0992 0x14d472440e38416 0x31fc6ac85610ad2) (w 0x1afc38a88b91a5e 0x240c28e877c837b 0x38c7bd80e300b2 0xcc01680be80b3)) (q (w 0x19ba105c3d10067 0xdf41d286f10c1a 0x9a43fa4369870a 0x19e62a584ce8c1b) (w 0x1cc612d876f193d 0x371a073c34901cd 0x11f433986710c42 0x39a158c7bd0562)))))))) (q (q (q (q (q (q (q (w 0x16456d46218032 0x213c28786448ec3 0x73c6f68851105a 0x1f7c0e186a303ae) (w 0x3b7c08b81811e3a 0x218c1fb84c90be6 0x2a620c0c30309da 0xf6402f84d30082)) (q (w 0x191654284ce87b3 0x1e362ef80211529 0x15144d883d90c89 0xf6615b878d0386) (w 0x20046b38f9d14b5 0x21b42ef847f07b2 0x13b4431818110aa 0x215c181886d01be))) (q (q (w 0x164162876110e6 0x81478a87408303 0x26c44e48a4f0df2 0xf661c18545136e) (w 0x3d2c20185d310c9 0x73c07380210032 0x32c42883d90f62 0x1c6c086811f023a)) (q (w 0x11fc43984c90be6 0x216443684ed10c6 0x32c0e780e68033 0xadc38d878d023e) (w 0x218c439801910aa 0x60442c886d09da 0x276c3b08059058a 0x6602c87610d6a)))) (q (q (q (w 0x215c5138fe314b5 0x863b0801900b2 0x84073c14f1b15 0x1d8427688630032) (w 0x6602c82c501be 0x362a010c5390809 0xe720a7c7130776 0x1e2c130892d0ada)) (q (w 0x1afc29c83731a8a 0x53c2648d8b0e26 0x1d8400c84ed10c6 0x218c0a780e700b2) (w 0x1d8416280df09da 0x32a202cc0590032 0x3a92073c05909de 0x3d1a0a7c32b024a))) (q (q (w 0x233c3748f99072a 0x594237856a8303 0x294c0d481b10b76 0xdc452b8e8f1bba) (w 0x228a0c0ce950302 0x52a162c951084a 0x33e45d1860b07da 0x13bc02c439d8d82)) (q (w 0xb32073c0e711ea 0x2a405f42cd9616 0xf667d282628777 0x39e02c84f501cd) (w 0x27443758ddd1ddd 0x16141918f4705b2 0x3ec29c88ce85b3 0x1a7c36183d88ba7))))) (q (q (q (q (w 0xf6637686e90c62 0x37b43b0c4f31105 0x21d409583d90a1e 0x1ba45668a828f17) (w 0x1e2e2a2878b0a72 0x17ec46686530d21 0x24f23c6caaf0c4a 0x251a3ddc6250bca)) (q (w 0x6c23efc8450902 0x2ac80181a914a2 0x5be0b7835490ef 0x22a245cc6ab12e5) (w 0x13142cd48c98d56 0xe4e1c98d4a898b 0x2532467c9b71175 0x1a9a034c84900d2))) (q (q (w 0x9cc34a493d895e 0x219a4d5c4630c5a 0x21424e8c88b0392 0x1dda4eac11d0232) (w 0xe6c6ac47778ca6 0x8145b94a278d7e 0x2b6218ec31b063a 0x52a3f3cb870fce)) (q (w 0x291e6538e390d82 0x12fc0a586c1194d 0x189466d8ccf0c9e 0xf5c1068aca94a3) (w 0x2a1627a88549507 0x37aa2b6c56d1259 0x1a52496c4c701be 0x2a562468ec508de)))) (q (q (q (w 0x2b2e2cd8a7f098d 0x194c69b89ab14d9 0x2b362a88d2e9357 0x2b662958aaf1fc1) (w 0x398a56dc20d170d 0x12444214af98ad2 0xa9c15a8695162f 0x2e7e35588de96e7)) (q (w 0x147e36686ab0a3d 0x2abc70681c710e5 0x36825d1c52b09de 0x98a608c5230a6a) (w 0x1b0c76a8e851b26 0x310e2fd86250d36 0x3116433840f10bd 0x5b400680f51771))) (q (q (w 0x3aac53884af0a1a 0x2f0c130824518ee 0x5b65e4852b14f6 0x5b424e86551791) (w 0x14ac53d8bc3057e 0x12763b787f882db 0x1dbe5e485571d89 0x1dba3fcc3f508e5)) (q (w 0x2f940c6476f8a56 0x310c5234a71898e 0x2f9610687429773 0x1d0e10683d70e85) (w 0x16ea621c6ab12ed 0x316632e822707da 0x42a64fcd331fa9 0x1a6c6ba4ca9819e)))))) (q (q (q (q (q (w 0x329c66b8a070956 0x8f2255c5f70c4a 0x251a5b4cb690816 0x341e6af894b0b92) (w 0x238c46c85c711c1 0x29ec5e14d079a0e 0x34ce2e787429a63 0x357e6a58af91eed)) (q (w 0x396a6bac5691f41 0x398c2918c530726 0x1afc47c8d751cca 0xb04651439398ee) (w 0x21f26bac25d18a7 0x1cc4044d938392 0x25a608089689013 0x9146d1c1cf1111))) (q (q (w 0x1ab4355896311ee 0x352c57c8bbe9b8f 0x1eb41ef4bbf8d7e 0x1d042d0828d08b6) (w 0xe0c08f86f9060e 0x19121efc5451afe 0x13cc432445b803e 0x27241ef45a183aa)) (q (w 0x328a3d6c9b71362 0x6c24dbc0c304fe 0x1244418882d0fba 0x131a6a5c46708c6) (w 0x38326e7cb8905ee 0x37ae5578903039e 0x914703c1cf10f1 0x277a706c6ad11a2)))) (q (q (q (w 0x202c0ea88571bbe 0x1eec47c85cd0d6e 0x1ab46f58545140e 0x36bc6984e399c1a) (w 0x21f443a884f0fba 0x10944fb81d5039e 0x151435b880b1392 0x34c43278f7e8fbb)) (q (w 0x52c3ee85bd048e 0x9146e783c5079e 0x1b043568deb1c72 0x329c503869b0d3a) (w 0x2efc43a47dd8c4a 0x73c44a887b119a 0x26da6f5c5390386 0x29e405a84910582))) (q (q (w 0x21ec46688751862 0x1b340e181cf03ae 0x98a4dbc5350a72 0x124405681fb1aea) (w 0x233443a8c31098a 0x70c0e781d710f6 0x2d0c624869b0d3e 0x14e429a86ad136e)) (q (w 0x371c31286cd0fba 0x26de0db88a68fbb 0x30444439009177e 0x371c3338e310a72) (w 0xb041314bbf8fba 0x352c63d88429c63 0xea40e581c706f2 0x10944538b731a86))))) (q (q (q (q (w 0x205440587a31392 0x250c32b85e10d6e 0x2f1c1e283cf0296 0x29ec53c8dcf110e) (w 0x1b0435688f5048a 0x371c3128ca70d3a 0x1f745df897111ba 0x12244a14b7386ae)) (q (w 0x38e62de85e10d1e 0x72c42184911ae9 0x29e40db88a7016a 0x14d460888872012) (w 0x2dce3ee8b730a72 0x23747e1864f1c71 0x210c2488c529aeb 0x109445380b50396))) (q (q (w 0x1adc131880b1392 0x1ab447a84c503f6 0x14d460888871aea 0x281c34d869f0a72) (w 0x25c45b98b431892 0x371c31287dd177e 0x213c0e6882c8fbb 0x281e15b8c42839b)) (q (w 0x23645b9c3d71481 0x21541b984f311c2 0x2efe47488791132 0x222c2798adb1105) (w 0x213c1318f3b1c9a 0xd9c444889510ea 0x28fc5cc824506da 0x31265aa86b71016)))) (q (q (q (w 0x14fc2b886191cf1 0x22645df89c7144e 0x73c62488e311d2 0x204440281d50386) (w 0x289e3ee8b550d6e 0xadc1d483791e99 0x233443c8895111e 0x1e8c5138539039e)) (q (w 0x1f745aa86b7102a 0x91465e4a2786ae 0x25a443a4bbf90f2 0x2e64122887d109e) (w 0x310c15b8d431893 0x7540e181cf1c1a 0x20543d18357144e 0x289e3ee8b550d6e))) (q (q (w 0x310e43685d3111d 0x174e44a85d310e5 0x21d405684751a19 0x30c44668e510c6e) (w 0x1ba430c844b0a72 0x310c2e986bf13e6 0x7540e181cf03ae 0x1adc40888050d9a)) (q (w 0x31222e9cb9f16aa 0x1adc40589c913ee 0x73c0e181d50a8a 0x220c279884e9887) (w 0x312628785391bda 0x2d545138c430ba5 0x9cc16545d38fba 0x6061128180944f))))))) (q (q (q (q (q (q (w 0x13e25aac4f31709 0x197c7384c438d6a 0x2d4265eca7918a7 0x9147f24b51841a) (w 0x34363ee81cf111e 0x23c26bac2990b69 0xdcc27988f91bbe 0x1ab4481889b10f6)) (q (w 0xdce2ee86b71016 0x4a456583cf0f8d 0x2ac0d8869b0d3a 0xdc47cc80eb0dca) (w 0x22cc44a884d0a72 0x19cc31e86190e1e 0xdcc29f85711ace 0x20140eb81cf0386))) (q (q (w 0x1e8c1d483791022 0xadc2ee86b7102a 0xdce0ea8ff706ae 0x1c412d847f1d95) (w 0x8dc5b6801b0e6e 0x222c1068dcb0e9a 0x39341438f3b06f6 0x2254427887504c6)) (q (w 0xdcc122836d06ce 0xd240eb81cf0386 0x26c43bf879703aa 0x20543d183a91016) (w 0x20444028bb706ae 0x6e2ee82b70d6e 0x23c46cf8181135d 0x295c29c812b09e6)))) (q (q (q (w 0x226c43d88eb13fe 0x204440284c90d5a 0x174c00d8d430dde 0x177435b88150f46) (w 0x70c0e78bbf056e 0x1c668687dd06ae 0x4ac7d289911115 0x21d443e8a7905a6)) (q (w 0x15144058071048a 0x1e8c2e9801b1a86 0xadc2ee86b7102a 0xd5c0e181cf177e) (w 0x2c1443340719a1a 0x1c442782450032 0x272400d86ef0a8a 0x2efc2ee86b71016))) (q (q (w 0x174c68681d5039e 0x6e1228da48033 0x1c616582971de1 0x1afc37485391c0d) (w 0x13cc4a8418191d2 0x1afc728847f04b7 0xdce37686e90c32 0x1c472884751945)) (q (w 0x27cc2b486190c62 0x30c444a8875015a 0x1b3429c8535119a 0x1ba41b98a2480e3) (w 0x70c0e781d700e2 0x2044402818103aa 0x642e987dd0d6e 0x349c3ae40719a1a))))) (q (q (q (q (w 0x1afc7b486e90b0a 0x17747b08fc5170a 0x174c3ee80710b7a 0x251a038cd0d0032) (w 0x6064fa878b09e6 0x217c427801b10cd 0x39444fb847f0302 0x1bb437e86190c7e)) (q (w 0x2044402880b1392 0x204c3f182b70386 0x7542a285dd0d6e 0x7540e78c49039e) (w 0x177435b88130fc6 0x6468680711c1a 0x40426340198ba6 0x1c600c8c028037))) (q (q (w 0x1adc1eb820d1b01 0x13cc79d894312ca 0x1a0c486900914f2 0x71c0db8863114e) (w 0x18bc3ee8fc711ba 0x644b88071138e 0x221c12290088303 0x60600c818106e7)) (q (w 0x229c2b48cbd2011 0x14e46088887036e 0x60600c89710302 0x36ba1bdc0192011) (w 0x71c45388630256 0x350c1d4890d070e 0x3f1c1bd8a791842 0x25ac15b818106ae)))) (q (q (q (w 0xdcc00c88dd0fba 0x15a44db41818032 0x2014337863d14da 0x237435b82b71022) (w 0x18643ee896b1f8e 0x14e44438c1113e6 0x6044b886bf0dd2 0x20147d7437b8032)) (q (w 0x316435b89651022 0x4245e18da10ff6 0x18c431786c101ea 0x1ba47b688c70c32) (w 0x18fc5a845d38dda 0xc2c57b84d28d07 0x351a37ec5850232 0x19bc31e86fd0de2))) (q (q (w 0x26c440a87970c32 0x1adc40888051016 0x1a0e08c868312ca 0x404193812b0741) (w 0x282c23e89e68de3 0xd841ad81792046 0x205440687a30752 0x1adc22989671246)) (q (w 0x369c15b8ec91ca2 0xadc1c1868310c6 0x40472746838c32 0x1d760e388628dfb) (w 0x6c2341c6830dfa 0x210c5d280b50246 0x16c453853f0842 0x10944fb8c590396)))))) (q (q (q (q (q (w 0x1dfc4e48965047a 0x1adc40a880b1bc2 0x1dfc3a9475d8eba 0x229c40a8e8f1d6a) (w 0x1bf44318a630d6e 0x98c053875d121a 0x13140ef81fb03fa 0x1b9c34d869f0d86)) (q (w 0x143c29a8c110d06 0x5dc35688f50ba6 0xadc1bd81811f8e 0x6446e87dd12d6) (w 0x6600c837300e2 0x1cc00984910189 0x15e40b287bf0136 0x3ec0c780f70326))) (q (q (w 0x14e40838e5280e3 0x2f9c644819281ef 0xdce6cc851a8303 0xdee2b786b507b5) (w 0x35321edc07302b5 0x2eca28dc53909d2 0x1f1a2e9c539020e 0x82c03984c70962)) (q (w 0x2ac04d8093018a 0x3ec74482c118f6 0x2254459884d0a72 0x21dc04988088417) (w 0xe541608c7b15d6 0x23ac29c8e890256 0x1a0e43d88371136 0x82c24d84910d0d)))) (q (q (q (w 0x70c0eb84f3109a 0x82e44a80fb0a72 0x29c2343cbfb1325 0x107c257816509e6) (w 0x14e40e1820b1166 0x2622105c89501f6 0xb046ae47539c36 0x1e2e6ff84d08ebb)) (q (w 0x14e4083836f183d 0x7a461a89028f7f 0x28b45cb41e983be 0x25f42a289f7121e) (w 0x22242b780190e2a 0x202c4e486ab039e 0x168441147c78d6e 0x16863558b9f0f8e))) (q (q (w 0x1d064128a610e81 0x1aac2d081d510c9 0x222407b8b968b43 0x6435a872b039e) (w 0x168635585a10ade 0x2aac1fd8065077d 0x9543fa47c788fe 0x1f1c1eb82ab0c96)) (q (w 0x1ccc3a387a70fee 0xeac23f8cb10c1e 0x204440288130f6e 0x1ab447842558d6e) (w 0x16742c286088557 0xee430c81df0b36 0x1ac5a98673047a 0x1e9a399c3f70572))))) (q (q (q (q (w 0x8940e0472f8e5e 0x1f762648c428f8f 0x31ea404c6ad11f1 0x355441986eb030e) (w 0x33120c3c5950d36 0x17943ae482383be 0x21344c380fb1d12 0x1d7631288951166)) (q (w 0x231e0d881290f85 0x2cfa4c4c2290b71 0x268c470499397be 0xb04038836f0f76) (w 0x1adc40589b10b42 0x3a2405584f311b2 0x73c43c853901f6 0x75c41a81c31132))) (q (q (w 0x131c03d87d2935f 0x89c148814b15e2 0x2f7c0e08f090ac2 0xf4c1eb88e10b0a) (w 0x26bc39586bf1482 0x236412e82610156 0x14e407d84f31d12 0x1ad443c8899106a)) (q (w 0x1adc2d0856f0032 0x1f4e0eb81cf0386 0x5a1b9c7d706e5 0xf3c0648f8b0452) (w 0x33042ca875710fa 0x225444585e50b0a 0x3e2a3ebc3d71016 0x32444e8c090452)))) (q (q (q (w 0x33143ab8cc10b2a 0x22cc45585e50b0a 0xa642dc47579016 0x19fc3448e8910ee) (w 0x1d7442689870d1a 0x21da346c0fb0e2a 0x20cc74789af8582 0xdbc3dd833b108a)) (q (w 0x1eee3128d4d06e2 0x389c0ef82ff0d05 0xe8c322826f1a96 0x52c1e78379074a) (w 0x131c37b89f7153a 0x1a7434f86c10dae 0x56c3ab868d0f76 0x1f5c07d84cf021a))) (q (q (w 0xf4c1eb805b00ca 0x10cc71b83fb0806 0xdcc20984370872 0x1ad426486cd0ae6) (w 0x26c440a8749101a 0x70c40987e30f6e 0x7541a481d7039e 0x1a1c2d086250fa6)) (q (w 0x27242b780190e2a 0x8f2137c6b71016 0xf5c1fc888b1046 0x22545fe8001099a) (w 0x1a1c4d888150efe 0x104e35b880b1392 0xa1c32382b3075d 0x33143ef88ab1d12))))))))) (q (q (q (q (q (q (q (q (w 0x411d823d03be 0xf5c1fc875d17fa 0x1a1c31288150efe 0x11d435b880b1392) (w 0x3ec3fe847b08ee 0x11ec3dc8413099a 0x70c4d8826f08ee 0x7541a481d7039e)) (q (w 0x1a1c2d086250fa6 0x27242b780190e2a 0x8f2000c6b71016 0x2a7403283a503c6) (w 0x1dfc44a87d70dee 0x70c0ea89c9102a 0x268c2668417039e 0x78e35b880b1362))) (q (q (w 0x213424d84911329 0x28b449f426f8eba 0x8dc0ef8cc51222 0x389c3ff8773042a) (w 0xe141d2845b0c8e 0x1bdc37989f7153a 0x20543a4877f03c6 0x18940e181d51392)) (q (w 0x133c02189a3082e 0x1adc40589b1099a 0x13ec4d1826f0087 0x202c4d885a10002) (w 0x75c0e781c30d6e 0x15bc00c87150fa6 0x10c3dc84128003 0x15cc44a845308f6)))) (q (q (q (w 0x42878539119a 0xd240e788130fc6 0x168431287d303aa 0x15bc00c87150d0e) (w 0x635b880b1392 0x2bac7478cf710ed 0x242412e82c10256 0x1eb429c80fb1d12)) (q (w 0x254444188a3107e 0x1adc40584c90002 0x1c540eb81cf0386 0x6279856f0032) (w 0x2bc40b0807b0fa9 0x3c2411382910e02 0x133c2c281c1021a 0x29041e98b451302))) (q (q (w 0x3a2412e82610156 0x211c35f853901f6 0x1cac279888f115a 0x6435a84c90002) (w 0x202c4d885a10ade 0x75c0e781c30d6e 0x9a4182838c8003 0x1e943cc862304ae)) (q (w 0x268c32587f70ffe 0xea420b828f099e 0x143c21b83a706e6 0x11fc6cf85731ca2) (w 0xd240e781c30d9a 0xaaa021c2b703aa 0x18640f1c6eb06de 0x201470d80431ca2))))) (q (q (q (q (w 0x26c440987e31022 0x20543d1877f1016 0x3e6c46342578d6e 0x78c36f862f0af2) (w 0xe6c12b84751606 0x228c41f8e890156 0x1afc02181d70386 0x15bc333872b0dde)) (q (w 0x20444028e1b0d6a 0x202c4d888130fc6 0x1adc40a87a30efe 0x1d8427980fb0b12) (w 0x1bbc35f8043039e 0x6435a86670e56 0x1f4c0008e1b0ade 0x204c3f18811100a))) (q (q (w 0x1e8c3bf880b1362 0x16842c486b7102a 0x9d478482ca83c7 0x122c04280c5017e) (w 0x30c443a8883015a 0x10c0f18539119a 0x386c39586ef0d7e 0x1b343e980010cce)) (q (w 0x16242b780190d6a 0x20543bf87a30b42 0x204c3f1880b1362 0x70c35b8811100a) (w 0x3fda000c1d7039e 0x61c42c41e3820e 0x1eb41e285f90942 0x1894439837b10be)))) (q (q (q (w 0x1adc40586670e2a 0x14e40eb882d1926 0x61e0ea81cf109e 0x3a242578f0919e9) (w 0x125435f8539066a 0x1afc021885f03c6 0x61c395886d0dde 0x2154434884f105a)) (q (w 0x6435a80011926 0x1e8c2d085890ade 0x202c4d888150efe 0x204440288130fc6) (w 0x75c0e781d50d6e 0x355434485948003 0xfec02d83b9018a 0xf5c05582c10802))) (q (q (w 0x14e407d826f1d12 0x96c44a884d0166 0x132438a86250a92 0x2b52021c5450a7e) (w 0x16142dd8711040a 0xf4c26583d71116 0x10d455383fb10fa 0x359c72882550c7a)) (q (w 0x162443c8875111e 0x204c3db88150f2e 0x14fc35b8811100a 0x61e2a085430a8a) (w 0x2f7c0d88e4711c1 0x20d474480ab0736 0x3ec29c86bf1132 0x6c4723898083c7)))))) (q (q (q (q (q (w 0x3a24055839b17be 0x95635f88ad108e 0x359c1d38b670751 0x3ec0f18255056e) (w 0x1e8c36681870a72 0x201440589b1102a 0x1cac35f853f1022 0x75c00085710086)) (q (w 0x204c3db81c3039e 0x6435a85a10d6e 0x39dc6a641878ade 0x359c728863d0c32) (w 0x13cc46c894b1146 0x1cac35f81870ec2 0x15bc00c86b50086 0x201440987b70b42))) (q (q (w 0x73c0e186b71022 0x42b8853f03ae 0x35341b78ff68087 0x1c544368e510c32) (w 0x215442788730d7e 0x42a285710086 0x204440281d5039e 0x62b780190d6e)) (q (w 0x73c4458ccd1105 0x16f470385cd0bc2 0x10e2d086250002 0x5dc48386ad1d25) (w 0x24c41b78070830f 0x3a2412e80ab0582 0x61c44c81d7106a 0x15bc00c871511d2)))) (q (q (q (w 0x3ec27982470b0a 0x16f431280430a72 0x3daa038c5a10002 0x1a4c1b784911f12) (w 0x97416086511262 0x75c451883f1d12 0xf2403885e10386 0x13cc12385850b2a)) (q (w 0x1894021853901f6 0x2d5400085bd0b42 0x75442a40438002 0x61e0218fb480e3) (w 0x414083837103fd 0x165434d8d551a9a 0x14e43ee83c51c5e 0x16842b78625030e))) (q (q (w 0x61e02180010b7a 0x78e35382ef0669 0x12bc12ac0130769 0xf1c36e81e30962) (w 0x1643f085951a4e 0xf1435f85852002 0x3f145c2872b1ed2 0x6435a8043030e)) (q (w 0x42de85a10ade 0x243c56b89728003 0x3cec69881bc8087 0x13cc45141878726) (w 0x23c47cd8e64837b 0x73c105425789e6 0x73c12288748417 0x2dcc0c3426f9136))))) (q (q (q (q (w 0x233c105826f1bd6 0x61e35686b71016 0x61e0c387150415 0x14e407d8f571d11) (w 0x75c4598895109a 0x1c544a888cf039e 0x31dc6f58256851f 0x1ab4467825b04de)) (q (w 0x202c0008187051e 0x1e6c74441878d6e 0x1274323425781f6 0xa344d18b1b0426) (w 0x31b462e86f9023e 0x26c400082310706 0x199c35b880b1392 0x202c0c387ad030e))) (q (q (w 0x30a20c3c6670d6e 0x20e473f887d07aa 0x37ac13789290c22 0x75c105871518ee) (w 0x435681c3039e 0x1aac021420b830e 0x82c35b880b1bbe 0x2712021c1870002)) (q (w 0x13cc41f888301f6 0x6f44fa832b0256 0x82e0e181cf03ae 0x10e00081870086) (w 0x61e41f82571105 0x251212bc3e502b5 0xace279826f8d56 0xa7a177c12b1389)))) (q (q (q (w 0x60c07584210252 0x2bc405e84630126 0xc3c3c880ab057a 0x3ec42380831d12) (w 0x223c45681d70a72 0x27dc48143058ade 0x21ec41b893f080a 0x356c053430f9136)) (q (w 0x20c05e80c50886 0x97405582bd0436 0x1e1441788751116 0x1ab418783311402) (w 0x202c4e48a4107ae 0xc1423f85730a1e 0x10c1fb81c3039e 0x1adc40987e30002))) (q (q (w 0x4045cc430f83ae 0xbbc43a430f861e 0x95a177c87d105e 0x202c4d88bd30106) (w 0xdce1ea89c484af 0x4ac0a78dd3102d 0x3ac41b98839108a 0x15cc28782ef04ae)) (q (w 0x75c40987e308fe 0x95c3568a1c84af 0x41188a4107ae 0x4bc6fc835c84af) (w 0x21f44178875043a 0x3fc07780fb002e 0x73c18281d704ae 0x41fb81c3061e))))))) (q (q (q (q (q (q (w 0x10c35b880b1362 0x36b44c340438566 0x291c1e983d70cfe 0x9843c884911482) (w 0x3ec0418e8904ba 0x2abc4598895109a 0x1c5434b42578bf6 0x225424886530592)) (q (w 0x95c29c88cd1862 0x3b3a12bc5fb0d9a 0x95c1c186ad195a 0x17ec78581c303ae) (w 0x1adc40589b10002 0x95e0e783f70086 0x2802159c9b11801 0x23f429c83058662))) (q (q (w 0x17ac129430f911e 0x21ec44580830662 0x3304481437b905e 0x20dc49f84050bd6) (w 0xf5c1bd83051136 0x11fc2b9850f1482 0x75c35689ff061e 0x40e782570566)) (q (w 0x1adc40987e31016 0x23e212bc3f70086 0x8c450e88eb1c0a 0x26c426489a30d5a) (w 0x3c2c1fb86b71016 0xace12b80430002 0x20e21c6c3731089 0xdca1c9c89d06e6)))) (q (q (q (w 0x211c195853901f6 0xdce489888f115a 0x3fc077821d002d 0x21d441782ef1bb2) (w 0x3be118887d143e 0x16e415e82a110ed 0x840418e8907aa 0x244441c85eb08ae)) (q (w 0x22aa010c0fb113a 0x841958bb5071a 0x3ec52083d307ae 0x11fc2b9850f01de) (w 0xacc0e181d706e6 0x15bc2648257039e 0x1adc40987e30002 0x1ab44ef40218086))) (q (q (w 0x30c4164878c81df 0x96c1478aaf0a72 0x1b3433381d707be 0x10c01081cf0002) (w 0x1e5c40589b11392 0x1d82021c6b7102a 0x8641ae40ff8a72 0x24c07584210252)) (q (w 0x2bc405e846308c2 0x20c74480ab057a 0x3ec2798187107e 0x3fc0de81d70ec2) (w 0x15bc0e780431802 0x1adc40589b10002 0x4010820b0042 0x10e20688888043))))) (q (q (q (q (w 0x185a07fc2111211 0x103c4bf41878236 0xcc402141bd8c1e 0x73c6a2888a8087) (w 0xcc420688748417 0x103212bc89b039e 0x10c47b425b8662 0x435681cf0d56)) (q (w 0x1d3c71a80088087 0x398c105406f80de 0x82e35f87151a5e 0xfec200801d00dd) (w 0x761a483d70e9a 0xc1441b840511f1 0x741bd820b0a72 0x202c40989b10f6e))) (q (q (w 0x73c0eb89ff0d6e 0x8c402186ad04ae 0x151c29f81470002 0x225200ec0210ae2) (w 0x240c198840d039e 0x1514000801d0d5a 0x3a0c481401d8042 0x14e420683931136)) (q (w 0x73c0eb89ff05de 0x8c400e86ad143a 0x151c2a2853f0002 0x96c441401d8042) (w 0x73c279802191e2 0x7600e80010d5a 0x2c1a037c3d71a9d 0x28dc27c420b8232)))) (q (q (q (w 0x96e38a8f7284af 0x14e4083836f04ad 0x73c42b884f01ee 0x1ad426486ad03aa) (w 0x95e00e80010ade 0xa3e35b8aa31015 0x202c4e482570ec9 0x95e0ea801d0d6e)) (q (w 0x1042159c6ab10c9 0x94a177c5ff078a 0x7415943058bfe 0xdb464b8a7886bb) (w 0xd721b9c2d3064a 0x216400083731d1a 0x1fca1aec257003a 0x2ca442f437b81ea))) (q (q (w 0x94c1dc83c500b6 0x21940fa85fb1cde 0x1ab442b83250d56 0x21b412b88590002) (w 0xde44e7438d803a 0x3aa410f831b021a 0x4192838d10ce 0x21cc12b885905a6)) (q (w 0x74356885706ba 0x21c18282b2871b 0x299442f81d7105a 0x3f441594087864a) (w 0x21c433821f0636 0xd74439838d0cce 0x1ab442b832505a6 0x95c00e88590002)))))) (q (q (q (q (q (w 0xc1600e8ff6810f 0x2d7c45e8e4b06f5 0x21441cc8305064a 0x21c2a2854710e6) (w 0x7442c80010d9a 0xc94206401d84ae 0x95e2ff8a54810f 0x72182ce8f1c95)) (q (w 0x13cc5c8401d83aa 0xdee3568fd286bb 0xe36220843d0b29 0x176c4784393894a) (w 0x35542ca43a789e6 0x217c1e28e2e875f 0x3f221eacf0b03ea 0x41ea886509e6))) (q (q (w 0x742e585c10b3e 0x226080808887ab 0x2221efc8cf1015 0x171443640898662) (w 0x3c4412943f990ce 0x1016436833105a2 0xcc41688ead04a5 0x16f420285db10be)) (q (w 0xb544de86a68827 0x105e35f8f6306ce 0x10ce7e484f31451 0x20242e580ef1fed) (w 0x219a077c01d03aa 0x10cc07783d51e16 0x3be0ea801d0002 0x19446d683d319fd)))) (q (q (q (w 0x151429c8c3d04c2 0x3b54356890310f6 0x2e6411f86250b0a 0x73c00e85bd0002) (w 0x222211fc0ef1d6e 0x22420680210baa 0xacc78682e10662 0x73c077823f1e1a)) (q (w 0x8600e800103aa 0x22644185db111d 0x8fe64f84f307f1 0x3ec35683a7061d) (w 0x409427984130112 0x8fc0e785bd06ba 0x400e802103aa 0x40948008412861f))) (q (q (w 0xc3c02c893703ea 0x401081d5047e 0x2f8a010c01d0b7a 0x162187cd31057e) (w 0x409478685951102 0x1f021aec6250b0a 0x3a3c51883a79c96 0xf561928a7b1a62)) (q (w 0x85c10e8c0f0f09 0x2e6a1fccb5f064a 0x7402c84f30d5a 0x4bc814443381de) (w 0x19ea21ac5bd029e 0x3ef475e8f8f0d02 0x11c58585b904a2 0x3a9c814813b00aa))))) (q (q (q (q (w 0xc94169831b1d52 0x365c3c24437843e 0x2d7c192843701ea 0x2d7c754843509f2) (w 0x15bc35a84c90866 0x84077801d0b7a 0x1324077835d0002 0x8400e85bd0002)) (q (w 0xf145e6837a81df 0x16f40008b93193e 0xd760778021003a 0x7402181d5126d) (w 0x28cc7e8404381de 0x13cc0fa805886f7 0xdec50c4433a002 0xfcc02a8ea900b2))) (q (q (w 0x16142358ed50866 0xd740218d9d176a 0x742de802101de 0xaca000c4c90002) (w 0x379c7fd401d89de 0x6446e8021921a 0x2192021c00112ca 0x215442c886715b6)) (q (w 0x1bc46c40ef90be 0x222a037c8e111a6 0x1adc6f0835d838e 0x3bc28f806f1796) (w 0x1adc4058a3f09de 0x10c39182450002 0x300a021cb991186 0x10c275806f8002)))) (q (q (q (w 0xdee277806e8087 0x6446e8fc30041 0x52a010c00112ca 0x24b472444359dc6) (w 0x2a542c1814b092e 0x350c4fb82a70a7e 0x202c3d187491392 0x2cec1ab86b7102a)) (q (w 0x329434e86c10e46 0x2b6475b852b0c4a 0x8402184eb048e 0x350c1538a94886f) (w 0x1adc40a87a30e46 0x110e1eb87808873 0x234c488890910b2 0x1adc40987b70872))) (q (q (w 0x13bc6e783b90296 0x13ac12384371746 0x32941ab869d0d82 0x8429587231676) (w 0x378a010c0430c4a 0x1ea424383bf056a 0x10b43a387bd0f92 0x15342a583ff0802)) (q (w 0x10de00090088087 0x10e600c87150de1 0x13e2229c1071f09 0x202c6c488a70872) (w 0x3fec35a84c90d6e 0x10e621b80010032 0x18941e285f9075d 0x71c44381071806)))))))) (q (q (q (q (q (w 0x1e0a1d7c00110c6 0x71c81044578e76 0x10e42798863075e 0x840008fc3086e) (w 0x10e02189a2875f 0x234444c84351259 0x3bac360869d0e46 0x3b8c45144358a56)) (q (w 0x1b041dc814b0886 0x2b2a21cc52b1dd6 0x3b8c455445b9f52 0x3fdc22d814b0872) (w 0x1a743608425086a 0x26cc7758ad90d36 0x27243db8b990c4a 0x205440588130e92))) (q (q (w 0xebc29584ef0d6e 0x741d74435848e 0x82439e8c3288ef 0x6f40f283bd08b2) (w 0x6f621683dd170e 0x6f40f2c1c71111 0x1b44f78443180e 0x20543bf83ab07ae)) (q (w 0x202c4e48a3f1362 0x82635b88130f6e 0x11dc28f88b904de 0x1c8c1228001173e) (w 0xef612383af086a 0x3d1c32b82910d29 0x226466a8d311d1e 0x3b8c42843dd94f6)))) (q (q (q (w 0x116421c835c88b3 0xf3c0a5848d07ba 0x1a743608dcf084a 0x18944d98eeb1746) (w 0x204c4e487b7077a 0x91427786b71016 0x14ac0108247086a 0xebc27583af0e46)) (q (w 0xebe51f8a2e8043 0x221a1dec3d7179d 0x385c51683dd836e 0x443183bd121a) (w 0xb8435b880b147e 0xef40a384f8877b 0x250c39586ef086e 0x13244b2801911ba))) (q (q (w 0x1ad40108b850002 0x10d631f8a2e877b 0x18fc1d7443991d2 0x116635b880b075f) (w 0x18f443989e51a6d 0x217c0778c451e2e 0x38b2077c86510da 0x8243a181bb0d56)) (q (w 0x28fc077826f0413 0x2e7c27786b71016 0x2e140008b99048a 0x3be1de852b0042) (w 0x338a23bc4ef1fed 0x1b346a78e8b022a 0x28fc47184391016 0x266a23dc3d71016))))) (q (q (q (w 0x244c456886b0086 0x37d2021c3d711fa 0x8f470a820f03ce 0x10c15b84590b5e) (w 0x110c60381bb085a 0x1d4c1d5874300da 0x1b341eb89ef08f6 0x20543bf85890002)) (q (w 0x204c3db880b1362 0x11dc35b8811100a 0x845c283bd01de 0x13bc42a42ab8556) (w 0x11de277886c88b3 0x6dc387855b10a1 0x19bc1d4863d06f2 0x30644fc861906ae))) (w 0x14ac277884f10e6 0x201440a87a3048a 0x243c2b71022 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139096341880919),(2,170982581846071),(3,991299),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,9445872499601592754263),(13,990907379897245849),(14,125359426052120),(15,10920940892388331790341),(16,9335137995262341881943),(18,130868728892618215167950853),(25,936857034120347781),(31,10847144912193109417993),(33,77354553196567658532766497108488124922418207831849163014066560734397301243912),(37,963883583378350217),(41,8560329705973257265287),(44,1139537711398584407),(46,10330568516986596392967),(51,89464347790445215033270289),(52,9150485859658302169097),(55,1139536065083678807),(56,92369178075176),(67,1139511323186765981),(68,8855337961076086874140),(71,900812294652559497),(72,131953274978448),(89,1139532766213562525),(108,1491011),(109,116010960257179),(112,76470314042282625911210012),(113,76473081297118850762317849),(115,1139537711398125655),(116,5679758047641222033877368202919940),(117,8191345248066774179987),(119,5192923325716353274900676959068247),(123,1148557008502694045),(127,69218382685811455291883574),(135,1396149973036507155),(137,170427993546777),(139,9187518997881305768086),(147,689133764974657566),(152,125357748363336),(164,99136086532888357612363801),(165,125908712800453),(167,1040432130579177619),(174,9187550532977523703905),(175,11596174124245554895049119026634272743867468112336104183961266309470322706),(182,42540427911503047814773085157563809913),(183,5071142200200959281524266887250066),(192,564567156213756615689453674644),(195,14647106643980540108804),(206,67405731727066671241920652),(220,86871888756833),(222,157163664658192162899550261032199100291072617571198129301178433544),(224,77077544414117043620905126),(230,702645114417979416),(237,1148554809748234424),(238,1085494517078286505),(241,619039238984782303666764161189),(242,125354795368473),(244,42208120929869843000247819157949980709),(260,2821357365277853326171852083307171412632215577),(261,12618036865012607672345),(264,1031424932129874068),(265,10847144907794660253702),(266,10847144912193109417990),(282,12618144956902162227225),(287,1080990362527146008),(289,833265998501306502),(290,140754468380829),(291,1035937876733272169),(297,76473118411300978417803400),(298,8043730788922128744580),(299,1031448572972048548),(300,4848070369274782622717381442863238),(301,77078356138423477672861853),(305,12483674284),(307,89464532510089730620424200),(311,125357748330568),(321,1067474069576982676),(325,13503521126143398363185),(327,4464580491881843449881),(330,72543223797123918272233608),(335,67103500272163014149587092),(340,8053768216),(341,5192923325715320167160556676767831),(342,1842034377115516977),(344,4416048466056957611287766147088211074752135209),(345,125354527105048),(349,38387564200843729929641992),(354,14094456496581216231496),(358,9372026958370261155984),(359,1080987069898621072),(360,1031423831812808851),(364,189338179076926421243410093487280147644418575907913878),(375,8449545644995675234440),(386,6789226072426266484871),(391,5192923329041046992433678455840937),(392,172883549261437837569455026645606103982100),(393,75264413966151874183225470),(396,616563963369094323334083297414),(398,3854113441943198152676959230550089),(410,1031445275041407124),(414,631425893117043758420573011996),(420,548888),(424,100067639189659),(425,1153061707239088283),(428,8523220018653901873287),(430,126454307012633),(436,61147063951931678592195082896741515327),(441,9408978992213727289513),(442,1135011022027194523),(445,1139536060318949463),(447,1819512527802261548),(453,1396185707164459033),(454,1044961022799651021),(457,594281345004146902877802709192),(462,34896172977227628620782222986861373019229797736510),(464,9371774752393350267028),(467,4624859862464849272964113027334244),(469,66525352976425),(470,1044961022799282325),(471,124826276857169123924959305),(472,108311694327940),(473,109411205955716),(474,116008275722372),(475,124804368744580),(477,7674561686727914750087),(478,76473044601815480662958167),(479,1459221259950268420),(480,990907380501389460),(483,8560320698774204096645),(488,1026932878649892996),(490,348491185451032966186615288865087837732964),(492,5192923326018621713375473496744086),(493,6789090952341408063623),(494,123155772080159),(495,207263780757535),(498,188026622558295),(501,8191322758109539254407),(504,1035945575865450695),(505,963883583378350214),(506,1035945575462789254),(508,76472970630181155809583204),(514,5132043911068876561469307408482328),(517,900803498021822473),(518,139100570427549),(519,13208364209366677250121),(521,42041703712039831843652078579980509208),(522,9408654724793481027741),(523,347130055963089089278365805808703210094761),(524,15053020595190753755202),(526,112709740839044),(528,113809252466820),(530,210015244443679),(531,120406322233476),(532,8523251547150365327510),(537,9335092958718527348823),(538,108203546837467972772749385),(539,1139533863107633239),(540,7261731562426308841358840346255400),(541,129661463572743782413180940),(545,812120101642940573180854870041),(546,1153060606586691772),(553,1008905832333312025),(554,188022327484495),(555,262463237855234218179547938820),(556,123706332741656),(557,4787215711312213245700122248380584),(558,15237582624165011775561),(559,33249297426092078395867158),(571,131956495745048),(573,513187851020477329540050624276784941957145),(579,62645062224688363972265050567367532568),(596,1148557009912176828),(597,77380587629366377950445736),(602,188029844250711),(610,584376917884796147473245946020),(618,423386198426705951),(619,89464347903039054343880729),(621,122608969900183),(627,1148554810352263394),(628,72544293960510362747117716),(635,1153058409375260853),(638,9408915964911775596741),(646,9408852908469007302810),(652,262472305979671133941301526556),(653,76473782543651417588211860),(654,1148557008704381087),(663,8560113501852780404871),(694,42540427933789595410130326321989599390),(700,990895282786115731),(707,15436906723),(727,89464679944432381115809817),(735,13208440776058035019846),(737,8191286701271551254663),(744,1121526065091354845),(745,76473413554700908003303569),(762,69823804916390844010201257),(769,1153058409308160169),(770,138003474841748),(774,307042076661112988414421516325),(777,1148557009912447198),(778,846777897163571333),(782,37272551695187691657453164375678201947836954255426),(784,1033125766064871907334),(794,1135039063399366828),(795,1080994217999302828),(796,1135039063399170220),(797,1135037413527748780),(804,846826251026898296333595844695),(816,1080995317645164718),(817,1144046262788145326),(818,1144045712428351662),(820,139653010145305),(821,139654687866905),(826,9408979020804653916343),(828,1540300897656692758),(834,8117450179332826775684),(869,1144052860663316666),(888,1144014922814054553),(894,8264988121267895533622),(909,572010484828921878),(919,1463706163987136516),(920,51510160965159272984061864052852621352),(921,33618195383758859511485768336414239308130097111057),(922,1044961022799282309),(923,1787965337157812228),(924,633901471333153050184327233708),(925,1823994134176776196),(926,1842008532686258180),(927,7748447747163028619411),(928,1724948482781536326),(929,31435871731112846156963865),(930,828762948898160788),(931,14499618272979467206722),(933,1139531116677685405),(936,572010484828921881),(937,1657456612388724777),(938,3350805),(940,3350807),(943,103367843513964111937658905),(945,3547417),(947,3547421),(948,3350817),(949,3186983),(951,76473450448213247295209593),(953,3350823),(955,9408979025202968649887),(956,3449129),(957,99136086640974748803276808),(958,123157382332441),(959,3547433),(962,9334881263145949929620),(963,14794766178158820032578),(965,123625283020393905364606980),(967,163281637924886),(968,7674633757517367353480),(971,3547447),(974,571990141716267030),(975,2695489),(977,3547457),(980,3252549),(983,314470926228392185669124931588),(985,314470925933311835585707646984),(986,3481929),(987,3514697),(988,14942340130748496445506),(990,14610298737421724516418),(991,76473708702606087356129432),(993,900800198816596040),(994,1134987379439861884),(995,631419243840446821343193063596),(997,1148531716178305178),(998,1144000075715584025),(1000,3514711),(1002,1080944183911415920),(1005,963850593599782998),(1008,9335097462319832735945),(1009,3514721),(1010,1035908187637710950),(1011,255046176679795866753950859272),(1012,197370860912734),(1013,3481959),(1017,684627416702812184),(1018,307042076661112988414421516332),(1020,4827783005190447967763901656973446),(1021,1008886589873487968),(1026,3481969),(1027,569509848836932697064733999257),(1030,3449209),(1031,71937838568131166416920721),(1036,68009752131199995640766599),(1038,1116972980930379896),(1040,314470926191642825358326612016),(1053,77077913146324987896111249),(1054,68915560935102388437680265),(1065,1148554810352263352),(1069,138554573168781),(1070,1117012568181407864),(1077,1148557008301383839),(1083,42207532655818064223487422192606650504),(1087,1139547611097530552),(1094,1819524075560099884),(1099,9335137996365679403184),(1103,846777347407683732),(1104,711649014467035166),(1114,12101681162682389569604),(1115,1121500773102297223),(1116,126459139006566),(1117,170430141227039),(1119,631418941572030871145016451222),(1120,40047699464041621140919992578110488745),(1121,1035953269896061033),(1122,13577366650332836864017),(1124,125354929758238),(1125,596759340149382546285063635079),(1127,227054990057503),(1130,8301958157414907936913),(1131,3800421132488084480022),(1142,1144046262788145329),(1143,572008833883758614),(1149,633894820027031418338370387996),(1154,70126220762173494038659208),(1155,69824827285535),(1166,84628017435285879810891796),(1167,9408961000907847622825),(1168,77380144857964065217847501),(1170,1148541615004549255),(1171,1148557009174143198),(1172,1153061709319733421),(1175,9408924968812025708689),(1177,9408668240540568223894),(1181,1153058409375260841),(1182,137454121869490),(1196,981902380337037398),(1204,8412539555860442243225),(1210,139654620758117),(1220,8781695141206178586759),(1222,440756830163169145189180882972),(1224,1860056472676524126),(1225,42374274434313760621544246199146750100),(1233,1540287703718486089),(1234,828761848849604741),(1235,855785096552554646),(1236,6936804533563372576901),(1237,77380661434357069821485239),(1238,779213455781740692),(1239,42207877481547381159018756632776679560),(1240,3383639),(1241,9335137994716412084412),(1242,9335097462319832735908),(1244,1071984270166614182),(1245,1720444884228038718),(1247,66498963570875804693971084),(1248,188574767759422),(1249,8560320698774472663204),(1250,6789163011584847675537),(1252,3383679),(1253,6936791010669057171596),(1254,1860034478551121945),(1256,1035913686403563617),(1257,1148557009912430812),(1258,711652309847171095),(1259,136349710483528),(1260,10268639304),(1261,8053653528),(1262,8560118009301034123397),(1264,1148557009375428796),(1265,34155954870293305429254217),(1266,9408979012007419617453),(1268,31133566520765789206003734),(1269,9408668240539762811030),(1270,9408668240540568117398),(1271,12618036865012607426579),(1272,8560329705973257527465),(1275,210015244501047),(1276,1148557008301686972),(1277,8486529217774857560160),(1278,7674768858908179153032),(1279,84122639171612),(1281,9445872513899069612189),(1282,13614192579538177277990),(1283,1080989263015059497),(1284,1143998427991883828),(1285,262470492037476332793191841836),(1286,77078356138427326098120900),(1287,7932928714643804070023),(1288,846777897163399315),(1289,103366442524819),(1290,109413554888838),(1291,77076068480927015890034836),(1293,9445872513898734067869),(1296,105015844151461),(1297,7268863929193220677766),(1299,1080967826297438376),(1300,8486529178192438960152),(1301,8781695141206178586793),(1302,1139511323186667673),(1304,7010591510958125162646),(1305,140200551833772),(1306,120959433859220),(1308,1148557009912398008),(1309,1153058409375244457),(1310,3088705),(1311,3383655),(1312,207264250781766),(1313,9335052421375286984858),(1314,8191340744467146784910),(1316,125354527137816),(1317,1121498015665127448),(1318,138548666081304),(1319,170432825581606),(1320,77380587629366378084737121),(1321,628941247698974383220349649038),(1322,1044961022799585444),(1323,139100905914525),(1324,76774980719650129266786446),(1325,125354526547992),(1326,86871619936280),(1327,38387195238940657773371433),(1328,3449175),(1329,69824827088921),(1330,4685981958111276752969),(1331,6789226077373397647508),(1332,10330568524683177787400),(1333,3449161),(1334,1153061709319880926),(1335,572008833883758630),(1337,8449437548707872874653),(1338,3481897),(1339,1126024165750956215),(1340,139100905971886),(1341,9445872508950931742893),(1342,2810167),(1343,810742502202318997),(1344,31435539689723368883929156),(1345,3800421132487614603286),(1346,136900472274968),(1347,75262642718388286111776792),(1348,69825297047590),(1349,1139534965237235890),(1350,9445818464106941382829),(1351,140204578291884),(1352,423386197419933718),(1353,136903023714438),(1355,257515709381291302889053274120),(1356,34155733401264832295256072),(1357,9408839379524156366998),(1359,828761849185247365),(1360,846777897297813668),(1362,138004615635100),(1363,9408965508355497320607),(1364,1040433780048076967),(1366,1121496924677243028),(1367,1148557009375502556),(1368,103915996954781),(1369,76472970819332340091953300),(1370,75566055071195379098968221),(1371,9408830389920510238877),(1372,1121499673590669445),(1373,7379454324941129851014),(1374,828761849185280148),(1375,1148518522441425049),(1376,67404108413587084887031944),(1377,74959046177398833338679416),(1378,1121499673590669476),(1379,1121500773102297238),(1380,9335097462319832473764),(1382,77380661420846272550281435),(1383,1148548761561579679),(1384,7674638264415529607304),(1385,1153061709319880894),(1389,108202661339699891323461673),(1390,7674638263315883761806),(1391,8892267487367984693388),(1392,138553766936629),(1393,9371909852130196578344),(1394,137454121574547),(1395,6567757048903082606739),(1396,100615985537171),(1398,1148548761762881695),(1399,1080949675764555804),(1400,4868332964281059952613237246247048),(1401,7674534665130284777605),(1402,594278926303840326245927731336),(1404,9445881516149314019487),(1405,8117553784115361456276),(1406,7010478906672111837326),(1407,124258908332187),(1408,6494042135699504857224),(1409,7674552683927042113669),(1411,1540287703248609302),(1412,76169374120719644240347284),(1413,139650795937950),(1414,138555176681568),(1415,138555176222816),(1416,1121523316177813670),(1417,963857191877664901),(1418,8117414164280441471121),(1419,8892339564757392293904),(1420,1135012122142802076),(1421,1540300897388191817),(1422,900799093062967305),(1423,9445881521098324426911),(1424,9335097462319832539309),(1425,896317493198864519),(1426,1144046262788087982),(1427,34156213174255431560249392),(1429,8781695141208258961583),(1430,38387564205347329960124464),(1431,828761849185206425),(1432,846777897163571353),(1433,9334881263145278742681),(1434,8523251547150365376687),(1435,1148557009039925468),(1436,136904230830152),(1437,1153060608667295932),(1438,846777897163235461),(1439,76472675441738631336927380),(1440,8117513258868225253510),(1441,9445872513900143747260),(1443,1044962122310688903),(1444,1071983720276738214),(1445,1153061708313157822),(1446,1022420481855627428),(1447,1022418282630906004),(1451,8523224525002509566087),(1452,67102135271649454511538321),(1453,8449437547608159715461),(1454,1076461478293684399),(1455,100617462030469),(1456,828762948898250902),(1457,1724930340168450070),(1458,111225861386506744800010288),(1460,732933046185504256289761730596),(1461,8191183131675536384150),(1463,9408668240540769550486),(1464,8117414159882394960005),(1466,77380661434328480975610037),(1467,792725353370058887),(1468,138555109965949),(1469,8523413689382341042342),(1470,8892375604550803497161),(1471,1071984270167023814),(1472,77078245372382394145038486),(1473,1135017067729715261),(1474,1080973873006977129),(1476,77380587570812985120686244),(1477,990895282651799685),(1478,1720444882482872351),(1479,125355601207437),(1480,1080989268317249641),(1481,1080990369707925609),(1482,16913301625),(1483,125356406153316),(1484,15302295673),(1486,1153060608666992797),(1488,455617249381100916695742120071),(1490,860283745827127432),(1491,77380661420845722727334094),(1492,633900261816956547207403921528),(1493,564567155771016743521914953876),(1494,9445872502354197463197),(1495,13577880060690827116592),(1496,76472675504795624666333293),(1498,1040457421293019305),(1500,77380587638373577205186729),(1501,7932901679850289528979),(1502,4464580466589988847624),(1504,77078171589914098054824056),(1505,9445872497403442348204),(1506,1026918033095172228),(1507,108313439338637),(1508,139653278580857),(1509,125356540370998),(1512,1121496924677243037),(1514,125358687854678),(1515,9445881522749269713084),(1516,9408884439712303276198),(1517,1148557009912430780),(1518,6383334645262242160775),(1519,9408965504507206557855),(1520,1080994217999245484),(1522,31435871731111196889522201),(1523,68916889231292180689494173),(1524,136354743689336),(1525,74960337607122626161082516),(1526,1148557009375576286),(1527,77380661434346622716108958),(1528,1148557009375445182),(1529,9298163434072474353694),(1530,77380661380308928101482672),(1531,950360688592978068),(1532,9445746397716005118097),(1535,28455149672),(1537,125359358943328),(1538,120960709066900),(1539,99135754491495030974652441),(1540,108312969494662),(1541,99135754568056224505602065),(1542,1117010368755073121),(1544,1139533865859792992),(1545,631425591586668718407550746814),(1546,89464348029139843910148101),(1547,9297974246605583335548),(1548,140204713017569),(1549,8523251546600273789063),(1550,990910128676315293),(1553,7932955736241568268447),(1554,1540300897387995167),(1555,136354744500320),(1557,70124486754712069675851909),(1558,66800715437450194964250757),(1559,8892262985418564313228),(1562,76473708490929757775700120),(1563,8892375605650314944687),(1564,1148557009375109293),(1565,1148548762098712766),(1566,9335115471767049961629),(1567,227053312335894),(1568,1139547059999326328),(1571,8892262976071775912072),(1573,9408979020803177095327),(1574,75264044833085625088704680),(1575,138553498476640),(1576,75264524642103917297320087),(1577,9445881505703953555615),(1578,12101960436988187844616),(1579,7010555477762455486575),(1581,170432825581590),(1582,207262103035942),(1583,9408965499558397796542),(1584,8855446076609772716231),(1585,1130504673687797908),(1586,99515802632220),(1587,564557484106178380711255556244),(1588,8892267488467496321164),(1589,126459139039334),(1591,70126220951332925597876358),(1592,138552827387990),(1593,1144052860663341242),(1594,8117490733720443977873),(1595,1153061709319905485),(1596,7674638264415529607308),(1597,8892267488468435869836),(1598,9445881521099196719263),(1599,9445881521099398045855),(1600,77078356174455570743861416),(1601,8523224525002509770911),(1602,828761849185288349),(1603,6493970066010503446663),(1605,1144046262788169902),(1606,8412548563055132721192),(1607,12101960372664677203976),(1608,12102005474083973177412),(1609,10604445793),(1610,936845489248256133),(1612,9445818456959444689053),(1613,9408961004756541432034),(1614,981886983952621719),(1615,1080990367828877417),(1616,8744788136213368578196),(1617,62871669684270893469147278),(1619,9445872513900143747292),(1620,6641530511650326749316),(1621,1044961018638082117),(1623,59848285192545700758487175),(1625,72846230123373860933148820),(1626,68915560935102388437680260),(1627,7674638263315883761800),(1628,626473226191728016115015000223),(1629,120960977502356),(1631,8892375604550803300525),(1633,1153058409979633848),(1634,1085497268072390820),(1635,1153058409979617464),(1636,1148554810352246968),(1637,6789108968389319204997),(1639,1121526065091354820),(1640,6457112614357020278920),(1641,450660955346230907172350394502),(1642,6752265023136403062824),(1643,1139547611097505976),(1644,69520245219352135872135336),(1645,1121527164602982497),(1646,1153058409308528824),(1647,77380661294714143680905388),(1648,314470925933311835585707712529),(1649,227054990180374),(1650,1035925232349929606),(1651,31435871731116695655464968),(1652,8449437547608159789189),(1653,1720444884026613847),(1654,1540278906014588953),(1655,206716307120201),(1656,2576128491667288936085707345477676),(1657,1126026915805282482),(1658,981897982155882520),(1660,115461677083684206663426110),(1661,1148557009174118590),(1662,1139547611097522360),(1664,4685936918815998140441),(1665,1153045214564843677),(1666,9445881516150320775343),(1667,1080990367829262441),(1668,9445881505701805940886),(1669,8523224525002509721750),(1671,227059285286982),(1672,1148557009375060127),(1673,99516138307731),(1674,1013429776952729733),(1675,77380144857966262831538351),(1676,4464580488032411901977),(1677,9445818456959444811921),(1678,9335137992517187502225),(1679,45943830283361617287807000),(1680,981889732597473426),(1681,9408924968811890991249),(1682,1085494518957596873),(1684,8707908164913420738729),(1685,8301967182757513912470),(1686,8449455562006065258644),(1687,9445881521099398504670),(1688,9445872508950931742894),(1689,3800421132487614603289),(1690,27649843304),(1691,9445881522748464226476),(1692,544759511306613043529272934533),(1693,13909313446075121041416),(1694,9445881514501254799550),(1695,9445881516150522241214),(1696,1040457421158686884),(1697,1441221703773904944),(1698,1153060609606402205),(1699,1860034479021023257),(1700,9445881514501254660255),(1702,1139548160517439645),(1703,1697904892972556313),(1704,9408663734191356371094),(1705,1153061706366836926),(1706,124809335308436),(1707,16710811672),(1708,9445872513898734149806),(1710,72846488539946319787458735),(1711,9445881516149313994911),(1712,8523395679382683246727),(1713,123707272921142),(1714,1612420065218322502),(1715,13577312605488242360361),(1716,9335137996365948010660),(1717,71637304344289428509073540),(1718,9408970018003512787175),(1719,77380661416341023722627262),(1720,1396185709312139289),(1721,13577312605488242302993),(1722,8781695141208057700527),(1723,8449626711987856973988),(1724,1720444883154165815),(1725,131957436235919),(1726,1135039063399170237),(1727,1540300898059345942),(1729,210015244632119),(1730,887310293809905828),(1731,8892253978219175354504),(1732,227057674674207),(1733,85772108308504),(1734,136905304703000),(1735,1153045214564941905),(1736,1153045214429700177),(1737,819740900598399001),(1738,9150292209824074612856),(1741,71939646596753318401589398),(1743,111225344864159682557190192),(1744,1008926177124515936),(1745,125354795368545),(1748,9408852910117267636248),(1749,1153060608667254963),(1751,824258249356419222),(1752,846777347407683748),(1753,8560329705974398263431),(1754,119687567288493311217205314),(1755,1031424932129742981),(1756,9408965508355497320620),(1757,990907379897245829),(1758,1148550411634647206),(1759,89464348029142593159110664),(1760,77077913403056559163367583),(1761,1071984270166999175),(1762,589329282504680839952236593287),(1764,5132063716900431733985938865586324),(1766,99135754595085519656919108),(1768,1071984270166999111),(1769,6789163013784072274053),(1770,69217054412140212074381445),(1771,1062975421308764293),(1773,855785096552554662),(1774,69823804974946434722029711),(1775,1860043277261791305),(1776,1697926885419704361),(1778,89464347903039054343864345),(1779,4686017987458655248425),(1780,1652879341253935148),(1782,106390158108042179981795401),(1783,1661884893657489481),(1784,4685896380920115945497),(1785,572008835561480217),(1786,30225949706249592599789572),(1787,210015244632123),(1789,99135754491495030840434713),(1790,1441214007326769193),(1791,15089828501747556081668),(1792,855784546662424726),(1793,572023680109625406),(1796,10920981455571303841800),(1797,9408979012007419617437),(1799,7010605008561659625614),(1800,945879886450987568304639893526),(1801,13577312604388730732561),(1802,54406311020664021645164574),(1803,67704494910301063121977368),(1804,6752323575429251383431),(1806,8560329705973257527431),(1807,115461676867485035196833886),(1808,9297992278594801811480),(1809,77078355872688551347273756),(1810,824258248752439446),(1812,59847953106111429574983815),(1813,1148550411634647238),(1815,9335137994714801275044),(1816,1085469776657350801),(1817,1035923583082487951),(1819,99135754523020228232028167),(1821,9445872508950931685533),(1822,1085497268072390852),(1823,1396163717401862163),(1824,556753465871342752221904209435695251767302),(1825,42041926823505998320409206280252891284),(1826,9297875169613139968124),(1829,7010591510957722427527),(1830,54709649410832983379918876),(1832,13577312604388730732585),(1836,1135026966690889852),(1838,77078356079875580388155545),(1839,7748333607848509722282904150597726),(1840,111225344864159681416372293),(1842,77078356138423477673042079),(1843,140200551743647),(1844,8818584112558756847766),(1845,59243416400319521383055493),(1847,9335137994714465509540),(1850,1139511872942481555),(1853,1040457421158785193),(1854,83572547641368),(1856,6494042131301458346120),(1858,132503634845865),(1859,783720903834050715),(1860,76472675441731484377055377),(1862,1031427681043259561),(1863,105015642783903),(1864,999886538518151231),(1866,5132011720999380514724000937722004),(1867,981897982155915292),(1868,77380587552798587014054061),(1869,70125372315538792245166215),(1870,9445872513898734067886),(1871,6678405983748827086872),(1872,12102005421855090442248),(1873,9408848406517640323168),(1876,1040432131384615062),(1879,9445818456959444811983),(1881,55617081744409742328144007),(1882,8264965591174996852832),(1884,76471605571119701638324383),(1885,6789226074075533926550),(1891,67102135280663800726134934),(1892,13577375657532561621039),(1894,9150409306713055330424),(1896,72544367756494956485927066),(1897,4706048928651060985213798170566822),(1898,9335097462319832473769),(1899,9150301217023463555192),(1900,8892375605650314879142),(1901,9150598491985956544632),(1902,9150598490336890331256),(1904,9150598493085333971064),(1907,77078356133923176916418719),(1908,9408956492908697215096),(1909,9335178533710396661980),(1913,9297920205609078169724),(1914,623994323909329235073576566948),(1915,6789217066326187810969),(1917,6936804533563708219540),(1918,6789217066326523355284),(1921,5050894465311299326956853083291785),(1922,1013431426018943123),(1923,74962182511230070920511590),(1924,1148555357825917087),(1925,9335137994713458876569),(1926,9335137995816191828137),(1927,72846340961487380228178089),(1929,7464501208145847891185961022586928),(1931,108203546837467422882717769),(1932,136349106503705),(1933,74959267587872811111186552),(1934,616563963369094323335022846103),(1935,9408911456360654536863),(1936,636378257774015576790543966358),(1937,7342632904285098229892),(1938,77682892871240829436764310),(1939,76171182140351089174880404),(1940,4685981958111478079561),(1941,6752310067929776644246),(1942,8560226109437797523465),(1943,6789226075724599992467),(1944,8117553768172308562060),(1945,77078171661973341225738360),(1946,5132068674705365723200650558799992),(1951,77380439942792452984569952),(1952,136354475212825),(1953,591805162288193768964094099480),(1954,963883583378350223),(1955,1130507972356915350),(1959,123705527697436),(1960,1121523316176773159),(1961,70125335395027397794472072),(1962,1085494517682479270),(1964,851279296895164548),(1965,837764099362381959),(1966,626473226597592430477972045996),(1967,8412724196295184293984),(1969,77077581330138582339649705),(1970,8412471985919958523928),(1972,8855473075661977755750),(1975,8191210140077751648279),(1976,77380587593332631719747760),(1980,8892267488468435869832),(1982,9445818463007429484711),(1984,9408979020801432281245),(1986,123155772080153),(1987,810742502202318983),(1990,38387195238940657974698025),(1992,1139540463332327612),(2002,8523220018653901873302),(2003,136350046027801),(2006,9408884439714383716527),(2007,111225861422538290866479152),(2008,633902378470208089879018397877),(2009,8191340761509711290518),(2010,10470228065),(2011,9187519006128850985095),(2012,42540468493656437207782447438632296568),(2013,1148554809681158351),(2016,1026930677478531177),(2017,8486511172590022500448),(2018,1080956277666685031),(2019,8855446054064213532768),(2020,1035953272043544681),(2021,139648446742553),(2022,65894058146376852752597022),(2023,124809201172684),(2027,136354743648309),(2028,136354744139896),(2029,139653077254264),(2031,125359358738485),(2036,136904499265589),(2042,1040433780786299047),(2044,557121078272726585324201902213),(2045,1157564208629399648),(2046,8191286718314182787217),(2047,8301967182756440096913),(2048,127008962584740),(2050,1139536614974398628),(2052,123157382897760),(2055,105015844151468),(2056,123157516566553),(2057,123155906297881),(2060,1026935627428962436),(2062,136349911810073),(2065,15495837029652341907482),(2066,1044962122512277637),(2068,70126220757662196286144644),(2069,574474000741979680196294533256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc5328d911acd 0x14ac22c8477090e 0x116635b8811100a 0x3ebc11e8ceb0c19) (w 0x38415b84790c7e 0x6ec21681c7111e 0x1d0c0368443180e 0x201422c847b0756)) (q (w 0x20443bf89c90f6e 0x1adc40a880b1026 0x162400086cd07ae 0x71c42f4459848a) (w 0x91422c888309de 0x845c280ef0556 0x16fc47440ef877a 0x301a155c8e311be))) (q (q (w 0x27bc0368443037a 0x244c456896910da 0x25dc4cd8adb1b12 0x27244d888150efe) (w 0xaac1d588130f6e 0xf5c35b880b147e 0x8240f4823c837b 0x25f4277887300da)) (q (w 0x20543bf80010d6a 0xaac5cc81bd056e 0x2e1435b880b147e 0xef4077871707ae) (w 0x379443241e98042 0x10c43fa84ef04d2 0x11747d78d6719d6 0xadc0f4863f1e2e)))) (q (q (q (w 0x201415583ab037a 0x20443bf8a3f1392 0xf5c35b88151016 0x1c5c0108b850d9a) (w 0x9bc5cc83bd01de 0x28fc21c88e2837b 0x83c0118df483d3 0x301c2d7823d08fa)) (q (w 0xf5c4f7806d0886 0x82427788728413 0x1dfc2c4899b056e 0x1edc40589b1102a) (w 0x9be1d586b71026 0xed45b4813b16b1 0x9ec01881df0aee 0x15e40c98beb098e))) (q (q (w 0x71c447836f020e 0x1b422183b90086 0x22b44898477028e 0x162429580010d6a) (w 0x1edc4d888150efe 0x36241d587531026 0x20140f4826f1bc2 0x1adc38b880b1022)) (q (w 0x5fc0ec4043970a 0x48428b80cb019a 0x1da43ec826b04da 0x10643c387f50eb2) (w 0x33ac6b38431041e 0x8246b98ce30b52 0xadc22e863f1f5e 0x9bc6c48de10086))))) (q (q (q (q (w 0x20140f487530756 0x26c451f89c90f6e 0x204c408877f0ece 0xf5c35b88151016) (w 0x1c5c5c280010d9a 0x2e411e40438b12 0x1fd43e48269090a 0x359c21884550e8e)) (q (w 0x27244028ceb1f5e 0x202c408877f1362 0x18fc15b86b7102a 0x246c4a5894912a2) (w 0x6f42c4804311b2 0x436680ef0e2e 0x10e1de8021170a 0x156c45540b99172))) (q (q (w 0x219c23a81bb0b06 0x1c5c30c84ef1ca2 0x219a065c52b1832 0xef402180cd89de) (w 0x18641dc8b8881df 0x37ea090ce511bf6 0xf920bfce511956 0xdf41c2832119e2)) (q (w 0x152c70f41bd86f2 0x4446ff815f0832 0xd7c1718151021a 0x35c448881bd0752) (w 0xd0447c81e703c2 0xadc596897f1256 0x57e470806d028e 0x11f40af8c3506b9)))) (q (q (q (w 0x8f410281df02fe 0x51c0368a630b5e 0x2e4065898701de 0x26c44e487b7100a) (w 0x1e8c3cb87630efe 0x202c4098811101a 0x251c15b86b7102a 0x14ac02188e11302)) (q (w 0x1ad45c28609077a 0x2372021c0210002 0x2e6021800109d6 0x10c065c4f310c5) (w 0x12bc55b40ef8002 0x16c23a8e9a82bf 0xed411e8e511b42 0x186431784b1095e))) (q (q (w 0xcd40ef81fd0b1e 0xdbc0838c350dd6 0x1ab447a81c7110e 0x1ad415b872b0d7e) (w 0x51c000896b0032 0x204440288150efe 0x5fe1e28fc50d6e 0x1bc0bf85391f09)) (q (w 0x84021800101de 0x282443940218172 0x3be09d83228173 0x8602184eb0041) (w 0x10c01084eb12c9 0x7403740218002 0x10e6718d34803b 0x2e64391876f02d9)))))) (q (q (q (q (q (w 0x5fe08487f282db 0x353a0dec4eb1f91 0x1e5c08c83831c22 0x76640589c9102a) (w 0x1fec51880f50f09 0xc945af8e4b1d6a 0x7a61ca8eb883cf 0x5b403741e783ce)) (q (w 0x2d7c1ea416d8042 0x1aac454890f172e 0x1c8c0b68a6303b2 0x8435b806f0a56) (w 0x6f44fd416d803a 0x3820b6c00102da 0x8260dd81bd838e 0x1ab447b824503c9))) (q (q (w 0x1aac4b1897d0e2e 0x223a134c01d0002 0x23f4043826b838e 0xe9c190426d9226) (w 0x32345af83f903d2 0x22a448786ad11ee 0x9a453181d90d56 0x740b68b930d6e)) (q (w 0x3baa0b6c0210462 0x1fea0f4c52b1772 0x1c8c0f44269879e 0x7a4065894283d3) (w 0x3aca065c23f0b96 0xf3c38887fb052e 0x30446d084c70ac2 0x25c211fc39b1e12)))) (q (q (q (w 0x6dc453823f086a 0x1a9435b880b147e 0xbf43c288870d3e 0x25ac5a79005081a) (w 0x7d408083311286 0x23d416884f31e16 0x5b406586ad10c6 0x13bc11fc0010042)) (q (w 0x18f46c7866c84df 0x21441cd855b0e1e 0x33bc4088805036e 0x279430c8bc310da) (w 0x21cc68f8c190e2e 0x215c29580010d9a 0x1adc40583af0557 0x9bc275885f10da))) (q (q (w 0x32c356823f03d2 0x32e0b680210002 0x3a3211fc3d71a31 0x41c6aa426f86e6) (w 0x95c0e388870a72 0x243411f8943078a 0x1ab447a81f504de 0x79c486423f8002)) (q (w 0x298c0ec81e7914e 0x1ab447a823f12e2 0x402211fc0010d6e 0x250c1e28e6f03ea) (w 0x8fc2e285cb12d6 0x13ac64f423f8002 0x82e4d8820a84af 0x2462137c115160d))))) (q (q (q (q (w 0x71c07080871c46 0x1b34105826f1c2a 0x1adc40589b10002 0x2544705888281c3) (w 0x14ac0e384eb11e2 0x23c2070c23f01c2 0xbba07fc4eb01fe 0x9be4788837093e)) (q (w 0x74413781071e9d 0x71c0a883d300b6 0x2642137c0df19c6 0x3fc13785a30996) (w 0x764136863f075e 0x1d8c51f86ad01c2 0x7a435b88151016 0x32c010816d047e))) (q (q (w 0x32c11f81e904ae 0x22e4065c02102da 0x32c066896481c3 0xc143f240cd8002) (w 0x1e146d880f503da 0x2d7c1928ebb14f2 0x3fe08681191222 0x1ab447c81c711f5)) (q (w 0x259436689870e2e 0x5b606680cb0002 0x222c0438c5b1221 0x1ab447c80ff038e) (w 0x1e5c0b68a631156 0x8406686b7102a 0x7a412b40878196 0x32c4b2808701c2)))) (q (q (q (w 0x19a010c0010042 0x15c1f940678572 0x29e2043c5b30b6a 0x351a065c6df1aba) (w 0x71c43e40cd8706 0x79207fc85901c3 0x71c441416d8d56 0x9140b6801c83b3)) (q (w 0x7965cc806f0e46 0x8fe44c8cd51f49 0xbcc0e38c8310e9 0x3644267425785a6) (w 0x226428e88e884db 0x71c19e889484df 0x3792171c52b0376 0x103417142ef856e))) (q (q (w 0x21cc38b848685c7 0x133c2a58368860b 0x29e41d48fa5021a 0xcf615b82d306ae) (w 0x234c47487171f61 0xd7e0e3887886bb 0x5b21b4c6b51b92 0x281c11e437386de)) (q (w 0x1adc40a877f00da 0x2fac0ef8ab303b2 0x1ad400e836906e6 0x794037837b1732) (w 0x2154182886c86d3 0xdce48e81d8860b 0xc140dd826f037a 0x20543b180210002))))))) (q (q (q (q (q (q (w 0x7ac01241bd8d6e 0x1cdc1038e4100ca 0x10ec1588a0b0832 0x5f40bc817b2046) (w 0x350c71f836106b6 0x1e8c40688130706 0x201440a877f0f2e 0x282a012c2b71022)) (q (w 0x408c21d86191d92 0x5f40bc817b0dd6 0xea467c826506b6 0xcf419183791d1e) (w 0x216416982290276 0xf40db8851004a 0x1fcc42782b708ba 0x2194434885f10da))) (q (q (w 0x1e8c406881310aa 0x202c4e489b1102a 0x182c35b8811100a 0x41c1af40258d6a) (w 0x1874146821482f7 0x135c39d873d0ee2 0x223c15b845d182a 0x5440e381111112)) (q (w 0x202c4e4877f00da 0x17440888050ea6 0x76435b88150ec6 0x6f4012817b06e6) (w 0x37c07a8109020e 0x167c00381e506d2 0x1d8c5cc852b0042 0x1bc1bd86b7102a)))) (q (q (q (w 0x3ba003c06f09d6 0x98469840258452 0x12c178824c80bb 0x194424685b91182) (w 0x1ba4698830f1d0a 0x29ec02e8aa90be2 0x2f0a025c7230a56 0x17c4025869b1db2)) (q (w 0x14ac53d805d1552 0x1bc01084c90e46 0x176003804b9732 0x3be12682f104a1) (w 0xd6c23e90231415 0x19cc0be817906c2 0x20543d1880d1a86 0x44640888051d92))) (q (q (w 0xdbc0bcc1c710e9 0x71c773889482fb 0x5f61b781bb02fa 0x14ac0be89f91791) (w 0x7402e8b9900de 0x7435b880b019a 0x5f61928dda80bb 0x24620f2c36f0411)) (q (w 0x7960f289f9113e 0x3840be8e8f02f1 0xdb41b3836f1552 0x227c5e5417994c6) (w 0x402e81e502f2 0x2e64037852b0042 0x5f2003c01d000e 0x41c0b6405d843e))))) (q (q (q (q (w 0x13ac5cc801d000e 0x4073400780de 0x12c5c8401d8042 0x1bc27580071f82) (w 0x1a9465086ea800f 0x164c17f404b8d3e 0x22d405e406f8dd6 0x29e406580ab08ea)) (q (w 0x89c0ac8cd28197 0x1b0c67c82fb04c6 0x210c06586eb0d3e 0x3fec46e82a7056a) (w 0x81c03284568197 0x8dc11e83a901cf 0xee45e38e370196 0x16544538e3f03be))) (q (q (w 0x30941c18b210b2e 0x16147fd85e50c4a 0x259c4918021000e 0x1e5c3d184370032) (w 0x27244d888150efe 0x1adc40987b71016 0x5dc00088dd0bc2 0x4a40d440cb8606)) (q (w 0x7f425880db076a 0x36840a59005098e 0x3c245ef8ddd0ac2 0x13241b38a790736) (w 0x421b80070b0a 0x3c7a0b6c0210d7e 0x19bc31e8ea317be 0x1bac30c862f0c62)))) (q (q (q (w 0x1afc45d88a702da 0x32c4b5872b056e 0x6400380210d6a 0x204440288150f2e) (w 0x250c46e85e10d6e 0xed2065c1770002 0x1a9c5728b61025e 0xb4c19386d714f2)) (q (w 0x161448686fd1b6e 0x15e411387fa82db 0x229c59f81fd19f2 0xe0c59085971a9a) (w 0x3fec2f28625184a 0x84003816d0b0a 0x5e6000888706de 0x22ec4538ea31325))) (q (q (w 0x1afc6a6862f0c62 0x221c1b781790e56 0x20543cb86b50196 0x1adc40589c91362) (w 0x10dc0b688dd0bc2 0x8400380191286 0x39c11e40cb8002 0x39e2f08d43046e)) (q (w 0xa9c15a8b170d25 0x38fc1dc8e3701ce 0x33141c1859503be 0x16147fd85e50c9e) (w 0x1e5c3d189671246 0x204c3db88150efe 0x9a20bcc5e10d6e 0x13142cd85c305ae)))))) (q (q (q (q (q (w 0x3c24576826303f6 0x196445d88a71d46 0x1b5444381790e56 0x14d460886dd0dc2) (w 0x1ad40b680cb0a72 0x6401080070b0a 0x1adc40a8797086e 0x44a188dd0bc2)) (q (w 0x32e35a84c909f2 0x32c080845310c5 0x1fea065c001086e 0xcc4168825300f2) (w 0x298c06681e682db 0x1adc405841712e2 0x165c2ed816d10c6 0x3c340fa8e7b12d6))) (q (q (w 0x17ac8128ed5086e 0x161400089430196 0xbea065c021000e 0x6ba025cbeb0096) (w 0x131c06d84cf0a7e 0x1b4c2cd40db879e 0x5b61bc8cb9073a 0x3df476c417985ea)) (q (w 0x5f62c285e50c4a 0x10340f2c35f10a9 0x13bc35a8303067e 0x350a0f3c0cb003a) (w 0x7ae155886d056e 0xb8c0e38aef1a85 0x20543d181e703d6 0x10341708b850d6e)))) (q (q (q (w 0x13bc35a8303067e 0x79e065801d0042 0x29e40f3872302f9 0x74003802106ae) (w 0xcfc02581e78196 0x13bc29586b50606 0x12e00380cb003a 0x4d409d80db0fe5)) (q (w 0xde46ee8fa5021a 0xb4c0db83a910a2 0x213c4368859056e 0x20543d185850992) (w 0x13bc0f2880b1362 0x5f45c286b7003a 0x8400380cb0a56 0x741b780e081b7))) (q (q (w 0x434136812081c3 0x223c6418fa505e2 0x38416981c710ea 0x20140f280db0376) (w 0x204c40889b10f6e 0x5f45c286b71016 0x8400384ef0a56 0xdbc1b383570096)) (q (w 0x36e065801d14f2 0x8fa090c1fd1bad 0xd744698a6305a6 0xd64428417d90aa) (w 0x2b940db87f303d7 0x1614427885905a6 0x81e010801d000e 0x71c00b835910e9))))) (q (q (q (q (w 0x6ec07082d315ca 0x1b7c36b8121040e 0x16141b78a7901b6 0x1c065801d09de) (w 0xed206dc04b0042 0x29dc66a8ae51836 0x98c44c86c3071e 0x234c0be8a6305a6)) (q (w 0x1c2c2885506ba 0x7aa070c52b0042 0x2406487f31b12 0x167c143803f0eda) (w 0x163c789400990b2 0x98c36186eb0c32 0x19402f82050012 0xadc169823d046e))) (q (q (w 0x1614436830510b2 0x77c29589b30042 0x201440a877f1016 0x3841d586b71022) (w 0x7400381fb03fa 0x15e409d87d48013 0x71c747888f0646 0x81448988ad05a6)) (q (w 0x6ec11e8239056e 0x1dfc070800900da 0x7ec0fe86b7102a 0x26cc5f58b8503be) (w 0x14ac35a804b01b6 0x1c065801d09de 0x12e0bd8854807f 0x39c0ef8bb10221)))) (q (q (q (w 0x21b401e82b708ba 0xdcc3a987f3109e 0x1dfc4028e3f0096 0x20443d187970ec6) (w 0x1adc1c188151016 0x79c4d98b85037a 0x1ad418180d9067e 0x37c00384ef0a56)) (q (w 0xfc083810901ea 0x371201ec0cb003a 0x21643f9822516ba 0x71c12b887c8097) (w 0xbcc53c804b0376 0x84003858505da 0x74083810901ea 0xf640b683228097))) (q (q (w 0x8a40db88510276 0x243f9884f05a6 0x3d42c286b510b2 0x41c06f81bd0212) (w 0x2e1435b880b1392 0xfc01e804b1366 0x14ac010801d09de 0xb62004c0cb000e)) (q (w 0x8a4169831f02f2 0x319443e887507b2 0x1b40a881c7021a 0x272400481bb02f6) (w 0x1adc40a880b0ec6 0x12c4d98b85037a 0xfc06f8107007a 0x14ac2c286b50992)))))))) (q (q (q (q (q (q (q (w 0x1c065801d09de 0x10340ec40098042 0x217c35a8303067e 0xdbc0ec403d89de) (w 0x4d409d87c2807f 0x8dc74782050646 0xb4c0ef81fb03fa 0x12c61a81d88097)) (q (w 0x298c40a88a30efe 0x252c4a886b7056e 0xfc4d989f9170a 0x236442f803d1212) (w 0x1ad400e84ef0012 0x26065852b000e 0x93201ec05b1d41 0x2d1c4dc804b852e))) (q (q (w 0x328a02fcaa904c6 0xa9c05580ef007a 0x1edc0e583a9105a 0x205440988510f46) (w 0x213c35b8383120e 0xdbc1ab841310e6 0x1adc0e38088807b 0xf47e580cd1016)) (q (w 0x2aa41b78e7b0772 0x16142f58ed506ce 0xf61b78a7901fe 0xb5c16a805f0761) (w 0x390c01e806e80bf 0x401429584c90422 0x7a42cb841709de 0x7d473d805f0196)))) (q (q (q (w 0x17ac8128ed5003a 0x8400385850012 0x165c36d86a6807b 0x3b540fa8e7b00be) (w 0x932044c5850bd6 0x72c153882d00ea 0x1adc40a87a30752 0xd841ad87308193)) (q (w 0x1e5c4028ec90192 0x1adc1c188151022 0x104c20280b9109e 0x7d4170823110d2) (w 0xe0c188826a8173 0x8c42cf80b91f96 0x3fc11080df0bd6 0x12f41d880891d1a))) (q (q (w 0x105c01e80f5020e 0x39ec76a902503d2 0x16140fa85970c32 0x2400e84ef0bd6) (w 0xf601080070196 0x1324721803f00dd 0x13bc42f902500be 0x3b5406581f50a56)) (q (w 0x2400e8e7b0bd6 0xf401080070b0a 0x2408381d88013 0x74277803d10be) (w 0xf627980098196 0x2d1c6d083e71ea5 0x78c25884af076a 0x20543bf80671086))))) (q (q (q (q (w 0x218c36e86d30d6e 0x6446e8fc712d6 0x1f8421981df0002 0x17a41e285950c4a) (w 0x400400e81fd0b0a 0xf400380210012 0x3f62000c00909d6 0x23a2003c00109ea)) (q (w 0x238457188e314ca 0x3f5a004c4c911ba 0x75443740198002 0x860ea8a5a803b) (w 0x21b201ec1d510cd 0x3f7a01fc8731e52 0xfa010c0070042 0xfe43787130e3e))) (q (q (w 0x84033c77d10ad 0x13b47eb4007800e 0x21ba037c0010043 0x1bc003408989da) (w 0x1bc27688fe80df 0x2242003c001000e 0x2e6000806f839e 0x4003896d048a)) (q (w 0x32e6c588628193 0x1c12280c909ea 0x9140ea8f848193 0x1ba064c0070192) (w 0x36e00e8001145a 0x23944cf8a5f122a 0x1c38f871512da 0x38600080c907ae)))) (q (q (q (w 0x8dc1fd858b1ca1 0x28fc3bf87b71002 0x83456d87ef0fda 0x36c48a82b707ae) (w 0x25e4472899708fe 0x341c000800712da 0xfc43140db81c2 0x39e2068f84807f)) (q (w 0x2f940ea890d0652 0x1c4c00484f5007e 0x3240708d0701b6 0x26003800107ae) (w 0xf64b284f50079 0x2600080091306 0x217a01fc1c91105 0x25344a184f503aa))) (q (q (w 0x21ba004c0010012 0x224427780c9838e 0x1c12280090002 0x1bd2003c00909da) (w 0x11e430f87b9111a 0x359c3378ceb08fa 0x28fc3f58801104e 0x267c15b863f1e2e)) (q (w 0x23944c18d07132e 0x24d44c5894d12f2 0x1c39087230e2e 0x602003c0010012) (w 0x1bc29c810706de 0x25b400c88ff0002 0x9147da40098002 0x6600384f500b2)))))) (q (q (q (q (q (w 0x3e1443140db8e3e 0x16412280db01c3 0x2438f800709ea 0x73c0eb882e81b7) (w 0x3fe27a800881df 0x44612284f500b1 0x38200cc0190011 0x2400c84f50222)) (q (w 0x174c4434019800e 0x218c0e881c71086 0x36c00380ff00b2 0x3fe35c840c81b7) (w 0x1c02c81119f6a 0x2400c80db09ea 0x224200cc4ed0013 0x103480e40c98192))) (q (q (w 0x71c3df889081b7 0x64003805910de 0x1e00484ef0002 0x1982004c3890ded) (w 0x137414e85b108d6 0x1c34387869d1e8e 0xcb479286bc8033 0xadc337416d8be6)) (q (w 0x5ee0848b5a82f3 0x163c13e86750c6d 0x2dd45628bdb0952 0x193c5bf417d89ee) (w 0x72e38f8a50837b 0x76615b85c9164d 0x253a0f1c5df1b3d 0x7ae4b781e789d6)))) (q (q (q (w 0x193c26c8b2307e5 0x81e2da85b7063e 0x16d42d980570455 0x94e150839e8413) (w 0x95e0e881bb1061 0x2572134c0570645 0x13b4448426b89da 0x9be359895484db)) (q (w 0x94213ec4df12b9 0x292155c9dd0116 0xbe0c8818f005e 0xb462c28ff50b75) (w 0x37320afc52502bd 0x13641fa42d98b8e 0x19641f485b285c7 0xb4c766832285db))) (q (q (w 0x1bac35f872a860b 0x179c2d9430f8dda 0x15c6de43118b0a 0x2d3c39a433d9c56) (w 0x144420c435983fa 0xa26144830686b7 0x1cca1aec6a90f89 0x179c2cc435f8906)) (q (w 0x10a41508d9a86c3 0x78a1b4c25d044a 0x50a0f1c5c9140a 0x17cc4824373819e) (w 0x204814437b865a 0xcac10f824f0a5e 0x18ec349424f829e 0xe1600088f286fb))))) (q (q (q (q (w 0x64a1c4c6251989 0x18bc2cd439d8a5a 0x1afc38a8b42873f 0x1bac31784e8874f) (w 0x1cb21dec53b13c2 0x20721eac70f19f6 0x4fc5ac43d98d52 0x7542728cf487cb)) (q (w 0x108421384df1b42 0x3e9452b43f5883a 0x198a1fccdab0dda 0xfee2db85b3053a) (w 0xd72202c0990315 0x36821aec81d0002 0x13d43f984ed03aa 0xd74213841d0842))) (q (q (w 0x108420e83f512b2 0x142c00a435d884e 0x104e2c283e90d4e 0x2fac2cc85e51af9) (w 0x8441e781fd0242 0x2a942cd44178b0a 0x12bc79a442785e2 0xbc462084c70d3a)) (q (w 0x2bfa214c05905ea 0x10a2218cd130962 0x98c168865d0296 0x1caa219c6c30d82) (w 0x1bac37386590a56 0x17942c8858f0852 0x207411485bb0b6e 0x7f42c2843315ca)))) (q (q (q (w 0x7d419f82f103f6 0xc1674783048853 0x7f440e82291f4e 0x10de362893c8867) (w 0x926192821d0491 0x421cc6a910e1 0x114e0978e188877 0x115627a866b10e5)) (q (w 0xfa40de4457933e 0x31c23380bc837b 0x1176313859488b3 0x1aa44d044678bee) (w 0x13940ea887288ef 0x31ba23cc4df12e2 0x1494007405380a6 0x3540c5447b8a6e))) (q (q (w 0x14140ba4485819e 0xf9c03b841082eb 0x17846f244878942 0x258400084768917) (w 0x64a22bc45708f2 0xefa1bac18d06ea 0x16141b043bf885a 0x21dc1488e2886c3)) (q (w 0xc42216c0a914a6 0x2fd2189c5850626 0x108c29e44778e3a 0x14c469c44798836) (w 0xa8c05b4495883e 0x12762788006816f 0x366a262c49b1ee1 0xda626c8369164a))))))) (q (q (q (q (q (q (w 0x6ba265c6a91201 0x15146f844cf82ca 0x16d402b824289d3 0xe1426540578b66) (w 0xe160b1818a8487 0x38f2265c17713fd 0x143e0a584fb8c4e 0x2da288c2a70d25)) (q (w 0xcf41f940b788e2 0x3b4438845179c56 0x147e3148e3c8a3b 0x2fb2297c9c91375) (w 0x28822a0c6530ac6 0x150e0d581b102c6 0xeea0dec5e50379 0x1c5463b454980e6))) (q (q (w 0x15ce34480c68ae3 0x2ad22c5c16b1775 0x75442b45a18a4a 0x16a626f88f509ca) (w 0x2e9a2dfc5251e61 0xf3c60245c18d8a 0x35641508a6c8b87 0x1c542e9c6bf0e1a)) (q (w 0x17c61a6900e8bab 0x3b52306c2a10cc5 0x21c2307c5850bd6 0x403a308c8e7066e) (w 0x2ab230bc34504e6 0x87c19285f31856 0x178435b461d83e6 0x17841af886c8c3f)))) (q (q (q (w 0x21ba311c86f10aa 0x18ee43086378876 0x191627784ed09be 0x230420d846106f9) (w 0x1a8c64282bf03ba 0x13c430084e302ba 0x11a462f415d8666 0xf9c70e437d87e6)) (q (w 0x140c6928e5887cf 0x7ec263844b0c72 0x12c407a8ae50b2a 0xf1c3e283c52002) (w 0x191e2f4858507ce 0xb4c17d83170e7d 0x19ae15083228c97 0xfca336c2251656))) (q (q (w 0x2c9409c801516fa 0x16dc2da832308d6 0x2a3c1a786c90022 0x161416984b10d4e) (w 0x192a33ac25f04c2 0x2bfc1a5867501ea 0xb4c2c284b10d4e 0x19d607a82fe8c97)) (q (w 0x98c0fd85970502 0x192c1698585044a 0x165c314860c8cf7 0x1a9c13182f50e0a) (w 0x34c3368323063e 0x11ac32582d3019e 0x161433d85b50b6e 0x165c14082fe81a7))))) (q (q (q (q (w 0x1b0400a468383f6 0x31cc5a046878fc2 0x35c1f986a70d0e 0x98c7d6866d0272) (w 0x16d423580d30d06 0x44325867b0b6e 0x4a069c2d30b0a 0x1a9c257814b08ba)) (q (w 0xfcc02a8323069e 0x32fc13182d30b62 0x11763278585186e 0x8a40fe83d90f89) (w 0x166439a83b08b63 0x19dc27b85b08c97 0x16dc114864b0c4a 0x16542c280d308ba))) (q (q (w 0x16dc114864b1812 0x1176069858508ba 0x8a41d981fd0c95 0x34c2c285b50b66) (w 0x19ee0fe835c8b63 0x12f42cc464b8c96 0x28cc35381fb0d06 0x19b41918b250e0a)) (q (w 0x192c11485b700aa 0x16c406982d30b0a 0x191c27b83d8897b 0xf142ca86250cee) (w 0x12f422e83e7078e 0xf6606985850b62 0x34e2c280d30c95 0x1b42f08d3b0c3d)))) (q (q (q (w 0x34c1f78e1c87cf 0x1b2a069c58507b2 0xd3c319862f1466 0x12cc54543d9883e) (w 0x3c1e6839e88bb 0x1264062439f83fa 0x21541af882c879b 0x217c311882c86bf)) (q (w 0x12f66be859a8967 0x8c1df878b0f55 0x26c43db848b180e 0x205440588130efe) (w 0x16c615b83e70d6e 0x36dc1938f2f1e45 0xdbc25e462385a6 0x3e9c43744bd85e2))) (q (q (w 0x2502336c5e70c8f 0x236c430895d07ce 0x15409a83b287cf 0x7f40fd8e8f0646) (w 0x1aa44cc468385a6 0x179c4cb86878002 0x17944ad80d30bca 0x2e34474468981a6)) (q (w 0x27241d482b71132 0x1adc40a880b0f46 0xde451983950c8e 0x10c323468d84ba) (w 0x188c1e985e70b7a 0x34c2d68323021a 0x5cc0d7404385a6 0x4d41d983cf097a)))))) (q (q (q (q (q (w 0x106c211846d0086 0xc8c26d805507e6 0x1614130868d0636 0x179c2f485bd05a6) (w 0x17942d686230bd6 0x5ce1ab868901a6 0x105c1d981350085 0xbcc02a83f30836)) (q (w 0x17a4169831b0646 0x29e42d686230bce 0xea2021c0d302e6 0xffa25ec6b7147a) (w 0x253403683a90f3e 0x1a3625e886f11ca 0xee434682b703c9 0x98c0fd82810b36))) (q (q (w 0x2ac40218379068a 0x16f42c2835702e6 0xf4c2f585e70bd2 0x1a2406985ad0c46) (w 0x435488e68087 0x179c15b88e502e7 0x79634480d30bd6 0x12d2346c0a70529)) (q (w 0x16f435b880b1362 0xd8c42744b581a6 0x2e0c1d585b110e2 0x8f40a6885086c7) (w 0x41c17f81df0d06 0x1344266819706c6 0x12d41918379097a 0x202c3bf89b102e6)))) (q (q (q (w 0x162400086b7102a 0x17ac2f485bd05a6 0x34c2d6862307a6 0x5360f280430d12) (w 0x16b431186830cd9 0x41c80e419781a6 0x21bc0cb81e585fe 0x179c1698043029a)) (q (w 0x10e06985ad0c46 0xc02081c701d1 0x1d54337828d042a 0x1e9c3d586190ed6) (w 0x77c01183bf0b36 0x20142d78de5180e 0x20443b1877f0f6e 0xee435b88151026))) (q (q (w 0x25041f382b700da 0x10c46d886112ba 0x16142cf85890606 0x179c2f485bd05c2) (w 0x16b431183d30bd6 0x3a001c68901a6 0x170c09085030896 0x14dc34181708083)) (q (w 0xf241ec84c70b36 0x10c419184130a16 0x1041d981391a26 0xfa42568a150d4e) (w 0x16142d6800307de 0x5c2001c0d305a6 0x14d429b86cb0ace 0x142c25683c9098e))))) (q (q (q (q (w 0x18c429c830e8083 0xb44365817106e2 0x5423785630aca 0x137428584df0082) (w 0x179409c8d130862 0x1a9c00180d30bce 0x1062c282d3095a 0xbfc36c844b1af9)) (q (w 0x10e2e181fd0242 0xc8c23787030c19 0x50411484dd0b76 0x10e084804281d3) (w 0x10c1fa80f50081 0x161425686a701d2 0xc06985e505a6 0x7ec1b682fe8083))) (q (q (w 0xb44112866a8087 0x3a600182d304c6 0x5360e881c7105d 0x20140a6835f10bd) (w 0x3245ff8a750f6a 0x65c0e88846832f 0x1cb42c080c70c8a 0xe6432c85690e1e)) (q (w 0x2342cd81710296 0xa041b5827304fe 0x10c17f83270d96 0x142c07481fb157a) (w 0x16f41698d130862 0x17ac2f385e50bd2 0x3d4008800d01a6 0x21820b8c58515ca)))) (q (q (q (w 0x95c31d41978876 0x98c5ae82d0842b 0x284c55e828d8696 0x2b9407a800305a6) (w 0xe1c25e435f8b0a 0x21b44288873056e 0x252a1b1c86f10aa 0x340c23a8d671bf6)) (q (w 0x141c26383b909f2 0xddc3658c730e4a 0x1edc1a580f50962 0xeae40888051026) (w 0xf6636090050029 0x236c11f842511d1 0x3416983ab047f 0x202c4e4834b04c6))) (q (q (w 0xeac35b8fa68757 0x70432e836307b2 0xc5c2dd863d04c6 0x5c409281350006) (w 0x17942f385eb0082 0xd2c06985bd0bd2 0xd7c178858515ca 0x9cc13f80bc8757)) (q (w 0x3404683ab07b3 0xd7c18b85bb016e 0x85400880030b0a 0x1040b88125026a) (w 0x34c2f485e70bd6 0x14b42bd868c86bf 0x7ec26384f90a52 0x8541af82ff0b22))))))))) (q (q (q (q (q (q (q (q (w 0x1042f385e505a6 0x49404681350962 0x17a400885eb02e2 0xd7e07a800d01a6) (w 0x201414a82570965 0x2044053877f0f6e 0x14b42bd88151026 0x131c27c86b70a52)) (q (w 0xbfc2c881fb0cda 0x16f4169835f06ae 0x12c402085e70bca 0x5c4092808d026a) (w 0x34c2f480110bd6 0x7020b8c0f5001a 0x108c331435f8d8e 0x1b1427e43ab8d96))) (q (q (w 0xec411485bb0756 0xdac14084270242 0x97412f81fb05fe 0x34c2f282d30b0a) (w 0x228a1d5c1710006 0x25021f3c4030376 0x1b411f42c5858a 0x1edc23a83e7058a)) (q (w 0x204c1b18d031392 0x4ec1ab83771016 0x13e41d882ff0d6e 0x131c20b83b90b22) (w 0x1b2c639841f0a0e 0x17a42de80e904c6 0x1a9c0b880410bd6 0x1794392858505a6)))) (q (q (q (w 0x85211fc0d30bce 0x13e4296813b1946 0x16440fe84c70842 0xbfc191841b08e2) (w 0xd3c16586631916 0xd7c11f82610696 0x17ac2f385e90b76 0x10400180d30bca)) (q (w 0x161416986a702e2 0xd2c33d82fe847f 0x8fc2d5822905a2 0x5c400180d30756) (w 0xc9c2c282d30d4e 0x256429a84c6847f 0xb44131865d0296 0x1b0436180430002))) (q (q (w 0x1a9c0208003047e 0x217211fc58505a6 0xb4413190050cba 0x1b0436180430852) (w 0xc9c00182d30b0a 0x34c2f3804112ba 0x22bc20b8304858b 0x196c36581bb083e)) (q (w 0xc16882630b56 0xd3e06985e710de 0x19b440e82290609 0xd3c1a582ff03fa) (w 0xc9c11f82c50756 0x1a9c0b880d30bce 0xbea11fc58505a6 0x1a9c11f8abd051a))))) (q (q (q (q (w 0x8fe00182d30b0a 0x852146c19d1a05 0x13e41468c9d11aa 0x35f442d85370882) (w 0x95210ac3770e4a 0x166c10a839f200a 0x856257814b05e2 0x21c212ac5350dd5)) (q (w 0xa36354895f14c6 0x22b442882ef1145 0x20543bf828d1132 0x4c33682550d6e) (w 0x163c22b83b50276 0x85417f81df03fa 0x196c5ae865d064e 0x161416880e904c6))) (q (q (w 0x179c2f485bd05a6 0xc06985e50bd6 0x12bc34e81710082 0x1aa44584215847e) (w 0xb464528001058b 0x65a177c17311b5 0x10416880410376 0x4072182c0d30cda)) (q (w 0xb4c21982ff06ca 0x179c43780d30bce 0xd3e10a817101a6 0xd9435481c71125) (w 0x256a1b1c00105fe 0x21b21bbc8db1c12 0xddc1b188551c12 0xec02d8323040a)))) (q (q (q (w 0x1042f581fd089e 0x48435b88150efe 0x5c41698025076a 0xf242c285e5047e) (w 0x35da1bbc0d30b7a 0x4bc182439f83f6 0x198c5198323004a 0x179416982290b76)) (q (w 0x98420d800301a6 0x16141e4839f042a 0x21540bc886c8757 0xf9e0e3888482f3) (w 0x18f4402817906c6 0xc5c35b85bb1022 0xd3c747836506ee 0x2d6c18282ff0c32))) (q (q (w 0xed46db81fd0242 0xb4c11f82150756 0x34c2f285eb0b7a 0xe7c0b880410006) (w 0x5ba0bcc5850792 0x28cc18d802505e6 0xb4c13086630d8e 0xa34439416f8452)) (q (w 0x267a11fc25710a2 0x257443788af14c6 0x110422780c1047e 0x2d7417a859b200a) (w 0x23b409d8047009a 0x5bc0e080e904c6 0x41c20e82290b76 0xb4c0bc81090202)))))) (q (q (q (q (q (w 0xc06985e50bce 0x107c20d81710082 0x3062c283c9073e 0x3a600984370c19) (w 0x71c4b88d031129 0x46b3872508fe 0x2584474899b12a2 0x5be35b8811100a)) (q (w 0x1adc40589c90dea 0x10a453c81e482f3 0x257400182d301b6 0x36e06985e70082) (w 0x71c4b68d031121 0x5e406d872503aa 0x3a4237865908ca 0x16f416983790542))) (q (q (w 0x18f406085e50bd6 0xc2c282290b76 0x34c2f485e70082 0x5e41c382d081b7) (w 0x198c645846f02de 0x21d2074c63d1f4e 0x41c0e3816f8376 0x3a412e8261042a)) (q (w 0x16ec2f585e50b7a 0x179c02080030b0a 0x36c01280d30bd2 0x4a06dc2d30452) (w 0x18ea074c659086e 0x10406985e701b6 0xc11485bb01d2 0xe2c282d30182)))) (q (q (q (w 0xc9c020c12f16ad 0x852001c2d30006 0x105c17f863106ce 0x4246db81fd0242) (w 0x1614060800306ba 0x5c406985e705a6 0x2af449983a08007 0x40c1ae40c185a6)) (q (w 0x1ac44ce40d381e2 0x5c60a5859481b7 0x52c0b88d6b06c1 0xd020bcc5e70b0a) (w 0x796191832105a6 0x1bc20bfc0f502fd 0xf1428f4215957e 0x106c20f856a847f))) (q (q (w 0x1a6c3638f62851b 0xbce2f3831285a3 0x37a2182c12907b5 0xa261c1828b0512) (w 0x3da2145c163035d 0x17ac81243139f8a 0xb8e02a82e2869f 0x5fa1b1c2dd0b15)) (q (w 0x4241ac417f8202 0xd9e2f7848686b3 0x26aa1bbc4af0b41 0x1c4c0be43878e2a) (w 0xe7e006849482fb 0x110a1d5c1051ba9 0x171c21a43db8b9e 0xd7e34d835e87df))))) (q (q (q (q (w 0xef21d7c5c7075d 0x171c67343bd8d7e 0x606083818087eb 0x2612158c5df0561) (w 0x2662201c94f0b96 0x2682209c8e70bba 0xf0c27d4417819a 0x1c743628acc884f)) (q (w 0x14842a985828853 0x25ec2eb88e68863 0x7741928efc8867 0x2a3c14885b483bb) (w 0x14452244358d36 0xd7221bc3f30026 0x5940b08443801e 0x253c2f088e6890f))) (q (q (w 0x64c13c803a892b 0x9e621f843d06ea 0x12ce299836f0325 0x250a1a1c3430611) (w 0x13c44a989651a66 0x7f41e784e306c2 0x12f63918b3a896b 0x31a2266c6af121d)) (q (w 0x35542cc44d18946 0x10041df83fe89f7 0x10062b08fb2877f 0x267227ec6ad1201) (w 0xcc448083370d5a 0x6b40b08ef302b6 0xe0c46b450781f6 0x15ee2ec8dbe8a3f)))) (q (q (q (w 0xefa2c5cae11201 0x17245b245a18e5e 0x16b60e9884a8b57 0x1ab45ca81f51201) (w 0x24040fe8b948b63 0x7040d383d88b87 0xde44c2837d1826 0xc2c1848a83040a)) (q (w 0x2cbc4a7869f05aa 0x257c6bf89a109e6 0x212c0ad810d025a 0x170c5a7830103ae) (w 0x1e5c2b788e70d6a 0x2c40589b1102a 0x212a0d3c0fd05c2 0x69c03d837d83ae))) (q (q (w 0x12dc091873e834f 0x98c72c87c502c6 0x3e405580ad0152 0xa221ecc09b0132) (w 0x157c4af8de11636 0x1284248894f1cb2 0x20543cb898f0cce 0x272400482af1362)) (q (w 0x26647bc853f1016 0xea44d086f9056e 0xa7c1bc839b0a7e 0x60c0c4809b0352) (w 0x202c4e488150f46 0x2902004c0ab06ae 0x1f144af8e2907a6 0x350c0b0853f17e6))))))) (q (q (q (q (q (q (w 0xa9c14881a90362 0x2ac00480bd174a 0x20543d183571562 0x2645880f91c8a) (w 0x64c00482f10075 0x1c2207cc43f087a 0x150c30b82ff0d3e 0x11943968a590362)) (q (w 0x62672c849108c6 0x5940c586170351 0x56c19d80f90312 0x15bc18188e70d6a) (w 0x1adc45880bf017a 0x7e461640f981f6 0x58c0b282631cb2 0x272c0c581930f8a))) (q (q (w 0x68428341899562 0x14dc0c64289833e 0xa7c2df8e58853f 0x56c0c4833b0512) (w 0x22c405480ad0156 0x13f20c4c3030d6a 0x1f140b0818b1562 0x2a4055818900f6)) (q (w 0x17d410341899162 0xfcc6374207843e 0x1b140b2851c8513 0x1b142b0870c896f) (w 0x16e402882a489fb 0x224a028c5e5044e 0x70c4584507839e 0x12c439f81610a3b)))) (q (q (q (w 0x141c1be80730f8a 0x8147aa8e588a87 0x7244498a910a4a 0x38ac08c89a10a8a) (w 0x102448b895f12de 0xc19a84e109d6 0x1f140ff84b101ea 0x109c11f900100fe)) (q (w 0x125421983c506ce 0x239c2e689850826 0x140c16b8cf28813 0xf1c50a8cbb0f8a) (w 0x140e25783c50b0a 0xcd429281c91125 0x12bc28181ff006a 0x7ac20883e11cb2))) (q (q (w 0x8fc21383670812 0x10cc2de9001078a 0x12842e689850bc2 0x21c44738413092a) (w 0x21c42d6849509e6 0x25ba0f5c49509e6 0x7ae24a81eb09d6 0x29fa11fc5250669)) (q (w 0x1ada1b3c3351682 0x25ba1efc1eb07be 0x62407c43e189de 0x118471440f983d6) (w 0x39643e280c50532 0x5940b085f104c6 0xf640d581b1069a 0x3e404d80930132))))) (q (q (q (q (w 0x75c0e7884b1126 0x22c40ac81570202 0x257c0a38e2107be 0x267419883e109ca) (w 0x11a4714418989ea 0x149462e8e59040a 0x68c689818f0f8a 0x98c2b4842c869b)) (q (w 0x5840b18e590f8a 0x241a681a90a12 0x26c049809907b2 0x73c425889301f2) (w 0x55c2b7810103ae 0x38841ef88b102b2 0x187c272895f028e 0x239c279894f07c2))) (q (q (w 0x62427a899d0662 0xdf404d80f88013 0x158472c81cf1126 0x241c189a10ad2) (w 0x5641ef88b10312 0x51c710833102ae 0x13d44ce83e10202 0x56a004c4e512be)) (q (w 0x69c72280f98a86 0x239c1ef861f1162 0x257c279894f0202 0x26741f0800909ca) (w 0x374c07c415789ea 0x62600483e10202 0x2a7c1e586a50035 0x3e4722851c834f)))) (q (q (q (w 0x40429b8157034e 0xf8428383e10012 0x69e28383e081f3 0x1a7c0af8f091cb1) (w 0x39146bf8a9f1342 0x233c4588189021a 0x13944af83e11362 0x4040ab8efd01f2)) (q (w 0x17a07cc009034e 0x16146a082fd06b2 0x2e542d885bd0806 0x97407c880b0d6e) (w 0x4040d381571dfa 0x2427a899d09e6 0x245c10a851c8013 0x3072004c3e10012))) (q (q (w 0x13ac395405f8a72 0xd8207cc24501fe 0x8140ef8b1118aa 0x29ac3bc823b1bca) (w 0x2d7466c40ff80da 0x6261638e3082af 0x18f46b380ff1005 0x177c15b847f19b6)) (q (w 0x19e276806681ff 0x5b60b684d91769 0x2b7a033c4f500cd 0x90c47f41a78132) (w 0x30a033c5a900ce 0x7dc30442158136 0x1702121c5950b36 0x2734405434d8846)))))) (q (q (q (q (q (w 0xf662ab8eae86fb 0x2e521efc6b100cd 0x3d460b43e18002 0xac639b82b08807) (w 0x10262c285e5197d 0xc02209c4df12bd 0x31ea1d6cb4d075a 0x60e05581af0306)) (q (w 0x302213c64d1b81 0x1ac44bd4433864e 0x123c40c80c4892b 0x141e2928afa8a07) (w 0x2f0228ec0011281 0x3cc1ae45438ac6 0x193417940f3820a 0x13c4271894085e7))) (q (q (w 0x16a6343895a8ac7 0xd722d6cb5f00cd 0x253a2d8c1410272 0x2443845c18d52) (w 0x175e07a87fa8b87 0x254a2f4c00112ad 0x44aa45ef8002 0x161477a83608be3)) (q (w 0x75442c45f58bce 0x243231dc4f50c47 0x18ee31d866b89da 0xf7a336c0570d2d) (w 0x138c485467b9476 0x1a260ea88708d07 0x1a3600183df09ea 0x33d234bc0ff11b5)))) (q (q (q (w 0x13d4438417982f2 0x45e78e81168da7 0x2ed408b816d06d1 0x179c2c2832d043e) (w 0x5b434b894082db 0x1a3402c886112b6 0x13d427884e30006 0x18ec34681cb0c76)) (q (w 0x254c02c872882db 0x5b40018b0c86d3 0x13b44a9468d8c76 0x1a3427a80590d2f) (w 0x18ec0b6800309c6 0x1b242808cf282db 0x18ee3588b0e8a03 0x1a8c4f884d9022d))) (q (q (w 0x3c8437f831b022f 0x17cc49d821f065a 0xc6c08b83208d1b 0x45e2f9821f065a) (w 0x164190c1d510c1 0x3d72364c72906d2 0x1e1417c84c104e2 0x185c27687290d92)) (q (w 0x183420d893b065a 0x2c944f886a30d36 0x13c434681170542 0xbe627185f302da) (w 0x3bea13dc27b0185 0x9ec1318203068a 0x11c0459029019e 0xbe44ee824b04a2))))) (q (q (q (q (w 0x18342388c8b043e 0x2c944f886a31a16 0x13c434681170542 0xbe619685f302da) (w 0x40a4166803115e5 0x4ac0aa812f04a2 0x342c17c824f029e 0x322c23889f10d46)) (q (w 0x1a34150860d164a 0x45c2f9821f065a 0x2fc16642f989e2 0x55479182510062) (w 0x87c127814f0256 0x13b46498368859b 0x1ca21a2c5f31276 0x227c1a2468d89da))) (q (q (w 0x45c30b8143019e 0x3bc1b4434589e2 0x9c55e818b09da 0x3a3c791802900fa) (w 0xd1409a819b2056 0x11b4166893b0c2e 0x15426c83f308c2 0x17cc19684f1022e)) (q (w 0x328c73a868c804f 0xecc13d8203065a 0x9c4ee824b0556 0x24ec10f832d059a) (w 0x11b4230841b022e 0x13c42f984d907e6 0xb0c045402780aa 0xcb42f9837b0496)))) (q (q (q (w 0x131c23c89ad043e 0x106c1d983d1029e 0x93a014c4f107e6 0xa2045cb1303de) (w 0x327404583b3019e 0x28e40ed83910732 0xfcc21180271b72 0x15426c869b0d42)) (q (w 0x16d46cd89b909b6 0x13c408b82f91456 0x17cc0b6832d043e 0xa610d8bd8804f) (w 0xd72045c16d0999 0x19ea077cb8b0af2 0x9c31141178e52 0x13b4013890d09ea))) (q (q (w 0x13c4003890a804f 0x5b4045891709c6 0x2c64626414f804e 0x22dc5ab813b1616) (w 0x2d5a0cdc2d30652 0x2ae4508835d0276 0xb4c1948c831562 0x80e1cb8b3483b7)) (q (w 0x93e358805910e1 0x19c19781d510c2 0x9ee271814f0652 0x1acc4aa80070929) (w 0x13c4271802702da 0x3d40cd835c8557 0x66e1698cb5020e 0x3040a181db1f69)))))))) (q (q (q (q (q (w 0x66c006800b0212 0x66e278800709ea 0x66c35a81d50551 0x1abc6d1419b80ce) (w 0x76e1698203190a 0x32040ed81d50b85 0x138c15580670336 0x53c013816d04f6)) (q (w 0x66e3578962829f 0x254c0cd849d12dd 0x13b40b6802709c6 0x5d40c54027829e) (w 0x76e0b68fde829f 0x87c2da8681040d 0x227c0678f22840f 0xb4c34086171456))) (q (q (w 0x2d8a13dcea900ba 0x774212854f07a6 0x33c09c8b0912a6 0x9ec1288047076e) (w 0x3ad408688a7040e 0x87c02e861d1d52 0x214c4b88cfd05a6 0x7762f684f70652)) (q (w 0x74433f80c51085 0x8a4023804d0b72 0x54c3fd8f2310c6 0xb4c0b68cb5019e) (w 0x7742f684f70652 0x9c48681db00ce 0x81e27a886282a7 0x50a10fc887038e)))) (q (q (q (w 0x8946418c5109ea 0x2c55c821f1562 0xca41698153001a 0x9c48681db00ce) (w 0x2d5c08485d6801b 0x50e16983290182 0x33c3fd8f231311 0x87a0a9c2d3196a)) (q (w 0x2ae430b8b351562 0x50c006868102a6 0xca416984f703ba 0x5b448681db00ce) (w 0x3a006c0270bda 0x2d2a0a1c5310a42 0x64a0a9c4e70c9a 0x13b400641db9562))) (q (q (w 0x576328815c801b 0x1c27a833300b1 0x13c42f6887f02da 0x1a0c0458917004e) (w 0x5b402c826e8117 0xcbc2f684f700ce 0x77604580271986 0x87e12e82c10e71)) (q (w 0x13dc0ee816d0b15 0x22c01384e30bda 0x22c27b80670d62 0x2c4a0eec0270bda) (w 0x32140608cb51906 0xc82128c2d3020e 0x9ee27a800d09c6 0x1c7c36981d50019))))) (q (q (q (q (w 0xb841ef802703ba 0x32140f6815c8557 0x340b6825117a2 0xca416981dd0e3e) (w 0x13d47da80270116 0x9ec26482ab00ce 0xb5c33a400d801a 0x3bf45a7891e804f)) (q (w 0xaf4769408b820e 0xb4410d80291e12 0x22c08381ed1dfa 0x35b438840298be6) (w 0xa6199802882bb 0x57632c856902b9 0x5b629b80a30325 0x29220eece7b1491))) (q (q (w 0x1864694425199b6 0x145435786d110ca 0x3bf477d884f06ae 0x94432d81dd0986) (w 0x20b20eec3330be6 0x7d40148865118a 0x3ed40e1808b10a2 0xccc0ee881f100a)) (q (w 0x132442f86b100ce 0x15bc08b402989e2 0x45e2f986cd0cce 0x170a0eec1f50759) (w 0xa408b42518d5e 0x13b443184e310c2 0xa408885c28053 0xa627688630c06)))) (q (q (q (w 0xa4436887f04a1 0x1b7c6be40298be6 0x7741e485970cee 0x161466d8e7b03ea) (w 0x180c2f9802910ca 0x19a014c4ed10c6 0x138c4308029049e 0x44629b8cf48053)) (q (w 0x184208bc0591aad 0x19c19b81170d62 0xa2127c2310666 0x360a014c24f09ea) (w 0xb74679424f9392 0x12c2da42518d86 0x81a025caa904c6 0x196469e420789da))) (q (q (w 0x258c3578b0e84f7 0xb3627189528557 0x5e2168ca4910e1 0x73c428884f02be) (w 0x13c414481c30016 0xce466e87290cb2 0xc0c366856f05c2 0x16140148667001a)) (w 0x5e61038cdb0bce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979533911),(1,127008962437301),(2,170982581846071),(3,1139536063473451095),(4,138550613057660),(6,16711999542),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,633902377990552206066352316566),(13,990907379897245849),(14,136349643374689),(15,10920940892388331790341),(16,125359426043957),(18,8523251546600273862791),(19,103366241058963),(20,136904701190168),(23,66498447197157976588894352),(25,936857034120347781),(30,136904634531942),(31,900805693891215385),(32,8523224525002509590663),(33,9335083925129450070164),(37,574474002033265277804783894664),(40,596759038545247553771170816135),(41,70126220951332925597876375),(43,71939646596776408280121521),(44,1139537711398584407),(46,1040435979809628329),(47,1139528916379541661),(51,1474612),(52,9150485859658302169097),(55,136349911810145),(56,92369178075176),(67,71939646596776410226475208),(68,123705259655192),(69,631424684191039474767072886941),(71,900812294652559497),(72,131953274978448),(89,1139532766213562525),(91,131402243891334),(92,1139547055636357207),(96,828762948898046100),(100,136349912072312),(101,123155772538904),(102,1860056470931300377),(105,99516339626118),(108,1491011),(109,138555109081141),(112,123155772538976),(113,76473081297118850762317849),(115,9335061408780781355033),(116,77077839584555615481380999),(117,8191345248066774179987),(119,8117414156583860052102),(121,10537312390),(123,1148557008502694045),(124,9372085532105062654109),(127,616563963479319867582683881497),(135,1396149973036507155),(136,8154442778558623580184),(137,170427993546777),(139,9335174024609922220056),(144,1062975421308903557),(147,689133764974657566),(152,125357748363336),(161,1013431426018943109),(164,99136086532888357612363801),(165,125908712800453),(166,10470162457),(167,547226323740560419559297925260),(169,9445881520549642690750),(171,72241804080033096134967464),(174,77078208523943438280278175),(175,140202430685341),(182,923341289315082388),(183,86871887806489),(184,8707908163813708087502),(185,92367097618472),(186,995397782834733202),(188,5050891988826314845266807326416920),(189,1031425481885761669),(190,9408979025199143248053),(191,99515802632216),(192,68916889186249586876154013),(193,4888610422728648514998616997470353),(195,14647106643980540108804),(196,132503634845841),(203,117657945710616),(205,125359358976096),(206,67405731727066671241920652),(211,8892267487368790024334),(220,86871888756833),(222,1085494519158989007),(224,77077544414117043620905126),(229,9335174030110903541857),(230,702645114417979416),(236,4169459615997910106153),(237,8117382639632805691532),(238,8560320677882342318249),(241,2292184663154700393794777030926374),(242,74960411403106120388247702),(243,138553565610056),(244,1139543212245655721),(245,1134999473396588649),(257,9408879910273146044591),(259,16710893592),(260,71939646596776408078729384),(261,15237474523479364001817),(264,1031424932129874068),(265,10847144907794660253702),(266,7674768869354344947854),(271,633901471333153050184327225489),(282,12618144956902162227225),(287,8449595189539579863188),(289,5030631864259581138656470505128069),(290,140754468380829),(291,1035937876733272169),(292,55315034761450421757214855),(295,227057674862647),(296,9335092958719131476115),(297,1144045709810942134),(298,1139548160517578940),(299,10604380185),(300,4848070369274782622717381442863238),(301,77078356138423477672861853),(305,12483674284),(307,89464532510089730620424200),(308,7342659925882862485639),(309,123709420404822),(310,123705528090652),(311,125358687567925),(316,5111684741020732026052410554253445),(317,9445881510652964102334),(318,136354542321750),(321,1067474069576982676),(324,4706091024657542326584348369027206),(325,8191210155471250104462),(326,1144037465621446861),(327,4464580491881843449881),(330,72543223797123918272233608),(335,923324245609709708),(340,8053768216),(341,1135044010597679200),(342,1842034377115516977),(344,33615953909756117758072579331456417519918586576900),(345,125354527105048),(349,38387564200843729929641992),(354,138549069291550),(358,136904230830166),(359,1080987069898621072),(360,138553767165976),(364,99136086636478846428848196),(369,126457260597399),(374,9408884439714182652111),(375,117659019452456),(377,9408961006405741748350),(386,6789117975588439728263),(391,76473708756679523212951740),(392,1121527164602982598),(393,1080990365681393769),(396,616563963369094323334083297414),(398,3854113441943198152676959230550089),(400,117657945514070),(410,1031445275041407124),(414,1148550411634647175),(417,1396149423549374486),(420,548888),(422,9445881515601102094555),(423,127008962322565),(424,100067639189659),(425,1153061707239088283),(428,1044961019980849285),(429,1010196854899879905402200621122),(430,9798992004),(431,9408970008105223291046),(432,1121523316177797284),(433,968376734893375635),(435,4645216556329540111601434193338502),(441,7895918115861831000198),(442,76170444013856571673182348),(443,1126021967331451037),(446,1697904891965784089),(447,1819512527802261548),(450,6936818032266821402764),(451,9408979020802640289975),(452,1139543212379906212),(453,1396185707164459033),(454,1044961022799651021),(457,594281345004146902877802709192),(462,1013413280788676748),(463,8301958157964865077381),(464,9371774752393350267028),(467,1148557009375502524),(469,8449347462419258081413),(470,8560320677882342318244),(471,15237582624166085582921),(472,108311694327940),(474,116008275722372),(477,7674561686727914750087),(478,9408979001010155659412),(479,812186592599971412728172576772),(480,990907380501389460),(483,8560320698774204096645),(486,8301958167859664371848),(488,1026932878649892996),(490,77078171666487937311948990),(492,9445881516150522347727),(493,99135717629532080812924953),(494,123155772080159),(496,15301812311),(498,67103315912816914783772817),(499,117658213859353),(501,8191322758109539254407),(503,13208440776058034905161),(504,1035945575865450695),(505,963883583378350214),(506,34155954825249611298553864),(508,5192923327529852774867304413634710),(509,76775645027646455489872070),(512,9408825870374541697174),(513,1135006621899997308),(514,6936754980772325261457),(516,1085494519158710445),(517,900803498021822473),(518,139100570427549),(519,13208364209366677250121),(521,138553565610070),(522,9408654724793481027741),(523,124830962956175188397842457),(524,15053020595190753755202),(526,112709740839044),(528,113809252466820),(531,77077913371531361771774111),(532,1148550411634614491),(534,42207532655818064186521871503011676295),(536,9445746396065931976861),(537,824258247879999636),(538,77078282337941882249027756),(539,4503224832614691859438760157749398),(540,138548666638360),(541,83571004596248),(545,981897982155833478),(546,1153060606586691772),(553,824258248953766023),(554,17047691390),(555,2080894),(556,932341889620869256),(557,4787215711312213245700122248380584),(558,1139534965237276850),(559,33249297426092078395867158),(563,9187564042126802657476),(571,77077913376038260135559344),(573,121509860581509),(578,846763051743076492),(579,7600977380114030616710),(581,89464975092337560468619289),(596,1148557009912176828),(597,77380587629366377950445736),(601,9335065910729531097228),(602,5050887035553782858534216700076057),(603,631421964071223011381980946589),(606,1139543212715417788),(610,77380587593332631518183569),(613,86321931657268),(615,8191340761509711290510),(616,8892344049661161619596),(618,423386198426705951),(619,89464347903039054343880729),(627,1148554810352263394),(628,4685909891718998056985),(637,8560320695475333529748),(638,1153061707037786271),(640,8523427207879213932722),(641,557135586046644744229106024583),(643,986391683158745236),(646,9408852908469007302810),(647,8892371100950639263949),(648,8892402629997261094961),(651,77077913371533560258347208),(652,262472305979671133941301526556),(653,76473782543651417588211860),(654,1139528366891671624),(655,4685936913317500477462),(663,1860056472676524094),(672,1148557009375387855),(673,9408956492909435781240),(676,7674561691126296838279),(689,16710811720),(694,42540427933789595410130326321989599390),(696,140204713058509),(697,77682376290318932411252872),(700,990895282786115731),(701,89464237222577361335427080),(707,15436906723),(720,54500457445390403898905619738776354820),(724,131955757621360),(725,111225861386506744732450857),(726,100616656429108),(727,89464679944432381115809817),(728,118209782145156),(735,986375740105851020),(736,138551887863880),(737,138550612819992),(744,1121526065091354845),(745,1153061709319749852),(746,1148557009375445212),(756,1139537163924217958),(759,1139533865389334624),(760,1139536064412590180),(762,76171514195261264894460068),(770,138003474841748),(774,1144046262788145343),(775,1139537714687090857),(777,1148557009912447198),(778,846777897163571333),(779,12819341489),(783,206716306792489),(784,1033125766064871907334),(794,1135039063399366828),(795,136349643104280),(796,1135039063399170220),(797,138555175993397),(802,1843224),(803,136350046290040),(804,846826251026898296333595844695),(805,8560320698772861632646),(816,1080995317645164718),(817,1144046262788145326),(818,1144045712428351662),(820,139653010145305),(821,136901412257846),(822,5192893617573409778599407530746038),(828,1540300897656692758),(834,8117450179332826775684),(835,131949516423255),(836,138548666663009),(843,136903559741526),(869,1144052860663316666),(873,138555176222744),(909,572010484828921878),(922,1044961022799282309),(925,1823994134176776196),(926,1842008532686258180),(928,1724948482781536326),(930,828762948898160788),(933,1139531116677685405),(936,572010484828921881),(943,103367843513964111937658905),(945,3547417),(953,3350823),(955,9408979025202968649887),(956,3449129),(957,99136086640974748803276808),(959,3547433),(967,163281637924886),(968,7674633757517367353480),(971,3547447),(974,571990141716267030),(977,3547457),(980,3252549),(983,314470926228392185669124931588),(985,314470925933311835585707646984),(986,3481929),(987,3514697),(988,14942340130748496445506),(990,14610298737421724516418),(995,631419243840446821343193063596),(997,1148531716178305178),(998,1144000075715584025),(1000,3514711),(1005,963850593599782998),(1009,3514721),(1011,255046176679795866753950859272),(1012,197370860912734),(1013,3481959),(1017,684627416702812184),(1018,307042076661112988414421516332),(1020,4827783005190447967763901656973446),(1021,1008886589873487968),(1026,3481969),(1027,569509848836932697064733999257),(1031,71937838568131166416920721),(1038,1116972980930379896),(1040,314470926191642825358326612016),(1053,77077913146324987896111249),(1054,68915560935102388437680265),(1069,138554573168781),(1070,1117012568181407864),(1077,1148557008301383839),(1083,42207532655818064223487422192606650504),(1087,1139547611097530552),(1094,1819524075560099884),(1099,9335137996365679403184),(1104,711649014467035166),(1115,1121500773102297223),(1119,631418941572030871145016451222),(1121,1035953269896061033),(1124,125354929758238),(1125,596759340149382546285063635079),(1130,8301958157414907936913),(1142,1144046262788145329),(1143,572008833883758614),(1155,69824827285535),(1166,84628017435285879810891796),(1168,77380144857964065217847501),(1170,1148541615004549255),(1171,1148557009174143198),(1172,1153061709319733421),(1175,9408924968812025708689),(1177,9408668240540568223894),(1196,981902380337037398),(1210,139654620758117),(1222,440756830163169145189180882972),(1233,1540287703718486089),(1234,828761848849604741),(1235,855785096552554646),(1236,6936804533563372576901),(1238,779213455781740692),(1239,42207877481547381159018756632776679560),(1240,3383639),(1242,9335097462319832735908),(1244,1071984270166614182),(1245,1720444884228038718),(1247,66498963570875804693971084),(1248,188574767759422),(1249,8560320698774472663204),(1250,6789163011584847675537),(1252,3383679),(1253,6936791010669057171596),(1256,1035913686403563617),(1257,1148557009912430812),(1258,711652309847171095),(1259,136349710483528),(1260,10268639304),(1261,8053653528),(1264,1148557009375428796),(1265,34155954870293305429254217),(1268,31133566520765789206003734),(1269,9408668240539762811030),(1270,9408668240540568117398),(1271,12618036865012607426579),(1275,210015244501047),(1278,7674768858908179153032),(1281,9445872513899069612189),(1286,77078356138427326098120900),(1287,7932928714643804070023),(1289,103366442524819),(1291,77076068480927015890034836),(1293,9445872513898734067869),(1296,105015844151461),(1297,7268863929193220677766),(1299,1080967826297438376),(1300,8486529178192438960152),(1302,1139511323186667673),(1305,140200551833772),(1306,120959433859220),(1308,1148557009912398008),(1309,1153058409375244457),(1311,3383655),(1313,9335052421375286984858),(1316,125354527137816),(1317,1121498015665127448),(1318,138548666081304),(1319,170432825581606),(1321,628941247698974383220349649038),(1322,1044961022799585444),(1323,139100905914525),(1325,125354526547992),(1326,86871619936280),(1328,3449175),(1329,69824827088921),(1330,4685981958111276752969),(1331,6789226077373397647508),(1332,10330568524683177787400),(1333,3449161),(1335,572008833883758630),(1337,8449437548707872874653),(1338,3481897),(1340,139100905971886),(1342,2810167),(1344,31435539689723368883929156),(1345,3800421132487614603286),(1346,136900472274968),(1347,75262642718388286111776792),(1348,69825297047590),(1350,9445818464106941382829),(1351,140204578291884),(1353,136903023714438),(1355,257515709381291302889053274120),(1356,34155733401264832295256072),(1357,9408839379524156366998),(1360,846777897297813668),(1363,9408965508355497320607),(1364,1040433780048076967),(1366,1121496924677243028),(1367,1148557009375502556),(1368,103915996954781),(1373,7379454324941129851014),(1374,828761849185280148),(1375,1148518522441425049),(1376,67404108413587084887031944),(1377,74959046177398833338679416),(1378,1121499673590669476),(1379,1121500773102297238),(1380,9335097462319832473764),(1383,1148548761561579679),(1384,7674638264415529607304),(1385,1153061709319880894),(1389,108202661339699891323461673),(1390,7674638263315883761806),(1395,6567757048903082606739),(1396,100615985537171),(1398,1148548761762881695),(1400,4868332964281059952613237246247048),(1402,594278926303840326245927731336),(1404,9445881516149314019487),(1406,7010478906672111837326),(1407,124258908332187),(1408,6494042135699504857224),(1409,7674552683927042113669),(1411,1540287703248609302),(1412,76169374120719644240347284),(1415,138555176222816),(1416,1121523316177813670),(1417,963857191877664901),(1418,8117414164280441471121),(1422,900799093062967305),(1423,9445881521098324426911),(1424,9335097462319832539309),(1430,38387564205347329960124464),(1431,828761849185206425),(1432,846777897163571353),(1433,9334881263145278742681),(1435,1148557009039925468),(1436,136904230830152),(1438,846777897163235461),(1439,76472675441738631336927380),(1443,1044962122310688903),(1444,1071983720276738214),(1447,1022418282630906004),(1451,8523224525002509566087),(1452,67102135271649454511538321),(1453,8449437547608159715461),(1456,828762948898250902),(1461,8191183131675536384150),(1463,9408668240540769550486),(1464,8117414159882394960005),(1466,77380661434328480975610037),(1467,792725353370058887),(1468,138555109965949),(1469,8523413689382341042342),(1472,77078245372382394145038486),(1479,125355601207437),(1480,1080989268317249641),(1482,16913301625),(1486,1153060608666992797),(1488,455617249381100916695742120071),(1490,860283745827127432),(1491,77380661420845722727334094),(1492,633900261816956547207403921528),(1493,564567155771016743521914953876),(1494,9445872502354197463197),(1495,13577880060690827116592),(1500,77380587638373577205186729),(1502,4464580466589988847624),(1506,1026918033095172228),(1508,139653278580857),(1512,1121496924677243037),(1514,125358687854678),(1515,9445881522749269713084),(1518,6383334645262242160775),(1519,9408965504507206557855),(1520,1080994217999245484),(1523,68916889231292180689494173),(1524,136354743689336),(1525,74960337607122626161082516),(1527,77380661434346622716108958),(1528,1148557009375445182),(1531,950360688592978068),(1532,9445746397716005118097),(1537,125359358943328),(1538,120960709066900),(1540,108312969494662),(1541,99135754568056224505602065),(1542,1117010368755073121),(1545,631425591586668718407550746814),(1553,7932955736241568268447),(1555,136354744500320),(1559,8892262985418564313228),(1564,1148557009375109293),(1565,1148548762098712766),(1566,9335115471767049961629),(1567,227053312335894),(1568,1139547059999326328),(1571,8892262976071775912072),(1573,9408979020803177095327),(1575,138553498476640),(1577,9445881505703953555615),(1579,7010555477762455486575),(1584,8855446076609772716231),(1585,1130504673687797908),(1586,99515802632220),(1587,564557484106178380711255556244),(1589,126459139039334),(1592,138552827387990),(1594,8117490733720443977873),(1595,1153061709319905485),(1596,7674638264415529607308),(1597,8892267488468435869836),(1598,9445881521099196719263),(1599,9445881521099398045855),(1601,8523224525002509770911),(1602,828761849185288349),(1603,6493970066010503446663),(1607,12101960372664677203976),(1608,12102005474083973177412),(1609,10604445793),(1610,936845489248256133),(1612,9445818456959444689053),(1613,9408961004756541432034),(1615,1080990367828877417),(1619,9445872513900143747292),(1620,6641530511650326749316),(1623,59848285192545700758487175),(1625,72846230123373860933148820),(1627,7674638263315883761800),(1629,120960977502356),(1631,8892375604550803300525),(1633,1153058409979633848),(1635,1153058409979617464),(1636,1148554810352246968),(1637,6789108968389319204997),(1639,1121526065091354820),(1640,6457112614357020278920),(1643,1139547611097505976),(1644,69520245219352135872135336),(1645,1121527164602982497),(1646,1153058409308528824),(1647,77380661294714143680905388),(1648,314470925933311835585707712529),(1649,227054990180374),(1650,1035925232349929606),(1652,8449437547608159789189),(1654,1540278906014588953),(1655,206716307120201),(1657,1126026915805282482),(1658,981897982155882520),(1660,115461677083684206663426110),(1662,1139547611097522360),(1664,4685936918815998140441),(1666,9445881516150320775343),(1668,9445881505701805940886),(1671,227059285286982),(1672,1148557009375060127),(1673,99516138307731),(1674,1013429776952729733),(1675,77380144857966262831538351),(1676,4464580488032411901977),(1677,9445818456959444811921),(1678,9335137992517187502225),(1679,45943830283361617287807000),(1680,981889732597473426),(1681,9408924968811890991249),(1685,8301967182757513912470),(1686,8449455562006065258644),(1687,9445881521099398504670),(1689,3800421132487614603289),(1691,9445881522748464226476),(1695,9445881516150522241214),(1697,1441221703773904944),(1698,1153060609606402205),(1700,9445881514501254660255),(1702,1139548160517439645),(1703,1697904892972556313),(1704,9408663734191356371094),(1705,1153061706366836926),(1706,124809335308436),(1707,16710811672),(1711,9445881516149313994911),(1712,8523395679382683246727),(1713,123707272921142),(1714,1612420065218322502),(1716,9335137996365948010660),(1719,77380661416341023722627262),(1720,1396185709312139289),(1722,8781695141208057700527),(1724,1720444883154165815),(1725,131957436235919),(1726,1135039063399170237),(1729,210015244632119),(1730,887310293809905828),(1731,8892253978219175354504),(1733,85772108308504),(1734,136905304703000),(1737,819740900598399001),(1738,9150292209824074612856),(1743,111225344864159682557190192),(1744,1008926177124515936),(1745,125354795368545),(1748,9408852910117267636248),(1749,1153060608667254963),(1751,824258249356419222),(1752,846777347407683748),(1753,8560329705974398263431),(1754,119687567288493311217205314),(1755,1031424932129742981),(1756,9408965508355497320620),(1757,990907379897245829),(1758,1148550411634647206),(1761,1071984270166999175),(1768,1071984270166999111),(1775,1860043277261791305),(1778,89464347903039054343864345),(1779,4686017987458655248425),(1782,106390158108042179981795401),(1783,1661884893657489481),(1785,572008835561480217),(1787,210015244632123),(1790,1441214007326769193),(1792,855784546662424726),(1793,572023680109625406),(1799,7010605008561659625614),(1801,13577312604388730732561),(1803,67704494910301063121977368),(1810,824258248752439446),(1812,59847953106111429574983815),(1813,1148550411634647238),(1815,9335137994714801275044),(1817,1035923583082487951),(1821,9445872508950931685533),(1822,1085497268072390852),(1830,54709649410832983379918876),(1832,13577312604388730732585),(1838,77078356079875580388155545),(1839,7748333607848509722282904150597726),(1840,111225344864159681416372293),(1842,77078356138423477673042079),(1843,140200551743647),(1844,8818584112558756847766),(1845,59243416400319521383055493),(1853,1040457421158785193),(1854,83572547641368),(1856,6494042131301458346120),(1859,783720903834050715),(1860,76472675441731484377055377),(1862,1031427681043259561),(1863,105015642783903),(1864,999886538518151231),(1866,5132011720999380514724000937722004),(1867,981897982155915292),(1868,77380587552798587014054061),(1870,9445872513898734067886),(1871,6678405983748827086872),(1876,1040432131384615062),(1882,8264965591174996852832),(1891,67102135280663800726134934),(1894,9150409306713055330424),(1897,4706048928651060985213798170566822),(1899,9150301217023463555192),(1901,9150598491985956544632),(1902,9150598490336890331256),(1904,9150598493085333971064),(1908,9408956492908697215096),(1915,6789217066326187810969),(1921,5050894465311299326956853083291785),(1922,1013431426018943123),(1923,74962182511230070920511590),(1924,1148555357825917087),(1927,72846340961487380228178089),(1932,136349106503705),(1933,74959267587872811111186552),(1939,76171182140351089174880404),(1940,4685981958111478079561),(1941,6752310067929776644246),(1942,8560226109437797523465),(1945,77078171661973341225738360),(1951,77380439942792452984569952),(1952,136354475212825),(1953,591805162288193768964094099480),(1954,963883583378350223),(1955,1130507972356915350),(1960,1121523316176773159),(1964,851279296895164548),(1965,837764099362381959),(1967,8412724196295184293984),(1970,8412471985919958523928),(1975,8191210140077751648279),(1980,8892267488468435869832),(1984,9408979020801432281245),(1986,123155772080153),(1987,810742502202318983),(1990,38387195238940657974698025),(1992,1139540463332327612),(2002,8523220018653901873302),(2003,136350046027801),(2007,111225861422538290866479152),(2010,10470228065),(2011,9187519006128850985095),(2012,42540468493656437207782447438632296568),(2013,1148554809681158351),(2017,8486511172590022500448),(2022,65894058146376852752597022),(2023,124809201172684),(2027,136354743648309),(2029,139653077254264),(2031,125359358738485),(2036,136904499265589),(2044,557121078272726585324201902213),(2046,8191286718314182787217),(2047,8301967182756440096913),(2048,127008962584740),(2056,123157516566553),(2057,123155906297881),(2060,1026935627428962436),(2062,136349911810073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165c319815f19e9 0x196432d841503f6 0x21444e48d7908aa 0x73c0e18801109e) (w 0x3442f85df1b3e 0xa442a82b710c2 0x336c31e85e70b0a 0x13c40bc8067040e)) (q (w 0x81432441799492 0x15144128a6114de 0x139c22a83831af2 0x21b435788650b0a) (w 0x81c006886102f2 0x344c033417989ea 0xbe64e1836085bb 0x3418182591935))) (q (q (w 0x406080806684b3 0x5e60bc84c91aad 0x12a416a850119e9 0x2c8453c8e9d04c6) (w 0x1c4c51c865b0672 0x179c66d8fbb0d7e 0x13d443288710b0a 0x81c014800d0606)) (q (w 0x12fc1b0432f82f2 0xce425c8cf305d2 0x340148cdd0606 0xba450d8fb485d3) (w 0xce4103817910e2 0xa4006830319ba 0x1b043618f4285d3 0x2c841038cdb05d2)))) (q (q (q (w 0x341818cdd0672 0x179c0bc88710052 0xbc422242e98b0a 0xba431789b5199e) (w 0x341818cdd0672 0x16140bc88710052 0x18bc0b842e98bce 0x179c2c2841b083e)) (q (w 0x1baa19bc17910e2 0x148c2578cf305d6 0x14e461e43458d82 0xd1467a8fb50cba) (w 0x21c42c981171642 0x336c2f3858502f2 0x14c7344117840e 0x34181805388d6))) (q (q (w 0x336c2f385850052 0x14fc2674369840e 0x11fc2ef88211f6a 0x295442f437b856e) (w 0x198c30682a306f6 0xe0c08b836919ea 0x70c42885e70b0a 0x21c4174871f10da)) (q (w 0xa422a885502f2 0x81c66d863d001a 0x12bc1b34117866e 0xa8c1bd885f1f6e) (w 0x108c33183fb0c1a 0x21442f385850706 0x215438f886d0386 0x18f4006802908aa))))) (q (q (q (q (w 0x1b741b0820719b6 0x45c667863105d2 0x33d208bc17910e2 0x214419b811700a6) (w 0x16142f38cdb0386 0xa4103830310ca 0x14e27a800d065e 0x174a08bc2270381)) (q (w 0x1c15441c18e26 0xa435a84f510e2 0x13c4029858902f2 0x2ac1cd81ae8053) (w 0x1054558840480a7 0x3c40b0805302f3 0x5945ef8178840f 0x26420a41798d8a))) (q (q (w 0xed2174c0530316 0xd9408b432f801e 0x1e7208bcab106d6 0x9d40534337856e) (w 0x110a053c0c5017e 0x7544a942758026 0x3c14290827486cf 0x5413a43698a62)) (q (w 0x63404984a684eb 0x33b21bdc00b090e 0x1e5c530830d1ea2 0xe0c6c1882b104a) (w 0xe4600680290232 0xbe62f3858505f1 0x41c55881a318cd 0x71c0dd8887114e)))) (q (q (q (w 0x1a6c351821f1a5e 0xbcc273864d02a6 0x210c2f680670dde 0x54e276802903a2) (w 0x58c6d08189185d 0xbfc6338537171e 0xddc10f8ab10302 0x41c34d86a30b0a)) (q (w 0x16cc2488a928303 0x221c0c0866d1b86 0x13c42f68303038e 0x74442180671986) (w 0x54c22a8907114e 0x3401484e312a6 0xe440cd418189da 0x14fc0c0863d0347))) (q (q (w 0x254c0a984551be6 0x1b34006802909c6 0x11847bc415389da 0x370c1048289011a) (w 0x258c2c284b50622 0x210c0d1863d0d5e 0x115448388a703a2 0xc0c46e81530e32)) (q (w 0x254c2788067028e 0x17b4006802909c6 0x36120a9c4ed12d6 0x39ec0fa8f0f068e) (w 0x6062c2840903ba 0x77627686cd0555 0x19c2f683330302 0x54e276896b02a6)))))) (q (q (q (q (q (w 0x1c31285d10955 0x2c3c67e871f0666 0x13c4033896b02a6 0x54e27684e312a6) (w 0x19c35c82451f09 0x19c073802909da 0x66a073c02909da 0x71c014418183ea)) (q (w 0x1ca40c0808a8413 0x54c33385f31476 0x19c27680e7161e 0x22c10488868117) (w 0x216c1dd408b89da 0xe4c0b88259168e 0x1abc4b185851f76 0x6060af8b0f0cce))) (q (q (w 0x404c0c085e70335 0x74442181c7110e 0x138c278808b02a6 0x13b401480e7161e) (w 0x1ca43578f3e8117 0x2c3c333859f0116 0x22e0a984ed01ce 0x37940c0c3a30f1d)) (q (w 0x177c014800d0232 0x5b420a4209856e 0x11540af865b1b42 0x16d4235863d0346) (w 0x6042d782050b6e 0x8240ef82ff0d46 0xadc80986bb06ae 0x23740e38887020e)))) (q (q (q (w 0x13c44a1808b0666 0x138c4a9811902a6 0x39c587800d0052 0x2f9a0b6c06709da) (w 0x11ac6d0853705f2 0xb9c4dc85b70a0e 0x60608386a30d4a 0xbfc1b585f50335)) (q (w 0x16bc0ef82050302 0x2c3c33380291bca 0x237415b89430bbe 0x35ba0c0c1070666) (w 0x26c0c98ab10cb6 0x57c0ae8da10a6e 0xea41bc838308aa 0x210c0c08a750f42))) (q (q (w 0x221c083816d03a2 0x237480982b7038e 0x22c19986b90d76 0x13b4278815301ce) (w 0x22e0338029001a 0x39e20686b90489 0x22e01481d50115 0x19a0a9c1d50051)) (q (w 0x3fc01440e781ce 0x5b6083806682bb 0x9d20c0c013065d 0x1c4c25486e909fe) (w 0xde47b741a38d7e 0xe2c183830b114a 0xb8407185628413 0x87e01481470116))))) (q (q (q (q (w 0x22c17080e304dd 0x8aa12cc029028e 0x9be58882411f0e 0x1b74235865d19ba) (w 0x333c1b089590c62 0xc0c25f85230a6a 0x13b44a98cdb001a 0x51c04582e101c6)) (q (w 0x9ba155c2590052 0x34181846b0cba 0xa22137c08b05c2 0xa262c2800b069e) (w 0x68c317834701d1 0x98c33189d30ba6 0x3a62f385851d32 0xb9e25786c119e5))) (q (q (w 0xb9c0b8862f12b1 0x44074826105be 0xa240ff82410632 0xc0c66e8e9904de) (w 0x22c17080e3001a 0x179c2c28029028e 0xfec14e8ed281d3 0x942120c66311da)) (q (w 0x98c11084210962 0x904235865d1622 0x3fc46d860f03ee 0xfdc07486b90e26) (w 0x336c2f38585043e 0x13b44a981cb12b6 0x22c17080e304b2 0x3a61558029028e)))) (q (q (q (w 0x8843da814911b5 0x94410483b10f26 0x2c44131820515fe 0x11ac238865d08aa) (w 0x336c0068fbb08de 0x87c0e5895b08fe 0xb8407184ed12a6 0x1cd401481470116)) (q (w 0xee42c285e71592 0x96407483610976 0x38c0ae88da81ff 0xa40a3808b05c2) (w 0xd1c0d186628293 0x3c0c025415d84c2 0x290c0a4815d1552 0x3fc4ac82e706a2))) (q (q (w 0xbe41b08ac90976 0x72c4ad82ab01d2 0x179c276895319b6 0x3418182590b0a) (w 0x51c04582e101c6 0x3610f83f70052 0xa6293853b04e9 0x9d2006c4e30019)) (q (w 0x22a025c5230a6a 0x54c587408b8d62 0x2c3a006c00d0116 0xccc033408b83aa) (w 0x3fe27a885e81d3 0x2b451383690325 0xb401980c70156 0x3252016c093006e))))))) (q (q (q (q (q (q (w 0xd2c36540338312 0x52630a8066806f 0x13e20a9c5691701 0x15a47fe415d8782) (w 0x18c07281508347 0x39626f82ee80c7 0x1c2a0a8c24f1015 0x2a120e5c6551a2e)) (q (w 0x2b1c033420983aa 0x90616b8066843f 0x3462083c10703b5 0x19a0edc3d70b96) (w 0x7e4033424f86d6 0x7b60f6806683f3 0x19a128c2fd00cd 0x269c0334259934a))) (q (q (w 0xa2617d806684df 0x19a155c32900cd 0xc0403342d785fe 0xb9e4e5806685bf) (w 0x42a177c9a900cd 0x40c033410b85c2 0x3c607880668207 0x19a076c0ed00cd)) (q (w 0x3f403340f581ea 0x426084806681fb 0x19a179c2f500cd 0x7cc03342f58662) (w 0xbe6192806683e7 0x19a17dc32700cd 0xbac03342d385a6 0xb5616a806685d7)))) (q (q (q (w 0x19a17ec36500cd 0x7ec03341f583ea 0x7f60fe806683f7 0xce217fc2e10681) (w 0xb8419d430185c2 0x7fe17081fe8617 0x19a178c2f100cd 0xdbc03342f785ee)) (q (w 0xc661b680668623 0x19a192caa100cd 0x299c0334327958a 0xcbe55880668653) (w 0x19a198caad00cd 0x2afc0334333967a 0xcee55e80668673 0x19a1a0cb0900cd))) (q (q (w 0x2dd4033434794f2 0xd3e5b780668697 0x19a1a8cb6100cd 0x2d3c033436196b6) (w 0xdae41e806686cb 0x19a1b6cc3900cd 0x2fac033436f9896 0xe2e5f3806686ef)) (q (w 0x19a1c8cc8500cd 0x280c033439398ca 0xece45b80668747 0x19a1dbcbab00cd) (w 0x29cc03343c198ce 0xfee696806687bf 0x19a202cce900cd 0x8440334421965e))))) (q (q (q (q (w 0x108e3a280668423 0x19a212cbd100cd 0x91403344439076 0x11166dd8066848b) (w 0x19a22acdb100cd 0x36dc033446b9b5e 0x11e6700806688e3 0x19a243ca2d00cd)) (q (w 0xe8403344959c4a 0x12765f780668743 0x19a253ce6500cd 0x3aa403344a99d3e) (w 0x12d673d80668957 0x19a25cccb300cd 0x3a340334415882a 0x130e50b80668977))) (q (q (w 0x19a266ce5d00cd 0x3bdc03344cf9c9a 0x136e599806689b3 0x19a206c40d00cd) (w 0x3ee403344e79642 0xf1e1e3806689ef 0x19a071c2e101c5 0xb8422d405d80ba)) (q (w 0x3de07b806688b7 0x19a090c12100cd 0x5f4033435986b2 0x166170805882fb) (w 0x19a27fc2e11951 0xb841ba45019662 0x6e00d806686eb 0x19a28ac2e11eb1)))) (q (q (q (w 0x924033445388a6 0x148650980668493 0x19a001c00300cd 0x192c03340c18182) (w 0x158e65f80668a4f 0x9e2021c04300cd 0x5fc033427985c2 0x34e069806682ff)) (q (w 0x19a0bdc17b00cd 0x2403342e18966 0x12ce63180668013 0x19a02fc05f00cd) (w 0x3e4033458b97ee 0x164e2e1806681f3 0x19a219c43300cd 0x9c03343ad875a))) (q (q (w 0x100e2018066804f 0x19a204c40900cd 0x81c0334345868a 0x5e60bc8066840f) (w 0x19a174c2e900cd 0x41c0334117822e 0x41e24d80c680cf 0x16be09d81350fb5)) (q (w 0x1496292853704e9 0x16ce009800f1f99 0x16de36382d50d4d 0x170e1978b150829) (w 0x10722e8c4c300b9 0x6b442e80a902c2 0x3b3425b81a30362 0xbf416b441d8732)))))) (q (q (q (q (q (w 0xd942cc42fd85aa 0x131c225859a8baf 0xbae1e486a505d6 0x14e1748053065d) (w 0x21ba174c5150b35 0x5841ae444b8566 0x1b142ae87088a2b 0x4742a389e88b37)) (q (w 0x104e209896e823b 0x99a0a7c14f0325 0x17e42ca41e183c2 0xe2a133c3c30c4e) (w 0x14e407c851b0d3a 0x167207cc31102da 0xaa21e1c5ff03ea 0x51c154451b8d52))) (q (q (w 0x146e0a3851a8a8f 0x25722f3c4f512b9 0x73c44245ed9aae 0x17d61208ae68be7) (w 0x229408087db024e 0x13bc0e189528bff 0xad40358bbc8c07 0xc144a088410bc2)) (q (w 0x77c0fe87db09e6 0x179c08082df0a42 0xc142ff85f28a43 0x13bc4a981d71082) (w 0x17fe452810103fa 0x210427781d712a5 0x22943ed83050c1b 0x11143718c708c1f)))) (q (q (q (w 0x90430783cf0242 0x17fc1b2858b04a2 0x229408085e70a42 0xa0437186388a43) (w 0xf3c09084450972 0xd9412882eb0b16 0x2714306428183ea 0x236c1fd8281024e)) (q (w 0x2502140c1010a42 0x180c14042eb89e6 0xfee14b87108503 0x257225cc1d31081) (w 0x18940b8452197aa 0x17ba29ec53d1f9e 0x1aa448b45ff8a56 0x12bc0b6823e8c07))) (q (q (w 0x7362798cf5039a 0x74c11fc6a91095 0x124c24486ad039a 0x12e443041cd8942) (w 0x138427981cd0002 0x148c29e41cd8942 0x1ab41e141d38a72 0x12c425781808787)) (q (w 0x12262f78c4e8303 0x13ac0e6849389c2 0x124e2758492839b 0x104402480470645) (w 0x9a602a82688943 0x12e631481fb0b39 0x189435481eb051d 0x189424984390a8a))))) (q (q (q (q (w 0x189463841eb89e6 0x7ac638428f89c2 0x26120f5c62509c2 0x21c435684b51a02) (w 0x18940f5828f0d52 0x7ae24984f3078a 0x169a147c3c50786 0x1dfc51f82391e5a)) (q (w 0x83435b88151016 0xf0e46d89570b9a 0x1734106837d0d6d 0xdf4354898486fb) (w 0xdf468088e086fb 0xf0c00084390002 0x38f42ce81df051e 0x17e427983c503d6))) (q (q (w 0x7ae24981cd09c2 0x13cc147c1d50871 0x74a1bec0010926 0x1c54557868f08de) (w 0xf143128571141a 0x73463884eb0bf2 0xdf427081eb12c2 0x242c000860283d7)) (q (w 0x14420f5c1eb09c2 0x8142d282370c7a 0x22942d78e8f03ca 0x202c0e1877f147e) (w 0x236c2e686b7102a 0x42f481df03fa 0x84414786251c5e 0x138427981eb0006)))) (q (q (q (w 0x130424981cd09e2 0xf142fc86ad0972 0x84613484a083cb 0x1dc05289bf0371) (w 0x8441f18e8f0822 0xf1c2588181076a 0x355419a8cbb04ce 0x12e40f28493039a)) (q (w 0x1ab416983c50bf2 0x3a3c108407783d6 0xf142fc84b9039a 0x29635681eb05a6) (w 0x298c4d08a330421 0x257c20180a51162 0x73427084f310e2 0xb4c1e285f90972))) (q (q (w 0x29603b81eb0d5a 0x38bc2ca82f71f21 0x7942fc83c50c4a 0x29203bc0770d5a) (w 0x276a03bc0770d52 0x13ac4b683f703aa 0x6e62788077014b 0x736102820d1e0d)) (q (w 0x5f20f2c62f01b5 0xbfc0b6417d8556 0x1a7434f815d13da 0x1dc123415d8a6e) (w 0x1c7469f40779186 0x8460fc82d683d7 0x30ba123c1fb05ad 0x9e2133c4430126)))))))) (q (q (q (q (q (q (q (w 0x31d213cc09b00f6 0x1394038428f8a6e 0x39446e817311b6 0x1c427688e480e3) (w 0x39410488dc81cb 0xc9a038c07111ca 0xd441a3826303f6 0x40c0c940e58556)) (q (w 0xc4437641738126 0x15645fc41fb8e46 0xbde26f88608413 0xcd600084df1281) (w 0x116a1bec4ed1299 0x443743c38296 0xf1627684ef10c2 0x148412280012039))) (q (q (w 0x40721e2c3c509da 0x1484000886f01f2 0x1c8c390871709de 0x71c04443c5878a) (w 0x841e2426d84da 0x147a010c3c50d5a 0x13bc4b643c58232 0x3ec44881cf078f)) (q (w 0x6042308cae87c7 0x3b5c26384b1076a 0x2f4049809b2032 0x1c04182bd0f22) (w 0x60629c8e890156 0xde4201c7410ded 0x232c028853f133e 0x2bc41f88437155e)))) (q (q (q (w 0x2f41e984610136 0x25b415e8791195e 0x132429c8e890156 0x2172028c0730302) (w 0x31418884610a0e 0x2e94149830b0136 0x14e474480ab072a 0x161417483108527)) (q (w 0xfc40a583bd0c5e 0x6c40d181651dd2 0x2ac14981a9085a 0xa4e00585391d12) (w 0x10b40d18aaf15e1 0xa4c71482990522 0x2ac182807300a2 0x60426485391d12))) (q (q (w 0x332c3e3830a80a3 0x18bc6aa83110486 0x3ba40a580ef103a 0x6a40d881a302c2) (w 0x9740af839b155e 0x14e474480ab04c2 0x20742318b028487 0x6c40b281610ad6)) (q (w 0x2d244c142938352 0xe5415089151f1a 0x90c4cf82930532 0x132429c8e890156) (w 0x75c42480510302 0x73c44881c3115e 0xfdc1f184ef12da 0x3ac40e424380e2))))) (q (q (q (q (w 0x11842348b030527 0xf5c20142e987e6 0xde414c85bb1306 0x6a44cf82530d46) (w 0x58429f8ee901ba 0x26c40e84b101d6 0x271419580bd0126 0xba41218083057a)) (q (w 0x3a24055826100a2 0x75c42484c90a72 0x73c44881c3115e 0xfdc1f184ef12da) (w 0x267c34e83fa80a3 0x131c0ce80bd174a 0x24541e780930e36 0x4340958ed702aa))) (q (q (w 0x3a24055818100a2 0x224445788490a72 0x25b40e781c303ae 0x1461f183f709de) (w 0x1e0418085000d 0x2072042cdb300e1 0x556038807d00ea 0x275c096805112b9)) (q (w 0x4e42d687f280a3 0x130c18d412d941e 0x6e442f418185a6 0x90e4338a290b96) (w 0x3d9417c812d0955 0x4b616982430006 0x3ed2121c0030565 0x21940fe87f315d2)))) (q (q (q (w 0x218c0e188510d56 0xb5c21d886109be 0x32a0bfc17f05a6 0x5fc18882e989be) (w 0x362a0bfc43b10c2 0x88c795432b8622 0x164430343f18282 0x18ac29a8693180a)) (q (w 0x102c3328cf50936 0x8e42b2855f054e 0x9a410284dd046e 0x1c40a084ad1846) (w 0xaca11bc3f103be 0xb5c11b8e8f0086 0x2054428877f0656 0x1ad427086b70386))) (q (q (w 0x90c436812d05a6 0x30417c84df10c6 0x10ec430817f0282 0x4b40b682e8825b) (w 0xba2096c43b10c2 0x199c26f872b048a 0x10ec43086b5025a 0x5fe354886e825b)) (q (w 0x1c211bc6b513b5 0x179c19042438976 0x2ee465342a78d6a 0xa9e153869685d3) (w 0x87c1ae813506e5 0x120c709432b8766 0x14ac557802087e3 0x27dc29f8d1c87f7)))))) (q (q (q (q (q (w 0x202c0e889c91082 0x178427788610d6e 0xba424980711282 0x242c1fd896117aa) (w 0xba6391852b0ade 0x229412282090785 0x7440dd88851082 0x1a6c34e86c1038e)) (q (w 0x7a42778ca710c2 0x12f431287230a56 0x7a62f38bd50c4a 0x99c2e1872d18a5) (w 0x7d60fa80708787 0xfee076824104a1 0x105216ac2d506a9 0xd567bc8443196e))) (q (q (w 0xa22201ced70361 0x1aa4004440b8d3e 0x10b627a89968823 0x250c42182b90f65) (w 0xae64b5897112ca 0x267a21bc6a91121 0x1dc189445b8d52 0x1e603c807080ef)) (q (w 0x1152189c20d152d 0x157c6d0445583da 0x13842f7446f8aca 0x6b40548f1a8907) (w 0x176c4c144a18362 0x85c19744ab8b8e 0x12d617c82d30636 0x2284049807b0179)))) (q (q (q (w 0xc6c09781250536 0x28cc1a784b5100e 0xce4169824f065e 0xbec169850105f6) (w 0xc0c26783391062 0xac66844b98dde 0xcec3f984150126 0xc6c25481350662)) (q (w 0xb4c15583b3043e 0xdac05e43b38732 0x85c25dc29106d7 0x101404984150156) (w 0x4d425487f304b2 0xb4c4f6831b0276 0x2a411744bd8732 0x159c1f281b104ba))) (q (q (w 0x126c39644c18732 0xa7414880c30e16 0x14dc0ae80670156 0x1304430800102bb) (w 0x10040d18cf50136 0x21bc1cc82d30646 0x2f403f84f8899f 0x672288c0ab0126)) (q (w 0x39aa28fc56908f6 0x64c1e5807f05e2 0x24c23d8cf509f2 0xb5c01580be88f7) (w 0xf0c39681851aa6 0x14c0cc847b04ce 0x24c000815f0a3e 0x4d443084a90fe6))))) (q (q (q (q (w 0xbe4267813f0276 0xe641d9886f097a 0x12e4649882d1f6a 0x15bc0e781c303ae) (w 0x13b40bf405385a6 0x14c431886b0b26 0x85624c82148333 0xece1818a8702fd)) (q (w 0x8bc43782ab063d 0xb4c1d983970d52 0xaac1388ba08767 0x93c04c886f064e) (w 0x9c61698a330d52 0x24940c8850b0e21 0x12641b486610026 0x2ddc05f82c7091e))) (q (q (w 0xf0e02780490132 0x7ac25189fd0025 0x314247801288f7 0x5a423d82cb079a) (w 0xf0c547826305aa 0x1240278223065e 0xb4c1d982710646 0x16041a64169909e)) (q (w 0x249424784a30026 0x36e2138c3cd018a 0x249412e82970a16 0x1264033818d137e) (w 0x5b429680110176 0x36e436280128177 0x24bc165829708e6 0x2fc04c809b124a)))) (q (q (q (w 0x2ee29682710176 0x11e0268055008e 0x6fc4168169109e 0x21440db86ef1a3e) (w 0x13602988630332 0x93c04c8485029d 0x15446dc414f84be 0x123c24c8cf50d8a)) (q (w 0x97e05e80bf052e 0x2fc12f84a30595 0x197c239425f817a 0x33d4171848f0aae) (w 0x63c28684eb065e 0x1fcc06a80d70a5a 0x97e12f809b0126 0x9c643184eb0119))) (q (q (w 0x97c13884df1625 0x33d212fc14f10c6 0x9c63628a8f015e 0x2c4c1cf85551b72) (w 0x9c46d48db88597 0xb2c3f980d511aa 0x12a40a7825f016e 0x347c4318169009a)) (q (w 0x6dc42780530dde 0x66442881bf105a 0x1fcc06a82d4809b 0x53c177840b04c6) (w 0x60413784b5042e 0xbe442784a90986 0xb0c0f68248816f 0x87403a831b1466))))))) (q (q (q (q (q (q (w 0x20b402682f9016e 0x66442881b7037e 0x7b4210404d85a6 0xd7205bc2fb05a6) (w 0x2dc1a781250b5a 0x2de026845305f6 0x6dc0b4c4ef114d 0x666026833900a6)) (q (w 0x1320b4c33902d1 0x2c0466c424989de 0x1ec51988070636 0x1fec2658093029e) (w 0x49412488871086 0xbec19c82d3025e 0x2dc0cc8169037e 0x56a029c053009a))) (q (q (w 0x125411780490202 0xbec05b805308d6 0x2ac719404d809a 0x156c1cc81b108f2) (w 0xc0c0a68875131a 0x71c0dd86ef05a6 0x249c1624053809a 0x155c10a85b2816f)) (q (w 0x87c45780b70aa2 0x33941cb829b053a 0x2de16988bf045e 0x26429680d30325) (w 0x2dc1918a33049e 0xb4c02988bf04ae 0x19a05bc04d0376 0x28cc1cb80990a5a)))) (q (q (q (w 0x12402780ba82d3 0x2dc0b4832304d2 0x13416988bf04ae 0x3c4450404f80a6) (w 0xd3c261821d04b2 0xbe423c89ed063e 0x6ec1698053009e 0x26c0ae404f809a)) (q (w 0x13044b68da10bde 0x100410f81a308f2 0x210c45383991aa2 0x51c169804f110e) (w 0x71c0dd81d503a2 0x2ac1b5404f809a 0xc5c672822f080a 0x24c081813b05a6))) (q (q (w 0x1cb438740539d6a 0xaac2888443052e 0x2de1cc82d30636 0x2ee20a832f0421) (w 0x25b42f7851f016e 0xb4c029831b0556 0x3ad404981030732 0x12d41774053827e)) (q (w 0x3ad41cc805305f2 0x14e4438843114e 0xc6c10b84550829 0xe6416982f9096a) (w 0x326427e800e816f 0x5762ad871d03d6 0x50c2c1843d0889 0x197c05d4199801e))))) (q (q (q (q (w 0x2c7c6a4869d0332 0x24205dc1030ab6 0xf0405a82a51ff2 0x7e401581fd082a) (w 0xb8a0ccc10305ae 0x34547fc847300fe 0x2d415287cb0122 0x156c37d8199065e)) (q (w 0xcbc04f839c80ff 0x40c03f8f09082a 0x156c0ae84b70176 0x1144293863480ff) (w 0x28408183cb1aaa 0x10f4047803a8123 0x40c30480910932 0x93c17884eb0142))) (q (q (w 0x3c0a180a10326 0xb4c155831700fe 0x12dc08180b710d6 0x4ec09a835d02ba) (w 0x71c02780530ab6 0x51c0e881d50376 0x1112007c399009a 0x102c0d78c09030a)) (q (w 0x2a9c14d869d0966 0x3c18d815719b2 0x4d405b835d0206 0xb4c2ad83990276) (w 0x6ec0e3804f00a6 0x1340a381d103aa 0x11cc27582e2801f 0x155c24780af0cbe)))) (q (q (q (w 0x63c28685b3065e 0xdcc06a80d711aa 0x11e0238b131142 0x5b41c882170301) (w 0xb4c296804705f2 0x14c007825709be 0x7540dd81c7009e 0x3e026814703a2)) (q (w 0x21ac44984ed086d 0x13c029800f10ea 0x7440ea81bb038e 0x224a007c04d028e) (w 0x21ac0e388910d52 0x164a023c00f001a 0x13e437804d8d52 0x3c006886b008e))) (q (q (w 0x19c3028bde808f 0x24c68a802d0a5a 0x345bc402d82f2 0x212a029c86b0006) (w 0x34c029855b005a 0xe6402e82d3004a 0x744435855b084e 0x4d41ae8047009e)) (q (w 0x4ac1cc802510d6 0xb6007800d05a6 0x6ec45783e11149 0xb40078003001a) (w 0x21bc3548d1e809f 0x34377804f00a7 0x13e0bb856f001e 0x98c2ba857d06a5)))))) (q (q (q (q (q (w 0x96401883b70316 0x80c1ae84d9065e 0x13c17d80410996 0x13e007800305a6) (w 0xbe402ec2030721 0x13e00782d3009e 0x28cc19789ad05bd 0xb7a03fc315072e)) (q (w 0x80c1978485171e 0x33c2e8800305a6 0x1c74203860a811f 0x30ec387835f0b6a) (w 0x2142048c00d0e22 0x5446a82571cfa 0x196c04885510aae 0xc5c1e0824f065e))) (q (q (w 0x3542e8807f011e 0xb4c02780cf024a 0x13e016800f0006 0x1fe0e381b710a1) (w 0x23e03f816f109d 0x13e016804f09de 0xedc199857f0529 0x80c66f832f0e3a)) (q (w 0x24c2e8800305a6 0x196436387108123 0x5cc0c5814302ea 0xfa413a409f8126) (w 0x196c38886c506be 0x24418b809f065e 0x1bbc0dd80528123 0x1fc2b7800f001a)))) (q (q (q (w 0x1fe016804f0266 0xe7c0a78a330121 0x214445082570206 0x4e40a0808f00fe) (w 0xb402781330aaa 0x6ec431402d801e 0x309a027cc93114e 0xb4001800d03aa)) (q (w 0xc006844b001e 0xbec02e407f801e 0x17600782d300fe 0x1fe0e781c310e9) (w 0xce403f83dd1c2d 0xb43778303028e 0x3ed4070407f80ba 0xb402e807f0123))) (q (q (w 0x23c0238090805b 0x584108835c808f 0x6b4763832f01a6 0xe640128fa50ab6) (w 0x59c450405d85a6 0x64c04c826302e6 0x34c197852d031e 0xc8a03fc229044a)) (q (w 0x95c169807f02d2 0x3c0dd802d00ba 0x34377856f00a6 0x14e0238177001e) (w 0x20b40d181110b85 0x5dc43184a903ae 0xa3a02ec04f0802 0x368417387fb0206))))) (q (q (q (q (w 0x75442181a30132 0x1054197805d03a2 0xe640128fa50802 0xb4c0238053009e) (w 0x302012c00f005a 0x92023c2fb0996 0x2282029c02d0866 0x3f40768017036e)) (q (w 0xbec020804700a6 0x3c01680250672 0x13d44b6400f85a6 0x22ba00bc4ef0386) (w 0x5e095801709ea 0x963fd81c31141 0x4cc0e185ef0821 0x5c46484ef002e))) (q (q (w 0x4bc092802508e2 0x40421984ef0256 0x9621d82f6802f 0x5c0ca81bb009e) (w 0x1aa420688b0805b 0x1241dd402d805a 0x2f458e82388083 0xed440a80310efe)) (q (w 0xa6c14884c70d6e 0x13ac03b8abb040a 0x12d418d8c0900e2 0x320c1ca81df0276) (w 0x2ba412883290512 0x65c296816d0722 0x137c016801705a6 0x20b40ea8842805b)))) (q (q (q (w 0x7440eb8862808f 0x4fc1a8839080a7 0x5c016804f05a6 0x16b405584ba80bb) (w 0x24c747831b0722 0x40c03bc36104b2 0x65c0ea848880ff 0xb6016801700ba)) (q (w 0x1fec1938a2116ed 0x40c078832f0132 0xc7c1a88e8f071e 0xb4c4b6821f0742) (w 0x2ddc5e2832680bb 0xcbc1ef809917ba 0xd4474781030952 0x21bc10f83a1063e))) (q (q (w 0x3c169805d03aa 0x11c027802d02ee 0x1fca02ec01700a6 0x5dc16984a900ee) (w 0x75403f8eb480ef 0x17409d813500ee 0xb4c0278053008e 0xda41bd405d802e)) (q (w 0x13442478499093e 0x2ac0818093192a 0x4ec148835d00ef 0xb4c1ca831b026a) (w 0x1fc169839080ff 0x1fc276864680ff 0x1fe00b802d00ba 0x17401680170111))))))))) (q (q (q (q (q (q (q (q (w 0x74427688488113 0x174016807f0112 0x3c0b683a0805b 0x2884192402d805a) (w 0x156474b809d0186 0x4ec0088d210356 0x46054838f1d1e 0x107c0538049063d)) (q (w 0x4ec00582d30022 0x14bc40540118152 0x127c447888319de 0x9fc061405d8946) (w 0x2a402e801104e6 0x71c0a688951116 0x3c74783790122 0x23c09d82d316ae))) (q (q (w 0x2440128017005a 0x2441368017005a 0x4ec1378017005a 0x4600b802d011e) (w 0x9ba02ec0011109 0x1aa4449805d027e 0x71c00b802d011e 0x1741c9834080ff)) (q (w 0xb4c0e3807f09be 0x4400b802d0122 0x5c0168091004a 0x32427680908023) (w 0x4600b802d0022 0x4415586a90191 0x137c02e402d802e 0x2440e3802d1126)))) (q (q (q (w 0x5c00882ab0192 0x5c04880c9004a 0x5fa012c0110556 0xb600b80110556) (w 0x1fe299862d03f5 0x21bc016812d0b25 0x441558017001e 0x5b402180f8805b)) (q (w 0x9400782d300fe 0x3d1c31782548087 0x2cfc695822304ea 0x14cc188816d0a0e) (w 0x1fe07c8e8f0276 0xddc0c780310a29 0x14cc18880d305c2 0x1c8c122407f80fe))) (q (q (w 0x5c007804300fe 0x9400882ab05f2 0x2d6412781728087 0x10440e407f8942) (w 0x26c63d832f02e6 0x3ffc76d807f1dc2 0x10625182d30646 0x30bc0cf8edb0321)) (q (w 0xcbc04c82c7034e 0x1fe25183951d1e 0x1fc0b98ecd0081 0x134404d8ee08083) (w 0x128c19781830156 0x3b3414580328113 0x3b6c7708fff015a 0x63a047c4a30a62))))) (q (q (q (q (w 0x10404fc16101e2 0x212403f8089011e 0x1fe0b6818e8083 0x22609d8fff0025) (w 0x26c04483b10d09 0x1fc0b2816d0326 0x64a03fc09f02e6 0x1fc747809902da)) (q (w 0x541da86a680ff 0x26c0098fcf006e 0x134403b85590aa6 0x3a3c16081830156) (w 0x128c169824f065e 0x6bc18a81aa8027 0x4c296807e802b 0x4e00780250086))) (q (q (w 0xe5474780a300cd 0x104009823e806f 0x74401280110556 0xc8a009c043005a) (w 0x6740d080c30522 0x26c46a803700ce 0xb4c2c1843104ea 0x94296820902da)) (q (w 0xaac00780430e4a 0x5201bc0130022 0xd740b285530152 0xdc24c837b04ea) (w 0x5b457484eb0412 0x4c39280250a5a 0x3c02180110556 0x4c11f88488027)))) (q (q (q (w 0x74400882ab0086 0x9144b74013805a 0xc4b1861b002b 0xde4b5863f12ca) (w 0x1aa44a1848312dd 0x2b4748404199de 0x14ec01486f508de 0xc442f7830f027e)) (q (w 0x186401b8c4f12da 0x5c0e88047004a 0x10440589c90e56 0x25b4007897112d6) (w 0xb40ea80130556 0x1abc00a40298022 0x3ebc4b2800312c6 0x10440888050052))) (q (q (w 0x1c4395896b056e 0x3c4b8802505f2 0x44155801312da 0x397a00ac02d03aa) (w 0xb5c17e832f0312 0x122c26b81df040a 0x2054405877f1392 0x5b424989430c3e)) (q (w 0x25b417c807105a6 0x74402380250556 0x4c0078971002e 0x5401681d50022) (w 0xa41d28e028053 0x4c4b6800f12e2 0xb40ea80110556 0x368429d8e88801f)))))) (q (q (q (q (q (w 0xb1c1428c2f05e6 0xf9412e862d0132 0x25b418885ef0e96 0x3c29f8c4f0556) (w 0x5c0e88047004a 0x44155801312da 0x3e00a802d03aa 0x3c7af80031f85)) (q (w 0xb40ea801312da 0x3e00882ab05f2 0xaac00786a90c8d 0x2292009c0170022) (w 0x4c458800109be 0x13c323802d0376 0x5c00882ab001e 0x4635f8bd6801f))) (q (q (w 0x1462009c0011215 0x51c0714015885e 0x960298046802f 0x143a014c71d07b1) (w 0x34609402d8836 0x1060578502806f 0xf52021c52b03a5 0x41428f4047801a)) (q (w 0x1de300807080a7 0x1c203fc2c300e1 0x7b4038408983de 0x2862fe8070811f) (w 0x1c2051c5fb00e1 0xcb403840af8bd6 0x2de1648070816b 0x1c205dc2bf00e1)))) (q (q (q (w 0x20c03840c3857a 0x20604080708107 0x1c203ec07d00e1 0x7cc038407580ea) (w 0x35617c8070819f 0x1c206bc21700e1 0x86c03840e18432 0x3b6110807081c7)) (q (w 0x1c2078c1f100e1 0x87403840f983ee 0x44617a807081fb 0x1c2074c0e900e1) (w 0x93403841258496 0x4b6118822c80e3 0x802097c2310455 0x8c40ff41338462))) (q (q (w 0x4e6118833e826b 0x2320a0c2310c11 0x8c417f408d8462 0x53611883008287) (w 0x16620a7c2310615 0x28c2cc415783ea 0x59e14c812e82bb 0x5a616982fb0a01)) (q (w 0x25403f807d018d 0x41e05b810682df 0x5ce1cd865b008d 0x340bac4f510cd) (w 0x189c1e4859c82ef 0x250400085c082f3 0x60e27584df0303 0x16f40bc86ad03e9))))) (q (q (q (q (w 0x176c2d481830bc2 0x7d20c1c4df0306 0x16642ef862f01b6 0xb42c289970b2a) (w 0x25341e485bd083e 0x61627684eb0306 0x15dc15182a10365 0x1a4c34c866501a2)) (q (w 0x2dc691810b09fe 0x74445788490136 0x125c437841b0376 0x7d40b88d5501a3) (w 0x5e4313845101f2 0x12ac2e78997092e 0x60c4a681851306 0xf2420f841b0b7a))) (q (q (w 0x13b427584ef0a52 0x2124034877a8217 0x26c0644183929a 0x14a41e48451030b) (w 0x62e24c84ed09de 0x8f410780230b41 0x29843bc89ef09ae 0x6561ed806d07ae)) (q (w 0x2a9c20e81050c09 0x16ac31e899f0ab6 0x65e4cb89830cde 0x191a0caca6b0329) (w 0x22440ca8803032e 0x189c4cb82b7038e 0x42c2c4818b0c32 0x21bc6998915126a)))) (q (q (q (w 0x260c275894d09de 0x14a41e484df12ba 0x13bc4378f1909da 0x3440fa410b89da) (w 0x5c42ce8d5501f2 0x125c31380a308a2 0xf24277841f0836 0x34608584ed0a52)) (q (w 0x21bc0e881851091 0x3c620c2c4ed09de 0x614228418b9dba 0xf24277886f0316) (w 0x61620f84ed0a52 0x245429f810d16b1 0xf5c67689a3160e 0x6660618c78832f))) (q (q (w 0x74442486b100ce 0x216c4ce80c90c8e 0x107c0c581850c5e 0x34408584ef10de) (w 0x55a033c52909da 0x106c057817103ca 0x21bc00b80da81a3 0x19c26f895d09de)) (q (w 0xf24068401789da 0x322068c585083e 0x4e42c5410b82da 0xeec4574185898e) (w 0x6760e281b51092 0x22444df83bb1e31 0x163c1ae8b47033a 0x131c0c284b103fa))))))) (q (q (q (q (q (q (w 0xb4317885b0216 0x13bc43780d1083e 0x19c00b80030b0a 0x5e29483c909da) (w 0x13bc437809b1e31 0x14a400b845109da 0x13b427780c90792 0x13bc20f886f0316)) (q (w 0x4438401789da 0x4a4091835c805b 0x161407c873480cf 0x3f41ae40d1815e) (w 0x3f64f689eb05b6 0x5840b18f5b06b9 0x1fd2085c1ad0362 0x173c2d5867108fa))) (q (q (w 0x7d421141238c7e 0x1794248866c8253 0x132424441638b0a 0x62e27a896d030b) (w 0x67633e868b0e15 0x67e157837f060d 0x23c75a8e8f04dd 0xd441a340cf819e)) (q (w 0x6860678eb5064e 0xcc20d3c07710fd 0x229c06781a10212 0x5f44b88a650a9e) (w 0x69c4b5800d12ca 0x242067c4f11286 0x3552082c18b020a 0xf3c35e859d0dba)))) (q (q (q (w 0x258c07c80a10e6a 0x33e06781050d66 0x70207eceb501f9 0x71c44385390ada) (w 0x1afc38980a101fa 0x69c0c588631472 0x321a07ec0cf0992 0x1fc04c810580ea)) (q (w 0x2445748b5906ba 0x229c0e88eb51086 0x25c4532853f0a9e 0x25ac4a180cf01fa) (w 0x62c43181a709e2 0x492067c00d12ca 0x33a07ec31b0c2e 0xd140b840cf816a))) (q (q (w 0xe242c285e5037a 0x10fc0e541098c4a 0x18ac00886e5068e 0xe409a40118d7e) (w 0x4962f289208073 0x193423b8a8d0869 0x261469989168343 0x26403f8284835b)) (q (w 0x2041ae40f181e2 0x23c192407980f2 0x254a040c0d50632 0x4fc00c41af8316) (w 0x106200cc5670732 0x361c13a413f855a 0x6d600788588367 0x44414041b783aa))))) (q (q (q (q (w 0x7ac27e8274837b 0x2b413a41bf8e3a 0x10040d18274838b 0x3c631880f08347) (w 0xc6c0a480d7068d 0x2044998a330b62 0xe8a040c2d301aa 0x157413a41498d7e)) (q (w 0xa1422084a48397 0x74e04c80c708b2 0x9d20f2c1af10c5 0x150438a80110b36) (w 0x26403f80c683db 0x7c629c8e8883df 0x111c6be40d381a6 0x7de3178b3683e7))) (q (q (w 0xb5a0fdc5b704c5 0x91a081c10316e2 0x1c5c0a441ff849e 0x1c2434f81fe8293) (w 0x80e2b082748403 0x7e030801f14d1 0x2fc42a080110395 0xcf40b340118e2a)) (q (w 0x4ac0d140619b7a 0x99c03d81b282cf 0x10a409282748347 0xfaa092c64d0e3a) (w 0x295c077813d827a 0x14e435f84ad1e12 0x13940db890c8367 0x6cc0a541cb8d5a)))) (q (q (q (w 0x17e07b805f02be 0x75c4168091009e 0x1ad439686ad03aa 0x159c02740f789ca) (w 0x9207bc4e501ee 0x229c2b3809100be 0x1e5c07b88630226 0x327c27286b7102a)) (q (w 0x1ad439681cb0d5a 0x3de1228fb480bf 0x6ce272805f0d5a 0x1194733807f15b9) (w 0x2e9c3868709015a 0x1d403e835c8397 0x13940d984388413 0x1afc62741b383aa))) (q (q (w 0x159c04880250396 0x24344318113114e 0x1adc40a87970366 0x138402f8c9f09ca) (w 0x1cb4356808080bf 0x13a040c05f0d6a 0x17c040801909ca 0x17e29182748033)) (q (w 0x2062b885410baa 0x75400c86ad009a 0x7d405180708367 0x6cc0408c4e8397) (w 0x1ab402641b38032 0x6626f8018841f 0x5cc6b080d30121 0x218c0eb882d009e)))))) (q (q (q (q (q (w 0x1ab400c84ad09ca 0x13a026c6ad009a 0x84602680d3828e 0xd8c013808f04c5) (w 0xfc4421408f81ea 0x204440281d51286 0x302c4a542158d6e 0x5bc10a884712d6)) (q (w 0xf2c1dc8be1094a 0x23c1ae80d1088a 0x35841a3830f0c32 0x12b435a821102e6) (w 0x1edc356801909c2 0x12c02686b71026 0x1340ea8c4e811f 0x1fc05e404d811e))) (q (q (w 0xd74167807d012a 0x694733813708e6 0xfa426e8659027a 0x13432c80470422) (w 0x11e256801909c2 0x33cc120808506b9 0xbb42cc814b0d8a 0x2e4406881f50b0a)) (q (w 0x1ab426f80470b7a 0x66256801909c2 0x7ea023c09b020d 0x36f42c2840901c6) (w 0x12b40d986ad172a 0x6626f80190102 0x13609c840d0121 0x64356859309ca)))) (q (q (q (w 0x1ab400781d50d6a 0x1ad4026407d8d52 0x313c356801909ca 0x137c356800f00fa) (w 0x13607d8c748033 0x642b38555009d 0x138442f401989ca 0x361c0e280c480fb)) (q (w 0x21624882748103 0x20605b8d870102 0x24c04c8e670215 0x195c1c68274811f) (w 0x34634c86910d36 0x41e2ea85710a85 0x12ac085c0a51299 0x4f60578596826f))) (q (q (w 0x4b20b9c0a10d79 0xe42ca41b38522 0x1894653869b1ad2 0x3c201cc71f0bee) (w 0xd40e940f186e2 0x4140b0820906ba 0xdc412e8e890322 0x9d201ac09900fe)) (q (w 0xa6014871d1932 0x25b2023c083008d 0x1894068419189be 0x30c74040d1994e) (w 0x34636080d0838b 0x2172017ce87005d 0x310408341fb985e 0x75c42441078a82))))) (q (q (q (q (w 0x8560dc8fd68423 0x151c26f801d12d9 0x332c40e42178992 0xe141314219860a) (w 0x74a10dc1c514ae 0x86c52b807f0112 0xa4a0e9c093038a 0x11642528279087e)) (q (w 0x365403f808f03de 0x85e271821683df 0x9943e881970191 0x26ec1f7888d0fda) (w 0x21bc10b895d1316 0xf3c07c8e6a843b 0x82409d8ecd01e6 0x3c45ac40f395d2))) (q (q (w 0x87442440f181e6 0x18fc6fb813f19c2 0x15343dc854f115e 0x265c437894d14ca) (w 0x25744ce80591306 0x24d44c5899f042e 0x60c07880c881e7 0xf5c079882514d6)) (q (w 0x4dc1e289150a7e 0x2534532854f115e 0x1644c1899710de 0x267c10b895d133a) (w 0x2d64687877481e3 0x16ac064826503c2 0x65442488030246 0x24d403682b70576)))) (q (q (q (w 0x24542a6853f07ae 0x153c4578137078a 0x260c437894d14ca 0x85c4ae899d00b2) (w 0x25e44cf899701e2 0x200473082d881e3 0x11f43f68a3f0f6e 0xf5c31f80f10b46)) (q (w 0x1644c1894d026e 0x25744cb899f133a 0x3c605286b3042e 0x3c42a58a650215) (w 0x265c4ce80591306 0x1ac410b895d133e 0x3ce2c2813c81e3 0x2eb40fb815f1e65))) (q (q (w 0x85c0e380211122 0x14ac4948e671a92 0x36c0dd88af0e2e 0x744b680f110de) (w 0x106c2468ba8803b 0x3e610a801c81e3 0x42e2b88ee904b5 0x20209bc21709f1)) (q (w 0x3e044f0413b82aa 0x14fc68e8f18827b 0x21bc00e81370a56 0x2cc42e413f933a) (w 0x1fa44cf41839dc2 0x18f44bc8571081e 0x225c24b86950146 0x3c405d81830c56)))))))) (q (q (q (q (q (q (w 0x14ac4a680c91c76 0x260c00e81370e46 0x85c4ae899d00b2 0x25e20cac647027e) (w 0x18ac6d58017063a 0x14ac07883950306 0x32471d86470e46 0x6540a18d33122a)) (q (w 0x14ac3918983027e 0x744ae899d00b2 0x4dc4378217129a 0x57c014401d8d62) (w 0x3e400e40298a5a 0x294c2368f44803b 0x29e05680a680b3 0x132078c8771d11))) (q (q (w 0x3ac1ae404d8a4a 0x2bd423084631c52 0x74c06180e3018a 0x3e674480ab0106) (w 0x1a8c6d5858d1ae9 0x37400384c70352 0x56c31e84b102c2 0x177c0a788210432)) (q (w 0x3a2405580f9056e 0x73c448853901f6 0x260c457810d1092 0x11fc0e1871b03ae) (w 0x151400e894d1e52 0x26744cf83830606 0x1cac4cb821712ba 0xff206ec0a50ade)))) (q (q (q (w 0x1e243d882e50c42 0x2a0207cc3d71bbe 0x84c3b987f10bc6 0x260c2dc83d31512) (w 0x28c03881df01f2 0x131c1dc83d10b12 0xa640498475095e 0x7147bc808104a6)) (q (w 0x20c0788261050e 0x212405b8e89008e 0xc0c2a2814703ae 0x46c08680dd0cce) (w 0x3ec29c871b023e 0x25340e78891133a 0x25742b78907115e 0x11e00e899f042e))) (q (q (w 0x141c03c80810421 0x37402383570af2 0x22444ce80fb0a72 0x257448388af039e) (w 0x11e00e899f042e 0x1c12e81350711 0x56c29c8e891996 0x53c4c1821101f6)) (q (w 0x73c44880471f1a 0x1c6c483810d115e 0xc0c4ae801d129a 0x37410b899d133e) (w 0x15aa003c6b1014a 0x3a540d4850916f6 0x16411280ab16b2 0x75c7478b3f1092))))) (q (q (q (q (w 0x1cac29c83f90506 0x22bc0958f291306 0x25744cb899f0386 0x267407d894d0ade) (w 0x740e788910d62 0x11e10b8007122a 0x149202cc07b1585 0x361c0fd4079988e)) (q (w 0x3ec2df8375058e 0xe544d740dd803a 0x1e603c80dc81e3 0x3a3c13180a91c1d) (w 0x1e40498099103a 0x2ba402c80f103e2 0x22bc424812b01f6 0x245400e81c303ae))) (q (q (w 0x11c2b78217000e 0x1e05281cf1122 0x116401d83cb0949 0x1fc0b780950112) (w 0x22604e80c6808f 0xd407d808f0435 0x276041853900a2 0x11c04981c504c5)) (q (w 0x20c14581b11dae 0xf2c1ae404781f6 0x217401b80eb0c0a 0x2a40568d7b0a4a) (w 0x1c3c0af80fb008e 0x7ba01bc09d0e5a 0x1fc08280bd034a 0x86a023ce670132)))) (q (q (q (w 0xd407d8ee90136 0xd60418539013a 0x22bc0eb80371091 0x1c0e788910386) (w 0x20c023801d0ade 0x22bc0eb8849006a 0x1c0e788910386 0x2b0201bc01d0ade)) (q (w 0x1340c6837504e6 0x15a404d80fb0a6e 0x20c01a80371dd2 0x70c45781d71092) (w 0x22442b78007003a 0x2ac57e4035839e 0x1440f882190736 0x70c45781d71092))) (q (q (w 0x3ec01a8007029e 0xd600e81cf1122 0x2fc6a8843d1469 0x59c578809b0522) (w 0xe640a980ab00b2 0x22bc02881f115d2 0xd40eb81c31092 0x7429c86bf01f6)) (q (w 0x73c448856f000e 0x20c040403581b6 0x2244003801d02be 0x75c4248035039e) (w 0x42a01bc1c3115e 0x30bc29240478a72 0x86454d80eb0312 0x1e203fc0fb011e)))))) (q (q (q (q (w 0x212400e807b0126 0x70c457804703ae 0x1c0e78891006a 0x3ba404d829e808f) (w 0x3b5c40e807f02c2 0x7407d8305008e 0xd40e78891000e 0x70c45781d71092)) (q (w 0x4f201bc037029e 0x224400380db0a72 0x29401b8035039e 0x25b4277801c800f) (w 0xf5c1894007800e 0x3ca4441401d8b9e 0xd6447888b112a 0x1a01bc3c51219))) (q (q (w 0x3e140f2404789ea 0x1e40238fb480f3 0x85c1534047842e 0x13d44394079800e) (w 0x1c276804680ff 0x20e2768006808f 0xda01ec00d0079 0xf40ea8943019e)) (q (w 0x1fac6b28ad28127 0x134c45387cf1cce 0x243429f81190376 0x171c38981c11252) (w 0x250c4b880cf07ae 0xf429c809303aa 0x85c00382a7008e 0x1c27880070116)))) (q (q (q (w 0x14e40e0807e8127 0x66427a80248133 0x15a413a8441089e 0x351429c89d302be) (w 0x13a04dc6bf0e26 0x26403f809b09ea 0xa9c01e89db1e52 0x24c0f28007008e)) (q (w 0x1c04986d3042e 0x15ec3d483be807b 0x1dd43d887bd00c6 0x338c2a5847d0eb6) (w 0x17245328b2d07ea 0x2eba027c06d07ae 0x338c30c8d371002 0x25c438989d31252))) (q (q (w 0xf5c699890d009e 0x25942e489671246 0xa9c15b8b39001a 0x1c5878539042e) (w 0x20042bd8122809f 0x2d6413283af0eea 0x2cb415c853f0a96 0x248c15b86ef14ca)) (w 0x1b41fb89650b92 0xc7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979533911),(1,127008962437172),(2,170982581846071),(3,16643981365),(4,138548733771828),(6,2040039),(7,1499188),(8,9408979020803177168948),(9,1139528365683712054),(10,262472305979671135590703185948),(11,125909182554232),(12,17114521721),(13,990907379897016372),(14,255041945181172799619887079432),(15,6004286520538175549615884430680069),(16,139103523578070),(18,15033630864),(19,103365100068916),(20,9408924968812025208989),(22,684615321202122776),(23,544755279439127159662150131856),(25,8892267494514810273925),(26,628946083992553136999522557980),(27,554652148410579747048499257369),(28,626472924403035518565576253481),(30,8264699857353954467880),(31,900805693891215385),(32,68009715093584563504480391),(33,76473450466229845768126668),(35,10469965877),(37,16980353230),(38,7600981899656576573585),(39,37221568527330819440322439818921582614),(40,9335169481426064302200),(41,77077248964448146896814213),(43,71939646596776408280121521),(44,9150274191577006022776),(46,1139528363938881564),(47,139103053660364),(48,77077913371533558714646569),(49,12053445395473441164620936992106841680471131503072737442996249),(51,87421443301508),(52,9150485859658302169097),(55,136349911810145),(56,8560081975006121230376),(58,79723788034088),(59,136905372803112),(60,8053768245),(62,118207701123096),(63,139654687866904),(64,72845824128356207287140392),(65,15100477493),(66,1085487370991141009),(67,71939646596776410226475208),(68,7674768869355418689672),(69,138555176222745),(70,7379382251952721133609),(71,77077212070959999410643085),(72,15033663640),(79,8117414156583860068404),(80,136904835899432),(81,132506789388328),(82,16644644984),(83,515045625780870991603714556036),(87,128108608659496),(89,1139532766213562525),(90,136901614297128),(91,132503030603816),(92,1139547055636357207),(93,132503030849576),(96,828762946817654836),(97,97318524297256),(100,136349912072312),(101,123155772538904),(102,1860056470931300377),(104,5192923332063693587372126399496367),(105,15033679897),(106,101717106917416),(107,100617059360808),(108,1491011),(112,96218475716648),(113,127005338427432),(114,76473745600600584188248116),(115,139104932306996),(116,136901613223976),(118,127004801294376),(119,8117414156583860052102),(120,42207877481547380900764339600842956936),(121,1062976521021718568),(122,10000425012),(123,1153060603029102644),(126,574461306762619314506298589224),(127,136902620020760),(128,10268876852),(129,8117414167029220417588),(131,9408979024653212901496),(132,9335137995816192106548),(135,1396149973036507155),(136,101715093651496),(137,170427993546777),(139,631419243840446822990715346996),(142,255046177048793809618980880415),(144,1062975421308510260),(146,9408924972111030395086),(147,689133764974657566),(148,8449437548705657290792),(150,1035927981531652137),(151,819750800901324841),(152,125357748363336),(153,1026915284114505769),(156,1116994424628510761),(157,5030634334696873759189564933472296),(160,9150666052579047833641),(164,1148557008301170740),(165,125908712800453),(166,833265996822650921),(168,207266465562679),(170,9150242665829321605160),(171,8560320698773867495464),(174,8892362092100640342056),(175,140202430685341),(177,5192893617573372876093613952909457),(180,103366375186484),(182,10537312308),(184,8707908163813708087502),(185,1153058409173942312),(186,136904633532440),(187,16710942744),(188,1085495068914720932),(189,1031425481684066356),(190,1148557009911996468),(191,136349643415576),(192,117661166936136),(194,123153423269975),(195,14647106643980540108804),(196,132503634845841),(197,123155570753623),(200,136353871233120),(203,465547487504681314626225060976029596196889),(205,125359358976096),(206,9408965510005503017137),(207,122112945239815046927032358),(208,633902378396466153429483135184),(209,42374030966153729232641629577207128116),(211,1139547611097137192),(214,623991299749632836744430034969),(215,123159664861280),(217,1035927981732978729),(218,83566508015640),(219,83569393713204),(220,16175112393),(222,8449572640197643239464),(223,9408924968810817503391),(224,1148557009912316124),(229,72846230033291969760231464),(230,614090199131996715687700930599),(236,4169459615997910106153),(237,4464575984432985858073),(238,136904499503200),(241,2292184663154700393794777030926374),(242,123159664394264),(243,138553565610056),(244,9335137992516650082390),(245,1148550411231813822),(246,9408979020804720877620),(248,9334836215053907296401),(249,1135039063399112893),(250,125905154768936),(252,95118829854772),(254,125905155432500),(255,8449410521610939695156),(256,5192928279894399048221125321588788),(257,1148540514352070815),(259,77077212070959999209316404),(260,80274080735272),(261,15237474523479364001817),(263,16912424984),(267,1761400),(268,41209800226411852443926134648843935864),(271,1121500773102043188),(282,12618144956902162227225),(283,16710696984),(288,12013690932),(289,1031427681042202664),(290,140754468184116),(295,103915459944500),(296,828760198978109492),(305,12483674284),(309,123709420404822),(314,14631420108),(317,9445881510652964102334),(318,136354542321750),(320,8449572657244570042420),(326,1144037465621446861),(327,923341288241266833),(339,16711860310),(340,8053768216),(341,136901614297140),(344,33615953909756117758072579331456417519918586576900),(345,125354527105048),(358,136904230830166),(360,138553767165976),(361,12282388532),(363,846774597487591476),(366,84672462872628),(367,846777896022474804),(372,76473450434696399421382742),(373,117658012532808),(376,103916265316404),(381,101717107744820),(392,139100905775156),(400,117657945514070),(405,616558824106055749874933071924),(407,103915527053364),(410,1139534414205624392),(411,4685981934469159133206),(413,828760199582089268),(417,1396149423549374486),(419,139100905914420),(420,548888),(421,77380661434328480975609908),(426,631422265490737414931649462324),(428,1044961019980455988),(429,1010196854899879905402200621122),(430,9798992004),(434,1022418281489924148),(435,123159664312345),(438,1148557009375043636),(439,9408979020803176914996),(446,123708480880712),(451,9408979020802640289975),(452,1139543212379906212),(453,68916889231292180689297460),(456,828760199649271860),(464,9371774752391269875764),(467,1148557009375502524),(469,8449347462419258081413),(470,8560320677882342178868),(477,7674561686727914750087),(478,9408979001010155659412),(482,4685936913317500477465),(483,136349710483552),(488,1026932878649892996),(496,15301812311),(497,136349710721144),(499,117658213859353),(505,963883583378350214),(509,828752501658509364),(513,614085361879016132741713395832),(516,1085494519158644788),(517,1130506872912248884),(518,139100570230836),(521,138546787385430),(522,9408623198495705374772),(523,124830962956175188397842457),(530,1121496923536334900),(534,131951663972464),(545,77077913128300693647663156),(549,136354743910424),(555,2080894),(556,932341889620869256),(557,139654620758141),(558,1139534965237276850),(559,33249297426092078395867158),(563,9187564042126802657476),(579,1139511321576022068),(590,77380661434346622581719092),(595,77078356138423477672861748),(601,1130504672546816052),(610,77380587593332631518183569),(614,77078356079875578777509940),(618,423386198426705951),(620,6789185535630768283700),(621,9334881253798960111668),(627,9335097462319832473652),(628,4685909891718998056985),(635,42540468493656437207741907895025860660),(637,8560320695475333529748),(643,986391683158745236),(651,77077913371533560258347208),(653,10268680278),(654,1139528366891671624),(658,14832746653),(659,8560320698770512724020),(672,1148557009375387855),(676,7674561691126296838279),(689,8892375604550803234868),(696,140204713058509),(697,77682376290318932411252872),(700,990895282786115731),(707,15436906723),(709,950360687451996212),(713,138546787024920),(737,631415917375805841116434145332),(745,1153061709319749852),(747,70126147029240944149037108),(755,117658012811350),(756,1139537163924217958),(758,117655797940248),(760,1139536064412590180),(761,117658213949526),(762,5866771763054439981108),(767,1139532216121892960),(770,138003474841748),(777,1148557009912447198),(783,206716306792489),(795,136349643104280),(796,1135039063399170220),(797,138555175993397),(802,1843224),(803,136350046290040),(820,139653010145305),(821,136901412257846),(828,1540300897656692758),(835,131949516423255),(836,138548666663009),(873,138555176222744),(922,1044961022799282309),(925,1823994134176776196),(926,1842008532686258180),(936,572010484828921881),(943,103367843513964111937658905),(945,3547417),(955,9408979025202968649887),(959,3547433),(971,3547447),(977,3547457),(983,314470926228392185669124931588),(998,1144000075715584025),(1000,3514711),(1009,3514721),(1011,255046176679795866753950859272),(1020,4827783005190447967763901656973446),(1026,3481969),(1031,71937838568131166416920721),(1070,1117012568181407864),(1143,572008833883758614),(1155,69824827285535),(1166,84628017435285879810891796),(1210,139654620758117),(1240,3383639),(1248,188574767759422),(1252,3383679),(1256,1035913686403563617),(1257,1148557009912430812),(1258,711652309847171095),(1260,10268639304),(1261,8053653528),(1265,34155954870293305429254217),(1268,31133566520765789206003734),(1275,210015244501047),(1297,7268863929193220677766),(1305,140200551833772),(1308,1148557009912398008),(1311,3383655),(1316,125354527137816),(1317,1121498015665127448),(1318,138548666081304),(1319,170432825581606),(1325,125354526547992),(1326,86871619936280),(1330,4685981958111276752969),(1333,3449161),(1342,2810167),(1345,3800421132487614603286),(1350,9445818464106941382829),(1351,140204578291884),(1356,34155733401264832295256072),(1367,1148557009375502556),(1383,1148548761561579679),(1384,7674638264415529607304),(1385,1153061709319880894),(1389,108202661339699891323461673),(1398,1148548761762881695),(1404,9445881516149314019487),(1415,138555176222816),(1417,963857191877664901),(1436,136904230830152),(1439,76472675441738631336927380),(1443,1044962122310688903),(1452,67102135271649454511538321),(1461,8191183131675536384150),(1482,16913301625),(1486,1153060608666992797),(1492,633900261816956547207403921528),(1508,139653278580857),(1514,125358687854678),(1519,9408965504507206557855),(1524,136354743689336),(1537,125359358943328),(1540,108312969494662),(1542,1117010368755073121),(1555,136354744500320),(1565,1148548762098712766),(1566,9335115471767049961629),(1567,227053312335894),(1571,8892262976071775912072),(1579,7010555477762455486575),(1584,8855446076609772716231),(1589,126459139039334),(1595,1153061709319905485),(1598,9445881521099196719263),(1599,9445881521099398045855),(1607,12101960372664677203976),(1608,12102005474083973177412),(1619,9445872513900143747292),(1629,120960977502356),(1635,1153058409979617464),(1636,1148554810352246968),(1643,1139547611097505976),(1654,1540278906014588953),(1655,206716307120201),(1660,115461677083684206663426110),(1664,4685936918815998140441),(1666,9445881516150320775343),(1668,9445881505701805940886),(1672,1148557009375060127),(1677,9445818456959444811921),(1687,9445881521099398504670),(1689,3800421132487614603289),(1697,1441221703773904944),(1698,1153060609606402205),(1702,1139548160517439645),(1703,1697904892972556313),(1706,124809335308436),(1707,16710811672),(1711,9445881516149313994911),(1713,123707272921142),(1716,9335137996365948010660),(1720,1396185709312139289),(1724,1720444883154165815),(1726,1135039063399170237),(1731,8892253978219175354504),(1733,85772108308504),(1734,136905304703000),(1737,819740900598399001),(1745,125354795368545),(1754,119687567288493311217205314),(1761,1071984270166999175),(1768,1071984270166999111),(1778,89464347903039054343864345),(1779,4686017987458655248425),(1782,106390158108042179981795401),(1783,1661884893657489481),(1790,1441214007326769193),(1812,59847953106111429574983815),(1813,1148550411634647238),(1821,9445872508950931685533),(1822,1085497268072390852),(1832,13577312604388730732585),(1843,140200551743647),(1844,8818584112558756847766),(1882,8264965591174996852832),(1894,9150409306713055330424),(1899,9150301217023463555192),(1902,9150598490336890331256),(1908,9408956492908697215096),(1924,1148555357825917087),(1932,136349106503705),(1939,76171182140351089174880404),(1940,4685981958111478079561),(1952,136354475212825),(1980,8892267488468435869832),(1990,38387195238940657974698025),(2003,136350046027801),(2029,139653077254264),(2031,125359358738485),(2036,136904499265589),(2046,8191286718314182787217),(2048,127008962584740),(2056,123157516566553),(2057,123155906297881),(2062,136349911810073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1864569863d03b1 0x25c438989d30732 0x344b283d700c6 0x229c59c8b0f0a72) (w 0x43408c8115121a 0xa9c02381d5009e 0x13e01e8007042e 0x1a031c177000d)) (q (w 0x13c4ed406d80fe 0x18646f786728127 0x1b40e089d30a7e 0x17240498f2908fe) (w 0xa9c023853900c6 0x79401e82b7000e 0x13c3698217009e 0x7544b5403d800e))) (q (q (w 0x1c01e8d8d007a 0xf6358800709da 0x1fe2023c0b50d79 0x2ac03a86570922) (w 0x2cc71d808104ea 0x2c3c29c80b7098a 0x221c45388430a7e 0x1d7c0e884d30d62)) (q (w 0x85c1fb83d7038e 0x259408c803d00ee 0x1e543e88235001a 0x13e00380791ae2) (w 0x13c4a181b91fbd 0x35c43ca87d1046a 0x2592027c079007a 0x3444809406383aa)))) (q (q (q (w 0x2c3c44386bf1a8a 0x71c01e866903aa 0x1a6c6b4406d800e 0x13c0364079994e) (w 0x1b60ea8942809f 0x1ac4027408189e2 0x24e0688ca6809f 0x184c2e9865300bd)) (q (w 0x13c808405f8ae2 0xf403b80470106 0x1c7c045404f800e 0x1ac4003803d009e) (w 0x7542768964809f 0x2662768b388107 0x26e13a814b08cd 0x14e45ce83710071))) (q (q (w 0xf431280070e3e 0xe427688868073 0x71c7f48007009e 0x1c31d81d5000e) (w 0x2a34519404f83aa 0x296a04ec1eb0ca6 0x14e471d80bb0126 0xf403b84f5109e)) (q (w 0x73c526804f000e 0x24e027800709ea 0x1c38f804f0da5 0x24e04986b1007a) (w 0x11e27a804710b1 0x1c02784f514b9 0x13c01c8d8a8167 0x117c1028c568073))))) (q (q (q (q (w 0x203a05ac3d713d2 0x9d43f38657040a 0x6a4146805b02ca 0x2d40868b5901e2) (w 0x9741ca82c10156 0x73c42785391c76 0xf438f803910ca 0x3e3442c85cf0ade)) (q (w 0x3443381d7105a 0x85c2f68545000e 0xde44e04039809e 0x24c01c8a4c816b) (w 0x2cc00384f5009e 0x1c027807e8073 0x1ddc10140398072 0x17c29f84d510a2))) (q (q (w 0x85c02785ed0ae2 0x2934003803d0e32 0x17b40bb83d7008e 0x1c6403b84f5042e) (w 0x1c01e804f0072 0x5346648864808f 0xf400383030d66 0xe1c021405f809e)) (q (w 0x29342b88aaf074e 0x216401e80070bee 0x13c52d804f00be 0xe4003804709ea) (w 0x217c0dc88648073 0x13c01c89da807b 0xe427681e48073 0x1e0038217009e)))) (q (q (q (w 0x224a01cc5e91309 0x644af404380ba 0x644b840479342 0x44b7404f92a6) (w 0x4e009891680bf 0x123413d809d00c1 0x1de38e85170bca 0x1fe4be801912a9)) (q (w 0x24e4ad80191335 0xd7204ec0c315a1 0x144c1ad40b38152 0x1e3568006817b) (w 0x257a014c55b0051 0x34ba067c1af03d2 0x49424685570342 0xa3c13a40d18e3a))) (q (q (w 0x17846f340db8a0e 0x14fc14c8ffc81bb 0x33e44fb817104c6 0x12fc37586c10d86) (w 0x38f409082f1024e 0x17942c284090712 0x229442080dd0072 0x4c1c181c303ae)) (q (w 0x202c4e48625019e 0x178414082fb0d6e 0x40de84f30a3a 0x3ae00384e50012) (w 0xd1c0258af91149 0x1c541d38aaf0386 0x406780eb12c2 0x33e00384e50012)))))) (q (q (q (q (q (w 0x1bbc39582450be5 0x3532075c0070ade 0x17cc078c0070622 0x186407589610d7e) (w 0x1adc40888051ca2 0x14742f086b508fe 0x6ba075c00112b6 0x33c07580f989de)) (q (w 0x13cc0048001037a 0x1ba067c00709ca 0x1c08881f509b6 0x302207dc4f5078e) (w 0x30f404f86511b86 0x1bc00385390622 0x161420483891c7a 0x18944c188af0bca))) (q (q (w 0x3ec4ec8f8d120e 0x121c037409f800e 0x1c27a809f122a 0x1cac122806e813f) (w 0x1c04f86ef0ade 0x3ba4047409f89ea 0xc44147819300a2 0x14600381010a72)) (q (w 0x21743188f09005d 0x14e418883bd00a2 0x1afc080815f01e2 0x70c457806f000e) (w 0x13d42f3809f133e 0x2427280cf01f2 0xbe3448009800e 0x374467640518826)))) (q (q (q (w 0x1e5400287d10c7a 0x76c01c85850612 0x13240dc80a3129e 0x21c402881190706) (w 0x54435b40058012 0x33ba04fc5c50c7e 0x4004066894f1016 0x144cc809f0072)) (q (w 0x2443880510992 0xe2002c00703ea 0x28c4a780d103b6 0x1324017896f0372) (w 0x2684004887100a2 0x82c0f34005800a 0x25bc2e286b71016 0x3b45a38070813f))) (q (q (w 0x35f413b80270a4e 0x3cc0ab84470c72 0x27c01c8585015e 0x21c40fa80051332) (w 0x144264802f0012 0x105c4054005800e 0x253c0d6861f00ee 0x1324017896f0372)) (q (w 0xc0c004887100a2 0xac43d74071800a 0xc343218343008a 0x350c33c8d4f021e) (w 0x1e8c08c838302a2 0x201440589b10f2e 0xadc3bf801f1022 0x177435b88150ec6))))) (q (q (q (q (w 0x10c5ef832e803f 0x37c0e384b305be 0x253c6f2891d03be 0x27c2ad803909d6) (w 0x6ec458801f1342 0x1adc40a87630efe 0x1c44cc82b70bba 0x1ad418180050272)) (q (w 0xbc4b7898f1272 0x2443880510992 0x3c0094005800e 0x14426480050027) (w 0x1ad46064005800e 0x1a6c07880ca803f 0x137c31280a31ad2 0x1c000886103ea))) (q (q (w 0xe61228090805f 0x218400c86b50e56 0x218426f80070002 0x1401780438002) (w 0x137c048402f8012 0x28c6b4869b01e2 0x11600381f50c4a 0x1c3958245110d)) (q (w 0x1ad40e381d509be 0x1400480450032 0x1d40e54045805e 0x14600380bb01c2) (w 0xd9a038c007036d 0x114017851d09d6 0x13e203ac0050002 0x1ad4022800905d2)))) (q (q (q (w 0xfdc18180050002 0xfdc00f407780ea 0x30c05880c4803f 0x15e407782090b02) (w 0x5b4188824503e2 0x71c0e8805d1082 0x254c2ff80070002 0x1e5c08988a5003e)) (q (w 0x44ad8cef102a 0x14004807500ee 0x1140098045005e 0x2403e401f800e) (w 0x1160038108805f 0x75427084df1285 0x1c007402f805e 0x11406e886680bb))) (q (q (w 0x6d4021801910e6 0x7c0178005000e 0x10e0ea802f8012 0x71c09c840d110d) (w 0x11600383030d6a 0x137c022805d1219 0x7c01780430012 0x4190402f800a)) (q (w 0x4e420683e68087 0x2443086b50606 0x7c01780050002 0x1c0178013000e) (w 0x75426482a9000b 0x4e27180050322 0x7d439180a300f1 0x3b345b5401f800e))))))) (q (q (q (q (q (q (w 0x354121817b068e 0x153c48a88af05a6 0x260c53283c50a7e 0x7c4cb80a5129a) (w 0x10200fc0070a56 0x63c06d8b3f0412 0x14ac18885791446 0x2124064816d000e)) (q (w 0x139c48381d1115e 0xc057891502ae 0x7544b6801f0b0a 0x4c4ae800910de) (w 0xe0038005133a 0x4c00480a51819 0x52480e401f800a 0xc4cf801f12da))) (q (q (w 0x144ce800910de 0x10340644003800e 0x244ce805d0272 0xe00380050006) (w 0xc004808b10e1 0x1c0748cd6803f 0x21b47948236805f 0x28e40f28873005e)) (q (w 0x219c07480a109da 0x292a020c007001a 0x13b466381e51f1a 0x219c2c4803d0e3e) (w 0xf60038041001a 0x21b4020cf2913b5 0x344338005007a 0x13b40f28009054e)))) (q (q (q (w 0x16009801f0006 0x14439871301ed 0x13b4009800903ca 0x16003801f0006) (w 0xcac1a3829901f9 0x7d416982430252 0xf600380a101d2 0x251c4a18d011211)) (q (w 0xd203ac00d008b 0x259201ac6ef0392 0xf403a8035006e 0xbc206835909e2) (w 0x3400480e90142 0x13b400982a7000a 0xbe003801f0006 0x1c276871f0071))) (q (q (w 0xde2768080806b 0x3ad410f838f01c9 0x229c16982ab02f6 0x2994699854f121a) (w 0xdc0ea896b12ca 0x34004802f006a 0x13b400982a7000a 0xbe003801f0006)) (q (w 0x25443898245007d 0xd604c800709e2 0x2842068a390f99 0xe60038d3301d2) (w 0x1c4c0be82451b25 0xbc01a803908ae 0x4c153801f000a 0x5ca01cc0070006))))) (q (q (q (q (w 0x5f44868d3301d2 0x13b401c89710e26 0x7c002802f006a 0x1c0018013054e) (w 0x1c4c12289d0800b 0xbc002898712ca 0xc006801f09da 0x2182001c0070012)) (q (w 0x5fa002c007037a 0x16001800509ca 0x75c0ad81551091 0xe0c35488ef021a) (w 0xfec00381110a8a 0x7d400181010222 0x14001817f000e 0x794277817e8013))) (q (q (w 0x1426480030012 0x263548002800b 0x17d2009c51b0005 0x39a40b1401f800e) (w 0x32442dc402f81b6 0x19441138f790772 0xbc178832f0b32 0x8642c284f3129a)) (q (w 0x1794080801f00b2 0x7f41d5402f800e 0x7345274035800e 0xc0c06d8e6907da) (w 0x16e423a8c8e8073 0x89c7bc82330772 0xcbc1d485990ca2 0xbc01c835705e2)))) (q (q (q (w 0x15bc39383030bca 0xe0c00186cd0dde 0x8642c284f3129a 0x7c02c803506ba) (w 0x3942017c0070202 0x11fc6f68dfd0d9e 0x224401789970bbe 0x1f8c7c681cf1306)) (q (w 0x1e8c3cb8a6b100a 0x25344578849021a 0x20ac41288271052 0x35e435481d711de) (w 0x13cc48385450706 0x13bc0c5402f8006 0x5fc0028013005e 0x7cc2cc40058006))) (q (q (w 0xc36680af01e6 0x6a009c00703ea 0x1364784814b0a4a 0x404259858b02be) (w 0x70c457806f000e 0x4440d78009133e 0x140fa84e509de 0x361c042401b800e)) (q (w 0xd740398355005f 0x110c0d18067003e 0xe6003815f0202 0xcbc302865b18f9) (w 0x57c06d814b0a4a 0x70c0d7403d800e 0x166277803f8992 0x120403582b50039)))))) (q (q (q (q (q (w 0x212401c806e80d7 0x1cd203ac99f00d6 0x100c03bc00703fa 0x145c2f2846908da) (w 0x260c2c28e2b00c2 0x267c4a6830300ea 0x13240d78059115e 0x3184714406189e6)) (q (w 0x4b41dd828f00f3 0x1c684808f065e 0x14dc17884fa80fb 0x3ba42b4804d0792) (w 0x7c0ad835d00fa 0x212402d80351dae 0x167c035801d0282 0x1b3439681010606))) (q (q (w 0x253423f81cf1122 0xc26481af09e6 0x760038997056e 0x15a432c820109ed) (w 0x75c424803d0836 0x73c448801d1306 0x1b340d780610e5a 0x13244cf81010006)) (q (w 0x13bc0038059115e 0x1400d80090552 0x170c104809c800b 0x156c0b6852d040e) (w 0x15408b401b800e 0x2f7c0d8840b028a 0x81c2e1839b0156 0x1c2ad816d0a5a)))) (q (q (q (w 0xc002817e803b 0x90407a8250800b 0x1363518562807b 0x161407980131e4d) (w 0x5b40fa80030d9a 0x7540024013800e 0x166004896d00ab 0x16c03480b70395)) (q (w 0x137c02c4061800e 0xf2034c00912ba 0x6fc457403d800e 0xde41c18381133e) (w 0x9c283813a80fb 0x65a013c00702da 0x9c127830914fa 0x21240a386470192))) (q (q (w 0x1c08c894d03a2 0x1f400280a500d2 0x16405181f502f2 0xff2040c0070012) (w 0x206c3d886d1002a 0x1842dc83d3187e 0x19dc1ab832f01c6 0x21242968d1b004e)) (q (w 0x22bc0e880c9038e 0x241c29f854d0a96 0x18644cf83b911de 0x161407980d102ba) (w 0x5e403e80811306 0xc0c06c80030146 0x25344c581f5028e 0x2405280690232))))) (q (q (q (q (w 0x1c02c856f000a 0x57c76e801a802b 0x4c4c183c5133e 0x191c06488490a5a) (w 0x25340a3801503a2 0x1400480a500d2 0xfb42dc401380b2 0x4ba00ac08d0092)) (q (w 0x370c00a85b51ef2 0xcbc06d4015810e 0x128c00a86510c9e 0x6ec45781d11092) (w 0x1dc0b681470606 0x25b426485850bca 0x1a4699898300aa 0x2944a68013000a))) (q (q (w 0x141a00ac0070012 0x212419b8edd06ae 0x1bbc39281d11752 0x14b40b681190d9a) (w 0x1c4cb81bb115e 0x267c00e8f188037 0x4e40dd88af0036 0x260c26481470606)) (q (w 0x25b400b80151a66 0x260c2c2800300aa 0x4c00280691a66 0x407400480a5129a) (w 0x2452002c009000a 0x1c0048005001e 0x1c0b681fe800b 0x4e6ab80048013)))) (q (q (q (w 0x165a00ac4e30009 0x175c1b283c91afa 0x5e00380030d9a 0x142fb804d0011) (w 0x1a6c04d4009800e 0x2420a8d5f18fe 0x1c002871902be 0x5427683668013)) (q (w 0x5a009c013000a 0x940b6832f00a2 0xf41ae84f50122 0x3a4050835903ea) (w 0xeb42768007000a 0x1407480a103ea 0x3e340f24015800e 0x5e26489db10ce))) (q (q (w 0x6e0228d3312c9 0x3427a84ed002d 0x5400980050d6a 0x13b4278801a802f) (w 0x341c1801709d2 0x5e00a8013000a 0x116405f81b300f1 0x2b42b4800d011e)) (q (w 0x21cc0048d8a8037 0x132427681e5002e 0x1ad44ed8a8313aa 0x13d4006801510ce) (w 0x9d2004c013000a 0x278c6da842b0036 0x57c00f835d017a 0xd40c3873d02da)))))))) (q (q (q (q (q (q (q (w 0x16c0328641109e 0xadc54c81e3039e 0x46c4ea80091b1a 0x2a0c416810d023e) (w 0x7941eb820d00d6 0x276c434886710e6 0xc27a84ed09e2 0x4c26480d90d6a)) (q (w 0x5c00a8005001a 0x34cc01b4003800e 0x4c0018015000a 0x1400680030106) (w 0xc27a88588007 0x7543354009800a 0xe00480050006 0x19411c802307fd))) (q (q (w 0xa002c7b10eea 0xd52001c007001e 0x1c0fc4009800e 0x4e0038250801f) (w 0x5b200ac00705ad 0x1c1204017800e 0x7e00382d28037 0xcba011c0070621)) (q (w 0x1c19d4025800e 0xd6003834a804f 0xdba01bc00706d9 0x1c1c54045800e) (w 0x13600383908093 0x1092028c00705b9 0x1c2214055800e 0x186003824480b3)))) (q (q (q (w 0x1272032c0070741 0x1c2534069800e 0x1e600384cc80ef 0x30203ec00701cd) (w 0x1c2c94081800e 0x216003840c8107 0xbea043c0070201 0x1c155408b800e)) (q (w 0x23e00380e8811b 0x5a204cc0070221 0x1c008409b800e 0x27600381ec8023) (w 0x2532003c0070205 0x267204fc95d1a66 0x6c1ae40a1961e 0x28e027896c8037))) (q (q (w 0x17b2052c8630316 0x139422540ab97aa 0x2ae00180ab0006 0xc057c6a917d1) (w 0x2de0018b948163 0x12205dc1d50155 0x2f600180230a72 0x2ee00180bb184d)) (q (w 0x2ee05d82a709c6 0x83a05fc6af0105 0x30600189790002 0x2e2061c0990c6d) (w 0x20c05d80c3010a 0x75405d80c10d5e 0x363404781a68173 0x30605c81d50106))))) (q (q (q (q (w 0x30e00184f51491 0x2ec3a880c10172 0x134c05a831a8193 0xf5c026810d01ae) (w 0x243c4a2801f00ca 0xc00b86ef12e6 0x23c00685450d5e 0xc6d1406589e2)) (q (w 0x2e405d80650d5e 0x4ca032c0c90182 0x3c400a80070c5a 0x14e405e869d0d4a) (w 0x13cc03780030046 0x2ec00083e3132e 0x194041800110de 0x1e05881d50176))) (q (q (w 0x1c200ac0270265 0x3fc27a88671f1a 0x3403280bb09e2 0x21ba003c1d5000e) (w 0x44ed4023805a 0xb6042806e804f 0x20c000806100dd 0x199c39580bb03aa)) (q (w 0x25ea030c6ef000e 0x19600189790be2 0x182038c6a912f1 0x10405d40618162) (w 0x340ba80070d6a 0x242003c1d500c2 0x25b44b7807d0316 0x1abc00380bb00be)))) (q (q (q (w 0x1e001800712c6 0xc4aa804189be 0x1324276806480bf 0x17e354800700be) (w 0x17c4bc84ed000d 0x186355805f8006 0x257202fc6af00bd 0x1060308041054e)) (q (w 0x9402686a50091 0x5400940498006 0x8400340138006 0x5600180410992) (w 0x15bc00a805f0141 0x1fa003c061000e 0x1c001897907c2 0x265c083899e802b))) (q (q (w 0x52020c0070bda 0x1bc052405f8d56 0x404c84ef010a 0x1c04180ab0046) (w 0x9d4034845c80c3 0x1c542a08c770e0e 0x1da008c09d0022 0x357c02582750ac2)) (q (w 0xde2b88715006e 0x18426f81d50145 0x12e003805f12ba 0x3d02008c0450021) (w 0x267402584c90042 0x1abc001806100be 0x1c5e44015802a 0x1aac03f40458006)))))) (q (q (q (q (q (w 0xc1f08003000e 0x17e27a80148097 0x23c27680850121 0xc02f82d1002a) (w 0x242030c1d500bf 0x18458784ed00fa 0x17e00a805f028e 0x17c00a806103b9)) (q (w 0x2f244cf40158006 0x13a02fc003000e 0x13d44ba4061830a 0x1c001897d10e6) (w 0x132400c804080cb 0x9c17588608083 0x8dc03280830082 0x267a013c2370162))) (q (q (w 0x1c4a8804509e2 0x9e0ea80268083 0x25b2034c0031806 0x1a4013807789e2) (w 0x164017800880d3 0x9c4a1400982be 0x14c589402780d2 0x2041cb8d050062)) (q (w 0x15400b804d0026 0x54046801f0e32 0xbe2758026803f 0x1041be80190301) (w 0x36a013c02f004e 0x7540324025804a 0x2f52017c00712e2 0xd72020c0030032)))) (q (q (q (w 0x56403d8073007a 0x1cc00d8012807b 0x4e00a815900f6 0x18146aa819d00ad) (w 0x15240548449018a 0x6e24d864d010e 0x131c0c48449018d 0xd74258805102d6)) (q (w 0x21c033815b0036 0x5ac028401b8936 0x1524063835d0312 0x9d424d801b089a) (w 0x6e033864d159e 0x136163849b0111 0x141402880b30355 0xf4413a85611976))) (q (q (w 0x21c00d8e67009a 0x29a00dc00300ce 0x6e00d841b0922 0x25c01d403d807a) (w 0x15cc2dc403b8796 0x399c0c4812f012a 0x2b3c5768bdf1a5e 0xfcc13a85610d8a)) (q (w 0x13600a800b0c9a 0x15a40568aed0065 0x1ec01d804d0922 0xce3268087007a) (w 0x4e04380130035 0x4bc547819d0b71 0x13424d8f79018e 0x399c005864d07e6))))) (q (q (q (q (w 0xc40078c47002a 0x2e01980130056 0xc01783e10081 0x22bc01f82a8801f) (w 0x4405f401389ea 0x219c106811d0bda 0x2144437800d0b0e 0x4c432886310b2)) (q (w 0x292008c003002a 0xe427a884903ae 0x67c11d4013800e 0x1dfc002873b00b6) (w 0x47c08d80090f2e 0x2a0c41687ef147e 0xaa40358adb07ae 0x17640068867041a))) (q (q (w 0x21a4431885910de 0x541a4801310ca 0x2c42440058006 0x17b403a81d71306) (w 0x13d427280a5122a 0x2924003801507ee 0x4401b8083000a 0xc0178027001e)) (q (w 0x2638a8034800b 0xc045809b172a 0x25e2005c0030566 0x26c27a8009017e) (w 0x362a004c0030116 0x218c43784e3003e 0xbc002800b0012 0x34c01b80b6800b)))) (q (q (q (w 0x259469982cc8013 0x754486896d001a 0x1401780270012 0xaa2002c05d002a) (w 0x92004c0070126 0x22005c6590cb6 0x21b421680050d0e 0x144b581d5000a)) (q (w 0x3f6a004c645000b 0x3e0028007008a 0x31aa008c4df04d5 0x546998fa7001a) (w 0x13b480e40138006 0x8405080130052 0x446b180030ade 0x24013804b09be))) (q (q (w 0x2602e8005001e 0x24a007c39b1875 0x24276899707c2 0x160018007000a) (w 0x2e52004c04b13b5 0xc0a380190086 0x22008c00700c2 0x754027401383aa)) (q (w 0xc00483e1000e 0x6c00980768037 0x13ac004c00900da 0x253c19a894c8027) (w 0x2600484ed0026 0xc00480130261 0xc03f89788013 0x640754013800e))))))) (q (q (q (q (w 0x199c04182a9002a 0xc29c80788037 0x6c000802300de 0xfdc00280a500be) (w 0x600380830012 0x403e84f50121 0x1c33440018106 0x25b4016899c800b)) (q (w 0x51c09c80050022 0x7541664005802a 0x5469980628023 0x1400680112022) (w 0x602e80090002 0x40618003015e 0xc0ea819a800b 0x82000c001000a))) (q (q (w 0x20c26f80058006 0x1c4ba8012801b 0x4e35780128023 0xc00080710019) (w 0x7400780488037 0x6a007c55b0a5a 0x36000800d0d5e 0xc00c8021008d)) (q (w 0x46008827d000e 0x282005c00b001d 0x442648005172a 0x4c001c0030ade) (w 0x1e003845a800b 0x224442480170015 0x260c0e381d1115e 0x1aa448a809f0376)))) (q (w 0xc00284c9000e 0xfdc00681470272 0x17400a80010012 0xc27680008007) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h81 h96 h106 h108 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z932 u81 81),(R Z1843 u44 44),Z2691⟩,⟨⟨Z181,Z3948,Z181,Z181⟩,(R u85 Z1111 85),Z2029,Z2894⟩,⟨⟨(R u106 Z501 106),Z4048,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1340 u122 122),(R u101 Z2307 101),Z3247⟩,⟨⟨Z703,Z4150,Z703,Z703⟩,(R u32 Z1559 32),(R u108 Z2478 108),Z3521⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u101 Z1894 101),Z2769⟩,⟨⟨Z291,Z3968,Z291,Z291⟩,(R u85 Z1170 85),Z2056,(R u121 Z2942 121)⟩,⟨⟨Z533,Z4084,Z533,Z533⟩,(R Z1392 u123 123),Z2359,Z3302⟩,⟨⟨Z765,Z4167,Z765,Z765⟩,(R Z1603 u96 96),Z2613,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3908,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1017,(R u101 Z1934 101),Z2812⟩,⟨⟨Z402,Z3999,Z402,Z402⟩,Z1218,(R u108 (R u106 Z2156 106) 108),(R u121 Z3137 121)⟩,⟨⟨Z558,Z4104,Z558,Z558⟩,(R Z1446 u96 96),Z2383,Z3333⟩,⟨(R u16 Z786 16),(R u106 Z1749 106),Z2649,Z3668⟩⟩,⟨⟨⟨Z155,Z3930,Z155,Z155⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z2855⟩,⟨⟨Z462,Z4027,Z462,Z462⟩,Z1288,(R u108 (R u106 Z2251 106) 108),Z3200⟩,⟨⟨Z645,Z4132,Z645,Z645⟩,(R u32 Z1514 32),Z2424,Z3437⟩,⟨Z894,Z1797,Z2667,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,(R u108 Z1853 108),Z2698⟩,⟨⟨Z187,Z3953,Z187,Z187⟩,(R u21 Z1130 21),Z2043,Z2902⟩,⟨⟨(R u106 Z505 106),Z4053,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2317 101),(R Z3258 u123 123)⟩,⟨⟨Z717,Z4154,Z717,Z717⟩,Z1566,Z2541,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R u101 (R Z1904 u69 69) 101),Z2792⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R u32 Z1187 32),Z2062,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z543,Z4088,Z543,Z543⟩,Z1424,(R u106 Z2366 106),(R Z3314 u96 96)⟩,⟨(R Z771 u80 80),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2619 u59 59),Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3915,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R u101 Z1938 101),Z2830⟩,⟨⟨Z406,Z4009,Z406,Z406⟩,Z1227,Z2170,(R u121 Z3150 121)⟩,⟨⟨(R u16 Z566 16),Z4108,(R u16 Z566 16),(R u16 Z566 16)⟩,(R u85 Z1481 85),Z2392,Z3339⟩,⟨(R u16 Z790 16),(R u106 Z1755 106),Z2654,Z3690⟩⟩,⟨⟨⟨Z159,Z3934,Z159,Z159⟩,(R u21 Z1083 21),(R u101 Z1995 101),Z2866⟩,⟨⟨(R Z484 u42 42),Z4033,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1316,(R u108 Z2259 108),(R Z3207 u122 122)⟩,⟨⟨Z654,Z4136,Z654,Z654⟩,Z1536,Z2428,Z3475⟩,⟨Z898,Z1808,Z2676,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,Z1867,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z193,Z3958,Z193,Z193⟩,(R u85 Z1156 85),Z2047,Z2907⟩,⟨⟨Z516,Z4058,Z516,Z516⟩,Z1370,Z2332,(R Z3263 u123 123)⟩,⟨⟨(R Z721 u80 80),Z4159,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1592,Z2583,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R u37 Z1908 37),Z2797⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,Z1195,(R u121 (R u106 Z2100 106) 121),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,Z1434,Z2370,Z3318⟩,⟨(R Z775 u80 80),(R u101 (R u65 Z1692 65) 101),Z2639,Z3652⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3919,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1040,Z1957,Z2839⟩,⟨⟨(R u65 Z437 65),Z4017,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1234 u96 96),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4113,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2411,Z3359⟩,⟨(R u32 (R u16 Z794 16) 32),Z1761,Z2658,Z3722⟩⟩,⟨⟨⟨Z163,Z3938,Z163,Z163⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R Z2884 u64 64)⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,Z1325,(R u108 (R u106 Z2263 106) 108),Z3231⟩,⟨⟨(R Z668 u69 69),Z4140,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1546,(R u16 Z2444 16),Z3505⟩,⟨Z922,Z1812,Z2680,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z287,Z3963,Z287,Z287⟩,(R u85 Z1166 85),Z2052,Z2911⟩,⟨⟨Z522,Z4064,Z522,Z522⟩,Z1384,(R Z2351 u42 42),Z3295⟩,⟨⟨Z761,Z4163,Z761,Z761⟩,Z1598,(R Z2591 u122 122),Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1013 u28 28),(R u37 Z1914 37),Z2803⟩,⟨⟨(R u16 Z371 16),Z3985,(R u16 Z371 16),(R u16 Z371 16)⟩,Z1201,(R u108 (R u106 Z2144 106) 108),(R u108 Z3097 108)⟩,⟨⟨Z554,Z4099,Z554,Z554⟩,(R Z1441 u96 96),(R u106 Z2374 106),Z3322⟩,⟨(R u16 Z781 16),Z1712,(R Z2645 u123 123),Z3661⟩⟩,⟨⟨⟨Z139,Z3924,Z139,Z139⟩,(R u21 Z1049 21),(R u37 Z1961 37),Z2849⟩,⟨⟨(R u65 Z449 65),Z4022,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1274 121),(R u108 Z2205 108),Z3192⟩,⟨⟨(R u108 Z611 108),Z4128,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u32 Z1501 32),Z2417,Z3430⟩,⟨(R u16 Z799 16),Z1774,Z2663,Z3746⟩⟩,⟨⟨⟨Z175,Z3943,Z175,Z175⟩,(R u85 Z1107 85),Z2017,Z2888⟩,⟨⟨Z497,Z4043,Z497,Z497⟩,(R Z1336 u122 122),(R u108 Z2274 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u16 Z674 16),Z4145,(R u16 Z674 16),(R u16 Z674 16)⟩,Z1553,Z2469,Z3510⟩,⟨Z926,Z1825,Z2685,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z934 u81 81),(R Z1844 u44 44),Z2692⟩,⟨⟨Z184,Z3949,Z184,Z184⟩,(R u85 Z1112 85),Z2030,Z2896⟩,⟨⟨Z502,Z4049,Z502,Z502⟩,Z1341,(R u101 Z2310 101),Z3251⟩,⟨⟨Z705,Z4151,Z705,Z705⟩,(R u32 Z1560 32),(R Z2485 u80 80),Z3524⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,(R u101 Z1895 101),Z2778⟩,⟨⟨Z293,Z3969,Z293,Z293⟩,(R u85 Z1171 85),Z2057,(R u121 Z2943 121)⟩,⟨⟨Z539,Z4085,Z539,Z539⟩,(R Z1393 u123 123),(R u106 Z2361 106),Z3304⟩,⟨Z766,(R u32 (R u16 Z1609 16) 32),(R (R Z2615 u49 49) u59 59),Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,(R u101 Z1935 101),Z2814⟩,⟨⟨(R Z403 u80 80),Z4001,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1220,(R u108 (R u106 Z2158 106) 108),(R u121 Z3138 121)⟩,⟨⟨Z560,Z4105,Z560,Z560⟩,(R u21 Z1449 21),Z2387,Z3335⟩,⟨(R u32 (R u16 Z787 16) 32),Z1750,Z2650,Z3670⟩⟩,⟨⟨⟨Z156,Z3931,Z156,Z156⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),Z2856⟩,⟨⟨Z471,Z4030,Z471,Z471⟩,Z1305,(R u108 (R u106 Z2252 106) 108),Z3204⟩,⟨⟨Z647,Z4133,Z647,Z647⟩,(R u32 Z1516 32),Z2425,Z3439⟩,⟨Z895,Z1798,Z2669,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R u108 Z1855 108),Z2699⟩,⟨⟨Z189,Z3954,Z189,Z189⟩,(R u21 Z1133 21),Z2044,Z2903⟩,⟨⟨Z506,Z4055,Z506,Z506⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2322 101),(R Z3259 u123 123)⟩,⟨⟨(R Z718 u80 80),Z4156,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1572,Z2560,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z983 u81 81),Z1905,Z2793⟩,⟨⟨Z334,Z3974,Z334,Z334⟩,Z1189,Z2063,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z544,Z4089,Z544,Z544⟩,Z1428,(R u106 Z2367 106),(R Z3315 u96 96)⟩,⟨(R Z772 u80 80),Z1659,Z2627,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3916,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,(R u101 Z1939 101),Z2832⟩,⟨⟨(R u1 Z408 1),Z4011,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1230 u96 96),Z2188,Z3155⟩,⟨⟨Z567,Z4110,Z567,Z567⟩,(R u85 Z1482 85),Z2394,Z3341⟩,⟨(R u32 (R u16 Z791 16) 32),(R u106 Z1756 106),Z2655,Z3716⟩⟩,⟨⟨⟨Z160,Z3935,Z160,Z160⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z2869⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,Z1319,(R u108 (R u106 Z2260 106) 108),(R Z3209 u122 122)⟩,⟨⟨Z656,Z4137,Z656,Z656⟩,Z1543,Z2429,Z3498⟩,⟨Z899,Z1809,Z2677,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,Z959,(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z284,Z3959,Z284,Z284⟩,(R u85 Z1157 85),Z2049,Z2908⟩,⟨⟨Z518,Z4061,Z518,Z518⟩,Z1372,Z2343,Z3291⟩,⟨⟨(R Z723 u80 80),Z4160,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1595,Z2586,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1008,(R u37 Z1910 37),Z2798⟩,⟨⟨Z344,Z3980,Z344,Z344⟩,(R u32 Z1197 32),(R u121 Z2102 121),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,Z1435,Z2371,Z3319⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3920,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,Z1958,Z2840⟩,⟨⟨(R u65 Z441 65),Z4018,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1265 121),(R (R Z2195 u44 44) u59 59),Z3186⟩,⟨⟨(R u108 Z595 108),Z4124,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u85 Z1493 85),Z2412,Z3412⟩,⟨(R u16 Z795 16),Z1765,Z2659,Z3724⟩⟩,⟨⟨⟨Z172,Z3939,Z172,Z172⟩,(R u85 Z1104 85),Z2009,(R Z2885 u64 64)⟩,⟨⟨(R u106 Z492 106),Z4040,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1326,(R u108 (R u106 Z2264 106) 108),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z669 u69 69),Z4141,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1547 u96 96),(R (R Z2456 u44 44) u64 64),Z3506⟩,⟨Z923,Z1813,Z2682,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3873,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1889 101),Z2764⟩,⟨⟨Z288,Z3964,Z288,Z288⟩,(R u85 Z1167 85),Z2053,(R u121 Z2939 121)⟩,⟨⟨Z528,Z4079,Z528,Z528⟩,(R Z1389 u123 123),(R Z2354 u42 42),Z3296⟩,⟨⟨Z762,Z4164,Z762,Z762⟩,Z1599,(R Z2592 u122 122),Z3613⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,(R Z1014 u28 28),Z1931,Z2804⟩,⟨⟨Z395,Z3990,Z395,Z395⟩,(R u32 Z1202 32),(R u108 (R u106 Z2145 106) 108),(R u108 Z3098 108)⟩,⟨⟨Z555,Z4100,Z555,Z555⟩,(R Z1442 u96 96),Z2375,Z3325⟩,⟨(R u32 (R u16 Z783 16) 32),Z1724,(R Z2646 u123 123),Z3663⟩⟩,⟨⟨⟨Z141,Z3926,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2850⟩,⟨⟨(R u65 Z450 65),Z4024,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1277 121),Z2214,Z3193⟩,⟨⟨(R Z612 u80 80),Z4129,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1503 32),Z2418,Z3432⟩,⟨(R u21 (R u1 Z836 1) 21),Z1782,Z2664,Z3747⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,(R u85 Z1108 85),Z2022,Z2889⟩,⟨⟨(R u106 Z498 106),Z4045,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1337 u122 122),Z2276,Z3239⟩,⟨⟨(R u16 Z685 16),Z4146,(R u16 Z685 16),(R u16 Z685 16)⟩,(R u32 Z1554 32),(R u108 Z2472 108),Z3512⟩,⟨Z927,(R Z1839 u44 44),Z2686,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,Z936,(R u108 Z1846 108),Z2693⟩,⟨⟨Z185,Z3951,Z185,Z185⟩,Z1128,Z2033,Z2897⟩,⟨⟨(R u106 Z503 106),Z4051,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1358,(R u101 Z2311 101),Z3252⟩,⟨⟨Z707,Z4152,Z707,Z707⟩,(R u32 Z1562 32),(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨Z61,Z3883,Z61,Z61⟩,Z980,(R u101 Z1896 101),Z2790⟩,⟨⟨(R Z296 u69 69),Z3971,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z2058,(R u121 Z2944 121)⟩,⟨⟨Z541,Z4086,Z541,Z541⟩,Z1422,(R u106 Z2362 106),(R Z3312 u96 96)⟩,⟨Z767,(R u32 (R u16 Z1614 16) 32),(R (R Z2616 u49 49) u59 59),Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3911,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1026,(R u101 Z1936 101),Z2815⟩,⟨⟨(R Z404 u80 80),Z4003,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1221,(R u106 Z2161 106),(R u121 Z3143 121)⟩,⟨⟨Z562,Z4106,Z562,Z562⟩,(R u85 Z1475 85),Z2388,Z3337⟩,⟨(R u16 Z788 16),(R u106 Z1752 106),Z2652,Z3677⟩⟩,⟨⟨⟨Z157,Z3932,Z157,Z157⟩,Z1076,(R u101 Z1987 101),Z2858⟩,⟨⟨Z473,Z4031,Z473,Z473⟩,(R (R Z1309 u25 25) u28 28),(R u108 (R u106 Z2253 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z648,Z4134,Z648,Z648⟩,Z1532,Z2426,Z3447⟩,⟨Z896,Z1799,Z2674,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u108 Z1858 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z191,Z3956,Z191,Z191⟩,(R u21 Z1142 21),Z2045,Z2905⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R (R Z1366 u28 28) u59 59),Z2325,(R Z3260 u123 123)⟩,⟨⟨(R Z719 u80 80),Z4157,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1579,Z2579,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3895,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z984 u81 81),(R u37 Z1906 37),Z2794⟩,⟨⟨Z335,Z3977,Z335,Z335⟩,(R u32 Z1191 32),(R u121 (R u106 Z2093 106) 121),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z545,Z4090,Z545,Z545⟩,Z1429,(R u106 Z2368 106),(R Z3316 u96 96)⟩,⟨(R Z773 u80 80),(R u37 (R u1 Z1666 1) 37),Z2630,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3917,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u101 Z1940 101),Z2837⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1232 u96 96),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3158⟩,⟨⟨(R u16 Z570 16),Z4111,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u85 Z1487 85),Z2399,Z3351⟩,⟨(R u16 Z792 16),Z1757,Z2656,Z3719⟩⟩,⟨⟨⟨Z161,Z3936,Z161,Z161⟩,(R u21 Z1086 21),(R u101 Z1997 101),(R Z2880 u64 64)⟩,⟨⟨Z488,Z4036,Z488,Z488⟩,Z1320,(R u108 (R u106 Z2261 106) 108),(R Z3210 u122 122)⟩,⟨⟨(R Z665 u69 69),Z4138,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1544,Z2430,Z3500⟩,⟨Z920,Z1810,Z2678,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,(R u37 Z1878 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z285,Z3960,Z285,Z285⟩,(R u85 Z1158 85),Z2050,Z2909⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,Z1373,Z2345,Z3292⟩,⟨⟨Z724,Z4161,Z724,Z724⟩,Z1596,(R Z2588 u122 122),Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1010 u28 28),(R u37 Z1911 37),Z2801⟩,⟨⟨Z346,Z3981,Z346,Z346⟩,(R u32 Z1199 32),(R u121 Z2106 121),Z3052⟩,⟨⟨Z550,Z4097,Z550,Z550⟩,Z1436,(R u106 Z2372 106),Z3320⟩,⟨(R u16 Z778 16),(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3922,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),(R u37 Z1959 37),Z2841⟩,⟨⟨(R u65 Z443 65),Z4020,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1268 121),(R (R Z2196 u41 41) u59 59),Z3187⟩,⟨⟨(R u108 Z600 108),Z4125,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1496,Z2414,Z3420⟩,⟨(R u32 (R u16 Z796 16) 32),Z1770,Z2661,Z3737⟩⟩,⟨⟨⟨Z173,Z3940,Z173,Z173⟩,(R u85 Z1105 85),Z2011,Z2886⟩,⟨⟨(R u106 Z495 106),Z4041,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1328,(R u108 (R u106 Z2265 106) 108),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z670 u69 69),Z4143,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1548 u96 96),(R u108 Z2462 108),Z3508⟩,⟨Z924,Z1815,Z2683,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u101 Z1890 101),Z2765⟩,⟨⟨Z289,Z3965,Z289,Z289⟩,(R u85 Z1168 85),Z2054,(R u121 Z2940 121)⟩,⟨⟨Z531,Z4080,Z531,Z531⟩,(R Z1390 u123 123),(R Z2355 u42 42),Z3298⟩,⟨⟨Z763,Z4165,Z763,Z763⟩,(R Z1600 u96 96),(R Z2593 u122 122),Z3614⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,(R Z1015 u28 28),(R u101 Z1932 101),Z2806⟩,⟨⟨(R Z400 u80 80),Z3993,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1214,(R u106 Z2152 106),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z556,Z4101,Z556,Z556⟩,(R Z1443 u96 96),Z2379,Z3327⟩,⟨(R u16 Z784 16),Z1728,Z2647,Z3665⟩⟩,⟨⟨⟨Z149,Z3927,Z149,Z149⟩,(R u85 Z1060 85),(R u37 Z1971 37),Z2851⟩,⟨⟨Z455,Z4025,Z455,Z455⟩,(R u121 Z1280 121),(R Z2222 u123 123),Z3198⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,(R u32 Z1511 32),Z2420,Z3433⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2665,Z3756⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,(R u85 Z1109 85),Z2023,Z2892⟩,⟨⟨Z499,Z4046,Z499,Z499⟩,(R Z1338 u122 122),(R (R Z2299 u41 41) u61 61),Z3241⟩,⟨⟨(R u16 Z687 16),Z4147,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u32 Z1557 32),(R u108 Z2473 108),Z3514⟩,⟨Z929,(R Z1840 u44 44),Z2688,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,Z941,(R u108 Z1852 108),Z2697⟩,⟨⟨Z186,Z3952,Z186,Z186⟩,Z1129,Z2035,Z2901⟩,⟨⟨(R u106 Z504 106),Z4052,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3257⟩,⟨⟨Z714,Z4153,Z714,Z714⟩,(R u32 Z1563 32),(R Z2537 u81 81),Z3530⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,(R u101 Z1898 101),Z2791⟩,⟨⟨(R Z298 u69 69),Z3972,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,Z2060,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z542,Z4087,Z542,Z542⟩,Z1423,Z2365,(R Z3313 u96 96)⟩,⟨Z768,(R u32 (R u16 Z1620 16) 32),(R (R Z2618 u49 49) u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3914,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1030,(R u101 Z1937 101),Z2829⟩,⟨⟨(R Z405 u80 80),Z4006,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1224,(R (R u106 Z2168 106) u122 122),(R u121 Z3144 121)⟩,⟨⟨Z565,Z4107,Z565,Z565⟩,(R u85 Z1478 85),Z2389,Z3338⟩,⟨(R u32 (R u16 Z789 16) 32),Z1754,Z2653,Z3680⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2859⟩,⟨⟨(R Z481 u42 42),Z4032,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1315,(R u108 Z2254 108),(R Z3206 u122 122)⟩,⟨⟨Z650,Z4135,Z650,Z650⟩,Z1533,Z2427,Z3458⟩,⟨Z897,Z1801,Z2675,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,(R u108 Z1859 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z192,Z3957,Z192,Z192⟩,(R u21 Z1144 21),Z2046,Z2906⟩,⟨⟨Z515,Z4057,Z515,Z515⟩,Z1369,Z2329,(R Z3262 u123 123)⟩,⟨⟨(R Z720 u80 80),Z4158,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1591,Z2580,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3896,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z985 u81 81),(R u37 Z1907 37),Z2796⟩,⟨⟨Z336,Z3978,Z336,Z336⟩,(R u32 Z1193 32),(R u121 (R u106 Z2096 106) 121),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z546,Z4092,Z546,Z546⟩,Z1430,Z2369,Z3317⟩,⟨(R Z774 u80 80),(R u37 (R u1 Z1672 1) 37),Z2636,Z3651⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3918,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R u101 Z1941 101),Z2838⟩,⟨⟨(R u65 Z434 65),Z4015,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1233 u96 96),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3178⟩,⟨⟨(R u16 Z576 16),Z4112,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u85 Z1488 85),Z2401,Z3352⟩,⟨(R u32 (R u16 Z793 16) 32),(R u106 Z1758 106),Z2657,Z3721⟩⟩,⟨⟨⟨Z162,Z3937,Z162,Z162⟩,Z1102,(R u101 Z1998 101),(R Z2881 u64 64)⟩,⟨⟨(R u106 Z489 106),Z4037,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1322,(R u108 (R u106 Z2262 106) 108),Z3211⟩,⟨⟨(R Z666 u69 69),Z4139,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1545,Z2435,Z3501⟩,⟨Z921,Z1811,Z2679,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3866,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z967,(R u37 Z1879 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z286,Z3961,Z286,Z286⟩,(R u85 Z1159 85),Z2051,Z2910⟩,⟨⟨Z521,Z4063,Z521,Z521⟩,Z1375,(R Z2350 u42 42),Z3293⟩,⟨⟨(R u16 Z731 16),Z4162,(R u16 Z731 16),(R u16 Z731 16)⟩,Z1597,(R Z2589 u122 122),Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1011 u28 28),(R u37 Z1913 37),Z2802⟩,⟨⟨(R Z352 u69 69),Z3983,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1200 32),(R u121 Z2109 121),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z551,Z4098,Z551,Z551⟩,Z1440,(R u106 Z2373 106),Z3321⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3923,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),(R u37 Z1960 37),Z2842⟩,⟨⟨(R u65 Z447 65),Z4021,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R u108 Z2201 108),Z3188⟩,⟨⟨(R u108 Z601 108),Z4126,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1500,Z2416,Z3424⟩,⟨(R u32 (R u16 Z797 16) 32),Z1773,Z2662,Z3742⟩⟩,⟨⟨⟨Z174,Z3941,Z174,Z174⟩,(R u85 Z1106 85),Z2016,Z2887⟩,⟨⟨Z496,Z4042,Z496,Z496⟩,Z1331,(R u108 Z2266 108),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,(R Z1550 u96 96),(R u108 Z2467 108),Z3509⟩,⟨Z925,Z1818,Z2684,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3877,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R u101 Z1891 101),Z2766⟩,⟨⟨Z290,Z3967,Z290,Z290⟩,(R u85 Z1169 85),Z2055,(R u121 Z2941 121)⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,(R Z1391 u123 123),Z2358,Z3301⟩,⟨⟨Z764,Z4166,Z764,Z764⟩,(R Z1601 u96 96),Z2594,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u101 Z1933 101),Z2811⟩,⟨⟨(R Z401 u80 80),Z3997,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1215,(R u108 (R u106 Z2154 106) 108),(R u121 Z3132 121)⟩,⟨⟨Z557,Z4102,Z557,Z557⟩,(R Z1445 u96 96),Z2382,Z3328⟩,⟨(R u32 (R u16 Z785 16) 32),(R Z1737 u42 42),Z2648,Z3666⟩⟩,⟨⟨⟨Z151,Z3928,Z151,Z151⟩,(R u85 Z1062 85),Z1983,Z2852⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R Z1282 u81 81),(R u108 (R u106 Z2250 106) 108),Z3199⟩,⟨⟨(R Z639 u5 5),Z4131,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u32 Z1512 32),Z2421,Z3436⟩,⟨Z883,Z1788,Z2666,Z3758⟩⟩,⟨⟨⟨Z180,Z3947,Z180,Z180⟩,(R u85 Z1110 85),Z2028,Z2893⟩,⟨⟨(R u106 Z500 106),Z4047,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3246⟩,⟨⟨Z696,Z4148,Z696,Z696⟩,(R u32 Z1558 32),Z2475,Z3515⟩,⟨(R Z930 u81 81),(R Z1842 u44 44),Z2689,Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
