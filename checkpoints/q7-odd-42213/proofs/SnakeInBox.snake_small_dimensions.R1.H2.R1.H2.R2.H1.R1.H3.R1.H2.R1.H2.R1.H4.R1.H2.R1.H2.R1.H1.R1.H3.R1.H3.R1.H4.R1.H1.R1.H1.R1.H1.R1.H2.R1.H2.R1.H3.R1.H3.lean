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
private def s2743080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (lf 56628540203047) (lf 13490495625) (lf 909419)) (node (node (lf 110512261243017) (lf 131951865233436) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693858444) (lf 132505178595473) (lf 9445818464107210014928)) (node (node (lf 12147925139) (lf 109963377180726) (lf 12147925139) (lf 12147925139)) (lf 1396149973036613654) (lf 68725987057741) (lf 141304224751857)) (node (node (lf 6241361947) (lf 15772467302) (lf 6241361947) (lf 6241361947)) (lf 140200551833759) (lf 1062975421309026468) (lf 3391803))) (node (node (node (lf 78582687194285503361908741) (lf 9663963152) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1035927981531652230) (lf 5436448837) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 136350046027806) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 1728709) (lf 1024053)) (node (node (lf 47830836387863) (lf 15301640259) (lf 47830836387863) (lf 47830836387863)) (lf 101717107875993) (lf 139103053652125) (lf 3326211)) (node (node (lf 105014032031895) (lf 138555109113976) (lf 105014032031895) (lf 105014032031895)) (lf 1614019) (lf 1908841) (lf 3293515))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 128104984289445) (lf 1695823) (lf 140203907735783)) (node (node (lf 82209907429028706310520840) (lf 17046683683) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 97318390276241) (lf 14430036119) (lf 68726792364093)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 12819325083) (lf 123710025162911) (lf 3473689)) (node (lf 6509797401) (lf 1630279) (lf 66528037642313) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 1925295) (lf 1712209) (lf 62129856716849)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 837769598330101906) (lf 15101141145) (lf 141304358887615)) (node (node (lf 12416393367) (lf 138552827412566) (lf 12416393367) (lf 12416393367)) (lf 69823216672799) (lf 1585320401457348688) (lf 3195179)) (node (lf 99517145063557) (lf 7896134315035445444742) (lf 132506789388489) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 1155085) (lf 10603487262) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 123709085556881) (lf 9445818463007429755056)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 855785096552530086) (lf 15101305051) (lf 17249050849)) (node (node (lf 6241624093) (lf 139653412798566) (lf 6241624093) (lf 6241624093)) (lf 17248542905) (lf 1612349146718330918) (lf 3195205))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 10920688686960707141640) (lf 7315628109) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 12080021539) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 1613973) (lf 17249018089)) (node (node (lf 47830836371475) (lf 1925187) (lf 47830836371475) (lf 47830836371475)) (lf 12416622745) (lf 53332690001999) (lf 3482023)) (node (lf 855771350710796430) (lf 1613893) (lf 57731273498665) (lf 3211601))) (node (node (node (lf 11208417415) (lf 100065759117336) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 100949364644900102929432590) (lf 140203907735727)) (node (node (lf 114910844559501) (lf 13087604776) (lf 114910844559501) (lf 114910844559501)) (lf 132503030833297) (lf 2040023) (lf 1153060609606910172)) (node (node (lf 100615985488007) (lf 15772221512) (lf 100615985488007) (lf 100615985488007)) (lf 1126004372998078618) (lf 140202699612375) (lf 3178785)) (node (lf 303139) (lf 56630687883271) (lf 108807751456828358694338600) (lf 3514795))) (node (node (node (lf 92918464454791) (lf 92369446043676) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 53331750395977) (lf 13577312605488510795824)) (node (node (lf 1220629) (lf 117659824472116) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 1794139) (lf 1153061709118554302)) (node (node (lf 10404369013426501156891) (lf 15033262176) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 17114325179) (lf 17248821457) (lf 3326251)) (node (lf 125906229502117) (lf 12101532530700077023300) (lf 128108474212521) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 127005875314855) (lf 1925325) (lf 68727060930637)) (node (node (lf 112709673787525) (lf 13087522846) (lf 112709673787525) (lf 112709673787525)) (lf 91277957943850287122137102) (lf 8855446076609906966728) (lf 1859795)) (node (node (lf 10537312389) (lf 138550679928886) (lf 10537312389) (lf 10537312389)) (lf 855784546461073558) (lf 15101305037) (lf 9482770506747171700960)) (node (node (lf 990878240020267148) (lf 16644923512) (lf 990878240020267148) (lf 990878240020267148)) (lf 140750240546992) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 11074183301) (lf 125353990062096) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331913224) (lf 14027432077) (lf 1957999)) (node (node (lf 96217938911367) (lf 14362001443) (lf 96217938911367) (lf 96217938911367)) (lf 11215841098488869093392) (lf 52232641372183) (lf 17114833147)) (node (node (lf 47832446984199) (lf 16107724912) (lf 47832446984199) (lf 47832446984199)) (lf 12416524441) (lf 69825498701855) (lf 3211535)) (node (lf 999903581552427150) (lf 15369576645) (lf 66527500755017) (lf 3473751))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 14027448463) (lf 131407143362735)) (node (node (lf 936845489248256136) (lf 125355600674856) (lf 936845489248256136) (lf 936845489248256136)) (lf 16174686353) (lf 16711868569) (lf 140754468831452)) (node (node (lf 7896026202252887867526) (lf 139651399532616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570810925) (lf 122609976598687) (lf 3211559)) (node (lf 24741763391493) (lf 113812943986823) (lf 128108608659625) (lf 3457383))) (node (node (node (lf 84122371432581) (lf 13087506460) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 53331750363153) (lf 141303419363565)) (node (node (lf 29139004497941) (lf 12080472116) (lf 29139004497941) (lf 29139004497941)) (lf 99517749035156) (lf 16846135515) (lf 141304359002361)) (node (node (lf 102814874558611) (lf 138553498501216) (lf 102814874558611) (lf 102814874558611)) (lf 12819226783) (lf 128108474425509) (lf 3375413)) (node (lf 1026915284316102788) (lf 12101532530700077006856) (lf 136904835670185) (lf 3539313)))) (node (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 1794243) (lf 139104396091621)) (node (node (lf 95118293049477) (lf 125354929586206) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 1794259) (lf 1024121)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 139103322218653) (lf 3227907)) (node (node (lf 120956816359564) (lf 17047576702) (lf 120956816359564) (lf 120956816359564)) (lf 17181376688) (lf 1071984270166999206) (lf 3162443))) (node (node (node (lf 4765048839) (lf 136349106503696) (lf 4765048839) (lf 4765048839)) (lf 101716705222823) (lf 15906611405) (lf 69826438291535)) (node (node (lf 783713206245908614) (lf 1925155) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879702673) (lf 1540282755446259734) (lf 17114816699)) (node (node (lf 87421443301511) (lf 16913031292) (lf 87421443301511) (lf 87421443301511)) (lf 9150418326558640242840) (lf 105785658228184424664121374) (lf 3162391)) (node (lf 2080579601) (lf 13758931077) (lf 62129454227529) (lf 3277149))) (node (node (node (lf 22541666164741) (lf 10201423896) (lf 22541666164741) (lf 22541666164741)) (lf 1433773) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 1234000593027235859) (lf 131952670539816) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12148170899) (lf 2040009) (lf 210015244632126)) (node (node (lf 1677910025) (lf 14362173526) (lf 1677910025) (lf 1677910025)) (lf 34638576148511) (lf 8265145767599913156766) (lf 3457321)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 15906250925) (lf 132505178595529) (lf 141303419347177)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 170428463505446) (lf 9224371956933029675162) (lf 141304358969585)) (node (node (lf 981886983818403986) (lf 131956697071716) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866551) (lf 130307497435301) (lf 3424567)) (node (lf 30239724216359) (lf 13490512009) (lf 9150666052579047833768) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 15638077641) (lf 1941739)) (node (node (lf 7379382255801213173892) (lf 136349911810076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1433647) (lf 132505178579145) (lf 9445818464107210014896)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 105015777091751) (lf 53332555702301) (lf 17249050873)) (node (node (lf 1946329101) (lf 131956831289446) (lf 1946329101) (lf 1946329101)) (lf 140200551768223) (lf 1062977070777794724) (lf 3277117))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 7315529805) (lf 139104127590605)) (node (node (lf 9961593105864873598982) (lf 138549069316126) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 14161584277) (lf 827445)) (node (node (lf 30238247673863) (lf 15302418532) (lf 30238247673863) (lf 30238247673863)) (lf 136901614297257) (lf 1826911) (lf 3350935)) (node (node (lf 105014032031887) (lf 139654620758136) (lf 105014032031887) (lf 105014032031887)) (lf 1630403) (lf 62129454243941) (lf 3342667))) (node (node (node (lf 10134610055) (lf 10200834072) (lf 10134610055) (lf 10134610055)) (lf 128105521160357) (lf 5436465223) (lf 132507192058063)) (node (node (lf 97316511015053) (lf 98967321215016) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833321) (lf 999917328870719638) (lf 1711436585126035516)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 16845889723) (lf 140202833862863) (lf 3490073)) (node (lf 6509797393) (lf 47834058006599) (lf 66528037642281) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 139648178307096) (lf 40134926016521) (lf 40134926016521)) (lf 1925307) (lf 53331750412361) (lf 62129722499121)) (node (node (lf 14161207443) (lf 12080144436) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 16711950489) (lf 141304358756543)) (node (node (lf 12416393353) (lf 139652339056726) (lf 12416393353) (lf 12416393353)) (lf 11732412989545260630046) (lf 141302345490653) (lf 3244331)) (node (lf 125906229469349) (lf 8486430125394151096454) (lf 132506789388457) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 1695949) (lf 1941613)) (node (node (lf 15944059559941) (lf 92369580261406) (lf 15944059559941) (lf 15944059559941)) (lf 3154436111) (lf 132505178579089) (lf 2056419)) (node (node (lf 10268876933) (lf 15772074038) (lf 10268876933) (lf 10268876933)) (lf 855785096552530070) (lf 16980353243) (lf 17249018097)) (node (node (lf 86322065875085) (lf 16107044971) (lf 86322065875085) (lf 86322065875085)) (lf 17248542897) (lf 1612345848116068390) (lf 3227975))) (node (node (node (lf 10000375941) (lf 109960827043856) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929636) (lf 100344827939109294114897932) (lf 8855504637150434525356)) (node (node (lf 96217938927759) (lf 12214255651) (lf 96217938927759) (lf 96217938927759)) (lf 62125695688745) (lf 14832672917) (lf 17249018041)) (node (node (lf 47832446984211) (lf 1597547) (lf 47832446984211) (lf 47832446984211)) (lf 16711622837) (lf 69825498701911) (lf 3514795)) (node (lf 999886538786652302) (lf 55530236715013) (lf 66528037642343) (lf 3359063))) (node (node (node (lf 13355901063) (lf 10201096216) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123428) (lf 14027448519) (lf 132507191861423)) (node (node (lf 792713258540826760) (lf 109962437656616) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879653521) (lf 1761433) (lf 140754468946156)) (node (node (lf 118208171532423) (lf 131954818023496) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 122610245099679) (lf 3211553)) (node (lf 319523) (lf 98531217785703672605851654) (lf 132506789404901) (lf 3539297))) (node (node (node (lf 110510650499207) (lf 98966515908636) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 62127843418185) (lf 13577312605488242360368)) (node (node (lf 15944596496403) (lf 123157382692916) (lf 15944596496403) (lf 15944596496403)) (lf 101167217918116) (lf 6241869851) (lf 1153061709118423230)) (node (node (lf 87421711769747) (lf 15772418144) (lf 87421711769747) (lf 87421711769747)) (lf 12819292335) (lf 1153045214564942032) (lf 3457327)) (node (lf 125905692565637) (lf 12101424440460528091144) (lf 136905372803273) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 1695939) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 109961766567966) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 8265082710607389065360) (lf 1859763)) (node (node (lf 12147990677) (lf 139650191573046) (lf 12147990677) (lf 12147990677)) (lf 12416639157) (lf 16980386013) (lf 3162371)) (node (node (lf 120956816408724) (lf 16912449643) (lf 120956816408724) (lf 120956816408724)) (lf 17181425848) (lf 127008828350631) (lf 3457353))) (node (node (node (lf 13221798021) (lf 126453501706256) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 14832738501) (lf 69826572574823)) (node (node (lf 113810124955783) (lf 15033172003) (lf 113810124955783) (lf 113810124955783)) (lf 11216124826914795126800) (lf 188022797295686) (lf 16980599003)) (node (node (lf 84022336846697872777953286) (lf 16643981379) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16711622825) (lf 69825364451415) (lf 3490065)) (node (lf 8191210140077751713934) (lf 13490495621) (lf 66527500754985) (lf 3490135))) (node (node (node (lf 40133852209159) (lf 123155503644696) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034107016) (lf 14966972615) (lf 140203773255855)) (node (node (lf 936845489248239752) (lf 126455112319016) (lf 936845489248239752) (lf 936845489248239752)) (lf 8855234388183685070992) (lf 1843401) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723570810909) (lf 140202699579551) (lf 3309863)) (node (lf 29139809902597) (lf 127008023060679) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 92918464454789) (lf 109961632350236) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 62127843385361) (lf 132507192107185)) (node (node (lf 29138736029701) (lf 15772057652) (lf 29138736029701) (lf 29138736029701)) (lf 101167217803412) (lf 16846151899) (lf 141304359002353)) (node (node (lf 120407060603027) (lf 139653010145376) (lf 120407060603027) (lf 120407060603027)) (lf 17114325167) (lf 130307497681061) (lf 3473717)) (node (lf 1026919682362613892) (lf 13490512069) (lf 9150666052579048063176) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 83572547584016) (lf 4630585349) (lf 4630585349)) (lf 127005875298439) (lf 1925339) (lf 132507057823949)) (node (node (lf 112711552966797) (lf 126454441230366) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 1728659) (lf 991333)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 12416639145) (lf 16980353229) (lf 3252619)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 1044962122311188646) (lf 3195211))) (node (node (node (lf 9597689991) (lf 138548129792016) (lf 9597689991) (lf 9597689991)) (lf 97318121824393) (lf 14832738445) (lf 69826438291503)) (node (node (lf 927837190414786694) (lf 16107044899) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686383) (lf 1540282755446259734) (lf 16846119099)) (node (node (lf 100615985504407) (lf 17046683715) (lf 100615985504407) (lf 100615985504407)) (lf 1531963) (lf 140202833862875) (lf 3211543)) (node (lf 6509813785) (lf 125907840311429) (lf 66527500738633) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 15771828248) (lf 40133852209157) (lf 40133852209157)) (lf 1532077) (lf 14966972559) (lf 9372022478413690945710)) (node (node (lf 10134659219) (lf 136350717116456) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 1646745) (lf 210015244501054)) (node (node (lf 1677893641) (lf 15772336214) (lf 1677893641) (lf 1677893641)) (lf 69823216705591) (lf 9371950412022486253726) (lf 3506473)) (node (lf 99517413531813) (lf 118211393151111) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 114912858284177) (lf 141303419347121)) (node (node (lf 10268876947) (lf 139650057355316) (lf 10268876947) (lf 10268876947)) (lf 170428463505430) (lf 1810525) (lf 17249067257)) (node (node (lf 981886983952621714) (lf 136354743648356) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866527) (lf 1062977070778040516) (lf 3473719)) (node (lf 56628003282983) (lf 128106595147913) (lf 9150666052578913616040) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 1958123)) (node (node (lf 7379454313395251101828) (lf 138548935098396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 114912724066449) (lf 9445818464107209818288)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 101717107859607) (lf 68725987057693) (lf 141304224686305)) (node (node (lf 4093878293) (lf 136354877866086) (lf 4093878293) (lf 4093878293)) (lf 9371806279240076607646) (lf 1892455) (lf 3309887))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 10000343173) (lf 10000343173)) (lf 26940786663433) (lf 6241755205) (lf 139104127590573)) (node (node (lf 87420906365063) (lf 139648580960286) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 1810629) (lf 2039929)) (node (node (lf 47830433718279) (lf 15435874371) (lf 47830433718279) (lf 47830433718279)) (lf 136901614297241) (lf 53332690034775) (lf 3391749)) (node (node (lf 122606218076303) (lf 139654889193596) (lf 122606218076303) (lf 122606218076303)) (lf 1728707) (lf 66527500755045) (lf 3490125))) (node (node (node (lf 11208351879) (lf 92369177608216) (lf 11208351879) (lf 11208351879)) (lf 128104447385737) (lf 6376005711) (lf 132507192058031)) (node (node (lf 97316511015049) (lf 100066832859176) (lf 97316511015049) (lf 97316511015049)) (lf 11879686289) (lf 1843415) (lf 141304224768237)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 12550824091) (lf 123710025097375) (lf 3522841)) (node (lf 6509764625) (lf 56630687899719) (lf 62129453998121) (lf 3473761))) (node (node (node (lf 40134926082057) (lf 86871887822876) (lf 40134926082057) (lf 40134926082057)) (lf 128655344124076) (lf 62127843434569) (lf 13577312605488510992464)) (node (node (lf 12013756563) (lf 13087703092) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 16711753881) (lf 140204578824383)) (node (node (lf 828746454143238280) (lf 125359358771296) (lf 828746454143238280) (lf 828746454143238280)) (lf 12819325111) (lf 15101321425) (lf 3260715)) (node (lf 125905424130181) (lf 8486466157489704943750) (lf 136904835899593) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1679555) (lf 68727060930661)) (node (node (lf 86321394720901) (lf 98966650126366) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 132505178546321) (lf 2056403)) (node (node (lf 12147957909) (lf 131953610063926) (lf 12147957909) (lf 12147957909)) (lf 828762948696850582) (lf 14832853149) (lf 17249018081)) (node (node (lf 121506572230797) (lf 16108052592) (lf 121506572230797) (lf 121506572230797)) (lf 17248493745) (lf 13208364209916567142438) (lf 3375433))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 10920940888539839889416) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 62125695672361) (lf 120960373522580) (lf 16712016057)) (node (node (lf 47830836371463) (lf 1925315) (lf 47830836371463) (lf 47830836371463)) (lf 101716973658265) (lf 53332690001951) (lf 3547567)) (node (lf 999903581552459926) (lf 11953940561512599404548) (lf 62129454243913) (lf 3408215))) (node (node (node (lf 13356032135) (lf 13087473688) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 14966989007) (lf 140203773452495)) (node (node (lf 936828446616682632) (lf 117659019165736) (lf 936828446616682632) (lf 936828446616682632)) (lf 16174686377) (lf 16711950551) (lf 140754468946140)) (node (node (lf 118209782210711) (lf 136352864600136) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860085) (lf 140202699612319) (lf 3178789)) (node (lf 1351717) (lf 98531217821735768159698950) (lf 136904835916005) (lf 3359079))) (node (node (node (lf 92919001325703) (lf 100066027552796) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 29138736029715) (lf 125356405981236) (lf 29138736029715) (lf 29138736029715)) (lf 101167217918100) (lf 1558297154291458074) (lf 1153061708313116862)) (node (node (lf 102815008792731) (lf 131956428636256) (lf 102815008792731) (lf 102815008792731)) (lf 12819292319) (lf 15504023779) (lf 3178801)) (node (lf 125906229436549) (lf 12101532526851584983048) (lf 136905372803241) (lf 3482023)))) (node (node (node (node (lf 106662426886276) (lf 3473791) (lf 106662426886276) (lf 106662426886276)) (lf 100617059360903) (lf 1794255) (lf 62129722466349)) (node (node (lf 112710479126669) (lf 117658348077086) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 8855378520966094717072) (lf 1728691)) (node (node (lf 12147925125) (lf 13422362691) (lf 12147925125) (lf 12147925125)) (lf 101717107974313) (lf 15101304989) (lf 3187075)) (node (node (lf 120956816408716) (lf 16913358972) (lf 120956816408716) (lf 120956816408716)) (lf 17181425840) (lf 131407143297191) (lf 3490121))) (node (node (node (lf 1105927) (lf 15771762704) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 15906480325) (lf 69826572574799)) (node (node (lf 113811198697607) (lf 15301640227) (lf 113811198697607) (lf 113811198697607)) (lf 11879702697) (lf 188022797295638) (lf 16980598971)) (node (node (lf 87421443301523) (lf 16644595832) (lf 87421443301523) (lf 87421443301523)) (lf 16711622809) (lf 69825364418639) (lf 3391763)) (node (lf 2080612377) (lf 125907571875973) (lf 57731273269289) (lf 3539287))) (node (node (node (lf 40134925950983) (lf 125354526933016) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 1204243) (lf 11275165736) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 2040033) (lf 69826438225983)) (node (node (lf 1253401) (lf 125358687682646) (lf 1253401) (lf 1253401)) (lf 11658900734477227884572) (lf 140202699514015) (lf 3375401)) (node (lf 55528894308389) (lf 118210990497927) (lf 132506789404873) (lf 3539303))) (node (node (node (lf 110510650499205) (lf 117658213859356) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 62128917192721) (lf 132507192074417)) (node (node (lf 29139004465157) (lf 131953475846196) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 14967070875) (lf 141304359002337)) (node (node (lf 102815008776339) (lf 126459138850916) (lf 102815008776339) (lf 102815008776339)) (lf 17114325151) (lf 130307766132901) (lf 3522869)) (node (lf 1026919682631049348) (lf 110514274869385) (lf 8855486620552901755048) (lf 3375481)))) (node (node (node (node (lf 2483200005) (lf 85771570872336) (lf 2483200005) (lf 2483200005)) (lf 819750800968704134) (lf 1053962173398220994) (lf 132507057823917)) (node (node (lf 774704907479523460) (lf 15771877406) (lf 774704907479523460) (lf 774704907479523460)) (lf 11745419407) (lf 14698602707) (lf 991285)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 12416639129) (lf 14832738461) (lf 3260675)) (node (node (lf 4228112407) (lf 138554572243056) (lf 4228112407) (lf 4228112407)) (lf 565315) (lf 1071984270166769830) (lf 3244363))) (node (node (node (lf 10134560903) (lf 139647641436176) (lf 10134560903) (lf 10134560903)) (lf 128104984289447) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 927837191354310790) (lf 16643981347) (lf 927837191354310790) (lf 927837191354310790)) (lf 132503030849681) (lf 14967038151) (lf 9372081034554964132026)) (node (node (lf 118208171548823) (lf 17047249022) (lf 118208171548823) (lf 118208171548823)) (lf 4228358203) (lf 123710025195679) (lf 3277079)) (node (lf 6509813777) (lf 15369543813) (lf 66527500738601) (lf 3318163))) (node (node (node (lf 40134925950981) (lf 131951596797976) (lf 40134925950981) (lf 40134925950981)) (lf 1925293) (lf 16040714383) (lf 1974385)) (node (node (lf 12013707411) (lf 138549740404776) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 2039961) (lf 1720444884026638398)) (node (node (lf 1261021641035644936) (lf 131955757547606) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823216705567) (lf 1843297) (lf 3522857)) (node (lf 95119098552453) (lf 127007486173319) (lf 128108608430249) (lf 3162479))) (node (node (node (lf 110511187435657) (lf 10469859356) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 132506252353743) (lf 141303419314385)) (node (node (lf 99516339626131) (lf 12214362166) (lf 99516339626131) (lf 99516339626131)) (lf 170427993604118) (lf 68725987057755) (lf 17249067249)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 105015642808479) (lf 1062977070778040484) (lf 3506487)) (node (lf 30239321546759) (lf 14027399365) (lf 1925227) (lf 3473785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811120685952352403462) (lf 745549) (lf 1925347)) (node (node (lf 7379454317793297612932) (lf 139648446742556) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228259887) (lf 132506252353741) (lf 9445818464106941382832)) (node (node (lf 10537345173) (lf 125356540198966) (lf 10537345173) (lf 10537345173)) (lf 105015642742935) (lf 12839492372788972978204) (lf 17249050865)) (node (node (lf 6241361941) (lf 138553901154406) (lf 6241361941) (lf 6241361941)) (lf 12819308721) (lf 1612349146718330950) (lf 3178821))) (node (node (node (lf 11074084997) (lf 100065222246416) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 7315497029) (lf 130307497500845)) (node (node (lf 96216999387271) (lf 11274616867) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 1810581) (lf 25233924200)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 12416622761) (lf 69825498701915) (lf 3449251)) (node (lf 122608365592731) (lf 1859779) (lf 57731273498697) (lf 3359055))) (node (node (node (lf 13355835527) (lf 98966247473176) (lf 13355835527) (lf 13355835527)) (lf 101716705222793) (lf 5302181903) (lf 140203907735759)) (node (node (lf 97316510998665) (lf 11274838056) (lf 97316510998665) (lf 97316510998665)) (lf 16174686381) (lf 1761481) (lf 141304224653533)) (node (node (lf 118209782145171) (lf 13422649416) (lf 118209782145171) (lf 118209782145171)) (lf 16845856923) (lf 140202833862815) (lf 3277083)) (node (lf 1297053187236364304) (lf 47833655336967) (lf 66527500509225) (lf 3490145))) (node (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 1117015867253129368) (lf 1153061709118554334)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 12819325087) (lf 17248821471) (lf 3309867)) (node (lf 99517413499013) (lf 1646665) (lf 136904835899561) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 1794253) (lf 62129722662989)) (node (node (lf 95117487743109) (lf 100066161770526) (lf 95117487743109) (lf 95117487743109)) (lf 7449600047) (lf 132506252353681) (lf 2056371)) (node (node (lf 99516339626117) (lf 136351656640566) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552431766) (lf 139103053766813) (lf 17248952545)) (node (node (lf 86321998758028) (lf 16643981419) (lf 86321998758028) (lf 86321998758028)) (lf 12752191664) (lf 131407277777063) (lf 3408201))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 10920940892388331929608) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 113811198713999) (lf 13422362659) (lf 113811198713999) (lf 113811198713999)) (lf 62125695639569) (lf 1761367) (lf 140754200363192)) (node (node (lf 47832447049751) (lf 16107044931) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 69825498701903) (lf 3383707)) (node (lf 999903581552459918) (lf 125907840344261) (lf 62129454243881) (lf 3424599))) (node (node (node (lf 7305658333200028598407) (lf 109961363914776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118005452542083208) (lf 16040730831) (lf 140203773452463)) (node (node (lf 936845489248256140) (lf 123156577386536) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030800529) (lf 16711868617) (lf 139105000063196)) (node (node (lf 118209782145159) (lf 138551887888456) (lf 118209782145159) (lf 118209782145159)) (lf 33538661785629) (lf 140202699579599) (lf 3227941)) (node (lf 29140078370853) (lf 127007486189767) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 110512261111943) (lf 10469531676) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 62128917192777) (lf 132507192107241)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 828761849185206420) (lf 14967087323) (lf 1148555359906676926)) (node (node (lf 120407194837147) (lf 136354475212896) (lf 120407194837147) (lf 120407194837147)) (lf 17114325175) (lf 1876069) (lf 3244337)) (node (lf 810742502202318980) (lf 12101532530700077023240) (lf 132506789159081) (lf 3506545)))) (node (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 1925327) (lf 110016824868412175078228012)) (node (node (lf 112711552868493) (lf 123155906297886) (lf 112711552868493) (lf 112711552868493)) (lf 11879702671) (lf 1761491) (lf 137454121795762)) (node (node (lf 6641530511650192507012) (lf 13423370312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 139103322218701) (lf 3195139)) (node (node (lf 990878240020267148) (lf 17046683755) (lf 990878240020267148) (lf 990878240020267148)) (lf 140750240546992) (lf 1071984270166999238) (lf 3539273))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 92919941079177) (lf 13758931085) (lf 69826572574767)) (node (node (lf 113811198828687) (lf 15435874339) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849705) (lf 188022327394326) (lf 17114816731)) (node (node (lf 100615582834835) (lf 16912449603) (lf 100615582834835) (lf 100615582834835)) (lf 136901614182553) (lf 69825364418591) (lf 3277077)) (node (lf 6509813789) (lf 15369609413) (lf 66528037642341) (lf 3440987))) (node (node (node (lf 40133315338245) (lf 126454038577176) (lf 40133315338245) (lf 40133315338245)) (lf 10994736881380318609442) (lf 13893165199) (lf 8855513644349823500462)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 1843353) (lf 210015244632158)) (node (node (lf 1677910037) (lf 126458199326806) (lf 1677910037) (lf 1677910037)) (lf 1564735) (lf 9371954918371161194702) (lf 3424553)) (node (lf 55528894275589) (lf 127007083520135) (lf 132506789404841) (lf 3228009))) (node (node (node (lf 92919001325701) (lf 123155772080156) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 101553310987325458780586000) (lf 141303419363537)) (node (node (lf 10182836931262867980292) (lf 136351522422836) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 34638307581975) (lf 16846119067) (lf 17249067261)) (node (node (lf 120407194820755) (lf 15772450916) (lf 120407194820755) (lf 120407194820755)) (lf 105015911309471) (lf 128108474179749) (lf 3359031)) (node (lf 1368103) (lf 15638012103) (lf 9150634525732254580904) (lf 3408249)))) (node (node (node (node (lf 4630814725) (lf 86871082516496) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 1679437) (lf 139104396091597)) (node (node (lf 918828891648401540) (lf 131951999451166) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 14430134419) (lf 1024101)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 16711622839) (lf 16980353181) (lf 3293443)) (node (node (lf 87421577519247) (lf 139654083887216) (lf 87421577519247) (lf 87421577519247)) (lf 581699) (lf 1071983720075411622) (lf 3260747))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 101716705222821) (lf 8707854109071898083468) (lf 110621361574202983892762670)) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (lf 11879686313) (lf 14967038103) (lf 2072701)) (node (node (lf 100615582834823) (lf 117661166649416) (lf 100615582834823) (lf 100615582834823)) (lf 1414164371881811994) (lf 140202833862871) (lf 3375385)) (node (lf 1946361873) (lf 8412634141899923931268) (lf 57731139051561) (lf 3375457))) (node (node (node (lf 22541666230281) (lf 136349643374616) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 8781650092566125265038) (lf 62129856913489)) (node (node (lf 14161191059) (lf 139649252048936) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 16711950537) (lf 141304358985919)) (node (node (lf 10268893321) (lf 136353804124246) (lf 10268893321) (lf 10268893321)) (lf 69823216672815) (lf 6510338129) (lf 3162411)) (node (lf 125905692598437) (lf 127008023044231) (lf 136905372803301) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 15771861020) (lf 110512261177481) (lf 110512261177481)) (lf 15906218125) (lf 123709085573265) (lf 141303419314353)) (node (node (lf 10537312403) (lf 13087719478) (lf 10537312403) (lf 10537312403)) (lf 1396149973036613654) (lf 53332555816989) (lf 17249067233)) (node (node (lf 1946378261) (lf 139653278580836) (lf 1946378261) (lf 1946378261)) (lf 140200551833775) (lf 1044961022799544484) (lf 3522871)) (node (lf 56628540153895) (lf 15638012101) (lf 893035) (lf 3506553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ca201c4030921 0xb5418549a7878a 0x26ae0f082f29353 0xd8436d49ad821e) (w 0xda41b98264935f 0x26c621b809e86d3 0xbb24d9c52d0971 0x20443d549b58652)) (q (w 0x1ca43e8858a936f 0x7fc25c87298f62 0x1dda4dcc3c50b6a 0xbec39f89bb9022) (w 0x26fe29889ae937b 0xbe2404c80b1011 0x95c4e0c35f03f2 0x1c6c3a6876303b2))) (q (q (w 0x1c38987190e2a 0x270e34985988e9b 0x1b6a4e2c6330db1 0x1c9e3d787271026) (w 0x1b224e3c12f05f5 0x204440749c98d62 0x273639384b49397 0x5e23f3c8090fcd)) (q (w 0x26ca404c2dd05b6 0x1bc44e449b38242 0x23e430c88ec939f 0x1c344b849d191ea) (w 0xdc413249d38e06 0x136447349d586ce 0x25324ecc8f713af 0x213a4edc4dd09b6)))) (q (q (q (w 0x276c42f89dd89b2 0xec40f1858293bf 0x1394271894093c3 0x25bc270894c93c7) (w 0x136c47344e193c6 0x1ac437b86cc93c7 0x1bec38189a493cb 0x1cc4402879a93cf)) (q (w 0x1400080a30812 0xcd419888da8003 0x28e35886cc800b 0x1cc643089e510c5) (w 0x203c4f4c8110f7d 0x27b62d5866a93d7 0x268a4f7c3750dd5 0x27c64f389a10dee))) (q (q (w 0x27ce3e887ed0f61 0x15ea4fac3810615 0x23124fbc3b10c32 0x1eaa4fcc31d0662) (w 0x8442cd49fb93d2 0x1f1e3e487c693fb 0x14422833310bd 0x2806395881693ff)) (q (w 0x280e19483271089 0x992502c6b10d95 0x281e0ed81e312ee 0x28a504c4db1201) (w 0x1cec09946f58dea 0x282e086886a8e77 0xbe2506c2bf04c9 0xe62145c28d0516))))) (q (q (q (q (w 0x434461428d859a 0x284640887e4941f 0x1b42509c10d11ed 0x1a3c3654a158c32) (w 0xca419888c2942f 0x286e08688fa9433 0x1e8250ec1e305d5 0x95c20487670f7a)) (q (w 0x2886107830c943f 0x404511c2d905d9 0x289e0808014944b 0xe42223c4470965) (w 0x76c1794a29859a 0x95c39187689457 0x28b6107830e8ed3 0xb741854a2f86da))) (q (q (w 0x28ce35a82649463 0x2382505c1071415 0x231251ac8c30642 0x28d651a832d062e) (w 0x5251bc27504c9 0x187c3684935926a 0x16dc42a4a398a42 0x5ac00a4a3b90ba)) (q (w 0x28fe28f80a2947b 0x992520c2110b39 0x183442a437986f2 0x291637886ae9487) (w 0x1fe2523c32f0d5d 0x20443e647f98ff6 0x292e0fb804e9493 0x1bd23b3c76704ad)))) (q (q (q (w 0x28444074a4d8a26 0x942527c6d91423 0x76c1294a518426 0x1eac25a4a53857e) (w 0x224400a4a558e5e 0x295e34f89429123 0x2966397877705f9 0x289a52dc6a31285)) (q (w 0x1a7c42a4a27822a 0x297e350886094bb 0x298614d8293071d 0x114c531c4f50aad) (w 0x1ed2532c1b10352 0x299e3bf84bb0e5a 0x1a5a534c3b10afd 0x1a8c42a4a6b8d76))) (q (q (w 0x29be068881a94db 0x204c3d7c7fb0f5d 0x12ca539c4b314e3 0x29de3978a758f56) (w 0x1f0c53cc7fb0f21 0x29f635886e694f7 0x1de640987fb0ef1 0x29ba53fc6db05f2)) (q (w 0x1e341f7805100c6 0x6c4097884094df 0x1cbc3bb82fd0232 0x217423785c514de) (w 0x212414d82930d0e 0x27fc111831f043a 0x2a060fb86a50d56 0x26fc08c81b11081)))))) (q (q (q (q (q (w 0x1cbc3d5880f0972 0x211442485c514de 0xa6c149820d042e 0x206a541c46f0a56) (w 0xfbc1628a8580c6 0x29dc543c78d14de 0xf0418582db04ca 0x290a544c52b10b6)) (q (w 0x18b41d4866d0af6 0x29bc54383e90552 0x197442d878d0fca 0x290e2e2886108de) (w 0x1b6c08c83571511 0x1cbc3d5880f0972 0x88c2e2821d1486 0x11bc295804d0782))) (q (q (w 0x29be2958a749487 0x1c543c3869f0759 0x140427e84090f32 0xfbc1f485610036) (w 0x29bc397878d0f7e 0x11bc295884b10b2 0x15fc13e862c94df 0x9f41294a758af6)) (q (w 0x65a543c62d04f2 0x34413289b102e2 0x2a1c2be823303be 0x141441f83eb00a2) (w 0x1e343df856109f6 0x29d41d4886108de 0x1a5a0cbc85b0cba 0x6cc07281750d7a)))) (q (q (q (w 0x26fc08c83571082 0x1eac40784b90db6 0xef400a81970e5e 0x215453a84a90942) (w 0x8444248a6f0b72 0x21845418a43108a 0x1054205885b0e06 0x114c54086af0882)) (q (w 0xe8c1f084570896 0x16542c984d9109e 0x1b4c2c883c1009a 0x197426488510a56) (w 0x15fc25482f2832f 0x7ba521c1e3101f 0x1fec3ab4a6f8062 0x1c2c42e47578fd2))) (q (q (w 0x114c54086af032e 0xe8c1f084570896 0x136442784c910a2 0x16441e0804d0b2a) (w 0x2a0e34786ee832f 0x29d24f4c9e90eed 0xb541774a87877a 0x65c37d88629513)) (q (w 0x112c2298a810d5e 0x132442883e108ae 0xf041d184d9109e 0x65e2ca8591009a) (w 0x94a540c52b0965 0x143c27c4a8b80e6 0x188c2bd4a8d82de 0x27ae4f586da951f))))) (q (q (q (q (w 0x39a390c7230e41 0x1f243d9472385b2 0x542549c77d1523 0x3f45114a9581c2) (w 0x2a5e1ab86da9447 0xe4a54cc2db04c9 0x12f43764a9b86ca 0xcbc35088e8953b)) (q (w 0x1bb414d8303043a 0x1abc26c83e108a6 0x2a7e02683a30992 0xf8422983750dd9) (w 0x2a7c257804d0746 0x2a862c8859509b2 0x1ba422986b70ab1 0xccc10e4aa38dda))) (q (q (w 0x2a8c14d8303154b 0x2a7c2578aa10d5e 0x16542c8804d0aba 0xa4c11c821c953f) (w 0x2a8635c82648473 0x23a2551c31f1549 0x15f4195895503aa 0x1cac3ad822d039a)) (q (w 0x171423783ef0f2a 0x23344ae862d00ca 0x964149820d0d0e 0x24fc205844b1546) (w 0xe8c4ad84d907c2 0x165402681f70782 0x164e2c886bf0b26 0x4640938a65111d)))) (q (q (q (w 0x1cbc3d589b30972 0x1942e283ef0f1a 0x2a8e2ae83c108de 0x12e4549ca9305f9) (w 0x13644804aa5824e 0x2a944628aa3154f 0x1e5a551c3c10a56 0x17143bf83ef0e5a)) (q (w 0x254417e846f00ca 0x237c48984d9024e 0x2a92551c3c11546 0x1a1c4cf890d0a56) (w 0x2a8c26c83e10896 0x87414e829b0526 0x7dc1e083a3063e 0x13644654aa9809a))) (q (q (w 0x2ab626c83e09557 0x1d6c557c7c90f29 0x16442ca8aa89563 0x1d122c9c3330b26) (w 0x13242c947458e5a 0x16443578a9f032e 0x1c6c38c80068b27 0x1c6e14983908e33)) (q (w 0x124c3404a9f8536 0xa6c14983949553 0x1a1c217862e9567 0x16fc1f6462f8d06) (w 0x29ae24e8a6a956b 0xc2a55ac0651569 0xbaa54cc2171532 0x1cb43ae4ab785aa))))))) (q (q (q (q (q (q (w 0x1dfe396877e8ebb 0x99255cc2d90029 0x1c2c47a4abb841a 0xfba55ec8ed0c1a) (w 0x19455fc46f0b8a 0x2b0e0b681949583 0xe3a396c72d0ee9 0xea42bf47758596)) (q (w 0xb7c34b4ac5839a 0x11bc1f446b98d72 0x1d8e3b18256958f 0x1022564c06507d9) (w 0x78455c479d8f3a 0x1faa55cc2f305da 0x19b43e287eb8fda 0x2b3634782f09597))) (q (q (w 0x1534567c16f09f1 0xc41764ad18d6e 0x21e013808695a7 0x1c0c56ac3330d5d) (w 0x2b663f6879295af 0x662072c0e505c1 0xc6455b4adb811a 0x2b7e18c89a895bb)) (q (w 0xbfa570c6250af9 0x74c3a64ae3823e 0x1c54389800695cb 0x1c560b581ac8e27) (w 0x2b92573c36115c5 0xdb41c74ae583aa 0x1d663f6875895d3 0x280436b4aeb8e82)))) (q (q (q (w 0x2a4c25b47b38f66 0x12e2576c1271403 0x18245504aef8232 0x2bc62a686ee9543) (w 0x1ba2579c05f1059 0xd5c17f4af58d62 0x2be618f890295ef 0x2ab257dc121111d)) (q (w 0xf82556c4c90746 0xe8c34384d90896 0x29f4295899e95fb 0x24341f08453154a) (w 0x2bf41e083a309b2 0x2bf44ae4aa5895e 0xab45724aa5954a 0x8b408d812306b6))) (q (q (w 0x1d6c17e82f9045e 0x1e54397872b0eee 0x1942e28abf0f1a 0x240c474893f12c6) (w 0x24644588959119a 0x132426c8aa51546 0xa7414d8af50782 0xcac18f8239043a)) (q (w 0x1340fb86af15ae 0x8e60cb85950b22 0x258a395c6a3120d 0x13644a847958992) (w 0xe8c26483e09547 0x2b5e26c8948954b 0x2ae211cc7030471 0xe8c0268a27065e))))) (q (q (q (q (w 0x2b960e088689573 0x221a57ec3bd0afd 0xcac1c74aff8382 0xbb2580c29b0526) (w 0x87418c8b0385aa 0xe8c5138ab91602 0xe043774ab9809a 0x2c1635089109603)) (q (w 0x33a583c16b0325 0x8e45824b098126 0x132457689609617 0x65c0fb83c10d42) (w 0x28f2585cb0b0472 0x12940cc8193011a 0xb240674a3d8952 0x4641b681b0961b))) (q (q (w 0x1eac4d984b91146 0x114c560878d0e5e 0xf844a7852b08ae 0x267426484d912c2) (w 0x1a844f388dd0e16 0x65c02683c10746 0x1cbe58582110472 0x237a3d5c6a312f9)) (q (w 0x1a5a587c8cd0a56 0x39a588c49b05ba 0xb74589c0ff02d6 0x6c44464b158936) (w 0x12e44d983570232 0x1fb440987b10db6 0x2b043c887930ff6 0x1c2c47d88f50a56)))) (q (q (q (w 0x23a447388c30df6 0x2ae40cb83c10e5e 0xf3c1ec845708a6 0x6bc54a81b08e5f) (w 0x1c9c0dd8357111a 0x1bec47d852b0972 0x2c2c47488e1024e 0x1341e0872f0422)) (q (w 0x115c2298ab9032e 0x2bb4488472f87b2 0x1abc18f896103ee 0xf041ec872f0b26) (w 0x2ab411c81970b22 0x1a7c4764197809a 0x65e26e81968473 0x34406584310921))) (q (q (w 0x1cbe40887548b27 0x1ec06847778eee 0x2a560b781928f27 0xd1e1a383450d2d) (w 0x12da4fdc9fb0ac1 0xb3c3c94ab98232 0x1b5c50886668f27 0x2ab2576c6370556)) (q (w 0xa6c3768aad88a6 0x23aa585c04d043a 0x25c258bc4d50d42 0x2c5e58b8b1989aa) (w 0x2ab43734b1b8d62 0x2c2c523804d1636 0x291e2c88595032e 0x137c47586a112e1)))))) (q (q (q (q (q (w 0x2a74376845307c2 0x291c181831915ea 0x65c2ca804d0746 0x25ca181c5910d5e) (w 0x65c181859189aa 0x291e18c86ae8607 0x15f254ec6a11349 0x65c2c84aad886a)) (q (w 0x2c6e3ab822e9617 0xc0e18186fb1615 0x2c2e2e28065045d 0x12e2527ca4f0ccd) (w 0xbaa58ec3c50a6e 0x9e4365868f04ea 0x2c8623983ee963f 0x19aa591c6330dad))) (q (q (w 0x2c9e36b8b259422 0x166a594c7fb1025 0x662595c5cd0ada 0x193c1324b2d8126) (w 0xb545698adc965f 0x2cc60a3893495a7 0x2cce1cc827505e5 0x2cd6342858f0d11)) (q (w 0x2cde032805f1055 0x1e2259cc3a90b01 0x7c41754789900a 0x196259dc25b05ae) (w 0x9ec0cc4b3d88aa 0x289e1d18a26967f 0x1fa25a0c56d0b31 0x1f3c33387fb8ff6)))) (q (q (q (w 0x2d0e319860d0b12 0x9925a2c537135d 0xe6416382bb1536 0x25242f5898c9537) (w 0x1f3e59487ce8bd7 0x2752594c7b10965 0x2d1e1c98399058e 0x1f323e8c7ed0fa1)) (q (w 0xf042cf472f8e5e 0x2d2608682ec8f9b 0x1e425a5c04b0b3d 0xfc433687918ff6) (w 0x27523fdc06308e6 0x2d361c98399058a 0x2d3e0fb83c10b35 0x1fd25a8c2170611))) (q (q (w 0x2d5625a8b53936e 0xd225abc36504c9 0x144c3684b5982da 0x2d761b7830896b7) (w 0x25125afc16d0325 0x8725b0c5c70b66 0xc1e14d83070092 0x252a5b1c6190d95)) (q (w 0x28da5b2c95d078a 0x1042cd4a37852a 0xbcc16b8a3696cf 0x167a5b4c39905da) (w 0x1a2c3744b6b8ada 0x2dbe34982ea96db 0xea41f84b718afa 0x2dd623983f096e7))))) (q (q (q (q (w 0x1ba25bbc69305dd 0x1c840034b798532 0x15b42e5859a8e43 0x2df603183f096f7) (w 0xdac38dc71b0611 0x170c2de897896ff 0x2e0e10d830c9703 0x3425c2c3c50b19)) (q (w 0xdfc1bc4b87814a 0x2e260f682ee86f3 0x1ba45c5c29f0611 0xc321bfc6b106fe) (w 0x2e3616a89a90536 0x18cc335879107dd 0x240a9479188e6 0x18cc333400b8016))) (q (q (w 0xc3c14e81b0971f 0xb40cc4b9186fa 0x2e562b286e69727 0x12d25cbc3c50b15) (w 0x9f43684a7194e2 0x206c157885c9733 0x2e761b789a89737 0x1ba25cfc0ad08bd)) (q (w 0x1140654ba19542 0xabc4154ba3807e 0x27541cb4ba59296 0x2ea60248308974f) (w 0x2eae30d83af0af5 0xc3a5d6c56d0b2d 0x19245504baf86da 0x252a5d8c6ed0dd6)))) (q (q (q (w 0xe625d9c5c70b86 0x1a2c2c04bb5858e 0x9941bd86ea976f 0x180c3654bb99542) (w 0xe4c1768b690d1e 0x226c097890896d3 0xb5416c81529777 0xb413d81f0977b)) (q (w 0x26c601789b0977f 0x196a35ec6090d79 0xe8c1f2465b8c0a 0x195e302865687cb) (w 0xf8a32ac6050ca9 0xe8c1f043e38746 0xefe1d083be87c3 0x18aa32cc6050cb1))) (q (q (w 0x180c316462b8c06 0x3961a280e48c5b 0x2cf21a2c3131739 0x4144da4b3d8c0a) (w 0x185e2ff8616973b 0x812103c1cb040d 0xe741d642058396 0xf361cf83cc875b)) (q (w 0x18fa1e5c39f0795 0x180431e463f8c02 0x7660e481d88c7b 0x294a517c149145d) (w 0xc645694a53864e 0x169e2d38b9695a7 0x2d0a58ec1211639 0x14d42234b438b46)))))))) (q (q (q (q (q (q (q (w 0x1fee15787fa888f 0x1e4251ec3a11479 0x7243a647918b5a 0x1c7e38f80068e9b) (w 0x1a38bc717000d 0x1c9401040078e3a 0x36639a80d88043 0x95a38ec75f04ad)) (q (w 0x1d9412b47258ec2 0xa463b5829084af 0x102219fc781067d 0x1e6c20447358f32) (w 0x1d863cf84088ebf 0x10223b2c7a10811 0x1e9421544098f46 0x11263d384488857))) (q (q (w 0x1122276c7b709d9 0x202c01044499022 0x36640580d88043 0xa4219fc80b067d) (w 0x1f2439942918fda 0x1d0e3e487428e67 0x1ce2215c7c90855 0x200c3ee47399006)) (q (w 0x1c76401871c8ed7 0x1c5a39ac8030e69 0x20143924717900a 0x1d7e402875e8e4b) (w 0x1e2a3a7c7f30e9d 0x1fcc3eb47818fe6 0x1e3f080068f17 0x1d8212bc7e104ad)))) (q (q (q (w 0x1ef438f47618fc2 0x1d963de87648e3f 0x523ccc92d0029 0xe9400a44138826) (w 0xe861d08014874b 0x523cdc8ad0029 0xe6c00a479f9256 0xe8e1d180148737)) (q (w 0x521d3c3a70029 0x106400a440d881a 0x1e8646480148833 0x523d1c9230029) (w 0x24e400a47a5922e 0x1ede49e80148f4f 0x523dec9310029 0x23fc00a47c99236))) (q (q (w 0x1f7649380148faf 0x523f0c84d0029 0x239400a47ed923e 0x200e41480148fe7) (w 0x107200ac8710029 0x3420e40138026 0x46008841c801b 0xc3a20ec31b145d)) (q (w 0x17143fd48059532 0x171c2de89428ff7 0x4400989349017 0x24d2408c991001a) (w 0xbea414c13f026e 0x21c640c884d8efe 0x4bc456c361168a 0x14ec2a180109193))))) (q (q (q (q (w 0x23fe1b089c691cb 0x245e0f182d905dd 0x250a48dc3790615 0x260a48fc5b70b82) (w 0x25f2491c5a50b6e 0x24ae34c89278d36 0x24b634d869d11d9 0x24c647385bb11d9)) (q (w 0x1d5e11887570cd9 0x24e6157805f08ea 0xe4c15c82c516ad 0xea4256493d8732) (w 0x167c31886d8945f 0xa840654a998d16 0xc41754bc1852a 0x2cee59d82d71787))) (q (q (w 0xe4c58f829504ca 0x6625e2cb690732 0x2f261798bc7977e 0x18aa5e5c46f07e1) (w 0x2f3e21c8bcd84fa 0x1b4436682791465 0x2f4635886ea9467 0xbb4018827d03e1)) (q (w 0x1b44366868f05d6 0xb5c59d82ec97a7 0xb1415c82649677 0x2f5e08d871897ab) (w 0x2f6631981ff0b11 0x1b3a5edc5270db5 0xbc43158bdd8d1e 0x6645df8093012a)))) (q (q (q (w 0x2f8616b8b5897bf 0x2f8e0e581c90455 0x1acc2a5849d1519 0x127c0a280e6893b) (w 0x127e07e816b05b2 0x2a364c88bd51071 0x2f96413890b17a9 0x185a5f3c15705f5)) (q (w 0xbea3ecc7650fb2 0xdb41854be98236 0xc4c5f6c14d17d7 0x1d643fe4bef85aa) (w 0x2fce2a98bd097e3 0x2fd64898375111d 0x2fd41b6836f1149 0x2fde1898ab697eb))) (q (q (w 0x2fe636584390c55 0x6c25fdc6b50d99 0x9fc4d84bfd814a 0x1b3c0cc84ad17be) (w 0xbc25ffc51f0226 0x147c0898199177e 0x147c0898bde9803 0x2f425efc83110f2)) (q (w 0x1bdc2a98c0386ea 0x71434d8bde980b 0x2f7e111865d0382 0x2ffe600868f17fd) (w 0x25fa003c0070e6d 0x1a6c48347378d36 0x301e31985889803 0x10d41788033077d)))))) (q (q (q (q (q (w 0x1b44256868f098e 0x125c28f81130d9a 0x302e0ff858a9813 0x30361b085310db9) (w 0x2552607c69b1241 0x2ffc4414c118d36 0x10e43664c138382 0x10e42858810982b)) (q (w 0x305e3588a050d9a 0x30662a8854b1021 0x2f7c4af84971825 0x161a5efc2230cba) (w 0x18d436b4c138c66 0x30760fe82fc9837 0x266400680110f6d 0x23403a80d2983f))) (q (q (w 0x308e37b8bd09843 0xe52612c06b170d 0xc4c1c74c2786ea 0x2ff60a58bfc9853) (w 0x294615c0930195 0x30be189830a985b 0x1b6a614c36d1851 0x48c5eb435d86ba)) (q (w 0x30c626388ae97af 0x1cda601c6f71805 0x47c17d4c3393ca 0x30de4e586da986b) (w 0xefa61cc3570729 0x12b421bc437005e 0x24aa61dc1130332 0x309449a4c3d97be)))) (q (q (q (w 0x14344084c259842 0x310634f897a987f 0x2f7c61e8c439342 0x5140a5893497bf) (w 0x2cc60a78b30987b 0x311614382890db1 0xa1e14382890db9 0x3022623c6f71409)) (q (w 0x125c5ff4c098e0e 0x1bf46134bff9812 0xacc38e876c9813 0x31261ad82f88567) (w 0x312e16a831305d9 0x2ad2626c6f314f9 0xe4255ac39f073a 0x1bf41898c4f86de))) (q (q (w 0x53c0a387a698a3 0x72c0e4822c98a7 0x1e00380f698ab 0x243207bc0650459) (w 0x24ba62bc9110e0e 0x275262cc9370e0e 0x1a3c3664c5b8c42 0x180436b4c5d85e2)) (q (w 0x1bdc383899e98bf 0x267437e89a498c3 0x1ff43534c6198c2 0xf4c2cb4c638eb2) (w 0x12b2632c6410baa 0x1941f74c67892e 0x30be16a8c2e98d3 0xfc2635c0330741))))) (q (q (q (q (w 0x741164c6d88e2 0x4c00887a298df 0x2ffc4954c71801a 0x1a6c11181c110f2) (w 0x31ce08a87a697ff 0x1ffa575caeb0461 0x44c2564c75955e 0x47c17e4c77892e)) (q (w 0x31ee3108a0498f3 0x12040d5818d019d 0x52c05280110aa2 0x2b424080ce98fb) (w 0x207428f883a98ff 0x320e37980a29903 0xdd45d882c70729 0x1e043ce4c858dfa))) (q (q (w 0xe5462d8688990f 0x191410b859898b7 0x31441638bb09913 0x1f22628c6fd06de) (w 0x256c009800d0022 0xc4c1b583909917 0x2ffe5ff8c10991b 0x130a53dca7b07e1)) (q (w 0x7dc1164c8f892e 0x324e35a86ce9923 0x2ec637e83691761 0x2e8264ac51d1875) (w 0x1bf416382bb06d2 0x325e1d583ec9743 0x1b3264cc1131895 0x32763598c9b8a16)))) (q (q (q (w 0x204264fc72f0459 0x7fc1164ca18a36 0x327e64f858a9947 0x316a652c2d10729) (w 0x316e38382d1091a 0x992653c6310dad 0x1ad42cd8597053e 0x1b4436686210d16)) (q (w 0x32ae3bc89be9953 0x325461f4ae795ce 0x33a61fc4971876 0x2b42408413011a) (w 0x30fc64a850d18fa 0x127c4c884971876 0x12346124c3f85a2 0x20e424f82d1187e))) (q (q (w 0x6ec0e288831142 0x2ffc4af899b0382 0x1ad43654bdf97be 0x30fe2648bde97ff) (w 0x31f645185311349 0xc6455b8ad303e1 0x32b60088c6a992b 0x1662657c00d077d)) (q (w 0x1be432086e70d16 0x1a2c2cb4cb18ba6 0x32c432081970dce 0x1f52658c6f90ba6) (w 0x149c3ce4cb38efe 0x1dfc17c4cb58a5e 0x26640098c1e996f 0x32e63788a04983f))))))) (q (q (q (q (q (q (w 0x99265dc44b0921 0x2662163c2c70576 0x32f630286090dce 0xe4263dcc7b06d1) (w 0xf042614cbf858e 0x1582661c1191983 0x45400a4a7b94f6 0x52c4324cc58226)) (q (w 0x20aa663c113198a 0x33264a48893169a 0x263400980110f79 0x333634f87a29997) (w 0x3312667c2d705e1 0x1a7c3d34cc58202 0x165c14f821c99a3 0x2f0c1764cd38b36))) (q (q (w 0x335615186569787 0x1af266bcc151971 0x1a7c4d24cd989e2 0x337604a819899b7) (w 0x337e4aa869f12c1 0x338630f851b1391 0xaf615e80ab019d 0x2552671c11305d9)) (q (w 0x32a672cc3f0d3e 0x1a541784ce7814a 0x12ac1784ce9977e 0x33ae08f88948957) (w 0x32fa676cb4d1059 0x1ddc1164cbf9676 0x714676889499df 0x113c32c4ced8376)))) (q (q (q (w 0x1c0c4ad8cec99e3 0x30fc1958ce512c2 0x1846364bdf97be 0x339621a83be98db) (w 0xe7c1ce83e91229 0x34401180ce99db 0x33d6104830899e7 0xc0e2cb83030b31)) (q (w 0x3840bd4cf78da6 0x1b7c1a186bc82f7 0x33e63e387fe8dbf 0x12b267dc3b103e1) (w 0x8c0504cfd8af2 0xc3a011c0cf01a2 0x114c1f24cff8232 0x293e3068a4e9a03))) (q (q (w 0x2cce37f8b3306d1 0x1b22681c70916d1 0xdbc1c94d058c32 0x34263208ba09a0f) (w 0x2d9a3c8c3c50f21 0x16dc46c4b67807e 0x19cc6234d0b91a2 0x341a339caf50722)) (q (w 0x1bdc57a4d078dee 0x343e3838a9a9a1b 0x1b72688c5230ac1 0xda41c94d138c66) (w 0x16c44694d15976a 0xecc67d4d179196 0x33ee5bb857e8767 0x1b3a68cc6250d9d))))) (q (q (q (q (w 0x12642564d1b84f2 0x347e34e88c29a3b 0x348630e81e90af9 0x2362691c4bd0361) (w 0x174c3574d258b82 0x165c0cb85989a4f 0x34ae2b6857c9a53 0x1be4696c5df0d5d)) (q (w 0x40c03881649a5f 0x34ce2b6857a9a63 0x34de3058d358b9a 0x1e825c5c2a31715) (w 0x2caa69cc1150202 0x2ea456f4d3b8436 0x1f3c2c44ba985aa 0x34fe3808d2c9a7b))) (q (q (w 0xdfc2c784590cad 0xdbc686867317a2 0x31ec339437f96ba 0x350626488cc8b1f) (w 0x87a6a1c3c50971 0x147c4f24d458092 0x18c415486669a8f 0x36c02487a09a93)) (q (w 0x34a26a5c30b0612 0x1aba6a6c5cd0ada 0x4943904d4f8b9a 0x49620484b5023a) (w 0x11226a8c2790721 0x26dc31a83c3088e 0x11265088664888f 0x1bb43758b8b1541)))) (q (q (q (w 0x2f541c74a1186f2 0x355637d86ea9aa7 0x2dd26abc0610f21 0x26dc25b4b7580c2) (w 0x356e14c86ec9ab3 0x6c26aec78d07dd 0x1b626afc30f008a 0x72c17c47cf8f9e)) (q (w 0x358e09384b69ac3 0x1fd2146c3270519 0x15b434b4d659376 0xbb416c8c6a9acf) (w 0x7044374d6985e6 0x35a66b484ac9ad7 0x1a7c4904d6d8226 0x249460588c69adf))) (q (q (w 0x11bc49785d30bda 0xe741cf85a107d2 0x35326b8c7d115b2 0x13744254d738c62) (w 0x1bb415281b09aeb 0x35e634e89329aef 0x238a6bdc4d31229 0x17045634d7d8d3a)) (q (w 0x212a6bfc39d073e 0x131c26d89191ac6 0x26dc5578d7f122a 0x36061cf87f50ffe) (w 0x170449083b11229 0x12b46c086a70d36 0x35ee2e08d7a9b07 0x2d4e6b18b530d4d)))))) (q (q (q (q (q (w 0x15aa6bdcd7b0d4d 0xf3c2cb4d85891e 0x362605b81b09b0f 0x362e19681e305e5) (w 0xe7c540852b0e4d 0x363e34c89369b1b 0xfb21f5c05107d5 0x150c3764d9198ea)) (q (w 0x365628989369b27 0x365e009800d0735 0xfb26cac6991b29 0x36661ce839f0b8e) (w 0x366e1e9856d19a5 0x302a6cec27d03dd 0xc9c1794d9f873e 0x31d43534da183c6))) (q (q (w 0x1942e38d991b47 0x144c67e8b5a9b33 0x36262a28d889b4b 0x1bb26d3c5470dd9) (w 0x1b3a6d4c6470aaa 0x18945024dab8a3e 0x26dc3fa8d7a9b5b 0x24626bdc39f1ac6)) (q (w 0x7044254daf8992 0xcac1764db1866a 0x36d63788bd09b67 0x231a6dbc4dd1265) (w 0x367a6dcc9251b3e 0x13544994dbb8b6a 0x35be6b789369b7b 0x12ea6dfc1ed15f9)))) (q (q (q (w 0xd8461a44bb824e 0x370e0a584c29b83 0x2ca26e2c62703dd 0xe7c2ec89151ae2) (w 0x248450a892e9653 0x21bc3518ac10a3e 0x24dc1998db1118e 0x2b6419588e30d42)) (q (w 0x2a0459487b10d5e 0x137448e884b0a56 0x24641cf891509aa 0x1b9c66a86ea90df) (w 0x33561d8857a9653 0x35d46d8c39f1ac5 0x371e2958b229aeb 0x368a6e4c46f19d9))) (q (q (w 0x9426bfcd7f0b82 0x231a6d1c06d0662 0xf6c2614dcb83c6 0x1ad427b81789b9b) (w 0x373e4ea838e89ef 0x3746086832916d1 0x24ca6e9c7f50d4d 0x35ec4974dd59b1e)) (q (w 0x375e28a856a9af7 0x1a226ecc5470ad5 0x28546bd4ddb859a 0x248438484c51232) (w 0x1a6434d8d95126e 0x135c4254d7b91fa 0x126c1d24d7b9af6 0x377635a82c69b2b))))) (q (q (q (q (w 0x2ffa6cbc0111b2d 0x24a46cb4bff8c32 0x377e13f862c9b2f 0x1b326f0c56d0afd) (w 0x113c3764de38e12 0x299c47f4de5889a 0x35ec6de48ff825e 0x24741f38dc894cf)) (q (w 0x35ee56c85a114ce 0x24542f885d91b71 0x168447e87d11af6 0x13246ba89189af7) (w 0x2b546bd87b111fa 0x1e344db8d7495ab 0x245423785c519da 0x23f456a88c709b2))) (q (q (w 0x2b566d78a67123a 0x24943188d4d1add 0x2a4440b8dc70dae 0x2474295839f0966) (w 0x1c0c37d893b14ce 0x1aba56acdaf15aa 0x1c2c6d887b11ae2 0x136448a8ad5125e)) (q (w 0x212c47e8a67123a 0x2540694ced89ba 0xccc6764d6f8916 0x1904437893a99db) (w 0x2ad449289211a9a 0x1f4467688c71b76 0x1c2c6d887b115b2 0x2b5449788fd095e)))) (q (q (q (w 0x136448a84dd1096 0x1aba437ca67123a 0x21bc6d74ab58656 0x2b5623c868690df) (w 0x17844638d991229 0x113c3414ced8bc6 0xb1c6cb8ced0d12 0x28545ff86b30a36)) (q (w 0x1a6c490861916c6 0x316443789331252 0x24cc34c865d126e 0x1a644994ced90de) (w 0x147c6b54d7190de 0x299c48e8d71126e 0x170c6e5857e9ae3 0x1a446c086a70b42))) (q (q (w 0xec434e88e31b06 0x33b44978d7f122a 0x24cc533891d11fa 0x35aa676cd7110de) (w 0x1a744718ced0226 0x21bc4998a67123a 0x33b64378933181e 0x35ae437869b1265)) (q (w 0x35c667684cb1095 0x367a6bac64b0d05 0x231c49287f51492 0x16842f185cb0d4e) (w 0x303c437893311fa 0x1a0247ec86f1266 0x24ec23086f30c8e 0x26dc5578a8107d2))))))))) (q (q (q (q (q (q (q (q (w 0xe7c35387f50ffe 0x24cc533891d073a 0x35ac490861910de 0x15f40f18d7c873b) (w 0x16c446389250ada 0x248430c839d0b8e 0x23f443789331ad6 0x136c48a439d925e)) (q (w 0x33b4425839d118f 0x114c22a86e6873b 0x231e6bf88c691fb 0x365c6b88919073a) (w 0x299c48e851b0a16 0x33b4425886f1266 0xe7643789331b1e 0x35e248ac86f1ba9))) (q (q (w 0x279448a492190de 0x231c62c439d873a 0x36341ab83290726 0x2484471839d1276) (w 0x245435f8ced1096 0x21bc4998a67123a 0xe746b88918873b 0x15fc6ce857a873b)) (q (w 0x844127486f8d22 0x24563828a14918f 0xc3a490c7010d5d 0x844186492586de) (w 0x24ee0868c4a925f 0x2812533c39d1afa 0x299c6db4c0f9aa2 0x31662e9892094cf)))) (q (q (q (w 0xbba55cc9b71571 0x7ba676c1e301f2 0x5d41a44d5184f6 0x35ae18a82ec82eb) (w 0x35c65338d991095 0x19625f0c37b17c1 0xb5c1754d798532 0xad45064d7b83c6)) (q (w 0x83415b8250941b 0xd6c1af8a1e9afb 0x360601981ee9aff 0x27f26c1c7011429) (w 0x11ec5cf4d8d8ada 0x5660ac83ee973f 0x9926c7c7070da1 0x17043534c939926))) (q (q (w 0x4400987e09b2f 0x5e26ccc85b001a 0x17044c14d9d8682 0xde457a4d9f8b62) (w 0x36c609382fa9b5f 0x147c4404db79376 0x346654db981e2 0x36740d54ccb931a)) (q (w 0x36ee31385809b3b 0x7626c6c5d11b19 0x1c7c3a78131183a 0x195a0ecc7670ec6) (w 0xf2a3a7c2a508ba 0x14ac25a4dbd8886 0x37263df85609b8f 0x22d26e5c6a11151))))) (q (q (q (q (w 0x27cc25c4dd58d3e 0x9924f9c3c50b4e 0x90435a827d191a 0x129c36686d117a6) (w 0x312c3818ab517ee 0xc226f3c3191172 0x13644574de98422 0xbb406d879a9bd7)) (q (w 0x22da6f7cad31bdb 0x17c42ed88af13e6 0x135445945f18396 0x379c0f48b569be3) (w 0xb5445c836b05d6 0x4543cd4b578632 0x2b7c5d480db0f37 0x2d5e625831916ae))) (q (q (w 0x2c2c397c72f0b11 0x37ce2f28dd49bcf 0x37d645b85cd1ba9 0x37ba6fbcdd5117d) (w 0x37be18c82d50092 0xdb444481bb1be1 0xc6416a8def0612 0x33d61b58cf49bdf)) (q (w 0xd9413281e91ba9 0x22e46f78b8d15be 0x22fc18c82d505d6 0x13244584b5796ae) (w 0x37be26e88429bab 0x72c5cb4b5796ae 0x22da6f8cdf5172f 0x173c6fac8bb180e)))) (q (q (q (w 0x37e62d081cb0bc2 0x3de0e481cb01ed 0x229c2e885e31be9 0x72c6fc88af01ee) (w 0x2924400875d0b42 0x53c5104df58fea 0x37ee34c88bc9443 0x2f0c6f64dfd96ae)) (q (w 0x37fe34d88b49bdb 0x2d5c45e8bf703c6 0x380e49d88429c03 0x22fc16a86f706fd) (w 0x37fa1bfc3131bfa 0xdfc46086a71bea 0x16845ab88bd1c06 0x37f61578be286ff))) (q (q (w 0x20846fe8d0f1175 0x208645c8709127a 0x12d26fec699117d 0x85c5a04e038a46) (w 0x36c10a879a9683 0xc2210acb8d1896 0x85616a821506d6 0x8523cdcc6301ed)) (q (w 0x27dc45f42158626 0x15b41bf89f78d32 0x16cc45b85bd116a 0x170c45d85c7115e) (w 0x2d5c45e8e01114e 0x3816086816486ff 0x219a703c6191169 0x5244448ce3036a)))))) (q (q (q (q (q (w 0x210c18982d51bda 0x14ac36b4e099276 0x20864108dfc9c17 0x272c36d83571351) (w 0x2d5c45e86a70fea 0xd14460831306fe 0x230441088b30a56 0x1d747048313068a)) (q (w 0x229c1bf86a71002 0xdfe5ab88bd1c02 0x1a6434d8e07117d 0x30bc0a78dec9043) (w 0x2fdc0f4826506ca 0x85416a88b90626 0x22f41bf88b11bfe 0x366c45a421596ae))) (q (q (w 0x16cc2de88af116e 0xdfe2d088a70b8e 0x22dc0f186191a55 0x16842dd85b1116a) (w 0x1dec3e885889353 0x366e28986c896af 0x145e28b862b0d95 0x26a62e089a91175)) (q (w 0x229a6f6c9bb1ba5 0x22bc4d4c9a90b8e 0xc9c50e4dfd89a6 0x1b34347879b114e) (w 0x22bc34d88b50a26 0x135c421870909a6 0x8341254a1d9bfa 0x78c6bd8265141a)))) (q (q (q (w 0x16ac45388b7064e 0x186431288bb0b86 0x22f26fec5a11172 0x358250eca1d09aa) (w 0x49c17e4e0186ae 0x36d43bf8af69c0f 0x14ac2d388c10faa 0x176c2f888b70a46)) (q (w 0x1aba2f8c1cb0d5e 0x17c445a87d58bce 0xcbc10a88ab024e 0x37ac6ea8a1d1166) (w 0x7a457045f19bde 0x8b40328dea95ef 0x49c17e877b0eb2 0x17c445381c90396))) (q (q (w 0x8544558ab50b42 0x2bd446041c99bde 0x3584318863306ae 0x22ec4dd8a490b12) (w 0x17342ef8755116e 0x210c0328bdf18aa 0x72c26784d1115e 0x287445982151156)) (q (w 0x2ad42d085f1114e 0x22f20e4c1c91162 0x17c642181c90f36 0x17c462ac327114d) (w 0x37b417e45f18b42 0x31526f5c5a10396 0x2fcc4608df917be 0x1dfc5248d6106ae))))) (q (q (q (q (w 0x222435388010fea 0x37ac093811f1162 0x22ac2d085f1115e 0x28744598843042a) (w 0xe522f8c1c9117a 0x20043ae8be30552 0xff42bd48898d4e 0x2dec2b682c7166a)) (q (w 0xf5445d88b717fe 0x170c2d98dfd115e 0x30fc44489a906fe 0x22e41ab8327114e) (w 0x22c42f88843042a 0x72445e8a1d1166 0x1a9c4d48c3086ff 0xdfc6b089bb0fea))) (q (q (w 0x22f445882151156 0x704433437f8392 0x210c50e88b3147e 0xf546e388c087ab) (w 0x49c17e877d1522 0x22cc0e5884306fe 0xdfe10a88ab143a 0xf5645a856d13ed)) (q (w 0x16cc2de88af116e 0x17c635385a11352 0x1a9c2f885c31175 0x22263208af48be3) (w 0x32fa1bfc32906fd 0x22e41c88b63059a 0x278445a49f786fe 0x169441088a7115e)))) (q (q (q (w 0x1a9c2f885a11352 0x20846b28d609043 0x1a6c1ea88ae9043 0x22f435385a11352) (w 0x37741c843d58392 0x26a61bf88b913ee 0xf54400877f1c02 0x20821eac2151156)) (q (w 0x85445589a906ae 0xf5445b81c9117a 0x37f46f68d6087ab 0x1a3c1c886cb06ae) (w 0x78c6bd82eb141a 0xdfc10a88ab1172 0x22f46ff81c9117a 0xaa41c848218392))) (q (q (w 0x1d746b08be306ae 0x17c42e188010efe 0x8544558821114e 0x22f41ea88bb06fe) (w 0x17a45b841c98392 0x1c0c45e437f83c6 0x7244dd87f50d4e 0x17c6154838e87ab)) (q (w 0x37d4521482197c6 0x36845b7810d1086 0xd5c41088a703c6 0x20043bf875d1ac2) (w 0x230434d88b50d4e 0x22ac38186f7117a 0x34f2410c1c9042a 0x22c245cc9c50c66))))))) (q (q (q (q (q (q (w 0x229c093879b1862 0xcac1938843117a 0xbf410a88ab0652 0x22ac0e5882107aa) (w 0x37f41bf43d5842a 0x229c45788b5064e 0x22f42e185c10b6e 0x72438387031176)) (q (w 0x148c37641c987aa 0x1de436c437f8c62 0x16de0e48df687ab 0x17b43bcc6f90d5d) (w 0x7246f988be8f37 0x1dec3e88df09043 0x49c6f749a98b42 0x22ac0e589e185fa))) (q (q (w 0x26a426488b1042a 0x132445881c9117e 0x381a410c821115e 0x1dfc4f049a98396) (w 0x85445581cb1032 0x2ad20e5c4c91162 0x230646082158df6 0x22cc0e588211c16)) (q (w 0x72e26488b109aa 0x72c41086331181 0x22dc6a685b69163 0x22cc0e586311162) (w 0x1c2c35741cb89aa 0xcac0e588bb0b6f 0x2fc411641cb9042 0x22c608c84c29043)))) (q (q (q (w 0x37ea459c3271af5 0x7260e488bf0396 0x11541f041cb9b96 0x12b24f0c5991183) (w 0x191c56a49f78762 0x290e1eb859a943b 0x22f256aca590ea9 0x10bc2bd48bd8d3a)) (q (w 0x2dc63208cf6966b 0x18aa5f1c2db0611 0x219a5f8c43d04fe 0x22d40788d830a3e) (w 0x17142df815d1176 0x136445780f700ca 0x1dec3be87590e86 0x210c45389a9024e))) (q (q (w 0xc7c19a83331156 0x72c45f81c91152 0x72c45f87030d5e 0x219e2528d348397) (w 0x12b2455c6a31169 0x179c45548b58d1a 0x22ee0e581c91152 0x2e5c45b85cd1155)) (q (w 0x22bc07b87551492 0x22a445d88a709b2 0x210c0e585a10392 0xcc41c940f789ba) (w 0x22a407b88bc8397 0xdbc68640f78392 0x229e2e98b709087 0x196a07bc0f71ba9))))) (q (q (q (q (w 0x196e3418689089e 0x165a455c0510459 0x1a22457c3d90ca2 0x1a5a45bc61f090e) (w 0xd1c072816f0d7a 0x22a407b88bc81cb 0x299c42540f78392 0x212e21e8dde8393)) (q (w 0x36b2454c3191751 0x1bcc44448bb8dee 0x22f63838a389113 0x35f245fc2d11811) (w 0xcb467649a98bae 0x299e2d78bd89473 0x335a5b8c5a31825 0x36c6634b978d62))) (q (q (w 0x2fce1898a9a9753 0x34523ecc5ff0fb1 0x1bf463d4c138dfa 0x30fe384893c9863) (w 0x163a223c535088d 0x1bdc339458f8dfa 0x28e616c8a388ce7 0x111a5cbc6f1172d)) (q (w 0x16f44ba444788ca 0x76c5fb4c558b66 0x31743468cfc98f7 0x147c65fc6cd0da2) (w 0x4c6564cc78226 0xff4343864b195b 0x18ac1df8243047e 0x994019843503e2)))) (q (q (q (w 0x1acc13e84ad05da 0x1824346868f0d6a 0x44c3668c5d0da2 0x2d8468b423f8a3e) (w 0x2cdc542884e96c3 0x2fc65f88198950b 0xc8c3574cd78da2 0x34560ff82fc99db)) (q (w 0x1b4268bc5ed1241 0x47425b4d3d886a 0xa242c44d61878a 0x161e1e285868513) (w 0x57253bca770fe9 0x25dc6384d65824e 0x35f631086d098e3 0x93a08ec11d0969))) (q (q (w 0x268a6d6c06d041e 0x1eec29c4dcb8d36 0xf1425b45398ebe 0x1eee65982fc896f) (w 0xfce51383f30959 0x27ca6eac12b05f9 0x24ac4d04ddd8232 0x37ae34c89909bbf)) (q (w 0x26ae194810d1355 0x258a6f7c69f1329 0x22926f8c5310a5a 0x37c66f888950a56) (w 0x247c4bc85bb1295 0x1e8c34d8934923f 0x368426e8da31be7 0xca408682ed05b2)))))) (q (q (q (q (q (w 0x82c6f94da3856a 0xbb416c8da109ba 0x12d26fac10d0652 0xa8c5a54df7825e) (w 0x373c0b2838f02a6 0x37d46d182450be6 0x136c4d58261056a 0x312c6d084dd0996)) (q (w 0x76c17682d90d26 0x916194810d05e6 0x281c4d5c69b1321 0xbb416b824504ca) (w 0x43419482f303b6 0x26ac4bb424589ba 0x2d2e26e810d1b42 0x1ec3c9867d04a1))) (q (q (w 0x1e4e34c8dde8cfb 0x22846d1c1bd1071 0xa8433e87931beb 0xca46d0838f14c2) (w 0x1c1c16684dd021a 0x373c17682d704ca 0x76c12282cd1696 0xa34194810d05e6)) (q (w 0x1a6c4b24245848a 0x1e4e29b84b48cfb 0x19f44b74b4b825e 0x1374122810d1b42) (w 0x37e634c8970848b 0x21926fdc69912c1 0x207240fc81f0386 0x207e40f81b7037a)))) (q (q (q (w 0x2cbe2cf8605165d 0x11d44a48bd51055 0x4c4014dfd88de 0x37fe41a8011001a) (w 0xc3a700c6f114f9 0x1f62703c36d0636 0x3826332866b04da 0x1b726b5c2d51ad5)) (q (w 0x14cc36b4b25964a 0x1e4e09087929c1b 0x1c4a348c6910959 0x3dc38b471381ee) (w 0x1c8607b87208e2f 0x1c7a38cc0f70e31 0x3dc3b3471f81ee 0x1da607b87688ecf))) (q (q (w 0x1c723b1c0f70ec5 0x3dc392471d81ee 0x95e07b82568e4b 0xaca50fc0f7143d) (w 0x3dc00342b381ee 0x2f5e07b8bd6800f 0x35fa092c0f70249 0x3dc0ec4d7f81ee)) (q (w 0x217c265895e81ef 0x132426e885083b3 0x21720ecc1d91c1f 0x20a41864e1189ba) (w 0x1c7c3a982049c27 0x241c2d289089c2b 0x1ee63b087b89c2f 0x166270cc9c30619))))) (q (q (q (q (w 0x386e2b682110ba2 0x38764aa81d51199 0x19aa592c46f1649 0x14ac36e4e1f88de) (w 0x3400887ec9c43 0x1022711c96b0026 0x144c4294e258e42 0x13bc22c8d989c4f)) (q (w 0x38ae34d885e9c53 0x1bdc6868e2917a1 0x38a662389e50872 0x38b63f487f90d4d) (w 0x7fc3fa8a490b11 0x351c41f4e2f8d4e 0x38a41ba8841036e 0x2102713c9e51c4e))) (q (q (w 0xdbc1ba8849138e 0x6dc42049c786ae 0xd7c1ea82f89c53 0x34f2718c2010c76) (w 0x9c12544338866 0x9fc0cc4d3d84a2 0x2f5404780ca9c67 0x9e41ca4e3580e2)) (q (w 0x7ae0f585829c6f 0x1cea71cc3c30965 0xc5455b473b8e2e 0x84c1ef859a9c77) (w 0x42418b8b889c7b 0x1a2c3498348862f 0x38fe0fb87cc8693 0x37f428289eb0ac1)))) (q (q (q (w 0x13544ad8e230a56 0x105c20882630992 0x21fa720c3570836 0x26542ec8e410226) (w 0x263430186090d96 0xbcc1c58ab50ba6 0x2a942cf4e41870e 0x9740f88009043a)) (q (w 0x105c30382610c0a 0x390e5ef8e22954b 0x12bc26884cd1b32 0x134620d84170822) (w 0xdd426884d50ab1 0x2a947208999197a 0x17642ed8c9511ae 0x105c12e8ab51a9e))) (q (q (w 0x13461c583870836 0x183403281d50ead 0x176c4c688d71bfa 0x265463885a10ba6) (w 0x1abc6cc8e231292 0x135426c86cb1a9e 0x98c30482a909ba 0x180c20d84170822)) (q (w 0x1344479838b070e 0x263416688d689a3 0x180c30486ca8c1b 0x2a960fb859e8eaf) (w 0x39062e385c10c19 0x181c30185cf19a9 0x391e34e89909c8b 0x1662724c04107c1)))))))) (q (q (q (q (q (q (q (w 0x1a644ca4e4b8b96 0xe2c727c7571c9b 0x1344729c9911ca3 0x1664026859689a3) (w 0xf2a72ac6070c0a 0x370a1e5c79d0f02 0xdd42ac4dc387be 0x106c20b8999197a)) (q (w 0x394e26e8e52997b 0x23ca72bc1d518e1 0x1ddc1174e598d3a 0x396e46b81ff05f2) (w 0x1e6272ec4dd1321 0x2aa23ccc137027e 0x105c208860505a2 0x16cc3064aa98c06))) (q (q (w 0x7fc5714e5f8b56 0x181c3018cd495c7 0x293e3198a4e99ab 0x293c26484d51979) (w 0x26041c583570552 0x293e728899109a2 0x39861ba81b91139 0x2c74731c4c91915)) (q (w 0x7541188755136e 0x227435788f30bd6 0x396c485836d192a 0x104412e8e611332) (w 0x15bc1ab841b082e 0xb346ff88d700be 0xaa4527898d05a2 0x106c7298d99070e)))) (q (q (q (w 0x13444c08411082e 0x39444c88757132a 0x16a430645eb8716 0x13444c085eb0b46) (w 0xe2c1c387d48bd7 0x39444c885eb12ee 0x25242f2857c8c1b 0x180c1158b0b039a)) (q (w 0x49c7314a4f8c0e 0x293c3aa89bb05fe 0x106c20b841103fe 0x25aa527c5af06ae) (w 0x387c6458e5b899a 0x20543d787eb163a 0x179436c89491026 0x266444e86af0c66))) (q (q (w 0x293c485836f06da 0x106c20b84110b5e 0x13542494a4f86ae 0x177c340857b07fa) (w 0x235c527898d05a2 0x26442f589770c1a 0x26047298d991ca2 0xaa41c3838b09a2)) (q (w 0x106c20b84110c0a 0x2aa2249c6070c06 0x15ec34083fd09aa 0x180c302870b0bbe) (w 0x73459c43fd8c0e 0x17ae727899089a3 0x1c1c726460d87fa 0xff61fe89910c1a))))) (q (q (q (q (w 0x7dc0ff83091215 0x1a941d885f88c1b 0x1aa44c846818b0a 0x7342be85810d02) (w 0x16bc30386030456 0x17e2340c8d7131a 0x2aa61d88a4f8d52 0x36640328cd51291)) (q (w 0x2aa42be80330f32 0x180c20d84170822 0x242c18785850c0e 0xce0fb88d703fe) (w 0x9740f782d50c19 0x97646b81ff1216 0x264412e81ed1cb1 0x15ec2c08a4f0bca))) (q (q (w 0x161430386030066 0x22740a68c8a8067 0x18cc59385310a56 0x1bec71189991bfa) (w 0x98c15485f90e1a 0x161420d84170822 0xec446b898d0b5e 0x8c40e6857d0b02)) (q (w 0x7fc485830f0066 0x180c154868103ee 0x26342d784930c0e 0xe3446b897707fa) (w 0x322c2678dfc8067 0x2664319866b1c16 0x264438686fb1c46 0x272c3fe87f10d4e)))) (q (q (q (w 0xcc3aa87590eba 0x105c20882630552 0xff44c685af0836 0x3352019c8d712ee) (w 0xcc2f5425d8bca 0x2c9c12e8dfc899f 0xaa4264895b0a56 0x184c50f425d84c6)) (q (w 0x235c2d7825c8c1b 0xff44c68633099e 0x13544b5425d92ee 0x976267825d07fb) (w 0x133e30486031b35 0xcc12e86e91331 0xce24986050c12 0x26ac12ec6fb0dd1))) (q (q (w 0xcc30486050926 0x1a0610f83088c27 0xca527c1ff045d 0x1a8c4794aa98d36) (w 0x366e019832b1673 0x37f61848d450615 0x1c0c4c68b431329 0x106c7314e4d8e16)) (q (w 0x2644728c411082e 0xb543404e539552 0x1d5c4ca46819152 0x17c56a822e9cc3) (w 0x2b560ff85a9024e 0x2b54731c4dd10b5 0x2d0c4c682d11bfe 0x242c0ff8e4d1cc2)))))) (q (q (q (q (q (w 0x104413082a90d02 0x1614249841b082e 0x184c4cc803311ae 0x351418446139ca6) (w 0x26aa340c2d5185e 0xcc59c80330c26 0x366c55489908067 0x1bdc3ab40338066)) (q (w 0x9746f54613932a 0x26ae30486050926 0x26ac4ca86f71c9d 0x1814304825d1322) (w 0x38b44f649ab8926 0x393c3848e2308ea 0xb2c6ff82a91cbe 0x18cc208841b082e))) (q (q (w 0xb344c689ab1332 0x39744f6c9950066 0x13243c8895a9553 0x366426c894900c2) (w 0xaa44f689911552 0x106c20b82cb1bfe 0x26344d589990822 0x31c23c8c033059a)) (q (w 0xf141f449ed8d3e 0x13241d4895b1553 0x181c30185e70af6 0x19ac3f48a7913da) (w 0x105c20885ad08e6 0x37ac56b86330836 0x105c1658dff0552 0x26343c884110836)))) (q (q (q (w 0x26ac4cc8033059a 0x1aa434f8e608067 0x105c20885cd18e2 0x1e4601989810836) (w 0x39546948e5b07c1 0x105c30287910b2e 0x1e4601989810c0e 0x176469484df12d5)) (q (w 0x260430386050f22 0x49c52c47918066 0x18416588348fd3 0x390463483ef11ae) (w 0x2bba41ac7911322 0x26ae2cf83110782 0xfb22f5c7910bd5 0x17ec032823109a2))) (q (q (w 0x168430386031292 0x1a6c63844d191ae 0xcc4c085cf13db 0x105c20d87911322) (w 0x1f342684ad58822 0x2b544a48b0b03ee 0x181c30282a911ae 0x20043ae867f131a)) (q (w 0x260435387ff155e 0x26442d085eb0066 0x105c20d8d990f22 0x17444f644d18822) (w 0x106c3c8899109a2 0xcc4c08411082e 0x20d41e0859689a3 0xb346ff898d08e6))))) (q (q (q (q (w 0x134430386050596 0x390435387ff155e 0x1e444c880331302 0x104420b841b1b32) (w 0x15f472b88f28cff 0x7dc0e689c305d6 0x235c032822f0462 0x1a9c400875d0cfe)) (q (w 0x180c30282a91c82 0x26442f5838d0c0e 0x105c20d8d990f22 0x134401989810822) (w 0x252466a89ec8bd7 0x1e444c884d10bd6 0x134620884170836 0x25222f5c1f714b1))) (q (q (w 0x25dc3538e411c8a 0x397401989810d36 0x36042bd467f89a2 0xf0455f48358afa) (w 0x2b563c88e4693db 0x148c29b86ef1331 0x40c0b24aef8972 0x2d0e1de85809673)) (q (w 0x8ba66ac12b0969 0xb446ff8d4580c6 0x104415489490bf6 0x20043ae841b082e) (w 0x1e6418b81f70cfe 0x1e442d088d7185e 0xca416a83090422 0x124c2688ad511e6)))) (q (q (q (w 0x134426d80331302 0x165c1e08aee862f 0x4ec4ad889d062e 0x182461781190282) (w 0x260424986070c0a 0x1fd44db84d10066 0x50656a88f30cfe 0x1ba437786ff0ab1)) (q (w 0x18240cd8b4b1332 0x12bc20d84170c0a 0x395426d83e0862f 0x105c30384af0b2e) (w 0x134401989810c0a 0x181c30285988823 0x256a3c8c0331302 0xcc4c083d30822))) (q (q (w 0xb2c05d8d2287a7 0xf845f7813d043a 0x105c130879107a6 0x5e21e9c4d10926) (w 0x3140b2810501f2 0x9840d681b10176 0x124c20d841704c6 0x4f425e84d10652)) (q (w 0xfdc1f040bb89a2 0x2ee20b83d30176 0x2ee05d8ad511e5 0x1fd448589b7062d) (w 0x124c4ad867f0282 0x134205dc0bb113a 0x381205dc0bb0996 0x134456a88f30652))))))) (q (q (q (q (q (q (w 0x2ee05d804b0082 0x874024803f02c9 0x18142cf8597047a 0xcc4c0860704c2) (w 0x43419481410176 0xce2688ad511e6 0x9844bb8a070af9 0x2ee303860304c6)) (q (w 0x332062ccb71001 0x4ec18740f98142 0x26dc4d3413d8642 0x8f603282308283) (w 0x87a130c35719fd 0xf8a11dc03f0476 0x1a844794263809a 0xc5e3578e610656))) (q (q (w 0xf142d681590971 0x1ebc53c8ad708de 0x14ac3198e0b1026 0x260473186fb1332) (w 0x263430386051a52 0xc5c386896b0e16 0x1c0c3ab41599ca2 0x266465e825c862f)) (q (w 0x37ba1e9c6050c12 0x2b0442d4317862e 0x382c4098a7909ba 0x12bc1e283d30c66) (w 0x17344c085e711ae 0x26342ae85e51292 0x56418b89770bbe 0x269a18bc3fd1ca2)))) (q (q (q (w 0x14ac70588130f5e 0x564354831687a7 0xc5e295856082b3 0x29cc59143f788de) (w 0x56472343fd878a 0x105e5eb87628823 0x37aa20dc52b0975 0x2ec46b449382b2)) (q (w 0x12ee18986808177 0x13461e285330965 0x126c16e81431625 0x181e22184b28c0b) (w 0xfc223bc05f08ed 0x7f438c467f80ca 0x36ac43f46818ec6 0x1c3630186090382))) (q (q (w 0x2652208c41111e5 0x124c4ca470d8e1a 0x1e4631b87628eaf 0xf823ccc3c10965) (w 0xf1c38c487f8096 0x265438484ce913b 0x1a6442d870d12d6 0x374a267c1591322)) (q (w 0x135c267470d9492 0x1c2428c86d090b7 0xfec1fa85828a33 0xfee42d896a87eb) (w 0x66242dc1f705fd 0x16ec05d48f3805e 0x16840ac89910b8e 0x25ae26d84ce8177))))) (q (q (q (q (w 0x36f24bbc93b099d 0x119c0fe8a81190e 0x3146898bdb08da 0xe3c27d83570ac2) (w 0x180c2fe86090d9e 0x1f1c29580331252 0xfec4db83290ffe 0xce26787f51396)) (q (w 0x1b3c01984fb07ed 0x18244bb890b0eae 0x1a9c3ff87c70c06 0x5644c883fb1332) (w 0x26543838e608067 0x235c019898d0926 0x124e4e58b228067 0x91401945fd8fea))) (q (q (w 0x39641fd855d099e 0x2ce2019c1591322 0x1a6430943fb80ee 0xce0ac89910066) (w 0x133a0acc1310e31 0xce019895b0996 0x1582139c2730cd9 0x2ec20844cf88de)) (q (w 0xce019896b1292 0x8b41188285040d 0x81e02f82308177 0x225a142c70917a5) (w 0xc4c61483990e12 0x228c1898bae8823 0x19944c546039222 0x184e0b681a88c13)))) (q (q (q (w 0xd561aa82570f05 0x41619481051791 0xe623abc31d1249 0x389c43147838e12) (w 0xd1448848d790c2 0x86c2cd490b934a 0x24a654b8392924b 0xc2c1b2836b04c9)) (q (w 0x6463749498066 0x6400e823092b7 0x294033804e8033 0x25ae1b68392803b) (w 0x16024bbc1cf0e99 0x7544bb49818c4a 0x2636052804e92ef 0x26464238c4b1091))) (q (q (w 0x2eb24cac33d0db5 0x36ba4ccc5cb0c82 0xcc1bc4a078066 0xab4155876286f3) (w 0x25cc4f2897095ab 0x2bbe37f8dd895af 0x2c4e47d8c4b1225 0x2d8a59cc32905e5)) (q (w 0xb46a84bc98d62 0x1bdc384897298df 0x73c1a782e4990f 0x15b43208e4a869f) (w 0x32f60ff858c996f 0x33fe4828bf711d5 0x15ea691c68b0af5 0x6c1164d518b96)))))) (q (q (q (q (q (w 0x366e6ea8721003e 0x23ec4778cb711e9 0x2ccc1c94daf91da 0x7ba599c0330652) (w 0x15b46a84dbd8c4a 0x23bc4e888f51aa3 0xcc1b44dd991da 0x996019826486d3)) (q (w 0x2a1a4eac03313a9 0xcc4024a878066 0x18be019862e900b 0x2d1a53ac03314e9) (w 0xcc5f94b478066 0x28de0198a3697e7 0x2e9a5a6c0331699 0xcc5dc4ba78066))) (q (q (w 0x246e019891a9773 0x2f12006c0330019 0xcc49e4bc58066 0x28ce0198a32927b) (w 0x425eac03317a9 0xcc00940118066 0x239601988e48027 0x32a262dc03318b5)) (q (w 0xcc5d04ca98066 0x2ec60198bb09743 0x163a657c033195d 0xcc163458f8066) (w 0x304e0198c12858f 0x3422618c0331861 0xcc6874d098066 0x2a6e0198a9a9a1f)))) (q (q (q (w 0x354a508c0331421 0xcc61f4d538066 0x28360198a0c987f 0x373a649c0331925) (w 0xcc6564dcf8066 0x37ae0198e34995b 0x23ea019c0331575 0x1cea55dc88d1806)) (q (w 0x212206bc1c901ae 0x19b239dc3130652 0x300e332863f0556 0x1bfc6f7c3750725) (w 0x381609a87a69bff 0xdbc713cb7f1bf9 0x1c3c5f94e2d85aa 0x390600687f29c6b))) (q (q (w 0x35fc50f83590a71 0x3400987d686b3 0x391600987a68a73 0x3400980110fb9) (w 0x392e34586e69c8f 0xe6415f83690725 0x4c0088e409c9b 0x77c30e857c9c83)) (q (w 0x77c30e85829c9f 0x28341c74e518bc6 0x1bdc7264e5393aa 0x30c45144e558662) (w 0x3400987a09453 0x28a637b8a289caf 0x94a72cc4270cc9 0x396e1988dcf03be))))) (q (q (q (q (w 0x28cc45986b50a2d 0xa3415a8b1f141a 0xd94506428d8f06 0x99228bc3990726) (w 0x36740d847838706 0x33ea58fc1390166 0x17446f04cfb8bd2 0x340088e449b3b)) (q (w 0x178c30c85829bc3 0x1d3e3a781b09c8b 0x2f226bbc3831aed 0x2543154bc98de6) (w 0x39760cc86cf0126 0x5ac13280990fad 0x397e0cc819302da 0x36726bbcd771771))) (q (q (w 0x4fc5164e6183c6 0xadc1618264945b 0x39960b682649cc7 0x399e0cc81930126) (w 0x992734c1e31c75 0x26221bec37d06ee 0xc6c28b4e6b9b1a 0x242e48588f88a2f)) (q (w 0x15621f2c8fd07c9 0x23f65e88af508b2 0x13e10580b1009d 0x3400980110029) (w 0x33ee0f18cfa9cdb 0x24ba737c42f0809 0x12246f04e7185ba 0x4472b4e7388fe)))) (q (q (q (w 0x14e600885389caf 0x24ba73ac36504c9 0x2d7c1324e7785aa 0x24bc34989fc9cf3) (w 0x394a73ec5dd1cf7 0x1a4c1844e5382da 0x39fe1b6821113fa 0xafc740ce530325)) (q (w 0xb2c04f4e83871e 0x3a040c7838f0876 0xa3221dce5313aa 0x312c482428d8e12) (w 0x3a06625886c9ca7 0x922742ce6304a1 0x1c2428b4e8780a2 0x17a450682529d13))) (q (q (w 0x592745c1e31166 0x8ea746c06d0272 0xe3c0b282090422 0x4f61b6813b027a) (w 0x72c1cc82bf13a9 0x8ee1b58e748397 0x23b44e885e30d05 0x5243f64e7591ea)) (q (w 0x2cf470d4e8f8286 0x84c72f4e919b1a 0xb6c7424e5f841a 0x84473e892f07f2) (w 0x11f42b54e7d8bde 0x175c73d4e858e0a 0x348e30c8d229cf7 0xe52749cd050bc6)))))))))) (q (q (q (q (q (q (w 0x50c49a4e95858e 0x27842cd4e978292 0x2cf42cc49e18bb6 0x3a6e0db88a09d33) (w 0x39f474ece4904a1 0x2cf422a82650586 0x176c4e189fd0546 0xc3416d8693061e)) (q (w 0x39f62ed86ae8587 0x2c8c36b8d7311dd 0x3a7e0ef8ae09ae7 0x4d609a81391269) (w 0x26b64d68a2b0875 0x2042515c6450b31 0x2f82750c47f0912 0x358a5f0c2651542))) (q (q (w 0x82c12847298e52 0x151440842b7856e 0x3a962a688109d47 0x24d2753c1c51071) (w 0x1a46164ea9807e 0x111c1e18d5c985b 0x3ab63828d049d57 0x3abe30c85e30af9)) (q (w 0x992758c62504c9 0xa4c6bd8b6f15c2 0x18b26bdc24f04a6 0x35ea759c57d086a) (w 0x76c1324d7b83c6 0x3ad617682f305ae 0x1aba616c2c11859 0x18443064eb78e06)))) (q (q (q (w 0x33ec48b83a08c1b 0x33ee1ba8d54922f 0x1bba6aac59d1309 0x1b41d346538ca6) (w 0x178c6bd8eaf00ee 0x160a51cc1e31472 0x20426bdc61b075e 0x3aba75cc53b0a86)) (q (w 0x15547524ebb8ada 0x11547318e9c9d4b 0x24bc73d82db1386 0x4e47024e7b8422) (w 0x3a76318859c9c0b 0x19b25b8c3c516e1 0x278275ec4610552 0x1b844e14ebf8422))) (q (q (w 0x3b06108892f061e 0x3b022c4c7cf0b11 0x5243d347cf8bb6 0x6840c94ec38286) (w 0x231a741ce831d8b 0x35646ae48c78ba2 0x27ec4d34d5d878a 0xea469b49fb88de)) (q (w 0x14ac1fe4d378cca 0x28341c58be29d8f 0x3b260dd88a48717 0x3b2e02883c10809) (w 0x9420c8c16f0321 0x3b3610889fd07f2 0x34274ec3c11d39 0x14ac4b74ecf815a))))) (q (q (q (q (w 0x3b4635f89f10e12 0x2284574c2cb15d1 0xc6c0e281bb1072 0x3b561f0859e9da7) (w 0x28ca76bc64d14f9 0x9bc1aa4ed9856a 0x3b6e11d839084df 0x34a24f4c9e90ac1)) (q (w 0x74c4bb4edd994e 0x2a4e54984b492ef 0x8c214ac2951465 0xf045004edf8552) (w 0x3b862cc859703ee 0x241a771c04707c1 0xda2772c9010bca 0x3ba63758ee79176))) (q (q (w 0x2f4233ac6751741 0x2e8635886e908b2 0x329a775c8c119a5 0x2fe45194eed902e) (w 0x2f5415c82c50d6a 0x27541ca4bf9872a 0x20c45a688989ddf 0x2bae575815c9de3)) (q (w 0x2382779c37517f1 0x17d277ac32b063e 0x11ec2024ef78ce6 0x3bee14f86569df3) (w 0xda277ec6430b39 0x18844ea4eff8c42 0x2812780c6cb0722 0x992781c8891dfe)))) (q (q (q (w 0x13bc4084f058162 0x2e8450289e50872 0x2b2c1fb4f0797a2 0x3c2610c859a9597) (w 0x36f62bd8dbd0afd 0x19044448eff0d05 0x16e44cd48899a12 0x7b42bf4eff92f6)) (q (w 0x197c36b4f0b876a 0x2a443df88170ac2 0x1242cd465f936e 0x32b423c86889e1b) (w 0x15ec35982c7075e 0x2e046854f0f8afa 0x342e5d988ca9703 0x3c4643485c31101))) (q (q (w 0x3c3a789ca0d04a1 0x18645b18bff0d16 0x2f4427788fc9e1f 0x16625e8cee713ca) (w 0x16f44614f158c9e 0x170c42e4f1791da 0x170c4614f19908a 0x78c75d4f1b91ea)) (q (w 0x2834019824a9d77 0x15b445981e31d3e 0x234c2e189829e3b 0xed40f28d9c9e3f) (w 0x224c7878898876b 0x3c8e74c859a9e43 0xc22792c0ad0199 0x17847874f278476)))))) (w 0x1e1f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(2,101715094208552),(3,19949194611137382822494212),(5,963870386419851397),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940892388331790341),(14,59847953106113079178043527),(16,126033025614159698469126149),(17,62871669684270893469147278),(25,1040433780048076967),(39,59848285192545700758487175),(67,7379454324941129851014),(81,140754603188444),(93,6004321182859828938078344638955526),(98,207262103035942),(107,16321605477540953281576964),(108,1878015339741216787),(114,5152356029419381379832756267360411),(123,3456759802112935745219127549122165059881156612),(124,515044717905901143068024832132),(130,8412706189046654935193),(142,1540282755445891091),(146,56826646987983072070380302455355416580),(154,9150301217023463555192),(158,6789226070776327905428),(160,1860043277261791305),(172,119989097627488584571437060),(186,9224227823600260079763),(189,981886983952621719),(200,8117553768172308562060),(203,1121523314164293729),(228,548888),(229,1153022671019303065),(236,8053768216),(245,8707908163811694452869),(258,10847144907794660253702),(259,89464347790445215033270289),(266,140204444549301),(284,125356406186036),(285,12819292332),(286,89464347903039054343864345),(287,1153060608130064541),(290,123157450399897),(299,1806001728584532012),(302,1148555360645005502),(304,828762947890700311),(305,1035941177416278183),(306,12483674284),(311,37480611392548597034950684),(313,111225344837124888237309997),(322,76472970819353781642633384),(323,1720444882952527919),(324,13208337187765423038502),(325,170427993677839),(326,1139534413132374185),(328,128452426897000134244352014),(330,1153060607593275569),(345,33853833920188962826453008),(347,72846340749790159054110855),(350,8892267488468435869836),(353,5152348603290450525030832210755734),(355,16174760113),(385,9187550532977523703934),(387,105014636109975),(395,12987079838376689066064),(415,1878035133500973082),(418,140200014946454),(419,124258908332187),(420,124807321968794),(423,11363433064927097757716),(426,37480611392548597035008028),(428,144295676237479092629783422816950273032236),(430,1720444882952609823),(436,17114325164),(444,140200551833772),(446,105015642783903),(447,1153061705090981983),(453,9482455216835339296934),(461,80273342496835),(462,1491011),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(470,1459221259950268420),(473,905331838540906661),(474,1040457421494231173),(479,1026932878649892996),(485,2150187984958800258232302042628102),(486,12027736550504854511622),(489,4685968447312595968073),(490,170982581846078),(496,963883583378350214),(497,1035941177416278150),(498,77380661420840224095264902),(501,12101681149487780249668),(505,8117513258868225253510),(506,8707894637619850805385),(507,106390158108042179981795401),(509,6789163013784072274053),(510,4685981958111276752969),(513,8855486617253091852492),(516,15053020595190753755202),(518,112709740839044),(520,9334876759546456178718),(521,113809252466820),(523,2150098843603716468584700197396484),(524,120406322233476),(525,103367843486942513972305945),(526,100616656642183),(533,129661279064764051601522700),(537,140754468577477),(539,125357748953229),(541,55616934143430056859566212),(547,15237582624165011775561),(548,14130714927699797540944),(571,6815127335798129937043953392230409),(585,1860056472676524126),(590,1139531116677685405),(591,968373436358566035),(597,995403831692378276),(603,1540287703248609302),(605,8486358058453056209064),(615,12987016787982040137801),(616,12618144960200965808201),(624,84120693375048),(630,1891563526716874778),(635,1139548704904274066),(651,17181368489),(652,139104060448925),(668,981897982156128310),(707,13208364209916567281737),(708,4685968447862754230310),(711,140204713058488),(712,139654687866976),(713,594278926303840326245927731336),(723,13208332683068834390054),(731,136905372795064),(757,227060358766614),(760,12752191537),(766,1697926886091186270),(769,76169005104756330701701150),(770,100615985537171),(771,1540282755446349903),(772,111230030337156604477898832),(774,2535581007852476998544656895000622),(777,7010605008561659625614),(779,13429788191944442740780),(789,1080994217999302828),(790,1135039063399170220),(791,633901471333153050184327233708),(798,13503521126143398363182),(799,13503584176538181550126),(809,9408965499558397722799),(810,1144046262788341934),(811,1080995317645164718),(812,1144046262788145326),(813,633902075796053850299794063534),(815,103670075013913662720819292),(825,1148557009375183032),(826,140203907686577),(830,125359358943328),(831,99135754491495030840434713),(832,17613609726801645310645872814238875652),(840,124809335308436),(860,1148542163887808659),(862,1144052860663316666),(879,1157563659545428159),(890,140204712927452),(902,24093073512),(905,1751936540138848260),(906,8191210140077953040531),(907,1769950938648330244),(908,1787965337157812228),(909,9445588750835842957487),(910,1751958533056086060),(911,1823994134176776196),(912,1842008532686258180),(913,7748447747163028619411),(914,1769972931565568044),(915,188574767759422),(916,31435871731111196889497625),(917,125356539822133),(918,3547445),(919,1337629569448730662),(920,990875489361952792),(921,3514641),(922,14352044320389790793794),(923,139653278580857),(924,3186967),(925,101716972716056),(929,3514649),(930,3547417),(934,3456788386828941772213592848973544889067290628),(935,72544367756494956485927062),(939,1148518521434742934),(940,3481897),(942,3547433),(943,14499618272979467206722),(944,14794766178158820032578),(945,1783483730447679532),(946,14942340130748496445506),(947,1819512527466643500),(948,1842030525603495980),(949,3187055),(954,104465954054289),(955,2548009),(956,1148554810352271544),(959,3547447),(960,3252551),(961,1148522920823586975),(964,3219781),(965,3252585),(968,119688342123810798424244268),(969,1540300897387798553),(970,139654687866966),(972,188029843783767),(973,1148554810351878313),(974,14610298737421724516418),(975,80273342496875),(976,756685010740740136),(977,1026900988382969956),(978,900800198816596040),(979,1134987379439861884),(981,138553766936629),(983,3449175),(985,188574767890526),(987,1143994578694602878),(988,12876304794493026664514),(989,197366028484630),(990,1080944183911415920),(995,3514721),(996,963850593599782998),(998,1071983720075149383),(999,636378258401204875296668721302),(1000,3481959),(1002,1153058409173942441),(1003,819735405523927094),(1004,307042076661112988414421516332),(1006,1035908187637710950),(1008,684627416702812184),(1011,3121521),(1012,1860034478551121945),(1013,3481969),(1014,1008886589873487968),(1017,810728206269186100),(1020,3449209),(1021,4169450589554852831249),(1025,657604719426961424),(1026,8523251547150365327510),(1028,981885336094474395),(1029,1026930674324283433),(1031,8560320698773063245988),(1032,1117012568181407864),(1039,86871888756833),(1040,13909313428480787251208),(1044,9150409303414520447096),(1050,71335183677961894102401192),(1057,140204713033911),(1061,138554573168781),(1062,238048428613654),(1069,1396207697866973206),(1075,1121526065091354845),(1079,70126147096801536703266948),(1080,210560637919254),(1087,963883583378350231),(1092,9445881522748665954535),(1096,711649014467035166),(1102,119989097659022580941733892),(1107,1148554810352263394),(1108,1121500773102297223),(1109,10921089541962360733732),(1110,572004985123102742),(1111,8560329705974398574767),(1112,999917328870719511),(1113,125906632220841),(1114,138003474841748),(1115,77380587593332632860598448),(1116,4685981958661636341798),(1117,140204712960173),(1118,139104395829405),(1119,140203907080337),(1120,1076477972109123718),(1123,69823915520293541906776200),(1124,69824827285535),(1131,83571340443672),(1138,1148541615004549255),(1145,990900230454149253),(1150,633902378470176560832933511326),(1151,4685896380920652816415),(1157,9297834622371274080308),(1162,1139543212245655772),(1163,567037293304356864596162691204),(1165,9408668240540568223894),(1167,1080989268317249641),(1168,1139547611097530552),(1169,1080990362527146085),(1170,8560329705973257527431),(1171,138553766936697),(1172,1720515807492956254),(1173,16913301625),(1174,15302295673),(1175,8523224525002509721750),(1176,8412616116501197168692),(1178,1116972980930379896),(1180,279807093712985176152765308945),(1181,12282405017),(1182,140749837885585),(1188,828762948696899734),(1197,10920940888539839766533),(1205,140749837885599),(1211,421971238626495623837783361260723659489286),(1216,9335083949869669654692),(1222,59847953106111429574983815),(1224,684628510845075480),(1226,1720444882952626235),(1228,1148550411634647238),(1235,1540287703718486089),(1236,8892371076208741654664),(1237,56829324605287432133439569433671221335),(1238,6789217063577073197204),(1239,1720444882952577055),(1240,108313439240333),(1241,12618009843414641926169),(1242,99517748945044),(1243,3383639),(1244,31133308234815862091358230),(1245,3383607),(1246,154485544902678),(1247,1720444883153903647),(1248,1396185707164590121),(1249,1071984270166614182),(1250,1720444884228038718),(1251,11438129848618463191064),(1252,1153061709319864540),(1253,3383679),(1254,572008835561537558),(1255,1148557009912430812),(1256,8744567407048492089396),(1257,141303955292256),(1258,12819202207),(1259,136901277843508),(1260,98964100153396),(1261,10268639304),(1262,136899398795288),(1263,8053653528),(1264,616563963369094323334083297414),(1265,98966314745908),(1266,17114833116),(1267,141303955308668),(1268,1400672816735158352),(1269,194072325898302),(1270,99139259521501017833545736),(1271,1153061709118423199),(1272,141295700902008),(1273,31133566520765789206003734),(1274,9408668240540568117398),(1275,1031445275041407124),(1276,101715093667880),(1277,34155954870293305429254217),(1278,8560329705973257527465),(1279,101712878960664),(1280,391851654179504150),(1281,101716972601368),(1282,140754603188460),(1283,9445881522748464226476),(1284,100065826373686),(1285,84122639171612),(1286,12483698857),(1287,756688860037414952),(1288,77380661294714143680905388),(1289,1116976830227611700),(1290,1153060609002873052),(1291,140754468831411),(1292,101715093651496),(1293,1143998427991883828),(1294,77380661380308926490812592),(1295,262470492037476332793191841836),(1296,7932928714643804070023),(1297,101167217746067),(1298,12349513875),(1299,109413554888838),(1300,1148557009375133865),(1301,8892375605650314879142),(1302,7010591510957722378375),(1303,120960373129285),(1304,855785096552300691),(1305,1153060607593160878),(1306,833250047327371304),(1307,105015844151461),(1308,76473450452694305189732505),(1309,8855464059666629992472),(1310,887296548303675526),(1311,140754603188381),(1312,8781695141206178586793),(1313,8560329705973458714759),(1314,1148557009912398008),(1315,1153058409375260853),(1316,3383655),(1317,7305586271207541497895),(1318,17114833121),(1319,89464348038150891925479432),(1320,70126220762169645747732615),(1321,1044934630963486856),(1322,227055460081686),(1323,125357748363336),(1324,227052842434582),(1325,125357747929141),(1326,125354527137816),(1327,138548666081304),(1328,12349464743),(1329,9371954918370892693659),(1330,628941247698974383220349649038),(1331,13208440776058034642985),(1332,1044961022799585444),(1333,1017933926738911410),(1334,125354526547992),(1335,810742502202318997),(1336,210562785665046),(1337,210562785665094),(1338,76171182117838041390874820),(1339,207264250781766),(1340,3449161),(1341,257520848090887012944982867976),(1342,1153061709319880926),(1343,572008833883758630),(1344,1540300898059345990),(1345,1148548761762906291),(1346,900803498021822473),(1347,76171182117838041390874757),(1348,828762948898160788),(1349,70124486732194071404748933),(1350,1116994974048518160),(1351,9335097462319832735940),(1352,3514711),(1353,423386197419933718),(1354,990912325216346260),(1355,210019539738718),(1356,115461677079162465094197310),(1357,140753663099063),(1358,139654889193525),(1359,140749837820071),(1360,140204578291884),(1361,139654687866952),(1362,1071983720075411495),(1363,136901412061238),(1364,99135754595085519656919108),(1365,136900472537128),(1366,8560320698774472663204),(1367,3514697),(1368,2695465),(1369,17181302951),(1370,140754200363189),(1371,101167352160420),(1372,227059285286982),(1373,9335052399378812010526),(1374,77682671415708311308050484),(1375,99136086609449551411879944),(1376,99136086609449551411879961),(1377,990894733030301836),(1378,1044961022798503973),(1379,99136086640987943144570948),(1380,99135754459968184181399577),(1381,21103786612797236257140692157595197488),(1382,138000857333908),(1383,75566055071195379098968221),(1384,9408830389920510238877),(1385,136901480063109),(1386,14610330271413866733609),(1387,1008927271266779232),(1388,3481929),(1389,990878239617589381),(1390,136901480063140),(1391,1121500773102297238),(1392,9335097462319832473764),(1393,93695551328666361425813529),(1394,756690505815097369),(1395,4685909874125201203225),(1396,828762948092813457),(1397,257506036793989630105254789128),(1398,38387564223371075324862505),(1399,1148541614803255455),(1400,9408965508355296051359),(1401,7895855029175781105673),(1402,1153061709319880894),(1403,9335097462319832539309),(1404,1121513967375269942),(1405,6715326459403781218327),(1406,1044961022799282309),(1407,1144000075715584025),(1408,9408965508355497320607),(1409,101167352160404),(1410,138550679355445),(1411,990879339733221523),(1412,7674638263315883761806),(1413,89464679944432381115809817),(1414,8892267487367984693388),(1415,9371909852130196578344),(1416,137454121574547),(1417,1143995677668720692),(1418,824246153520529555),(1419,138555176681568),(1420,138555176222816),(1421,13614165527149926465544),(1422,103367843513964111937658905),(1423,549711271537546043973914738823),(1424,99136086640974748803276808),(1425,1720444884228038750),(1426,2576145827361938038853907807453232),(1427,38387564232378274579873840),(1428,77380661420845722727334094),(1429,1121523316177813670),(1430,990887036314615953),(1431,77077544414117043620905126),(1432,9150553435095270719608),(1433,9445881507351475986580),(1434,8560320698774741164228),(1435,900799093062967305),(1436,99516809420948),(1437,1026923531727184040),(1438,1144046262788087982),(1439,990887036851560596),(1440,8781695141208258961583),(1441,1062975421308764293),(1442,1720444882482815007),(1443,140753663099039),(1444,101167217918105),(1445,1540300897387995167),(1446,140749837688977),(1447,1044962122310148135),(1448,8523251547150365376687),(1449,4464580488032411901977),(1450,207264250781718),(1451,1400679964231917606),(1452,9224227823600260079773),(1453,140754468831457),(1454,1148519072331612326),(1455,990894733030301844),(1456,1035937876733272169),(1457,1153060609606951141),(1458,8855401035659521876039),(1459,1044962122310688903),(1460,1153060605177274516),(1461,1071983720276738214),(1462,1153061708313157822),(1463,124806919266468),(1464,108203546837467422882717769),(1465,12101951378660031799304),(1466,99136086640974748669124625),(1467,1022418282630906004),(1468,9445881521095975510191),(1469,1085494519158849702),(1470,99135754491495030840434705),(1471,1153022671958982831),(1472,1080989266169765993),(1473,8523224525002509566087),(1474,108202919607636519171989542),(1475,7674638255618496987271),(1476,8449437547608159715461),(1477,1076461478293684399),(1478,828762948898250902),(1479,111225861386506744800010288),(1480,8191183131675536384150),(1481,990882638268104837),(1482,9445881521099197128913),(1483,140204713124045),(1484,1153060607593128101),(1485,8855121781692070961176),(1486,99517748977817),(1487,71939277553794800009076881),(1488,1153061709319626942),(1489,792725353370058887),(1490,8855337954475728314409),(1491,1153022671489171615),(1492,7932915186250788618268),(1493,8892375604550803497161),(1494,1071984270167023814),(1495,828762947891486870),(1496,140203907596460),(1497,1080973869852729385),(1498,140753663099053),(1499,1130533264211607716),(1500,9445881505701738938527),(1501,8486322015906839584791),(1502,7896021713497137275014),(1503,125355601207437),(1504,860283745827127432),(1505,101167217918085),(1506,9445872501801690243240),(1507,8412706181899628028052),(1508,140204713058533),(1509,99136086640987943144554504),(1510,1080994217999302821),(1511,1080994217999442085),(1512,77380661434350473892774046),(1513,77380587534779237883355304),(1514,12483698833),(1515,14647012062339038109700),(1516,108203546837467972772487209),(1517,1720444883154198590),(1518,139104060407987),(1519,8412530502476195242009),(1520,9408654724793481027741),(1521,855786745887121574),(1522,837769598127751184),(1523,1396149973036507157),(1524,1396149973036507155),(1525,828762948696793238),(1526,968375087236792479),(1527,118209782390943),(1528,8855504633851362386068),(1529,140753663090869),(1530,105011816611870),(1531,12282405028),(1532,9445872508401712873617),(1533,140754468700347),(1534,8191322747111201710215),(1535,1153060609002873019),(1536,125356540370998),(1537,61151911480016112704235382378603331625),(1538,140204712845471),(1539,13208440776058102145062),(1540,140203907219615),(1541,13208337187766832390185),(1542,14093884489946423025695),(1543,9445881522745243009197),(1544,125358687854678),(1545,17114734776),(1546,1153060609606918349),(1547,9445881522749135503480),(1548,9150589481488032718968),(1549,1720444884227965007),(1550,1396146123806261255),(1551,1144034165945630846),(1552,7674750854955835465861),(1553,140204712902846),(1554,5030552625516973389041000359534712),(1555,140754602557599),(1556,100617462087839),(1557,6494033123002691993736),(1558,6383334645262242160775),(1559,104465887043734),(1560,140204713058495),(1561,1139536064815284345),(1562,1396149973036556313),(1563,227057674731582),(1564,17181311039),(1565,8412706204991721218205),(1566,9150553421901131186296),(1567,1139534413132390545),(1568,136354743689336),(1569,138555109965944),(1570,210015244132399),(1571,17114833132),(1572,1396185707433091110),(1573,12282405012),(1574,1148557009375576286),(1575,1153061704688918704),(1576,1148550411030290613),(1577,9298127387684947132540),(1578,1035953266741813289),(1579,1157525168114761782),(1580,1139547611097522360),(1581,9335137996364068413585),(1582,9445872497403442266260),(1583,210015244607582),(1584,141295700902000),(1585,19932323944),(1586,9408924972110828986569),(1587,120960709066900),(1588,99135754491495030974652441),(1589,108312969494662),(1590,99135754568056224505602065),(1591,98967322140813),(1592,1026940575633997924),(1593,9297974246605583335548),(1594,3088713),(1595,990910128676315293),(1596,1396146123605008409),(1597,100617462063273),(1598,9372080983420290474079),(1599,8892262985418564313228),(1600,995374690807808016),(1601,140204713058524),(1602,140203907596447),(1603,141304223744096),(1604,8892375605650314944687),(1605,981902380337037398),(1606,1153022122068934831),(1607,122060220711062),(1608,10921224649951181832200),(1609,1139540462862188716),(1610,9187505470039859232936),(1611,99135754586070623149162501),(1612,12282405021),(1613,140754468946139),(1614,17181941979),(1615,31435871654534059164729352),(1616,9335169515515287289976),(1617,89464348038150891455676424),(1618,140753663148177),(1619,210022760964190),(1620,77380587593332633263374534),(1621,1400689309610598431),(1622,981897982156251301),(1623,8412697195593711812805),(1624,9408961006405741690977),(1625,2941239),(1626,119688342092277903713206338),(1627,1148550411634647206),(1628,140204713124076),(1629,8855446076609772716231),(1630,108202919607636518030991401),(1631,9445872502353861976212),(1632,999917328870326343),(1633,999917328869679127),(1634,99515802632220),(1635,1153060608197173405),(1636,9445633786824666365968),(1637,1080983771162443888),(1638,1026900988382969981),(1639,102816485245076),(1640,1134987379439861861),(1641,70126220951332925597876358),(1642,1540282755446136851),(1643,77380587588826833874034836),(1644,1144052860663341242),(1645,139654889193573),(1646,990904628500660369),(1647,138553767673942),(1648,1153061709319905485),(1649,101167217918109),(1650,1067478469435760772),(1651,6493970066010503446663),(1652,8412665656650008526989),(1653,7895918079571503816727),(1654,1153058409375260841),(1655,11474343210751126437896),(1656,1144046262788169902),(1657,936845489248256133),(1658,828762948696924329),(1659,9408961004756541432034),(1660,3088737),(1661,1148555360644874399),(1662,8744788136213368578196),(1663,1008896482927362100),(1664,1035950524204638342),(1665,1139534413132374164),(1666,9445872513900143747292),(1667,140204712591543),(1668,140203907670193),(1669,8855337967673156640840),(1670,140204713033918),(1671,139104395657399),(1672,1585389670891225168),(1673,14093884491596093440062),(1674,1396172513025007638),(1675,1139547611097137321),(1676,1139548160047939757),(1677,1139548159443607725),(1678,120960977502356),(1679,98967321780264),(1680,8892375604550803300525),(1681,9335183037310225391812),(1682,8855193826645483528232),(1683,1153058409979633848),(1684,9187550532977523703905),(1685,1062977070912282788),(1686,1153058409979617464),(1687,1148554810352246968),(1688,6789108968389319204997),(1689,1062977070912282820),(1690,1121526065091354820),(1691,7464543298107294035887320063410245),(1692,815243901531111464),(1693,9187519006128649724039),(1694,8560118009301034123397),(1695,1139547611097505976),(1696,136900472651816),(1697,12618036868861838041110),(1698,89464347903039054343880721),(1699,17114833053),(1700,13577880095875534782568),(1701,470472832268456841484048564264),(1702,1121527164602982497),(1703,1153058409308528824),(1704,1085497268072390852),(1705,104466088394897),(1706,74962182511230070920511590),(1707,314470925933311835585707712529),(1708,227054990180374),(1709,9445881505702812721327),(1710,31435871731116695655464968),(1711,67102393580122876247457927),(1712,12618036865012607426579),(1713,1540278906014588953),(1714,10330568524683177787400),(1715,1126026915805282482),(1716,8117513249521168187526),(1717,100617462030484),(1718,8117513249521168261254),(1719,8892253978219175354504),(1720,66525352976425),(1721,7748497031952146794148087038984244),(1722,77380144848956864486310063),(1723,9445881505701604614294),(1724,1144046262788145329),(1725,8892375604549394178212),(1726,1153060609002799277),(1727,2576128490155799620174094440783916),(1728,887308094182588581),(1729,1139547611097506012),(1730,9445818456959444811921),(1731,8781695141208057831625),(1732,8301967182757513912470),(1733,1031423831812808852),(1734,1040457421293019305),(1735,139104396083420),(1736,13909313446075121041416),(1737,9445881514501254799550),(1738,14161068164),(1739,206716307120201),(1740,981897982155882520),(1741,556753465871342752221904209435695251767302),(1742,1040457421158686884),(1743,1080990362527146057),(1744,125906229469332),(1745,1116971880478941215),(1746,77380587539285588034494612),(1747,9445881514501254660255),(1748,9445881516149314142367),(1749,139105000063133),(1750,70124486763719268796407943),(1751,54407786769205916978675764),(1752,1396163717401862169),(1753,136901345820820),(1754,1148557009912316094),(1755,1860034479021023257),(1756,76473413523137769741950997),(1757,8449626711987856973988),(1758,626467786025566774630070681732),(1759,1044961022799421573),(1760,1396185707164459033),(1761,8523395679382683246727),(1762,71637304344289428509073540),(1763,1540300898059345942),(1764,1855536379099578448),(1765,139654620758117),(1766,8191322758109539254407),(1767,101166882324639),(1768,140754468380825),(1769,27649843304),(1770,1396163716931960851),(1771,1153045214564843677),(1772,59244006547491298290204724),(1773,9445818463007429755049),(1774,45640750174646680762785830),(1775,138555109965948),(1776,1135026966690889852),(1777,139104999973084),(1778,1153061706366836926),(1779,2292184663457153209615223741530137),(1780,8523251547150365376681),(1781,6862968002277859770501),(1782,20871848040),(1783,140754602623135),(1784,1144031963700273247),(1785,1117018061712441476),(1786,1116979578671136865),(1787,1540282755446136863),(1788,138553498476640),(1789,138552827387990),(1790,69520245219352135872135336),(1791,140202833543327),(1792,1148557009912447198),(1793,188031454339094),(1794,9297875169613139968124),(1795,824251651682721942),(1796,500916249433740747871160036878566971506754),(1797,1720444884026662999),(1798,1720444884026613847),(1799,16710811672),(1800,136905304703000),(1801,614073876825560952273103782008),(1802,252559716987521837668862312452),(1803,8486529194685113376822),(1804,71939646596753318401589398),(1805,1071983720276615337),(1806,8412679160296561352741),(1807,111225344864159682557190192),(1808,14093884489946423287870),(1809,1008926177124515936),(1810,262470492037476332790507159556),(1811,77379738813395270127468712),(1812,711652310518046744),(1813,136349643218968),(1814,77380661330742940699893928),(1815,4464607518978239553577),(1816,69825901027375),(1817,1067474069576982676),(1818,132506252140725),(1819,140753394712749),(1820,1540282755446333513),(1821,100617462030500),(1822,8560329705974398263431),(1823,1071983720074371111),(1824,981897982156111924),(1825,4624944052664238853412622015209497),(1826,9335137994714465509540),(1827,1035947774888738918),(1828,963883583378350217),(1829,1153061708313157854),(1830,140754602623145),(1831,8892375604550803234985),(1832,1085493417432424617),(1833,1008905832266203190),(1834,140204712468633),(1835,981897982156013608),(1836,111225344864159681416372293),(1837,70126146939160704928915592),(1838,626473226597592430474817601681),(1839,4685781367073181979403871421890614),(1840,1040457421158785193),(1841,132503634845865),(1842,783720903834050715),(1843,8117351106189076889745),(1844,125906363785385),(1845,76775239046128054444212326),(1846,981897982155915292),(1847,71637415024765417651994760),(1848,8523224525001905586323),(1849,9298172442926566744188),(1850,5192886172401683367290121199845428),(1851,8523224525002711048342),(1852,8117351113336036761748),(1853,4888635188481643178648316107104406),(1854,1153058409308160169),(1855,70126220825224439517225119),(1856,815237304393580572),(1857,66497709241819488461185172),(1858,9335137992517187502287),(1859,6789194545579406163977),(1860,139103321907369),(1861,8449514110451293954184),(1862,6789163014883583885447),(1863,8264965591174996852832),(1864,76775645023141753464930473),(1865,77380587593330983257538729),(1866,140753663148218),(1867,9150409306713055330424),(1868,628946084066479763372562038950),(1869,1116979577060335645),(1870,1044962118283944007),(1871,9335097462319832473769),(1872,9150598490336890331256),(1873,74961702855362755492569208),(1874,9408956492908697215096),(1875,1116971880478941209),(1876,9150337241971252297848),(1877,314470925970205327583498280968),(1878,9335178533710396661980),(1879,9335137994716478775460),(1880,1139541013222080686),(1881,623994323909329235073576566948),(1882,828761848916811924),(1883,139104932921528),(1884,9408956494009484279928),(1885,9335137995816191828137),(1886,13577744987886713667688),(1887,616563963369094323335022846086),(1888,636378257774015576790543966358),(1889,9297983259302731743356),(1890,8117427667382742212756),(1891,4685981958111478079561),(1892,1144001175227211801),(1893,8560226109437797523465),(1894,574474002033332838397203841193),(1895,7674777876553733906568),(1896,9482766000939929952343),(1897,9150409312208532807705),(1898,589329282504815960586917822598),(1899,9445881522747994783951),(1900,1153060607593160873),(1901,1153022671958966444),(1902,945861454206631246657548460126),(1903,10921269685947455537160),(1904,71939646596776401702412310),(1905,963883583378350223),(1906,9187527987482803634230),(1907,140204712960191),(1908,9445881522749269909726),(1909,4848070369274782622717381442863238),(1910,235311528403038),(1911,140749300924575),(1912,9445759887616111788048),(1913,77380661434356521474711697),(1914,136901613240372),(1915,5172640917019469882282382810611880),(1916,70125335395027397794472072),(1917,1080995317645164711),(1918,8892375605649039999142),(1919,9150666049822886010953),(1920,77380587633869974557556895),(1921,1153061709319905511),(1922,837764099362381959),(1923,9445881522749135372408),(1924,8560329705973257461895),(1925,8560320698774204096645),(1926,8560329705973257265287),(1927,1153060609002873033),(1928,8855193845888011018268),(1929,8560127020898335375496),(1930,9408884439714182324390),(1931,8412526037911579992116),(1932,8855193843688987762712),(1933,8855247895680609230900),(1934,76473118420332916885594281),(1935,8855473075661977755750),(1936,633901773564580891553335672862),(1937,76775645027646455489609894),(1938,7674777867206945505416),(1939,828762948696899750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743080,get4 s2743080 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743080 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea794cb5705f9 0x275474a4c7b98f6 0x3400887a49e57 0x3b641ca4f2d8026) (w 0x3cbe74489649db3 0x3cc64bc85ab12e9 0x3bf2799cbff058d 0x4640d94efd879e)) (q (w 0x9940198f148367 0x2a3e1d78a8e9e2b 0x1ad4694864504c9 0x307a79ac6210d16) (w 0x99279bc6410c86 0x190c6c34f398c42 0x19be3378a069b0f 0x1b3a79dc00903dd))) (q (q (w 0x3a72287c6b30a1e 0x18843374e9d83ee 0x1e0e1bd87828cdf 0x3b72695c5cb1a55) (w 0x195c57a4edd8d16 0x19640498f248caf 0x3ac257accf104ca 0x15547964eb18d6a)) (q (w 0x353442b4f258a9a 0x20d279ec6310c66 0x1b4279fc6c90d16 0x195a758c6cd1d62) (w 0x189436846579742 0x3d0e1d48dbc9e83 0x2d02558cab11795 0x1d3c5804f458c9e)))) (q (q (q (w 0x10fa3a7c3810276 0xebc2908485012a 0x40c56d45218c46 0x2c41528ed48207) (w 0xc8451640b7816e 0x2b6e18a8e76945b 0x3bf2580c5e11af5 0xc846d64d7b8baa)) (q (w 0x22de38288b69b5b 0x3ada514c3271451 0x17546c34e778656 0x2e3e2d58b8e9b0f) (w 0x3762527c5b3149d 0xc9c7454dd98d7e 0x39fe18d8e7e9d17 0xa32726c3271c99))) (q (q (w 0xc8c3e7428d864e 0x3b5637d8cec8f9f 0x28e20e5c3310395 0x1bf44444a39865a) (w 0x3bf62e98f349113 0xf2a337c6790cdd 0x1bfc59943cb873e 0x2c7e0078b1e8cf3)) (q (w 0x4f2599c3131c59 0xc9c4d6413d863a 0xe2e1c6838a935b 0x1832716c5dd1d99) (w 0x174478e460d8bfe 0x2de14e80b69d9b 0x3aaa144c2010511 0x1bdc28b4eab88ca))))) (q (q (q (q (w 0x39ee2eb8e7a9e3b 0x397a222c4450c0d 0xadc31546078422 0x10d41df840107fe) (w 0x9f40f882d704ca 0x12b42bc8d690012 0xbb434786cf0d2a 0xade08982f30a3e)) (q (w 0x341a11fccc7047d 0x105458f43bf863a 0x10061938ecc87ff 0x99258fc0651ac9) (w 0x112c2cb4cc78532 0x17142da89829cbf 0x1b4435a8f389d9b 0xf442024f358d9a))) (q (q (w 0x3d1e0f18eae9e73 0x3a8a7a4c68f0621 0x115443f4ea38a7a 0x21fe70d8d8d1cf6) (w 0x32ce17c8cb30b15 0x343a60acc151409 0x2ac41184e7b863a 0x15541c186529563)) (q (w 0x17343268cf68ca7 0x19441814cf78ada 0x3a8c2b54303983e 0x3d3623f88109e97) (w 0x6627a7c7eb0ef5 0x202c4654f519362 0x23442d288d29ea7 0x16cc46c4c5598aa)))) (q (q (q (w 0x170c4b64f558b56 0x16ec4684f57919e 0x222a405c80b1ea6 0x342a7a9c89f0b86) (w 0x1b72685cbb31a4a 0x14ac54080c51d3a 0x34963fa89cb136e 0x23ba74ec6930615)) (q (w 0x1eda7acc8ed0b4a 0x26a475a4f5b8292 0x2fec13240818102 0x4c00683a69353) (w 0x248c7984bfb8022 0x3cc634586cc9247 0xc2434982db1e29 0x3a427aec21106f2))) (q (q (w 0x16ac4774e918546 0x16ac4a24f5f91ea 0x1a8c4bd4f619296 0x239a7b2c8f71ec7) (w 0x13544a04a5b94b6 0x3da635189649ecf 0x23dc7b5c4d511d5 0x3dbe35188d09edb)) (q (w 0x266c7b8c4d512d9 0x1a8c26a89649ee7 0x18644338d829eeb 0x142c28d8e5690cf) (w 0x3ade18f8eb69eef 0x3bc27bcc36f1741 0x1cac381831f0d46 0x2aea395c1bb038a)))))) (q (q (q (q (q (w 0x2aee291852b0a5a 0x1c0c0e2893d1049 0x1cae39588e1063e 0x1abc26a831f1209) (w 0x20ba778c6bf13a6 0x3daa7bdc1bf127a 0x14e2395c72b1eea 0x1b4432886b30c46)) (q (w 0x21b428f8eb10d9a 0x1c0c357831f0382 0x1cac2e68ef11a9a 0x6f449e881a8e57) (w 0x1b427bac96b1082 0x17345364f7d8a3e 0x212418f87030d5e 0x2e4a395c72b108e))) (q (q (w 0xec45348dbd0062 0x3dfe2b6851f0b9e 0x7044418f6309ce 0x217c47b84af0aba) (w 0x134c4a64f818e56 0xe5415c8a329f07 0x1c24450836d1f0b 0x25ba7c3c96f0a26)) (q (w 0x144c7c24f8989a6 0x112c4084f8b8e12 0xa643598f4b0b3e 0xe543668623042e) (w 0x6fc44185191d62 0x22841b68f871072 0x15b44b787090a26 0x3ac41b58f849f0f)))) (q (q (q (w 0x3d8c7c381b91072 0x25bc3848513121e 0x1cac47b885f1f02 0x3e0634e88e08e57) (w 0x24b46ec83b111cd 0xe527c3c69b0d3a 0x1a744354f8d8576 0x3e4632686ee9f1f)) (q (w 0x3e4e35385c31f0d 0x23ea7cac6a30f45 0x171c7c94f978d3a 0x10941d64f938d4e) (w 0x239c7bf892c9f33 0x1a7447a4f9b8d3a 0x3e7e1f384e69f3b 0x1a942ae84af1f36))) (q (q (w 0x2aec25a4f9b8e56 0x3e6c0e08f8e9f43 0x146c6cc4f8f8e56 0x1a744234f9b8a16) (w 0x3e3e3958f8f1f47 0x347a7d2c4d311cd 0x4440cc4f939f26 0x2b40d84fa7811a)) (q (w 0x29a27d5c5451f53 0x3427d6c56d0b9e 0x3ebe05681b1089a 0x3ec631183b70b01) (w 0x1b3451982171e91 0x1a744754a33872a 0x3e3e3958f8f1f67 0x484446836d1465))))) (q (q (q (q (w 0x28ce38485130232 0x28cc0ae80651f49 0x20043a28d1f0d3a 0x1cac7c785851f26) (w 0xe4c14a83989f1f 0x1cac7c78f80852b 0x33b2395c72b1f46 0x1f3c1614f8f8bb6)) (q (w 0x27f2161c2110646 0x1f3e2ed8ebf0096 0x328275fcdc71345 0x17742734ca18a16) (w 0x3bf677e86cc9f6b 0x3ede678844b0b3d 0x3e3a7dcc46b0cc9 0x3ed469e4f8f8e06))) (q (q (w 0xc2474b82db141a 0x84418d836d1c0e 0x3eee0dd88a09f6b 0x3e3c257896f1f6a) (w 0x3ef60da88a09f6b 0x3a247da4fbf9106 0xccc3818e7c9f6b 0x1cac7da890f1f83)) (q (w 0x142c28d8e6c9f6b 0x15b40f28afc9f87 0xe9c1d189fc9f8b 0x3a467488e1a9f8f) (w 0x1b347988e991531 0x14cc2764e9986ae 0x10243078fb889db 0x26dc6e3460f9c1a)))) (q (q (q (w 0x18c43d98a809f73 0x24b46c68e1b0782 0x1a744758abb11f6 0x3ed43958f1d1d12) (w 0x12ca3d9cfb51f02 0x3c7636e86310f9a 0x217a7c0c7b31f45 0x1ecc4248f811f1e)) (q (w 0x3e84475472b8e56 0x36dc1ab8f8b0f67 0x26dc6b28061104a 0x49c40087f50e8a) (w 0x32b27c0c72b0d3a 0xb3473a8643193a 0x15b475783b70e0e 0x365c4968dd911ea))) (q (q (w 0x32762c286bf0d36 0x144c656c1c111d5 0x23ec6a389e510d6 0x1a747c08c9c9ceb) (w 0x26dc26987b29d5f 0x1fca3d9c1270fea 0x18c47704f8181fe 0x12d454888170dae)) (q (w 0x15b426988eb1576 0x239c2ee8127125a 0x39d4757872b0d3a 0x1ecc4734e758d3a) (w 0x1a744618b1f0d3a 0x39d47c988010e8a 0x2c1a3d9c72b0b0a 0x49c52a4b0781fe))))))) (q (q (q (q (q (q (w 0x380e7018db49ceb 0x34a757c52b1ce9 0x1acc13f86291e9a 0x3e145ad86cd13aa) (w 0x1b6a770c5130e12 0x14dc7a6c77f1032 0x3b841ab88a11b62 0xb2c28987091f0a)) (q (w 0x49c0ae80511072 0x39f61998e7c9dc3 0x49c0ae80611dc1 0x220a770c7091cfa) (w 0xd5c76c4f8f837e 0x1cfc7d0c9bb1b62 0x3e0c38485131dc2 0x6ba770c7091cfa))) (q (q (w 0x113c22682a71cca 0x17243c5876e9f07 0xb94141826b0562 0x18c432c86690cca) (w 0x15bc3b887e5039a 0x18ac757824d0b3a 0xf9c2ee83d70c16 0x3e0c00884910a1e)) (q (w 0x25423087071336 0x275406580d11db2 0x24d41098c2d014a 0x147c7d38b070596) (w 0x6ec44188391142 0x57402881c1038a 0x1b4c11181270b0a 0x1cfa2e4cee112de)))) (q (q (q (w 0x25bc2e485dd9d5e 0x7044b745c99dc2 0x351c4f288830a26 0x3f042e489a30edf) (w 0x23da2e4c72b0f66 0x17263d985c91f82 0xa523c5c4d91281 0x3e8e2898ee18e12)) (q (w 0x371c4f88f071345 0x26ec4db8db106ae 0x3ed609386bf0e7e 0x25344418f7f1ec5) (w 0x25bc7da8b1f0382 0xbd446d83391f46 0x3ed639585c90f66 0x293446f4fc989aa))) (q (q (w 0x3d367a68db09f97 0x21a428f8f8506ae 0x57403081c11046 0x1c0c2ee852b024e) (w 0x237c6a38ae48bbb 0x177646785dd15cb 0x17141f680091e85 0x16641e0845507c2)) (q (w 0x17344338b2b1ee6 0x3d0e1f389650ada 0x219c59589ed133d 0x3d0c6e38e0312fe) (w 0x36c417e835703ee 0x26ec4db8ad90d46 0x2c7c032873f0e82 0x1ecc09384af0bba))))) (q (q (q (q (w 0x3f247da872b0b92 0x27b613f80ca8bbb 0xe1c3d289d5014a 0x3df45838f851f4e) (w 0x21cc449851f169a 0x14438184d9166e 0x2cde0ae81c10376 0x3ee439f4e03824e)) (q (w 0x380e0938e031e87 0x2e84285851b1e59 0x1c0c26c895113ca 0x1cfc4dd8db106ae) (w 0x2aac3c58e03166e 0x1cac2e481270bba 0x21aa2eecfc91f6a 0x23ec6a38b378382))) (q (q (w 0x13544758e039d5e 0x13644738b1f0e7e 0x17242ee88f71186 0x3e6a2e4c72b0f66) (w 0x17764e389e51742 0x4c417e80390971 0x1cae34e885e8073 0x271e2e487b3908e)) (q (w 0x1a8c42a8ca71a99 0x271c26a88530a56 0x3cfa7b9c5c9108e 0x199427d860b1e82) (w 0x217423785c507ee 0x17346a688670c62 0x1fac3e386a310aa 0x213c7b98815102e)))) (q (q (q (w 0x3f04381884509b2 0x271c26a8853108e 0x3e6c3664f3f8b92 0x1ac42918e010c9a) (w 0x33dc5364f738de2 0x2794285851b1b32 0x211c4e38f3f10c6 0x441f045c98b92)) (q (w 0x3cfe2e08664938f 0x166c2cc8455138d 0x1acc2568033076e 0x17442b6868d0d6a) (w 0x3e6e34e896e938f 0x1a2c3478ca71355 0x26dc4e58a971357 0x1e663cc8d8c994f))) (q (q (w 0x3ed628984d3138d 0x3f26078869d1105 0x1a343598caf0959 0x4400983a09f9b) (w 0x12b27e7c3bd076e 0x346578013074a 0x85c79a4caf8022 0x3f4e35188789fa3)) (q (w 0xc3a1cfc39f0965 0x75405d4fd58096 0x3f5e2ae84e68177 0x3ed27ecc4af09cd) (w 0x14643668cd70c4a 0x26c411d8f849f6b 0x1a3425681991c66 0x147c7be8fdb8d9a)))))) (q (q (q (q (q (w 0x3a434e890f1106 0x381a7eec5c901e2 0xeb2703c31b1d06 0x3b4c4b74fdf8f0e) (w 0xae405782a69da7 0x324c40882170ca2 0x25347bf8bf10a1e 0x254049823b1f3e)) (q (w 0x3b4c0e288390332 0x243c441896f0a3e 0x3f7438487070d3a 0x172407484af01e2) (w 0x70474488ea815f 0x12b424c8e409da7 0x20941d4847f0912 0x15ac23081bf0cfe))) (q (q (w 0x3f7628987090a46 0x239c7ee8a330969 0x32b446184d31467 0x1fd43ff89b7155e) (w 0x16147698f931e36 0x23dc47085c901d2 0x6ec4464ed3815e 0x381c7eec8eb1e37)) (q (w 0x147c07482111d12 0x1c247ed85189c0f 0x85c4d545198a3e 0x24c1b68e5d1cf2) (w 0x6647bf888d104a 0x2aec28f81bb038a 0x3e7c473851911d6 0x1fd44db89cb0a32)))) (q (q (q (w 0x3b4c4358e071f26 0x17240748585095e 0x26ae05788f711c2 0x21aa703c7070a2d) (w 0x14642698f171466 0x230c0748513122a 0x1ffc55787f5136e 0x14662c28e071f26)) (q (w 0x147c3668fd1194d 0x23ac55d81c110d6 0x381c7c987f50a32 0x23dc47089ab0e0e) (w 0x2be2e48585015e 0x147c3598499159d 0x26ae0fe80068a33 0x3de0ea81cf01ed))) (q (q (w 0x75628f87091f69 0x49c36987271d7d 0x3e9c7534a338a56 0x2a4c70a8035126a) (w 0xd7c1b088a1160e 0xbd41ce81271466 0x88c0ea896f0a56 0x75628f8585095e)) (q (w 0x20e41c782b91ccd 0xd5c1b088a1038a 0x147c770896f1466 0x1a7444181d50672) (w 0x3c405782f501d2 0x7562e480ed01e6 0x20446c388f319c9 0x1b3434686b3095a))))) (q (q (q (q (w 0x22f47be8a151e62 0x1c1c34e88830a3e 0x172407480f103aa 0x32747d087f483ab) (w 0x144c38484d311ce 0x329e6db87f49467 0x7dc24d8a430fe5 0x2a4c2b689f7076a)) (q (w 0x1a9c473892d0b42 0x3abc3fa43b59b2e 0x13ec32f84b49487 0x2aec52186a7076a) (w 0x3a447a8a3311d6 0x1c1c7d043b5824e 0x32747c3465f8a26 0x197c4754a338b0a))) (q (q (w 0x197451987f51d5e 0x3e8c47543b5876a 0xce47c987f51c06 0xbd40ea88f7076a) (w 0x2be2e48585015e 0x7562ed82c319d9 0xeb2161cfc1015d 0x1c5c3c387510176)) (q (w 0xfdc1e384250e26 0x1942e28ac11796 0x2ee3df878d0eaa 0xc7c1dac51f0529) (w 0x1c0c48288770cbf 0x55c7dc875189aa 0xc7c14a415781e2 0x1efc1fb84fb0e06)))) (q (q (q (w 0xe7405d88c49467 0x24f205dc5851466 0x243441b8a33863e 0x2ee38181c50176) (w 0x2ec480865f10e5 0x3cc078875102ae 0x2ee38184d901da 0x55e28f8efd1b1d)) (q (w 0x174c18f8ef110da 0x2bc38180bb18b2 0x2ee16185c901e2 0x38cc4ea8f851361) (w 0x22b443b88970332 0x3df4366868d095a 0x49c07486bf13a6 0x2ec07888770a3e))) (q (q (w 0x2bc26a85c9015e 0x25dc56a82308587 0x1ed4393877f06b6 0x2b041e384b50e32) (w 0xe7409387550f1a 0x1942e2852b05ea 0x21f4295812714aa 0x1944758465f90d2)) (q (w 0x12b466b8d4d1f9e 0x147c366868d0d66 0x3cc07880e90cbe 0x3b63818fc101da) (w 0x3e1471989d5113d 0x3df40e288370376 0x1c0c07688811b72 0x3532076c0f101d2)))))))) (q (q (q (q (q (q (q (w 0x38cc4ea83850546 0x7144158f8519ae 0x147c7be86cd0d6a 0x3b438184d910e6) (w 0x2bc36980e90586 0x2ec17a85c901e2 0x1a1c2258fcc8177 0x22f415d86cd1952)) (q (w 0x147c79a864510ce 0x13542e9870110ee 0x1c040ab40ed89b2 0x3b44338fd301e7) (w 0x3c405780e90176 0x2c244ea40bb8b92 0x171433f40ed870e 0xb0e1b88f8482af))) (q (q (w 0x223441287031cce 0x21ac28f81bb038a 0x197e07484d511d6 0x197a3a8cfb90f7d) (w 0x172426a88eb0382 0x3da057c0bb015e 0x268a05dc2f5073a 0x3e7a07bc0af0d3a)) (q (w 0x49c57d465f895e 0x3dc6a38fc890fb 0x3e0c24840f78b92 0x17341818eb0915b) (w 0x66466b86b3087a 0x279c7be86cd1e62 0x3a407b851f0d7e 0x2bc2e480f1110e)))) (q (q (q (w 0x2bc4b9888701e6 0x172407b84d501e2 0xc0e0dd886481e7 0x290e32685551c01) (w 0x28fc0788fc313c9 0x21da51fca430de2 0x3cc51f8d470606 0x3dc2e480f109aa)) (q (w 0x23ec5268cac81e7 0x390207bc0f3015e 0x351c43543038a36 0x3cc05788fb01ee) (w 0x3de0dd88ea815f 0x12d2181c50b0605 0x18543c84a3f8a66 0x2b54235866d0cd6))) (q (q (w 0x4b425a46158f3a 0x2bc3d9412d8e32 0x1c0c18f8f748f67 0x2bc3d984d510a6) (w 0x335c2e68edc9487 0x2aee381851f0d9a 0x1b7456ac35b0c29 0x1a8c42a8f3d1c1a)) (q (w 0x61c1fb87c50fd6 0x171429588590392 0x2bee07a81c90e32 0x2bec09881fd14b1) (w 0x111c66a8abb107e 0x217429589b71396 0x2aee07484d510a6 0x335c3058f3d0cc9))))) (q (q (q (q (w 0x13ec0c3883f1efa 0x2aec3df87e507ee 0x3f0442285c50e06 0x1354429846f10c6) (w 0x290c424885d01d2 0x1ecc05788470b92 0x2bc3d986a513be 0x17244338a6c8b93)) (q (w 0x172605787b3108e 0x27a22eec6f70bb9 0x11bc4f285dd09f6 0x13544298f7310ba) (w 0x1ecc2e484d9109e 0x174c44445dd815e 0x17762e487b30bba 0x1ece2ee84d71f35))) (q (q (w 0x4de19081371ce1 0x3512444c4d70bb9 0x222447549e9855e 0x29406647b38f66) (w 0x273609789cc9113 0x1a7449a4a4386c2 0x2bee0988c1c9577 0x23aa60ec3311d19)) (q (w 0x3a45174c599f36 0x327611d8804945f 0x1b4435a86211e55 0x13743d94ca98d9a) (w 0x32a445047b38bba 0x328431189c899af 0x31c2672c5551d4a 0x1ac44f28b630a16)))) (q (q (q (w 0xcc41c84d4599c2 0x116c2ab4d8f859a 0x1e326dcc1ad0352 0x18c23883ef0282) (w 0x290a701c3c50b6a 0x298c0d84e078a56 0x298e0558faf0352 0x2794285836911f9)) (q (w 0x12bc2ae8c470c42 0x397634d89749c2b 0xe42738c69b1131 0x221a746c2cd064e) (w 0x3afe47d823f036e 0xdd46d4869b1a89 0x146c5d08cca9a8b 0xdd46a289e50a16))) (q (q (w 0xc9c0ed82ea9a8b 0xca40e288629da7 0x3b766528391107a 0x7a4255c4ab0b01) (w 0x1a2c3478edd13aa 0x186450a8b631e66 0x3b7647d869b12fe 0x3c044ea868f1da5)) (q (w 0x3b4e16683271d1a 0x3b72778c3291789 0x3a6c4414edd9a8a 0x20e4030894c9dfb) (w 0x96412d83849e03 0x3cae24c86969e2f 0x18861b486211971 0x3cf643481c11089)))))) (q (q (q (q (q (w 0x3dce43281c11081 0x3dfe43d81c110ad 0x21cc7c1c1c1109d 0x4bc7bf89b91f0f) (w 0x21b279ecf3d1ee6 0x3cf679e888f036e 0x1f527c9c31f1a0d 0x326c47e47d58666)) (q (w 0x23f6358855d095e 0x9fc13c80cf103d 0x326e6a383691972 0x12bc2ac845b089a) (w 0x23f435886cd0a16 0x6d46cc4f9b8aba 0x113c64d4f9f9cda 0x3e7c4484c9b88ba))) (q (q (w 0x3e7e009800d0022 0x3e7c7cd8c9b1c01 0x2e5c35886cd0a16 0x23f66a384dd11fa) (w 0x326e09781271081 0xdee1bd838105c1 0x3f4a700c1c11b31 0x351c7cdca6d0382)) (q (w 0x45c2564f9f89ba 0x4c0068011074a 0xb8208bc6231f9e 0x37634b84ad01ba) (w 0x351c4e481171f3d 0x36d42a68ba109ba 0x38047e149c986ea 0x13746a389c90a36)))) (q (q (q (w 0xdd46da854d1742 0x27245cb8e409393 0xdd46da8ba10a9a 0x36d6703889a9393) (w 0x3772058c0b10351 0x3776184830b03ee 0x29b435181bb1131 0x381e11d8e269c03)) (q (w 0x136418f88671e79 0x38046c18d3f0a3e 0x219e26e84af1be2 0x21e2700c6a312e9) (w 0x147c6544f3d8382 0x2d8a7cdcf9b1f3f 0x177c252857b0d16 0x219a7d0cd830c32))) (q (q (w 0x219e7d084dd1f36 0x3e6e45281bb10c5 0x341474986b31f9d 0x3f3c3598d049d27) (w 0x353469a8643094a 0x3d0c58f4d058c32 0x7fc5004f43824e 0x21127d1c3c51f43)) (q (w 0xd5c17d4fb589ba 0x2f365e686ca9f93 0xcac69f832b1789 0xbcc3478bcc9f9b) (w 0x146c2538db3179b 0x12b27e8c32b17a6 0x169a7e9c58114de 0x2f0c0f845a783fe))))) (q (q (q (q (w 0x3f6e16a8bf70626 0x225c41789d51949 0x26d27f0c1b5037e 0x7a47f049b5821a) (w 0x1a3c4da88530956 0x21dc5b18a150d16 0x22427f0c619047e 0x4400680131952)) (q (w 0x36a61ba8da89fc7 0x3f96285851b1c45 0x3a7c7318d7504c9 0x178c30c868b0d6a) (w 0x23fe29b88fe9aeb 0x2b5a6bacd751d25 0x3b9c5d086bf1fca 0x7fc3944ad792e6))) (q (q (w 0x7fc1e287289cc7 0x3fa634d89789fcf 0x3fae28986b31bc5 0x3fac665862316b5) (w 0x6bc07081789997 0x2d943944feb8362 0x31725b2c4af03fe 0x144c366868d1b4a)) (q (w 0x8641ee859e9b4b 0xc4c7034fed8ca2 0x3fb44c18b65121a 0x369408a81010826) (w 0x134c1328d0b1f3a 0x3cc4312868f0d6a 0x236442e8b5b0d9a 0x3d82703c51309ae)))) (q (q (q (w 0x1a3c1754f619b3e 0x3fbe19386cd03c6 0x16627f8cfe71299 0xa127f9c3951af2) (w 0x147c43b4ff58626 0x252c2d789449fef 0xc6c6274ff99d9a 0x3fee2da8fe6989f)) (q (w 0x38527fec0470361 0x3afc4524e159a8a 0x20fa75fc65d1dba 0x21b276ec1bb036e) (w 0x400639d8fff8382 0x3bc4801c1c110a9 0x2594476823f10f2 0x3852778c69d0d36))) (q (q (w 0x7044324e158cba 0x3b7676e8f72a00b 0x3dce4238f9f166d 0x7044228dd11a3d) (w 0x3bc430c8f7d10d2 0x1a7470a88faa00f 0xb8c70a8ebea013 0x3ccc3424ebfa012)) (q (w 0x118430c86d70c62 0x1f1c50a84fb0ac2 0x1a9c3fa87ff1396 0x1a0a75fcebf0a56) (w 0x3ccc5b08f2d0c86 0x2854285851b1e1e 0x401c75f85a10b8e 0x31625b0cef10c32))))))) (q (q (q (q (q (q (w 0x2d8477886a51fc2 0x221c7798c8096c3 0x3b7446b81c1038a 0x147c35f8bc50652) (w 0x139a619cc33125a 0x3174256827d0766 0x102c2ab81ae8767 0x994315881f052e)) (q (w 0x5e471b83951f0a 0x1b6c1ab83b30202 0x26d435387f51396 0x1ad4359892d047e) (w 0x1b44366868d0d1e 0x1b4c5c086a5095e 0x31665b08c330a56 0x206a75fce370c55))) (q (q (w 0x3bce41f8ef18386 0x3bcc0e081c51901 0x320454b8bf89903 0x1fd44e58bc50652) (w 0x316428f892d0d4e 0x30cc2958b810d7e 0x286c5894a9796c2 0x27945d08f769627)) (q (w 0x3b725fcc8df1dce 0x30ce0db889309b6 0x155479284db1b31 0x148c2b0846f1866) (w 0x1bb2619c1c109f6 0x30cc77383951a92 0x147c50286230c16 0x281635886cd0a16)))) (q (q (q (w 0x3f0c619cee71741 0x1ac4366851f140a 0x12bc6a28bd0940b 0x1fac5024bd1952e) (w 0x1a9c3ff87fd0f8e 0x2a5c5fc8bd10b86 0x2f462378b72940b 0x221c0e08dd111ad)) (q (w 0x1a7435f88fb047e 0xc741cb4a05940a 0x2ebe09d8bae97f3 0x139a62cc4db1a15) (w 0x86c1844d458d4a 0x1a746e888f49a93 0x147c1618eb09e4b 0x227c44088370587))) (q (q (w 0x21740dd81c1038a 0xaa461c4f259e4a 0x182c33686db1f87 0x11bc1fb84fb0da2) (w 0x283c5b44fe18a56 0x278a507ca191186 0x1fac7f089290652 0x1ffc3fe89cb0f8e)) (q (w 0x283c2e186a70fea 0x208a494c52b0d3a 0x71444588690586 0xb0e42281bb0382) (w 0xd5c0e28f851065 0x283e59186db10ae 0x283c28f84931efd 0x14ac4e586d30b92))))) (q (q (q (q (w 0x401e7f6801096d3 0x454318859f0746 0xecc36b8ab30202 0x188c34686b31352) (w 0x1b347988a0f0c4a 0x14ac35284af0da2 0x1a9c3fa8b691396 0x3c9449482c30b86)) (q (w 0xece54b8a0516c2 0x101401180511dbd 0x173c1e781cd03d2 0x36641d880ad1f5a) (w 0x124c7bf8eaf109e 0xc4c8008a0f8a56 0x158476e8b4d08c2 0x13ec285851b1902))) (q (q (w 0x3f845b4823f0766 0x1d744e587c70fd6 0x20043fa87ff0ffa 0x24a416185c30d4e) (w 0x2a5c5b086bf1e4a 0x3ca2161ca050a56 0x136c4a843b383fe 0x34e47f68e569253)) (q (w 0x1b3465f89a90d66 0x4342564a058ada 0x2da6161867c952f 0x320643b823f1f65) (w 0x2b5e1618ad716d1 0x4341948bcd1369 0x1ff43f58b8e979b 0x1fb47f686a712ce)))) (q (q (q (w 0x40408a89a91c46 0x182c31286230d66 0x1b443668f31197e 0xece31983b29dbb) (w 0x49c17e8e3f0971 0x1b546db4e3f8ada 0x182c33386311c7e 0x1fd44db88010efe)) (q (w 0x259c35387fd0fd6 0x20ba333c1270766 0x99402f83950572 0x7340f4823113aa) (w 0x1b2c34786b50956 0xecc4b3856d0cce 0x1d740938b4b112e 0x1a9c3fa89b71002))) (q (q (w 0x17e76e8dd110a6 0x17c48283131ef5 0x17e4758dd110a6 0x1dfc0938fc90729) (w 0x374442986a71002 0xc4c0f48eda8ccf 0xaa4333890519fe 0x2da434e88eb00be)) (q (w 0x2d844b68f57119e 0xb0c64082c315ae 0x12b426d843680bf 0x2fc40cc8dab0d1a) (w 0x36aa161c51f020e 0x6645f88bbf159a 0x4a409644378226 0x33a40cc4129896a)))))) (q (q (q (q (q (w 0x1ee4283412d9876 0x1574352865e8a0f 0x199e383805e8cbf 0x2b367f487b98aba) (w 0x2b5e18582db1aa5 0x238418e8b6986da 0x354a640c825111a 0x4ec56b4ce984b6)) (q (w 0x349271fc31d06da 0x136c6a985fb06ae 0x23b44ba83291676 0x38fc483869d0926) (w 0x20c444c86f712fe 0x70c0db8acd0d36 0x1fd42ae805f0d4a 0x20c63dc8b810d4e))) (q (q (w 0x25fa566c06702c9 0x3496295869b0dee 0x20c62ae805f1062 0x38fe02e83ab1795) (w 0x21e25f8cbf11b55 0x147c5f842c38586 0x20c434d82c297e3 0xe439042c38f72)) (q (w 0x33541cf88010efe 0x158201cc7f5136e 0x400a1cfc46d0a06 0x147c21b446d8d36) (w 0x17242498974886f 0x21e437b843712fe 0x1a9c3fa869b12f2 0x1ee4161846d1702)))) (q (q (q (w 0x17c692855d00be 0x317c4cb42c38aba 0x1b5c147863c88db 0x1ee626d894a8c7b) (w 0x12cc25a80370795 0xfa402e83ac806f 0x1f621e5c46f157e 0xf14601863f04aa)) (q (w 0x1d7c3c387df0796 0x11bc70486010e6a 0x18fe37b892884ab 0x1ffc5578d7104a9) (w 0x95635387fd0fd6 0x239a3efc329056d 0x21cc3ef88318d3a 0x3264480492989b6))) (q (q (w 0x251442785dd024e 0xb5c6a9499790e6 0x230c50c89b51703 0x1a9c34e80c506ae) (w 0x2da262fc1c31046 0x81462f88c513f2 0x12cc25a83c70232 0x208c44586370ea6)) (q (w 0x70c0db8e090eca 0x15bc35f839f09fe 0x1ff43f589b70586 0x111c46a81550392) (w 0x1f1c1fb846f0fea 0x237c1fe86a70ffe 0x1bdc587870711b2 0x816257855d00be))))) (q (q (q (q (w 0x81443487df1a3d 0xdb46748804840b 0xd5c5c04753863a 0x23d436d89b50652) (w 0x272c0e188370d3a 0x1afc63086a70fea 0x1f7c7ce48d58e0e 0x235638388d51102)) (q (w 0xe7c27f8e3904a9 0x11bc2b087f5136e 0x2c3e35387ff0f8e 0x2c3c44387df1f2d) (w 0x30da3efc56f0d7e 0x1745e58d9b05ee 0x12d4204877f0072 0x1d743ff8aaf088e))) (q (q (w 0x1a9c3fa89b71002 0x5941948c808073 0x2c3c0868c80961f 0xeb45e580510d3a) (w 0x46401c81330006 0x1cf41e583c7096a 0x13fc39a87610f0e 0x26dc1cf81c3036e)) (q (w 0x11b40aa81c9155e 0x11bc2b089cb0dee 0x1fd422387ff0f8e 0xab411740398d4e) (w 0xf2e38b872500ba 0xf2c3a589e9038d 0x72466a82f706b6 0x14458743cb833a)))) (q (q (q (w 0xeb434e8bcb1416 0x1e2439c81330006 0x5540e3874b0e92 0x17e2001c19d0232) (w 0x7342c085830ada 0x19b411883a90c16 0xf9c157806316fa 0x1d741e580c48267)) (q (w 0x1c5e3fa89b71002 0x4a61ae81290c29 0x26541728a0b161d 0x71c06b874b0e4a) (w 0x14402e87170252 0x18dc1568227044a 0x1094332866d1796 0x200439685070852))) (q (q (w 0x46425983c70392 0x11bc2b08447096a 0x55437b846d0f8e 0x1ffc55787fd0fd6) (w 0x1fd44db86bf1396 0xf2c00140d78d4e 0x101c5ed8e0d051e 0x12d41e3813301ae)) (q (w 0x11bc3ef80390966 0x15bc352846d11aa 0x26dc400875d0586 0x1ffc55787f51396) (w 0x55435387fd0fd6 0x17c38386f7040a 0xd5c6a940038aba 0xca416b803985f6))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc34e88fb136a 0x1d4a06bc6a71002 0x262406b89130276 0x1a9c3fa89b7096e) (w 0x1f8c2c58c0281af 0x2c4a094c1c91b36 0x19b411281290d3a 0x2afc1f48055084e)) (q (w 0x1d743bf80d70962 0x9542578df11002 0x15bc29585290a4a 0x1ff43f581550d7e) (w 0x1fd452487ff155e 0x3184099883d0d4e 0x1c1c001852b0abe 0x17c35286bf0dee))) (q (q (w 0x20043ae82c30aba 0x1ff43f587ff155e 0xe32f82050d4e 0x1ee202ac70711b1) (w 0xc2ae805f0e0e 0x121423d8c1e81af 0x13fc60d80368253 0xe7c3fa89cb136e)) (q (w 0x71e35387ff0f8e 0x13b41ab81671b71 0x119c01b84e917b6 0x11b42ae84af0ac2) (w 0x124c0e384b50232 0x6dc4db87f91126 0x1fd44e586f708da 0x1a9c3ff87c7073e)))) (q (q (q (w 0x71e34e88ee806f 0x35c31f84db006d 0xde2ae805f0006 0xc01b852b0c7d) (w 0xc494855d00be 0x35e2958492806f 0xe3c0358ebd1111 0x72608082e90fc2)) (q (w 0x3bcc507847b1b31 0x1b1c68e4205909e 0x182c0e48991040a 0x2a3c17180a113aa) (w 0x17740f681e90af6 0x215c2b68fad0b9e 0x218c42083b101ae 0x3bcc42e8845109e))) (q (q (w 0x1bdc0be81c1036e 0x265c25a41c98e0e 0x25444a5852b01ae 0x17c38386f7136e) (w 0x4647d742058aba 0xdc415c84b50022 0x147c2568e670932 0x8940898f9c844b)) (q (w 0x2c1c29087bd00d6 0x147c44f88371f4e 0x220429581bb038a 0x1c1c35f8c6110ba) (w 0x89e1d8855d00be 0x1ac11281131f2d 0x3e9c58385210f6e 0x71428f88a5107a))))) (q (q (q (q (w 0x1bdc43188870376 0x8961d8855d00be 0x215c689819d0969 0x20fc4248c990b92) (w 0x35220cec1bb1486 0x21b466282e705d2 0x7a47578e8113aa 0x124c7bf8fad0bba)) (q (w 0x1bdc0ce883f10ca 0x3c2212ac9b71396 0x44c3f08e7907ae 0x173c2ee81ed03d2) (w 0x215c583856d1f5a 0x17240e3428f9082 0x1f5c784890886bb 0x49c43e83c11cf2))) (q (q (w 0x12cc312857503da 0x126c6d582f1096a 0x12b4348868d0d2a 0xa3c1ae81131932) (w 0x6741d8825501ae 0x7241028227044a 0x1d743fe87eb0006 0x17c37b82c31002)) (q (w 0x26dc4e580370aba 0x15ea0cec6a70fea 0x35c7bf856d0b9e 0x8940ce851f0d8e) (w 0x72410282270762 0x1d743fe87eb0006 0xdc2ae805f1002 0xb0c35387f5136e)))) (q (q (q (w 0xae42e7865481af 0xf440688405173e 0x307c3db80ad00d6 0x2c1c09485211f4e) (w 0x71428f8519107a 0x14ac6f88863110e 0x8141d880d70a46 0x12bc37b87070392)) (q (w 0x1fd4161855d00be 0x1ff43f588010eba 0xe01b80030d4e 0x39e424c90070749) (w 0x1b1c5838113095a 0x2bdc7858f111ea6 0x7040dd857b151e 0xec478c856d0bba))) (q (q (w 0x3d546858c591e3e 0x16842ae805f0e0e 0x27da001c2c30006 0x223201bc69705ce) (w 0x91449640d78396 0x376a0cec0030aba 0x1a7406b41c98e0e 0xc0ce8a390e0e)) (q (w 0x174472d40d7836e 0x1ec47d83fd11de 0x22344128e550596 0x1574122869d11ea) (w 0x70c0db819d0006 0x26dc6fb40d781ae 0x2c1c1fd87f28397 0x223460e851f1d06)))))) (q (q (q (q (q (w 0x28645058d8b10d6 0x35c0e582230d3a 0xc35387f5033a 0x29dc1e289828397) (w 0x238443f88ee840b 0x269c34e8223146a 0x1a9c3fa89b7095e 0x6740018a3907ce)) (q (w 0x1e6410242258396 0x1fd44db8003121a 0x8940e5819d0d4e 0xff43cc887a840b) (w 0x89643683bf110e 0x54a113ce6b1225 0x5940a9c21301c2 0x242403d85d10b3a))) (q (q (w 0x8ec1c74255904e 0x363441982cb0126 0x9560cd81bd04aa 0x4f66c6813d1135) (w 0x24242e886070b39 0x18c412a813d111e 0x6640c982270dae 0x29dc1e083c51a8e)) (q (w 0x158427d8225020e 0x12bc4fc820508de 0x35c0ce89cb0446 0x26dc3ff87c70396) (w 0x35e00186a70fea 0x30da09ec69d13c5 0x4f20e5c38f06ae 0x35c001855d048a)))) (q (q (q (w 0x4f600b87f281af 0x174403d82cb1cb5 0x89612288e6840b 0x23ea0acc12b02b1) (w 0x1822113c2451caa 0xeb212ac5ff0c02 0x6e1f783e90036 0x89a147ccf90d4d)) (q (w 0x14ac001855d0d3a 0x351c43240d781ae 0x2072113c8410382 0x1bdc6a383950596) (w 0x6ec0e2822706ea 0xc35f88d70382 0x3b4a113c6d301ae 0xb2c0e542c38e0e))) (q (q (w 0x3e7c62d8ef28397 0x3bca173c7070bde 0x211c50182b70396 0x88c35387f50d3a) (w 0x89c431852b0006 0x44c4d641cb81ae 0xd76452888711f6 0xe7e3538e750fe9)) (q (w 0x10c445643bf8396 0x34406587070252 0x30b405281f71f0a 0x1edc17e835700d2) (w 0x14641658fa71b62 0x221c41e851f160e 0xefc291852b1be2 0x71435388010efe))))) (q (q (q (q (w 0x12bc0e581270382 0x4a611380030aba 0x1012113c69b10a9 0xada1dfc5e90762) (w 0x1c1c74643cb862a 0x17a453443fb98f6 0x119e0a18f5a880f 0x17743fa84931211)) (q (w 0x3b641938c570d4e 0x14ac61689d5071e 0x2c1c16589130fae 0x209c28f8d471f4e) (w 0xc35f886d111e 0x6ec0e0812901ae 0x209206bc1cb038a 0xc6c34e888d15d2))) (q (q (w 0x72c0e281bb0006 0x1074662412981ae 0x4a41e58d6b10ca 0x72c0e081bb01ae) (w 0x16c450440d78006 0x72e34e8f5e8253 0x21521e5c6f31c29 0x2dbc7a3441d848a)) (q (w 0x88c501841d03c6 0x14ac5218f20883b 0x25fc236c2c30e0e 0xec423689508963) (w 0xc25881e31c8a 0x2402236c0d70b42 0x11b470b8c571e1e 0x161432e86bf0796)))) (q (q (q (w 0x11b606b85b10b4a 0x202112c225109d 0xb0c6da4081821a 0xcb404044b19312) (w 0xc9c5b784068103 0xcb64918f6103c6 0x1a747ac44b78802 0x16c441844e981ae)) (q (w 0x123440f451981ae 0xb9c38381c91efa 0x16840e3851909b6 0xc274861901ae) (w 0x14863838f7c8a33 0x14847bf452590e6 0x3df4246881c8a43 0x16c429287070392))) (q (q (w 0x5540e081c50a42 0xc27486190a32 0x12c20e4c0d70b42 0xc0e483cb08da) (w 0x21247be8ffe8393 0x242470b81290c32 0x35c35f81c918ae 0x38a441f41298cba)) (q (w 0xadc112808105ce 0xb8c20e8a030b76 0xe62040c2230aba 0x177416687070662) (w 0x4a400180d70102 0x72616188988103 0x2bc0dd8ebb0d36 0xc094808102aa))))))) (q (q (q (q (q (q (w 0xc19681ca8103 0x4a604080af81ae 0x1a6c43c8327056d 0x6742ee8a3b0382) (w 0x20406b819d8006 0x81444f41cb8252 0x8144494225906e 0x70c11285c11056)) (q (w 0x17044404205836e 0x54c128422590e6 0x1ec16581651cb6 0x64c6d58623013e) (w 0x147c08389c70332 0x136c1988205044a 0x15b47e285dd1d3e 0x12bc09481cb096e))) (q (q (w 0x20406b85a10006 0x24b2094ce7b0103 0x54e040800307f6 0x54c6a287071e1d) (w 0x4a62ae84af0252 0x54e4c485b112a1 0x72e47785b111cd 0x2f8a057c129015d)) (q (w 0x2ba102cf1306ca 0x67609480d7033a 0x1772161c3791d21 0xb9e7d684db03c6) (w 0x2b6c2ee82c31459 0x3a7c17383e10096 0x386c6c6856d08aa 0x20409480af033a)))) (q (q (q (w 0x12bc00180d70b42 0x20626b82268007 0x391a057c70716c2 0x3f8c72b853915c6) (w 0xd5c151868708fa 0xaec35988b7072a 0x1dfc79a85130d9a 0x144c05786a71002)) (q (w 0x2be62a870716c2 0x212442b85a710a9 0x19f206bc84f108a 0x67626981298006) (w 0x17da161c4d70251 0x4a435280af09a6 0x18643828b5a815f 0x2be33380af065b))) (q (q (w 0x3eca1b2c3c51591 0xcb449643cb8006 0x35f47ed432d8cce 0x2bc19685130e0a) (w 0x199c28989150cce 0xcb63868cbc815f 0x4047478d5f0fd9 0x394c1b68313022a)) (q (w 0x225c1e5832d120a 0xff431985230a6e 0xf14467805f190e 0x259c4b680031282) (w 0xcb60578d0b0006 0x23445268b7111bd 0x23646cb87f51492 0x11b63198586883b))))) (q (q (q (q (w 0x2d6a258ce071995 0x15ac23086650c16 0x12c431985fd0a46 0x3e5c35387fd0fd6) (w 0x71c2898d0b149a 0x1c2419680af125a 0x107446544b7865a 0x49c1d98950883b)) (q (w 0x10746008b651fce 0x27945e9831301ae 0x135c35387f51492 0x2bc685832d0a26) (w 0x222c1ab81ae81af 0x2c7405a86d90a46 0x34e44d4863307fa 0x232c46f8e57108a))) (q (q (w 0x3f0c36c40b58a26 0x10763988633171e 0xea42bf82e90529 0x3e2a274cf3106ca) (w 0x2e3c36c8ba506ae 0x107427489510c66 0x12c40808179016a 0x35c65f86230c4a)) (q (w 0x8fc35285f90d7e 0x182c35986b513ca 0x1fd44e589b716b6 0x1ff43f587ff155e) (w 0x144c6f184d70d4e 0x2bc685832d096e 0x46411d8c2e816b 0x3a458f815d1212)))) (q (q (q (w 0x19472e8cbf0c4a 0x2d4469894510ae 0x135c35388010e8a 0x144c0578d0b16b6) (w 0xcb438484b7065a 0x35e0908d58816b 0x2d400184d3119d 0x2d426d8852865b)) (q (w 0x11dc118441d8006 0x1f643af82710f52 0x2e3c3358423088a 0x1fac4db88010eba) (w 0x272c3198e0d0ffa 0xeca138c6a70fea 0x23ac2088905024e 0x1e4c13882a90d3a))) (q (q (w 0x24741f386bf190e 0x1fd44db800312d2 0x25b402f856f0d4e 0x10740948f550006) (w 0x2be19680af016a 0x218a138c5230925 0x134c057432d9436 0x134c4b340af816a)) (q (w 0x2be00180b5015e 0x25fa040c0810251 0x27940e489071192 0x1a7434d88ed07f6) (w 0x2d60948513015e 0xf147978b53120d 0x674001869b1286 0x2d44918081015e)))))) (q (q (q (q (q (w 0x2d608a87e08103 0x3ab20cec05b192d 0x72638285131aea 0x1a74429824511d5) (w 0x135c208c003015e 0x108e3848fee883b 0x1044289841d108e 0x104604080af0d3a)) (q (w 0x1ca46b281f71d0d 0x250440083c50e8a 0x2dbc07484070d4e 0xc9c67f8a0d1b42) (w 0x1a7447581e31166 0x78c7d944078006 0x25b44a083b11c8a 0xc20385ab0b62))) (q (q (w 0x108c74488e0880f 0x101c28983c516a6 0x108c7d2441d8d3a 0x101c289869d083a) (w 0x107605780810822 0x72420e84d31ec1 0x2bc0408411080e 0x71a0e4ce5d0103)) (q (w 0x259c0e485130846 0x20605780030102 0x27542298457035d 0x2be00481e719a6) (w 0xc4c0188d490fd9 0x33fc72982d506da 0x394c08082e3120a 0x7261578206838f)))) (q (q (q (w 0x167c22e8459035d 0xbec0bc81f706ae 0x1a4c16c82d705fa 0x166402683e0840f) (w 0x1c147c644078b2e 0x1a9c3fa8db706ae 0x89c28987051e6a 0x3002113c1290586)) (q (w 0x1c146be82271fb6 0x89e49681290a26 0x12b2208cfed1b31 0x9f4346862b0866) (w 0x1c2462e8de30da2 0x4a4496841d8a26 0x2c7c4a84445844e 0xcb6074832d1f96))) (q (q (w 0x2acc7f683711fe5 0x1142a281aa88ef 0x18a474c8d99060e 0x210423b89a91c6e) (w 0x3cc436889e50fc2 0xc1e6f186b30e12 0x102c6bc85eb0b31 0x36dc1ab83951d7e)) (q (w 0xcb45a58307024e 0x378c3688f3109ee 0x144c040870913ca 0x26dc400874505c6) (w 0xb0c35387f51396 0x40435285fb0252 0x11144968113022a 0x2e644d442c3844e))))) (q (q (q (q (w 0x2944f689a8860f 0x223c4138be508ee 0x1f5c0da8b67037e 0x1ad4189873b10da) (w 0x378c14286d11e62 0x1a942fd870913ca 0x111408081150226 0x24b428980810586)) (q (w 0x4a426982270252 0xb0e12f8f34844f 0x89c496828d0251 0xcb628986cc844f) (w 0x28ac4d444458e0a 0xcc2eb84450d16 0x1c142898d7d0586 0x1eca222c1290102))) (q (q (w 0x247a258c0810006 0x134c113880b088a 0x33f436741298252 0x26d4179868f0d2a) (w 0x1fb2113c4e70652 0x7a40f682651fda 0x26d417982d905ae 0x2f9a222c56d0652)) (q (w 0x2c2c0fe871915aa 0x384024815083fb 0x113c0d781b10b3e 0x2754011844d1976) (w 0xf741d044b7815a 0x160401782d9040e 0x12dc0f482810956 0x13b40fe44b78ada)))) (q (q (q (w 0x3bc075817f0552 0x5f40df882f096e 0x25b44b4891d095e 0x214c58f812709f6) (w 0x1b1c7fb8941088a 0x89c285851b1fca 0x111c3f58b4b112e 0x1dfc3a2875d136e)) (q (w 0x20043fa87fd0ff2 0x12bc7298c4b1b2e 0x171c09480810d4a 0x25041e58c87119e) (w 0xc02f870712da 0x1d1458f81c683fb 0x365c0da8801112e 0x434089885310ee))) (q (q (w 0x1c1c4b681fd01d2 0xf2c467805f0102 0x3eca0e3c0031282 0xc09480810802) (w 0x369425841c7838e 0x71c3848129038e 0x89e20887e083fb 0x28144008745163e)) (q (w 0x188c31282650d4e 0x1b4435a86b31a16 0x4543848de3122a 0x15b40fe80e90202) (w 0x71c25884d70a26 0xc1a1e5c0810252 0x2fdc1898d4b06d6 0x2c2183c8c505aa)))))))) (q (q (q (q (q (q (w 0xc4c44787d713aa 0x57477081190242 0x1894132822700ca 0x1ad435984f70c46) (w 0x1d142b68de30da2 0xc1c2e386a71002 0x454089870901d2 0x135c28981fd0202)) (q (w 0x20409481c70962 0x3fb44d440b18796 0x188c31287a51e5a 0x1b443598101022a) (w 0x2c43848de3197e 0x204094856d0962 0x2d0a058c1c70a26 0x108c258412183da))) (q (q (w 0x4a40e385130162 0x3be20e3c4db0163 0xe945b38e2307ae 0x20bc01b849b0932) (w 0x1a9c400875d0392 0x25b442986c70d8a 0xc02f88cf1eae 0x186454782e7039a)) (q (w 0x15b42e783b10af6 0x2c47d684b103da 0x134c0e381290102 0x13747b240038162) (w 0xc7b240378006 0x266c76883fc80bf 0x1afc4f8894d130a 0x29b2040c7030e0e)))) (q (q (q (w 0x296c70085b51fce 0x230a058c0371ede 0x23bc42388e71ff6 0x19ca058c0370162) (w 0x17d443381298c42 0x23f20e3c31f0d5e 0x20401b8fd91392 0x3bdc35741fd8006)) (q (w 0x25bc482836f063e 0x2c4001808103fa 0x89e0018f6283fb 0xb9e4868ec71225) (w 0x17d4173831f0d5d 0xc040822710ce 0xb9e7b481fd0162 0x219c18f85f50d5d))) (q (q (w 0xb9c4c289671212 0x2c4001808103fa 0x25040e3890083fb 0xc04081fd129a) (w 0x3dcc2fa41c78162 0x6ec77a888d0d5e 0x71c47b884711d6 0xc04080370162)) (q (w 0x2c638e876c806f 0x3d8a0e3cec710b9 0x7f601b800309aa 0x7f4173c4d511ed) (w 0x217a01bc003006e 0x3f3400180371ba2 0x70444141fd806e 0x8fc001896f060f))))) (q (q (q (q (w 0xdc7e681fd006e 0x2f3428d8bd283fb 0x70442f43cb8652 0x25bc44183cb0803) (w 0x7f47e8823f0006 0x2060018081006e 0x243a0fec1c110e5 0x135c42f8ff11fea)) (q (w 0x25ec46d89850b52 0xdc04085130006 0x100201bc08109aa 0xc11f88831ba2) (w 0x17e001896f00be 0x20600186bf13e1 0x335471f87210c1d 0x272c53c87eb0c62))) (q (q (w 0x1f0c3e28597136e 0xfdc22083dd0f7e 0x9f436784fb1942 0x24cc49a81f1006a) (w 0x236c4bd85bf131e 0x2ba1e5c52b0006 0x142c65088a102f2 0xf2c0048d691486)) (q (w 0x1a3c349869505b2 0x26d44878b3b05e6 0xc49d83291426 0x220c200852b05c6) (w 0x25bc4cd8081086e 0x89c47b40818006 0x253401b85fb0102 0x17c383805f0006)))) (q (q (q (w 0x20626e85dc80bf 0x202057c7011f9a 0x17c05787031fa2 0x2be26a805f806e) (w 0x38dc1ab885b1d31 0x11dc4dd89cb1352 0x6d458f88a10e7e 0x236c189890f024e)) (q (w 0x177411f888310be 0x2d6c00189a31e62 0x40408a89350dea 0x25342ee851301d2) (w 0x17ec02f841d0006 0xa1405780370bba 0x17c28980370bba 0x243a113c05f09ae))) (q (q (w 0xc4c66b89a31192 0x135c2ee82851e06 0x17c2898037044e 0x17c3848003015e) (w 0x22c02b8020815f 0x860eb83ab01ea 0x18ba02bc35b0db5 0x11bc12a408b8dfa)) (q (w 0x4545c441d79316 0x9f4337862a844f 0x2b7465c8b970aea 0x190c5d64255948e) (w 0x8ce11983908757 0x34121e5c31f17d5 0x132447444118e02 0x108e0fc8680883b)))))) (q (q (q (q (q (w 0x387a21bc4c912c1 0x134c4a744418b8a 0xb24132444592e2 0x165c026821c8593) (w 0x330c1f744478b32 0x12c634e88e888ef 0x257a25bc69d12bd 0x13a6474869d09aa)) (q (w 0x13de28b83131789 0x13dc2ee84d3006d 0x7a411d8392806f 0xcb227bcbf70626) (w 0xaa46ab432d8e12 0x8ec7c283951072 0x26144d1894d1336 0x135448a862510be))) (q (q (w 0xc28984d30da2 0x1c2427b85dd0d62 0x1c2428b8037065a 0x3ccc38d82d2806f) (w 0x1c240f4823b0722 0xc4c61f8bf705aa 0xcb42898284865b 0x1a8c4aa42858626)) (q (w 0x13de262895e865b 0xdc14284c509d1 0x131473484b0850b 0x1354142803709ee) (w 0x135434d895e850b 0x1314142803712aa 0x34f40418250806f 0x12c622a8684850b)))) (q (q (q (w 0x23344af85bd12a9 0xde26b803689d3 0x1ca227bc5ad1551 0x5d2101c2030792) (w 0x97c16941758d6a 0x13465b43c984b6 0x2ddc57e404d9332 0x13f4204451783da)) (q (w 0x1f7475d87a08a33 0x16c42e387bd0f4e 0x1a9c6cb86990fe6 0x1a643d345218d3a) (w 0x14a623981328a4b 0x14e63b487db0c2d 0x38622afc5cd0afd 0x96410b88050546))) (q (q (w 0x16a616d82c68b4f 0x93c6d680771f8d 0x4de09b83210422 0x2332190c3271d69) (w 0xc47445c997be 0x17be35087f28bd7 0x195a2fec6a30fe5 0x186469546018de2)) (q (w 0x182630686648c0f 0x272c4e282611ab1 0x183e34e87f284c3 0x224230bc4c90f91) (w 0x1a6449a46218376 0x56c5b98c668c57 0x2c4158415b81d2 0xac61ad86d88163))))) (q (q (q (w 0x18fe0a6836d0621 0x18cc0fb859f0fb9 0x1f5c36c82ff0c62 0xe9c2618119029a) (w 0x366232ac3a50746 0x132440846578996 0x199e2f38ccc8cbf 0x1492337c4c51c45)) (q (w 0x704736815b0a3e 0x1034209841902ba 0x2abc23788010e8a 0x132c3f085210ffe) (w 0x1d32339c9350f4a 0x2c2c11682ad003e 0x19cc17b81230236 0x15bc1cd879f06b6))) (w 0x2f2c400875d0efe 0x14843ff8aaf00ca 0x24d426587e10f4a 0x737))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,16979533911),(2,101715094208552),(3,19949194611137382822494212),(5,963870386419851397),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940892388331790341),(13,812186592599971416576866459718),(14,59847953106113079178043527),(16,126034243265919892595023877),(17,62871669684270893469147278),(25,1040433780048076967),(27,16980385975),(28,11437819096395413905430),(38,1148550411634647175),(39,59848285192545700758487175),(42,1157564203730337832),(43,1720444882952609847),(47,9335079445170799050839),(64,1139547610426015831),(67,7379454324941129851014),(69,631425591254582289634528985260),(81,140754603188444),(87,1139536063473451095),(88,32038674262801896899411984),(90,6678405983749633261592),(91,69823804974946434722029711),(93,421967749017621098016838501415330152333316),(98,207262103035942),(107,1860034479557697561),(108,1878015339741216787),(110,619038332069011620116506788020),(114,5152356029419381379832756267360411),(118,62871190109450226908668046),(121,76473081297118850762317849),(123,1008905276067405849),(124,515044717905901143068024832132),(129,990878239953133701),(130,8412706189046654935193),(139,5132036482521614609736889760186520),(142,1540282755445891091),(144,1062975421308903557),(146,56826646987983072070380302455355416580),(148,1148557009912471736),(150,68916889186245737712951444),(153,33618195383758859511485768336414239308130097111057),(154,9150301217023463555192),(155,8560329682331811217561),(158,810728206268530693),(160,1860043277261791305),(169,9371981927318366920809),(171,99136086532888357612363801),(172,14647106643980540108804),(173,812155164623856634980152320021),(186,9334908288042517389459),(189,981886983952621719),(200,8117553768172308562060),(203,1121523314164293729),(206,99135754586070623149301765),(217,8191210140077751648279),(227,594257162724064806676216750104),(228,89464680084040120937947153),(229,8486403092796035375156),(234,9187518997881305768086),(235,13577884560991651110985),(236,8053768216),(245,8707908163811694452869),(254,900805693891215385),(257,3837386685925652897799),(258,8560118013149324820616),(259,421988520862419844761249509009149143736342),(266,140204444549301),(274,8855337961076086874140),(275,1031425481885761669),(281,9445588750834903343269),(284,125356406186036),(285,12819292332),(286,89464347903039054343864345),(287,140754468380829),(290,123157450399897),(298,9445881522749202423989),(299,1806001728584532012),(302,1148555360645005502),(304,8377090783557078043452415968731206),(305,1035941177416278183),(306,12483674284),(311,37480611392548597034950684),(312,1860109250174263399),(313,111225344837124888237309997),(322,4706014259679983407852216439144582),(323,1720444882952527919),(324,13208337187765825708079),(325,170427993677839),(326,139103321890985),(327,23690420328),(328,128452426897000134244352014),(330,140754468700344),(344,1720444884026351671),(345,33853833920188962826453008),(347,139100570427549),(350,8892267488468435869836),(353,1153060609002799291),(355,16174760113),(356,1085469776657367185),(371,123707138703412),(385,1139532215585505332),(387,1116978477548707865),(395,12987079838376689066064),(400,99517480640660),(406,125358687567925),(415,1878035133500973082),(418,140200014946454),(419,124258908332187),(420,124807321968794),(423,11363433064927097757716),(426,37480611392548597035008028),(428,144295676237479092629783422816950273032236),(430,9371707167054200291356),(434,812120101642940573180854870041),(436,17114325164),(444,140200551833772),(445,9408699764088759378066),(446,105015642783903),(447,1153061705090981983),(453,1157525721427812518),(461,185596552041515386486555706860173358377227974175285289),(462,1491011),(463,4464580491881843449881),(464,108311694327940),(465,109411205955716),(466,116008275722372),(467,124804368744580),(469,8892375605650516467910),(470,1459221259950268420),(473,38387564205356124442271766),(474,140754468405405),(479,8449545644995675234440),(484,1080966726785761424),(485,1121496924475875478),(486,12027736550504854511622),(489,4685968447312595968073),(490,170982581846078),(496,963883583378350214),(497,1035941177416278150),(498,77380661420840224095264902),(501,12101681149487780249668),(505,8117513258868225253510),(506,8707894637619850805385),(507,106390158108042179981795401),(509,1139543209158287529),(510,4685981958111276752969),(511,8191286701271551254663),(512,1116976278525452317),(513,8855486617253091852492),(515,71939646596776410226475208),(516,15053020595190753755202),(518,112709740839044),(520,9335174030110903541857),(521,113809252466820),(523,2150098843603716468584700197396484),(524,120406322233476),(525,103367843486942513972305945),(526,136901277958196),(529,2150098843603716459575852614696964),(533,129661279064764051601522700),(537,140754468577477),(539,138555176222806),(541,55616934143430056859566212),(544,111225344864155832655675433),(546,138546787385416),(547,71939646596776408078729384),(548,14130714927699797540944),(563,9371770235597569949822),(566,108203546837467972772749385),(571,6653180060362701513112376395882504),(585,1860056472676524126),(590,1139531116677685405),(591,968373436358566035),(597,71335072983983904251068580),(600,77380144848943670346965168),(603,136353803845685),(605,8486358058453056209064),(615,12987016787982040137801),(616,12618144960200965808201),(624,84120693375048),(628,9150611998933997396054),(630,15495837029652341907482),(635,99136086636478846428848196),(643,307041169708493860410606764060),(647,139104060399773),(651,8560320675683117465733),(652,1010196854899879905402200621122),(656,113647476310160123131535433),(658,1134987379439861881),(660,4103783616181501405210665080128691321323200529),(668,307042076882518952194490089516),(687,9187519006130528878756),(707,13208364209916567281737),(708,4685968447862754230310),(711,140204713058488),(712,139654687866976),(713,594278926303840326245927731336),(723,8560329682882506645654),(724,132503433535665),(731,136905372795064),(740,68916667739741308687400985),(750,1139537711398584407),(757,1139528365549494324),(759,810728206269186173),(760,12752191537),(766,810728206269186149),(768,77078356174462170967818414),(769,76169005104756330701701150),(770,100615985537171),(771,1139543212379906212),(772,500916415587240220985275169935878724730926),(774,309519165997544756919495245870),(775,810728206269186169),(777,7010605008561659625614),(778,4416048466056957611287766147088211074752135209),(779,1121476580557750358),(784,5829828726513952628761),(789,1116972980930379901),(790,1135039063399170220),(791,633901471333153050184327233708),(798,945896811412502722554310017087),(799,968374537145335967),(809,1148555357825917087),(810,520002968743257931949863352819783341842494),(811,981902930092851224),(812,1144046262788145326),(813,633902075796053850299794063534),(815,981902930092851320),(819,75264229214937625144623229),(823,981902930092851296),(826,140203907686577),(828,1148541612185559188),(830,125359358943328),(831,99135754491495030840434713),(840,124809335308436),(860,1148542163887808659),(862,1144052860663316666),(879,1157563659545428159),(905,1751936540138848260),(906,8191210140077953040531),(908,1787965337157812228),(911,1823994134176776196),(912,1842008532686258180),(913,7748447747163028619411),(915,188574767759422),(916,31435871731111196889497625),(917,136349642825752),(918,3547445),(919,1337629569448730662),(921,3514641),(922,14352044320389790793794),(923,139653278580857),(925,101716972716056),(929,3514649),(930,3547417),(935,631424986754742959874925387929),(936,1589840493960421398),(939,1148518521434742934),(940,3481897),(942,3547433),(945,1783483730447679532),(946,14942340130748496445506),(947,1819512527466643500),(949,3187055),(951,1148557009844371481),(954,104465954054289),(955,2548009),(956,1148554810352271544),(959,3547447),(960,3252551),(961,140200551743647),(965,136904230830152),(968,119688342123810798424244268),(970,139654687866966),(973,1148554810351878313),(974,14610298737421724516418),(976,756685010740740136),(977,1026900988382969956),(978,900800198816596040),(979,1134987379439861884),(981,138553766936629),(983,3449175),(987,1143994578694602878),(989,197366028484630),(990,1080944183911415920),(995,3514721),(996,963850593599782998),(998,1071983720075149383),(999,616563963369094323335022846103),(1000,3481959),(1002,140754200338601),(1003,819735405523927094),(1006,1035908187637710950),(1008,684627416702812184),(1011,3121521),(1012,1860034478551121945),(1013,3481969),(1014,1008886589873487968),(1017,810728206269186100),(1020,3449209),(1021,4169450589554852831249),(1025,657604719426961424),(1026,8523251547150365327510),(1028,981885336094474395),(1031,8560320698773063245988),(1032,1117012568181407864),(1039,86871888756833),(1040,13909313428480787251208),(1044,9150409303414520447096),(1050,71335183677961894102401192),(1057,140204713033911),(1061,138554573168781),(1062,238048428613654),(1079,70126147096801536703266948),(1080,210560637919254),(1092,7674561686727914750087),(1096,711649014467035166),(1102,119989097659022580941733892),(1107,1148554810352263394),(1108,1121500773102297223),(1109,10921089541962360733732),(1111,8560329705974398574767),(1112,999917328870719511),(1113,125906632220841),(1114,138003474841748),(1116,4685981958661636341798),(1117,140204712960173),(1118,139104395829405),(1119,140203907080337),(1120,1076477972109123718),(1123,69823915520293541906776200),(1124,69824827285535),(1131,83571340443672),(1138,1148541615004549255),(1145,990900230454149253),(1151,572004986129932319),(1157,9297834622371274080308),(1162,1139543212245655772),(1163,567037293304356864596162691204),(1165,9408668240540568223894),(1168,1139547611097530552),(1170,8560329705973257527431),(1171,138553766936697),(1173,16913301625),(1174,15302295673),(1175,8523224525002509721750),(1176,8412616116501197168692),(1178,1116972980930379896),(1180,279807093712985176152765308945),(1182,140749837885585),(1188,828762948696899734),(1197,10920940888539839766533),(1205,140749837885599),(1211,421971238626495623837783361260723659489286),(1216,9335083949869669654692),(1222,59847953106111429574983815),(1224,684628510845075480),(1226,1720444882952626235),(1228,1148550411634647238),(1235,1540287703718486089),(1237,1338775222962880103470760982626308),(1239,1720444882952577055),(1240,108313439240333),(1241,12618009843414641926169),(1242,12148162713),(1243,3383639),(1244,31133308234815862091358230),(1245,3383607),(1246,154485544902678),(1247,1720444883153903647),(1248,1396185707164590121),(1249,1071984270166614182),(1250,1720444884228038718),(1253,3383679),(1254,4685896380920115945503),(1255,1148557009912430812),(1256,8744567407048492089396),(1257,141303955292256),(1258,12819202207),(1259,136901277843508),(1260,98964100153396),(1261,10268639304),(1262,136899398795288),(1263,8053653528),(1264,616563963369094323334083297414),(1266,17114833116),(1267,141303955308668),(1269,194072325898302),(1271,1153061709118423199),(1272,141295700902008),(1273,31133566520765789206003734),(1274,9408668240540568117398),(1275,1031445275041407124),(1277,34155954870293305429254217),(1278,8560329705973257527465),(1279,101712878960664),(1280,391851654179504150),(1283,9445881522748464226476),(1285,84122639171612),(1286,12483698857),(1288,77380661294714143680905388),(1289,1116976830227611700),(1290,1153060609002873052),(1291,140754468831411),(1293,1143998427991883828),(1294,77380661380308926490812592),(1295,262470492037476332793191841836),(1296,7932928714643804070023),(1297,101167217746067),(1298,12349513875),(1299,109413554888838),(1300,1148557009375109289),(1301,8892375605650314879142),(1303,120960372482069),(1304,855785096552300691),(1305,140754199961745),(1307,105015844151461),(1310,887296548303675526),(1311,1540300897656692758),(1312,8781695141206178586793),(1314,1148557009912398008),(1315,1153058409375260853),(1316,3383655),(1317,7305586271207541497895),(1318,17114833121),(1319,89464975227449398050234376),(1320,70126220762169645747732615),(1321,1044934630963486856),(1322,227055460081686),(1323,125357748363336),(1324,227052842434582),(1326,125354527137816),(1327,138548666081304),(1328,12349464743),(1329,42207532655818064223487422192606650504),(1330,628941247698974383220349649038),(1331,13208440776058034642985),(1332,1044961022799585444),(1333,1017933926738911410),(1334,125354526547992),(1335,810742502202318997),(1336,210562785665046),(1337,210562785665094),(1338,76171182117838041390874820),(1340,3449161),(1341,257520848090887012944982867976),(1342,1153061709319880926),(1343,572008833883758630),(1344,1540300898059345990),(1345,1148548761762906291),(1346,900803498021822473),(1347,76171182117838041390874757),(1348,828762948898160788),(1349,70124486732194071404748933),(1350,1116994974048518160),(1351,9335097462319832735945),(1352,3514711),(1353,423386197419933718),(1354,990912325216346260),(1355,990907379897245849),(1356,115461677079162465094197310),(1357,140753663099063),(1358,139654889193525),(1359,140749837820071),(1360,140204578291884),(1361,139654687866952),(1362,1071983720075411495),(1363,136901412061238),(1365,136900472537128),(1366,8560320698774472663204),(1367,3514697),(1368,2292169806059954773563903186337800),(1369,17181302951),(1370,140754200363189),(1371,101167352160420),(1372,227059285286982),(1373,1116972980930379829),(1374,77682671415708311308050484),(1375,99136086609449551411879944),(1376,99136086609449551411879961),(1377,990894733030301836),(1378,1044961022798503973),(1379,99136086640987943144570948),(1381,21103786612797236257140692157595197488),(1382,6789090952341408063623),(1383,75566055071195379098968221),(1384,9408830389920510238877),(1385,136901480063109),(1387,855785096552300689),(1388,3481929),(1390,136901480063140),(1391,1121500773102297238),(1392,9335097462319832473764),(1394,9334809175310173798425),(1395,4685909874125201203225),(1397,257506036793989630105254789128),(1398,38387564223371075324862505),(1399,1148541614803255455),(1400,9408965508355296051359),(1401,7895855029175781105673),(1402,5152326322786561964697823422324872),(1404,1121513967375269942),(1405,1396163716931985415),(1406,1044961022799282309),(1407,1144000075715584025),(1408,1085493418036633764),(1409,101167352160404),(1410,138550679355445),(1411,120956950651027),(1412,7674638263315883761806),(1413,89464679944432381115809817),(1414,8892267487367984693388),(1416,137454121574547),(1418,824246153520529555),(1419,138555176681568),(1420,138555176222816),(1421,13614165527149926465544),(1423,84628017435285879810891796),(1424,99136086640974748803276808),(1425,1720444884228038750),(1426,2576145827361938038853907807453232),(1427,38387564232378274579873840),(1428,77380661420845722727334094),(1429,1121523316177813670),(1430,990887036314615953),(1431,77077544414117043620905126),(1432,9150553435095270719608),(1433,9445881510100389503144),(1434,8560320698774741164228),(1435,810733701343641625),(1436,99516809420948),(1437,1026923531727184040),(1438,1144046262788087982),(1439,990887036851560596),(1440,8781695141208258961583),(1442,1720444882482815007),(1443,140753663099039),(1444,101167217918105),(1445,1540300897387995167),(1446,140749837688977),(1447,1044962122310148135),(1448,8523251547150365376687),(1449,4464580488032411901977),(1450,207264250781718),(1451,1400679964231917606),(1452,9224227823600260079773),(1453,140754468831457),(1454,1148519072331612326),(1455,990894733030301844),(1457,1153060609606951141),(1459,1044962122310688903),(1461,1071983720276738214),(1462,1153061708313157822),(1463,124806919266468),(1466,99136086640974748669124625),(1468,9445881521095975510191),(1469,1085494519158849702),(1471,1153022671958982831),(1472,855785096418320529),(1473,8523224525002509566087),(1474,108202919607636519171989542),(1475,7674638255618496987271),(1476,8449437547608159715461),(1477,1076461478293684399),(1478,828762948898250902),(1480,8191183131675536384150),(1481,990882638268104837),(1482,9445881521099197128913),(1483,140204713124045),(1485,8855121781692070961176),(1486,99517748977817),(1488,1153061709319626942),(1489,792725353370058887),(1491,1153022671489171615),(1492,7932915186250788618268),(1493,8892375604550803497161),(1495,828762947891486873),(1496,140203907596460),(1497,1080973869852729385),(1498,140753663099053),(1499,1130533264211607716),(1500,9445881505701738938527),(1501,8486322015906839584791),(1502,7896021713497137275014),(1503,125355601207437),(1504,860283745827127432),(1505,101167217918085),(1507,8412706181899628028052),(1508,140204713058533),(1509,99136086640987943144554504),(1511,1080994217999442085),(1512,99139185734528572896911368),(1513,77380587534779237883355304),(1514,12483698833),(1515,14647012062339038109700),(1516,108203546837467972772487209),(1518,139104060407987),(1519,8412530502476195242009),(1520,9408654724793481027741),(1524,1396149973036507155),(1526,968375087236792479),(1527,118209782390943),(1528,9335178533160573182100),(1529,140753663090869),(1530,105011816611870),(1531,12282405028),(1532,1153025970493849753),(1533,124809201172684),(1534,8191322747111201710215),(1535,1153060609002873019),(1536,125356540370998),(1538,140204712845471),(1539,13208440776058102145062),(1540,140203907219615),(1541,13208337187766832390185),(1542,14093884489946423025695),(1543,9445881522745243009197),(1544,125358687854678),(1545,17114734776),(1546,1153061709319979213),(1547,9445881522749135503480),(1548,9150589481488032718968),(1551,1144034165945630846),(1552,7674750854955835465861),(1553,140204712902846),(1554,5030552625516973389041000359534712),(1555,140754602557599),(1556,100617462087839),(1557,6494033123002691993736),(1558,6383334645262242160775),(1559,104465887043734),(1560,140204713058495),(1561,1153061709319807183),(1562,1396149973036556313),(1564,17181311039),(1565,8412706204991721218205),(1566,9150553421901131186296),(1568,136354743689336),(1569,138555109965944),(1570,210015244132399),(1571,17114833132),(1572,1396185707433091110),(1573,12282405012),(1574,1148557009375576286),(1575,1153061704621752489),(1576,1148550411030290613),(1577,9298127387684947132540),(1581,9335137996364068413585),(1584,141295700902000),(1585,19932323944),(1586,9408924972110828986569),(1587,120960709066900),(1588,99135754491495030974652441),(1589,108312969494662),(1590,99135754568056224505602065),(1591,98967322140813),(1592,1026940575633997924),(1593,9297974246605583335548),(1594,3088713),(1595,990910128676315293),(1596,1396146123605008409),(1598,9372080983420290474079),(1599,8892262985418564313228),(1601,140204713058524),(1602,140203907596447),(1603,141304223744096),(1604,8892375605650314944687),(1605,981902380337037398),(1606,1153022122068934831),(1607,122060220711062),(1608,10921224649951181832200),(1609,1139540462862188716),(1610,9187505470039859232936),(1612,12282405021),(1613,711652309847171095),(1614,1040432681274671254),(1615,31435871654534059164729352),(1616,1139547059999326328),(1617,89464348038150891455676424),(1618,140753663148177),(1619,1697904892435685401),(1620,1153060609002799263),(1621,1400689309610598431),(1622,1008905276067389465),(1623,68916889267324277317238932),(1624,9408961006405741690977),(1625,3837386676580274069542),(1626,119688342092277903713206338),(1632,999917328870326343),(1633,999917328869679127),(1634,99515802632220),(1635,131404123218092),(1636,9445633786824666365968),(1638,1026900988382969981),(1639,102816485245076),(1640,1134987379439861861),(1641,70126220951332925597876358),(1642,1540282755446136851),(1644,1144052860663341242),(1645,139654889193573),(1646,990904628500660369),(1647,138553767673942),(1648,1153061709319905485),(1649,101167217918109),(1650,633902378470284653271908081784),(1651,6493970066010503446663),(1653,7895918079571503816727),(1654,1153058409375260841),(1655,11474343210751126437896),(1656,1144046262788169902),(1657,936845489248256133),(1658,828762948696924329),(1659,1148554809681158351),(1661,1148555360644874399),(1664,1035950524204638342),(1665,1139534413132374164),(1667,140204712591543),(1668,140203907670193),(1669,1080973873006977129),(1670,140204713033918),(1671,139104395657399),(1672,1585389670891225168),(1674,1396172513025007638),(1675,1139547611097137321),(1676,1139548160047939757),(1677,1139548159443607725),(1678,120960977502356),(1680,8892375604550803300525),(1681,9335183037310225391812),(1683,1153058409979633848),(1684,9187550532977523703905),(1686,1153058409979617464),(1687,1148554810352246968),(1688,6789108968389319204997),(1689,1062977070912282820),(1690,1121526065091354820),(1691,7464543298107294035887320063410245),(1693,9187519006128649724039),(1694,8560118009301034123397),(1695,1139547611097505976),(1696,136900472651816),(1697,12618036868861838041110),(1698,1008923977698181241),(1699,17114833053),(1702,1121527164602982497),(1703,1153058409308528824),(1704,1085497268072390852),(1705,104466088394897),(1706,74962182511230070920511590),(1709,9445881505702812721327),(1710,31435871731116695655464968),(1712,12618036865012607426579),(1713,1540278906014588953),(1714,10330568524683177787400),(1715,1126026915805282482),(1718,8117513249521168261254),(1719,8892253978219175354504),(1721,7748497031952146794148087038984244),(1723,9445881505701604614294),(1724,1144046262788145329),(1725,1085494517682479270),(1726,1153060609002799277),(1727,2576128490155799620174094440783916),(1728,887308094182588581),(1729,1139547611097506012),(1730,9445818456959444811921),(1731,1085494518957596873),(1732,8301967182757513912470),(1734,1040457421293019305),(1735,1153054008510062745),(1736,13909313446075121041416),(1737,9445881514501254799550),(1738,14161068164),(1739,206716307120201),(1740,981897982155882520),(1742,1040457421158686884),(1743,1080990362527146057),(1745,1116971880478941215),(1747,9445881514501254660255),(1748,1153061708514320543),(1749,139105000063133),(1751,54407786769205916978675764),(1752,1396163717401862169),(1753,136901345820820),(1757,8449626711987856973988),(1758,626467786025566774630070681732),(1759,1044961022799421573),(1760,1396185707164459033),(1761,8523395679382683246727),(1762,71637304344289428509073540),(1763,1540300898059345942),(1764,1855536379099578448),(1765,139654620758117),(1766,8191322758109539254407),(1767,101166882324639),(1769,27649843304),(1770,1396163716931960851),(1771,1153045214564843677),(1772,76471790025011701868167220),(1774,3854113441943198152676959230550089),(1775,138555109965948),(1776,1135026966690889852),(1777,139104999973084),(1778,1153061706366836926),(1779,2292184663457153209615223741530137),(1780,8523251547150365376681),(1781,6862968002277859770501),(1782,20871848040),(1783,140754602623135),(1784,1144031963700273247),(1785,1117018061712441476),(1786,1116979578671136865),(1788,138553498476640),(1789,138552827387990),(1790,69520245219352135872135336),(1791,140202833543327),(1793,31133418946813199529615377),(1794,9297875169613139968124),(1797,1720444884026662999),(1799,16710811672),(1800,136905304703000),(1801,614073876825560952273103782008),(1804,71939646596753318401589398),(1806,8412679160296561352741),(1808,14093884489946423287870),(1809,1008926177124515936),(1810,262470492037476332790507159556),(1811,77379738813395270127468712),(1813,136349643218968),(1814,69823804916390844010201257),(1815,4464607518978239553577),(1816,69825901027375),(1817,1067474069576982676),(1818,132506252140725),(1819,140753394712749),(1821,100617462030500),(1822,8560329705974398263431),(1824,981897982156111924),(1825,4624944052664238853412622015209497),(1828,963883583378350217),(1829,1153061708313157854),(1830,140754602598569),(1831,8892375604550803234985),(1832,1085493417432424617),(1833,1008905832266203190),(1835,981897982156013608),(1836,111225344864159681416372293),(1839,8781695141208057848015),(1840,1040457421158785193),(1841,31435871731111196889522201),(1842,783720903834050715),(1843,8117351106189076889745),(1844,125906363785385),(1846,981897982155915292),(1847,71637415024765417651994760),(1848,125354929758238),(1849,9298172442926566744188),(1850,1860038328989442073),(1851,139104932921525),(1853,139104395649177),(1854,140754200354985),(1855,8560329690579087990943),(1858,9335137992517187502287),(1861,1031434827734524040),(1863,8264965591174996852832),(1864,76775645023141754001875113),(1865,77380587593330983257620649),(1866,140753663148218),(1867,9150409306713055330424),(1869,1116979577060335645),(1870,1022421581367271574),(1872,9150598490336890331256),(1873,9150598493085333971064),(1874,9408956492908697215096),(1875,1116971880478941209),(1876,9150337241971252297848),(1877,38387564205347329960124424),(1879,15237582615368918556697),(1880,1153060608197492910),(1881,623994323909329235073576566948),(1882,828761848916811924),(1883,139104932921527),(1884,9408956494009484279928),(1887,9445813959957289730238),(1888,636378257774015576790543966358),(1889,9297983259302731743356),(1890,8117427667382742212756),(1891,4685981958111478079561),(1892,1144001175227211801),(1893,8560226109437797523465),(1894,1080990361453142057),(1895,7674777876553733906568),(1898,1148554809747890345),(1899,9445881522747994783951),(1905,963883583378350223),(1906,9187527987482803634230),(1907,140204712960191),(1908,9445881522749269909726),(1909,4848070369274782622717381442863238),(1910,235311528403038),(1911,140749300924575),(1912,684626314707312664),(1913,702645114417979416),(1914,136901613240372),(1917,1080995317645164711),(1918,1116979579476443233),(1919,9150666049822886010953),(1920,9150485859658302169097),(1921,1153061709319905511),(1922,837764099362381959),(1923,9445881522749135372408),(1925,8560320698774204096645),(1926,8560329705973257265287),(1929,8560127020898335375496),(1930,77077581330138582339649705),(1931,1144019320927789214),(1933,810734800855269401),(1934,7748727289405614060789395989651518),(1937,76775645027646455489609894),(1939,828762948696899750),(1940,4058752127205888016406),(1941,137454121869490),(1942,981897982156275784),(1944,140754468757724),(1945,1153060609002873009),(1946,1153060609002799278),(1947,8892407130847169839230),(1948,70125372315538792245166215),(1949,810742502202318983),(1950,1026906483659120665),(1951,111225640025578960065265737),(1952,1153060608197492909),(1953,314466089639674506419445637140),(1954,9408884439714383716527),(1956,1130507972356915350),(1957,633900261816956547207403921528),(1958,4685896380920115945497),(1959,3023159),(1960,8117454696127331991696),(1966,77077581330115492394139817),(1969,136354743648309),(1971,136902620217416),(1973,136901278040116),(1974,98964100350004),(1976,136905304703072),(1978,9445561728686241882136),(1979,1139532215585407016),(1980,1153061709319626935),(1982,140754468831389),(1983,1035913686403563617),(1984,6641535013599545688116),(1985,900803494867959837),(1986,1153060607593267345),(1987,900805697582407752),(1988,136352931709024),(1991,1116978477548118033),(1992,9408965504507206820030),(1993,140204713124023),(1994,1026900988382969909),(1995,139650057355385),(1996,1459221261091119108),(1997,1144001176972279905),(1999,1153060609002299549),(2000,3800421130838347161622),(2001,3800421132487614603286),(2003,120956816334981),(2004,8191286718314182787217),(2005,8301967182756440096913),(2006,127008962584740),(2007,62568921720526025079791752),(2008,1139536614974398628),(2010,136900472274968),(2011,628946084029563747881694118054),(2012,1860056471602651158),(2013,1116979577060335641),(2014,1116979577059778585),(2015,1116979579476443161),(2016,139104932913321),(2018,1044962122512277637),(2019,70126220757662196286144644),(2020,170437120548886),(2023,125908712800453),(2025,4787215711312213245700121644335272),(2026,7342659926432953974919),(2027,1117010368755073121),(2028,1117015866313211991),(2030,1008905283181117465),(2031,1747451636101980164),(2037,67103426624814251014062222),(2038,1040455772629491847),(2044,1080990367828746281),(2045,3800421132487614603289),(2046,8191250689517163823239),(2047,819740900598399001),(2050,711654509541310489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743080 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d408c8c2f0c1d 0x344426146738fae 0x22440ad814d09f6 0x1f5c339815d0376) (w 0xe941d1846f0736 0x20043a2806506ae 0x14843ff87c7155e 0x24d426587e10f4a)) (q (w 0x17342e887a10cde 0x106420985a10b9e 0xa7c32c439b881a 0x3e5214fc59b0b2e) (w 0xe9c1d1829f0736 0x19ce32e84130da6 0x176c3d084cd1c85 0x19cc3f98df3095e))) (q (q (w 0xe8c369829f0736 0x132c3f0865d074e 0xe6e20c8413081a 0xb5418482331c75) (w 0x7144014233864e 0xd8444884cd969a 0xd5c19382330fae 0x131471184cb0fc2)) (q (w 0x8ce20c840d0826 0x132c3f0832b0999 0x103420984c51c46 0x13361b088910832) (w 0x4643fa82710985 0x133449a83b30d4e 0x1e842d783a50746 0x9c61cd87dd0466)))) (q (q (q (w 0x1f5c16a83131c4d 0xe6c1ab823304e2 0x1f845f786208467 0x104c2628e230996) (w 0xeca138c419081a 0x2c8c3d085231162 0x1fd46a989cb064e 0x1a9c40186b50767)) (q (w 0x1a942d581c50e22 0x1b4c1d283a30cba 0x1f7426587e106ae 0x104c2628e230736) (w 0x1f5c1198419081a 0xe9c34b865f04e2 0x10642068413074a 0x1a9c1d988028467))) (q (q (w 0x132449a85ab038a 0x9c43eb823305ae 0x1f841ab83a50746 0x388c1cd87dd0996) (w 0x10642068413098a 0x1064209865f0c1e 0x20645914233881a 0x21c436d42718efe)) (q (w 0xe4c51b83988737 0x19542d08dec8767 0x18cc44887dd0b2e 0x1b6429185310c62) (w 0x8cc1d183a70db6 0x132449a84c51c46 0x8ce20c8413081a 0x16842d5829f0fb9))))) (q (q (q (q (w 0x104c1d183a70cba 0x133626489350da6 0x1a9c3fa89cb0465 0x8ce26684c9126a) (w 0x6ec4488c050a49 0x8cc3db84c9126a 0x103420c84130cae 0x1064209840d0cde)) (q (w 0x13362f28a748467 0x149649a80030a49 0x1a6440884cd1999 0x3cb41d083a70cba) (w 0x1afc20684130832 0xc26c8810899b 0x8cc64584cd0f4e 0x103420984191e5a))) (q (q (w 0x31c473087a0899b 0x16b42dc85c50fba 0x103420983a10832 0x29d46664531899a) (w 0x10341d083a70cba 0x16e63d386670f4e 0x52307c5e714e9 0xadc71180158382)) (q (w 0x1f8419785b909aa 0x1064206841309ba 0x70464c8e6c8b73 0x1e8c0578cd08cab) (w 0xe8c1d38cd30b9a 0x322c26685b907ce 0x106420684130466 0xc646718e6c8caf)))) (q (q (q (w 0x1f8432b81c105aa 0x104c26a8e2309ba 0x1f5a32bc419081a 0x1f741e28e630caa) (w 0x1f8426a8e230cae 0x104c1198c8b09ba 0x14c42668419081a 0x1602298c5b90f42)) (q (w 0x17ba2dcce33167e 0x14c42fe45ef8a62 0x103435f860f0f46 0x17f632e83a70742) (w 0x148c36684fb13f5 0x1edc35886f11652 0x197426a8e231d8e 0x322c29880810fba))) (q (q (w 0x106420684130466 0x17f62fe87a7099a 0x1f7414f85cd1f29 0xe9c32e87b71d8e) (w 0x322c29887f30746 0x104c26a8e230466 0x183e2668419081a 0x180412f8f9305c1)) (q (w 0x1734594855906f6 0x1ac43788dbd0d2e 0x183c2f787a7015e 0x197429885fd09aa) (w 0x322c1d283a1074e 0x106420684130466 0x14941bdc4cd07ce 0x104c20682331916)))))) (q (q (q (q (q (w 0xc4c5c442338832 0x1adc79544cd85aa 0x14c659a8a748a4b 0x10bc0f780270809) (w 0x17be53a857b04fa 0xc2fec69910c1 0xd140248b5c8c03 0x1f22307c2d50626)) (q (w 0x222232ac07100ce 0x174c343465780d6 0x7041ae465f8e16 0x1a4528435d8376) (w 0x13541ae89728ccf 0x19be4d184dd10c6 0xc64176811315fd 0xf14731891305aa))) (q (q (w 0x258c26a89730b6a 0x237c26c89510992 0x2bd45b380868ce7 0xb5c6948d530546) (w 0xbb4354870b0d26 0x20f41958b4d0226 0x13640e081c5110e 0x19cc4c484d512e6)) (q (w 0x13544b98ec910c6 0xf641d5467390c6 0x9d413e865a8757 0x3fec4a8468184b2) (w 0x137433786728d1b 0x2a72337c9a311f6 0x1a844f846738a3e 0x19ce33988868d8b)))) (q (q (q (w 0x15ea37accef05f9 0x2fd41c88e9d0d52 0x3e6c4898467063e 0x34d44c48ffb0376) (w 0x7cc0f7827504fa 0x25cc17180310952 0x2544264896309aa 0x1c1646f886309b2)) (q (w 0x1c3606984510195 0x34b238bc1c110c5 0x1c7618f871b8e16 0x17342b68f3714e9) (w 0x1c5c33947259a9a 0x2a1a339c4d512e6 0x119c38d8b7f0d52 0x2fd41e5831f1bfa))) (q (q (w 0x3fec0dd8f9b1226 0x1a5424c87251312 0x218c46f84ad0d22 0x13244b184d912a2) (w 0xf2c59f8d808797 0x186c2bd43cb92e6 0x20f2392c5df08cf 0x15ec30589391f4e)) (q (w 0x17144b981cd10de 0x1cc64a888df133e 0x6ec4898bf51c4d 0x1ab42e689891ff6) (w 0x1a5439287310d52 0xf2c1db84ad0d22 0x25444b9886311be 0x2f1c264896309b2))))) (q (q (q (q (w 0x25cc1718717110e 0xf2e339870509aa 0x24f43ae81c91079 0x244c55f831f0f2e) (w 0x3b344cf8ffb078a 0x177402f8a151312 0x19433983cb0e06 0x1364264895112c6)) (q (w 0x73443184d512e6 0x137446f82e31346 0x13744d1405f9346 0x20f41998b4c8797) (w 0x16464318591038a 0x7760ee89d50ee9 0x17c1e586c50b21 0x52c3db405f9346))) (q (q (w 0x17c3374591828a 0x19be12c865880bf 0x229426a81bb12e5 0x268c1e5805f10c6) (w 0x15b471e88de80bf 0x25442d081530b8e 0x237c0f287b682a7 0x54e4a885c702a6)) (q (w 0x84413283430621 0x51c64482dd1622 0x19ce0f18f968797 0x1c162e386c591be) (w 0x1a9c263872592a2 0x27542f8473180be 0x6d43ae88a50462 0x1940e687311002)))) (q (q (q (w 0x221c0a984c712a2 0x44c08082e911be 0x17c26381e303d2 0x54e02f88631f2e) (w 0x17c0a9869d1435 0x1ce634c89a482a7 0xfb239ec0651945 0x131c4a883a91982)) (q (w 0x1943624749892e 0x254426588630e92 0x3b22362c05f098e 0x1b3c3598fcf0aa2) (w 0x13144b984cb10c6 0x1b1439c84a50af2 0x1a3c07346c580be 0x2abc38286c481cf))) (q (q (w 0x131c4a887310ffe 0x186439c46c580be 0x1ff4398470580be 0xe2434047318eb2) (w 0x1d241be8ec88e93 0x7fc4898311061a 0x194398822d03ee 0x1a4c4c4867311be)) (q (w 0x734382857b1aa2 0x25cc362872512a2 0x131c2658863098a 0x3b40d8467380be) (w 0x2d3426180ad0896 0x14742868711183e 0x148c44388a50a3e 0x15840e081bb107a))))))) (q (q (q (q (q (q (w 0x11bc3ff87c7038a 0x13ec339899f1b2e 0x125c35286c518ce 0x218c263895102a6) (w 0x13144b9805f0996 0xdb40f480e48ce7 0x2b40d881ab13aa 0x14742868c1f0aa2)) (q (w 0x221c452883d0a3e 0x125c0e081bb038a 0x13144b984cb10c6 0x19cc2bb8c670ae2) (w 0x7b47cb40e582a6 0x17c0728ec90b22 0x132c43184c512e6 0x54e7868cd281cb))) (q (q (w 0x15c628e850d0019 0x39602f80e50e6d 0x10122c8c5091a39 0x1234339c3d700d6) (w 0x258c00187388d8b 0x1c4202fc05f01ca 0xe3c1c982d7058e 0xeb2072c329173a)) (q (w 0x15b42af47058842 0x1c962a58fce8abf 0x13bc226842d1c81 0x1fa45a784b88e63) (w 0x19fa3a4c127136e 0x1d243c687e51a6e 0x1abc3ea88c31dea 0x18c423785cd0ada)))) (q (q (q (w 0x392c2cf47499a9a 0x1d3626c80ae8e97 0x1d4e0ff87bb14cd 0x2cda3afc08111dd) (w 0x23ac42380a30a3e 0x23e437884d509ba 0x7fc13882fc8ec3 0x23d4763875e84e3)) (q (w 0x275c3b088fb1a7e 0x345c47a476991f2 0x275c04088ef1d8e 0x1db647c876111f6) (w 0xf9c3b68769015d 0x211a3b4c8f913ae 0x285426e851f166e 0x23ec76388f50e02))) (q (q (w 0xf9c47c80af0ec2 0xccc47c875f13ae 0x38623afc41d0ed2 0x169e26085a7167a) (w 0x3daa3b0c4cb108d 0x3bd4357475f8ebe 0x1db634c88f88ed3 0x10723bac2cb1515)) (q (w 0x35cc476441d9d8e 0x1e263df89cb0d3e 0xdea3c9c75f07ee 0x22341658667160e) (w 0x21ac0e281bb104a 0x211c3c984fb0a0a 0x23bc26484dd11d2 0x20921bdc75f083a))))) (q (q (q (q (w 0xcec6a9441d838a 0x29c41b686db06c6 0x23d42e28abd15da 0x2234470875f0e16) (w 0x199e3c4875e86c7 0x211a07bc2e701ed 0x23dc07b878989ba 0x13740e2884681ef)) (q (w 0x3dc4468b4d104a 0x23dc37d82e711d6 0x23bc3a4823881ef 0x275c3af85c51ff6) (w 0xccc46188f70df6 0x23dc77a8335108e 0xe54162841c85cf 0x3fec477864f1772))) (q (q (w 0xdd437684d911ce 0xb9c291852d111a 0x211c19988c30df6 0x3dc77a88e9066a) (w 0x2db469442e791ee 0xb9e1738f6c8e93 0x34243458b950cbd 0x3fec47788a70c82)) (q (w 0x23a437d84df11ce 0x211c19988c31dea 0x23d447b80f7066a 0x13d40ca44df85ce) (w 0x1cc4226855904fe 0x22c32f8c090d06 0x32c468485d30ada 0x1d7c35f88a70c82)))) (q (q (q (w 0x275a045c8eb0df6 0x137c04588ef1ff6 0x3bd447482e711ea 0xccc4618335108e) (w 0x3212045c8f701ee 0x16a41c840f78aa6 0x23dc264808a85cf 0x137e26488f68117)) (q (w 0x22c43584d51959 0x22e47b84dd108e 0x156611682f70db5 0x16da11cc5df0471) (w 0x16a647b85ed0666 0x23bc7fd82390ed1 0x230c385875f1a4e 0x23a426e88470b52))) (q (q (w 0xe6a11cc8f70992 0x71441282d11872 0x14ac11c8ef5024e 0x132426e88e9108e) (w 0x23dc385808b11f6 0x16a60b78e408473 0x19b211cc23913b1 0x1f9430685b7855a)) (q (w 0x3abc1ad835f1afe 0x3aac28084fd0736 0x23a42958793024e 0x11bc2e280650992) (w 0x3bd4461884713b2 0x23c44718333066a 0x23dc3af808b11f6 0x16da32fc23911ea)))))) (q (q (q (q (q (w 0x7743ba45b78b8a 0x1f942db88c306f6 0x20945a686a91d5e 0x1e4c28081c51afe) (w 0x137447488470a56 0x223432f88f10992 0xd7c471860d06c2 0x23ec1ad88f70ebe)) (q (w 0x8e447a846f0116 0x11bc4ec41dd93b2 0x13f429386670ac2 0x106a1bdc8f70ebe) (w 0x137447488470786 0x204c3d789d90992 0x23dc31a852f0dae 0x106c1bd81dc8837))) (q (q (w 0x22c47d823911ea 0xdee2958f4c83bb 0x132426e88e9108e 0x23dc04588fb03ba) (w 0x49410d813c83bb 0x4641e1830f162a 0x23c447184b50966 0x6ec3d7888d06da)) (q (w 0x13f4477881310d6 0x3b1c36d85010a0a 0x1d7c474852b0f26 0x774470865f11ee) (w 0x23d404588fb13b2 0x23dc26f87890472 0x270c0a488c0824b 0x4f60cb8309061e)))) (q (q (q (w 0x15b4543840b053d 0x5240a183630fe6 0x1d943c286bf0232 0x230c2e280651d56) (w 0xd5c1f3813d1cfe 0x23bc0ee88e1024a 0x22345a686a91d8e 0x714412865f0376)) (q (w 0x13f447884dd108e 0x23d43c9850111c6 0x137c474852b0472 0x23dc3af808b11f6) (w 0x211c0e2882515ae 0x774470865f09ba 0x2764092835711ee 0x1db2045c8f71ed6))) (q (q (w 0x5f450541258bd6 0x65e30d8d50827b 0x51478d41dd9f9e 0x39c27c4239908e) (w 0x12947e7854b02ee 0x1db2073c4970952 0x39c78d41779bb2 0xeac2d885bb02ee)) (q (w 0x38f47e287f30472 0x23d42e388c30b42 0x72c2b688e70b82 0x132c42384c71262) (w 0x8e635c8f148397 0x72e0e584c511d5 0x5740ad851f0ed9 0x20043a2846f0232))))) (q (q (q (q (w 0x2abc03281c110d6 0x239c6cb88c30ffe 0x23ac47a81cb098e 0xd8e2658847098a) (w 0x10bc2cf866f1fa5 0x106e2b680cf1746 0xaa46bc8aa51615 0x4443f980a50836)) (q (w 0x13ec04a84ad01fe 0x15442a985611c82 0xd8c26185230a96 0x6ec0e0888d10d6) (w 0x2f2c41283c10752 0x1f1c3f581331582 0x1ffc3fe875d155e 0x230c0328d971002))) (q (q (w 0x15b40e584970d4a 0x239c23784cb108e 0x23d426288eb098e 0x19642a98f1a8267) (w 0x166c2cb820d08b2 0xd8e2e8856d097a 0xb7c20f8a6b1c81 0x16643c380330036)) (q (w 0x16c02986310e26 0x2abc3f583ef1e7e 0x72c47187ff0ffa 0x35447a846f0ade) (w 0x182c6ce81df0782 0x130c1ec80e70af6 0x6ec4468145092e 0x211c26288eb06c6)))) (q (q (q (w 0x1fcc26388e70996 0x17442b68e3d1f8a 0x6e0e586a70266 0x2232029c14501cd) (w 0x23ac0bb8053137e 0x19742c2856f098a 0x125c11c88fb0756 0x238435387f51396)) (q (w 0x38f47e287f30796 0x15b400d85cb1c9e 0x1a644e840d58396 0x19742b6856f106a) (w 0x39e06a801b0b96 0x15ec26280531fb9 0xeac2b680e70c3a 0xfb2029c01b0b96))) (q (q (w 0x1d74557822d158a 0x19435388010ffe 0x26640fb88e70782 0x15bc47d8daf18ca) (w 0x172c32e856d0b0a 0x16142b7817681cf 0x31143b141338cba 0x2384158878104d2)) (q (w 0x18c41e6822f045a 0x165c22181f70436 0x1941f6867f16f6 0x1fcc473803507be) (w 0x4cc1d483bd0762 0x1ffc3ae89cb155e 0x23c435388010fea 0x172c2b68585095e)))))))) (q (q (q (q (q (q (q (w 0x35446180e700a6 0x130a00dc1cb0036 0x7043b04053829a 0x144c43580d591d6) (w 0xf82073c5eb0a3e 0x1db2026c999009a 0x3542073c08b01ce 0x154472041338c3a)) (q (w 0x5143f941778a96 0xd8e3838f328473 0x30ca1e5c6f71dd1 0x153c62643cd8dee) (w 0x172c1d5441b8c8e 0x110e31e86da8757 0x3cd2259c6f319c1 0x3fc25644bd8e0e))) (q (q (w 0x3e0226fc3b10936 0x52c11c44f98222 0x16de2868ace8473 0x30b40278e650355) (w 0x319a027c14b014a 0x13e02784f9147a 0x20940dd888d01ce 0xf041f8805118da)) (q (w 0x2abc33f88c307d2 0x131447586a70ffe 0x211c26488f70396 0x2cdc26388e70996) (w 0x131447584cb108e 0x35626280d487d3 0x13a0c8c50d0321 0x2b406680e70896)))) (q (q (q (w 0x209402881911c82 0x223426388e700c2 0x23ac26588470376 0x16ee06a886b098a) (w 0x6343f983db009d 0x14405681ab02d6 0x184412808d0472 0x132c42384c711ce)) (q (w 0x39042868c668bd7 0x6ec44685bb0bd6 0x131447584cb108e 0x35443583e90752) (w 0xf6c2d481aa87d3 0x13e4027814b014a 0x18441283e9094e 0x223426388e700a2))) (q (q (w 0x23ac26588470376 0x13e06a886b098a 0x125c027847702b9 0x20043a284c711ce) (w 0x72c35387ff155e 0x132447b84cb108e 0x31a4661815c809f 0x125c02788c300ca)) (q (w 0x131c47384cb108e 0x1ffc55788010e8a 0x132447b81cb0d4e 0x23402880cc809f) (w 0x18608c823902ba 0x33cc15ec2bd0591 0x5b41ed87f3011a 0x1840d584c302d6))))) (q (q (q (q (w 0x132c4238497015a 0x72c35388010e8a 0x6aa164c4c911ee 0x24c0c8406180c2) (w 0x29405584f904ca 0x5bc2db86bb00c2 0x211c24b82c91c82 0x1a9c40087450996)) (q (w 0x118426488f70396 0x11c4412846f11ea 0x239c26288eb009e 0x132c4238b37098e) (w 0x211c78d84c511d6 0x13e26288eb0996 0x2340c8870d1c81 0x3a416581c110d6))) (q (q (w 0x6ec446823900e6 0x211c26288eb009e 0x2fa44d540618996 0x5b46a942c985fe) (w 0x2b41648357035e 0x21ac04681911c82 0x18446183390382 0x238400b81c5104a)) (q (w 0x6ec44680530472 0x125c47181190982 0x1dfc07484cb108e 0x23ac02786a71002) (w 0x132447b81cb098a 0x6b405685a880a7 0x39c0cc40618362 0x21ac03089d50126)))) (q (q (q (w 0x20940dd81c1111a 0x3a42658847038a 0x14c26288eb009e 0x23dc0e5828e809f) (w 0x6c49640538992 0x132c78d88468037 0x23d2030c4c511d6 0x33a073c8ef138a)) (q (w 0xd5c073848b057a 0x2940d581b102da 0x3372073c0950296 0x272c07381ab89f2) (w 0x23dc0e586a70fea 0x354435851d0992 0x211c030801b009e 0x107426488f70996))) (q (q (w 0x131447584cb108e 0x23ac0dd88468037 0x33a027c4cb098a 0x3560d58061814a) (w 0x70447c88bd10d5 0x211c23788f50d32 0x23ac26388e70996 0x5dc26488f7098a)) (q (w 0x39e00d804f111a 0x25424582d101a9 0x69427c819281ab 0x2b0c5ea41a5814a) (w 0x1c447a48daa8357 0xe540348ba30672 0x6640d384f9071e 0x6ac0d280cb032a)))))) (q (q (q (q (q (w 0x6940d580cf085e 0x13ec435809501aa 0x5dc07385610382 0x714412804f111a) (w 0x6c29184bf00a6 0x1b4c26484c511d6 0x22a00dc4cb108e 0x1adc594404f8d32)) (q (w 0x3561de8c6680a7 0x39e353884d1001 0x21820bbc2a30cb1 0xc220d2c8dd066e) (w 0x121432b41cb8d1e 0x2f541b386128473 0xaf62e386a6851f 0xb2642880f110e9))) (q (q (w 0x1314428860110bd 0x10fa1edc4d709aa 0x2492048c3b90122 0x361c6f043e987ae) (w 0x12b421c862d09e2 0x404588857b03d2 0x1e9c1d88fad0936 0x173c2b683e91e16)) (q (w 0xbb41828722883b 0xa8c188430585aa 0xf8223bc2171682 0x2cf40a380131756) (w 0x166c2cc831108aa 0x2a841a186bb001e 0x15b416a849b0d2e 0xc1227cc25b04be)))) (q (q (q (w 0x126c1a384f90202 0x40417843058ada 0x85c13281e909f3 0x5da2d4c30505aa) (w 0xba4372857d0c3a 0xc44186869704ca 0xb5406d80df08ee 0x16642cd8455060a)) (q (w 0xbc206fc56d0b52 0x1acc00945b783d2 0x33641f945bb951e 0x38c1f086970b76) (w 0x9947a28477028e 0x166422a80df0b6e 0x3c18285a90b36 0x4206fc2d50ada))) (q (q (w 0x1a5c24c8fcf08ce 0xf8402583110686 0x348413282d50b2a 0x38e321856d1912) (w 0x86c0f6862b0f4d 0x15fc57e83a0860b 0x19c452383048687 0x166c10d83430c32)) (q (w 0x15ec2b680df01c6 0x166c10d834318d6 0x38e06f856d01c6 0x86c1d181ed0685) (w 0x37c2b685990b2e 0x119e11987bc860b 0x15fa2cac34303da 0x1a5c0f485b70946))))) (q (q (q (q (w 0xc4459e86e506f2 0x86c2cd804b08ee 0x37c16a856d0b2a 0x291c3154311860a) (w 0x15ec30c8671083a 0x38c1f48f0b0762 0x37c2b683050622 0x1482182c4c701c7)) (q (w 0x291c49a85c71042 0x1f8433881f700ca 0x132c2bd8b7b0b2e 0x31ac3d083a30f4a) (w 0x16540e681e303da 0x15b407180df0686 0x364415e40df860a 0x2492182c0650b8e))) (q (q (w 0x15b407180df07be 0x7b41dd858081bf 0xc34c899c81c7 0x23721a1c99b0623) (w 0x236c1d1c0030d32 0xfa60808c4a8777 0x107635e84150cb1 0x233223bc6991145)) (q (w 0x7a46dd44a38746 0x8ec0f48bf68a43 0x16a418983088b53 0x422dbc21b05aa) (w 0x2e0a292c64d0a4a 0x454266413f827e 0x37c2e585b708ce 0x43c23340df87d2)))) (q (q (q (w 0x7a44c040fd81fa 0x133635089a087d3 0x157a2dbcfcf0af5 0x15b47e785b71b8a) (w 0x40405a45bb8b9a 0x3ec0858934816b 0x4ce1d881328217 0xf2416982971fd5)) (q (w 0xf2631486d0852f 0x2b322f5c329071d 0xb6411941398272 0x180617981ed05da) (w 0x6ba309c31b19e9 0x1bdc7bc462b82da 0x195e37e8da88c7b 0x2d232fc5d11f89))) (q (q (w 0x96c6f540b5821a 0x19b618e896a8ccf 0x5d228bc1150a2d 0x1754362417586ce) (w 0x1ae637b8f028cdf 0x952362c7071f3d 0x17fc29c42558de2 0xd962da83648a73)) (q (w 0x2852236c5ad08d9 0x1c3c5a345ff8e0e 0x1bce2da873c8dcb 0x4b2391c5ad1ab9) (w 0x171430a412d8226 0x81e20a82068c2b 0x261a294c2230a51 0x25f22d8c94f0b62))))))) (q (q (q (q (q (q (w 0x26722d2c9870b4a 0x261a398c8dd0b86 0x37a22d5c99d0b56 0x65a39ec23b0636) (w 0x16f446e4197875e 0x17044ce45bd92fa 0x1bfc2b5475f929e 0x1d8e00684668ec3)) (q (w 0x1d964a785c711b9 0xbc23b4c70b1569 0x3c9a043c0fd010e 0x333c0bc40fd8626) (w 0x42459c476d8b22 0x18645db8b628213 0x25411c47758e0e 0x1e0604981948473))) (q (q (w 0x241a3c2c31f1535 0xae41c747898d3e 0xda413289b10f27 0xb5c0cc81e9095a) (w 0x9140828b390d2a 0x4160898329173a 0xfbe1f7870507d9 0x2a82382c69d11f1)) (q (w 0x13644a7464f8c9e 0x1e7e0ff88b88f33 0xbfe585877705fd 0x92a3bbc7ab11f1) (w 0x22cc19387a1941a 0x1e823d4c1e30bd2 0x1e8619381e31166 0x23e23d9c1c51075)))) (q (q (q (w 0x1ee634e892b03c6 0xc9c1288a530065 0x1eee0dd88a28067 0x115471685a71c91) (w 0x270c4fe8a0d1e26 0x3b54191869305b6 0x79412945a78422 0x1f0e13a8be08f7b)) (q (w 0x16fc4ce871b12f9 0x12c53245bf8b8a 0x115405b82a307c2 0xf8466940b7967a) (w 0x1c2c19a8b468fb3 0x49c29582708fb7 0x1be4320874884e3 0x1adc2a686ea8e93))) (q (q (w 0x261c763894e8fbf 0x1fce3188b248fc7 0x20ea401c4d70489 0x28943d3480b8386) (w 0x594405807100ce 0x208644284d712e2 0x2212412c4dd1341 0x1dfc01c480b9016)) (q (w 0x1d9440586a71002 0xb5448882d712e2 0x89c49540398232 0x135c41088030072) (w 0x38140db88a28073 0x221426b89710072 0xe626d88251042 0x31c5ea8171031d))))) (q (q (q (q (w 0x7dc6bd8de09017 0x7044428a930a1a 0x266409389a50a56 0xfe4488896112e2) (w 0x37c4fb84c709a6 0x1e9c0f7849b0202 0x65c0998fad00ea 0x1d942de83b10cde)) (q (w 0x23742d989870e62 0x13c416c8d6680eb 0x3c2c5138d1d0f4e 0x13c624c83b10ada) (w 0x1434410c1c11109 0x13c40f7803113ee 0x10141e78de10932 0x65c3378075088a))) (q (q (w 0x16847d683b10266 0x16cc4c385c70b7a 0x23743988765091a 0x1d63b284db10c2) (w 0xb6c35d84991acd 0x32246c382651bc2 0x4ce0cb81330ada 0x136c43080750f65)) (q (w 0x134c4b840758eca 0x374a03ac76500ea 0x218426989711d5e 0x2444263896109b6) (w 0x1d44cc89a50266 0x111628689f68267 0x65c6f084f10e09 0x4ce09983cf07ae)))) (q (q (q (w 0x65e4fb83f314dd 0x65c24d85950e09 0x15ec53a827d0872 0x15b41eb8fad0762) (w 0xec42f741978266 0x65c099856d1f5a 0xebc737857a879f 0x20ec0358cd2875f)) (q (w 0x134c43089711272 0x29d430583af09b6 0x3eb41d881cd0af6 0x26740cb83cf01be) (w 0x1d446e856d0266 0x65e0ff8cb28267 0x17aa1d7c4d712e1 0x228c1ba86530f86))) (q (q (w 0x378423785610a5a 0x13ec28e850d133a 0x2e7434781051826 0xaf43ff87c71672) (w 0x43426589610072 0x237426d894f0652 0x26841d7855d048a 0x1f344c3410589ba)) (q (w 0x5040fb86311502 0x14ac1ab82f91c42 0x272c08289a501ca 0x20043fa877f136e) (w 0x23745ce8693057a 0x157408682450072 0x268426d894f075e 0xca4265896109ba)))))) (q (q (q (q (q (w 0x244416a8b9c81cb 0x434194803901ca 0x39616a830c8073 0x26944518c7d135d) (w 0xebe3dc8a68820b 0x8121e7c51f18ed 0x45c36442058422 0xf2c61985490606)) (q (w 0x1bdc3588d470996 0x23e4496801b11f6 0x49200dc08b009e 0x2e2c6fe404f895e) (w 0x22e352808a824b 0x2c32181c5c718d1 0x77c09b43cb8126 0xa40f541378ba2))) (q (q (w 0xb0413c83f50106 0x77c09b824b118e 0x36342e8804b1eba 0x13c47b41378422) (w 0x1fc1df404f8116 0x6c474407f891a 0x1c1c74a401b809e 0x1e603c87bc809f)) (q (w 0x14a045c03f0441 0x9b40584053882a 0x1fd2058c6650cd6 0x11341ff41eb8fd2) (w 0x34406584310922 0x282136c0a500ce 0xae45e080d10862 0x1c2c1c942b984b2)))) (q (q (q (w 0xd8c59d82c687af 0x1c1c1f9c399059a 0x28545e943f58652 0x13c61948c1287ff) (w 0xd5c1ba8c351129 0x13c6278801a8b7b 0x19042b685cb088d 0xb445798a4e8bd7)) (q (w 0x167c2fb45ef8552 0x11f4742868708a6 0x2acc0278c8b0546 0xb0c30f86b30576) (w 0x378c50a8f311e6a 0xa342898b5b09a6 0x1a8400d404f8036 0x14ec2a18c8a8587))) (q (q (w 0x150e351801a88fb 0xc9c1908a2518e5 0xc3d4892a8bef 0x2fdc5a989108c3f) (w 0x16c401c88610f72 0x261c30f894f078a 0x17443d0461f8006 0x8342fb46538c3e)) (q (w 0xf144c3866f8426 0x49c32981f71402 0x1aee001803910c2 0x24aa382c0031255) (w 0x194e001866f0ca6 0x1e448b8101074d 0x1aec4a785e9075e 0xc15a820b0e0a))))) (q (q (q (q (w 0x1e6329861f064e 0xfc35d8e8b129d 0xc03c85f70e0a 0x17da03cc6530c3e) (w 0x1e44888209041e 0x1e600186530c3e 0x82e03283c5193d 0x134c1d7c1c112e1)) (q (w 0x2214105861f929e 0x218446e80751932 0x7dc5fb81cd0072 0x2f0c3d3821b130e) (w 0x82e1898a2505aa 0x24444518ec30c05 0xc4c5e1820b036a 0x244464c888505aa))) (q (q (w 0x31ca105c03910c2 0x13541d746038202 0xe4430820b1342 0x82e4888c99110a) (w 0x2f7c329c4c512e1 0x218462982270cdf 0x1aee4b082d50072 0x1aec61785a90cdd)) (q (w 0x2444189820b12c2 0x82e01c886111ba 0x1aee43084c5075d 0x44c44287318072) (w 0x253c4de8b1e8ecb 0x49c0e0897109a6 0xe4430876512c2 0xd5c089888501d2)))) (q (q (q (w 0xbcc0f4866e8ecb 0x12bc01c886113aa 0x21843b281b51146 0x27543dd466f8072) (w 0x25c41798bdf03d2 0x19bc44284c50226 0x19be01c8861095e 0x19bc4b0812701cd)) (q (w 0x23741ab803910c2 0xbca337c20b00ea 0xb643d3892b03da 0x173c09947658c06) (w 0x1e8663186f28267 0x1d96301876505d9 0x21844b881131041 0xebc43047a98072))) (q (q (w 0xf7c59747b98072 0xb1c14989870e22 0xe4c1c787a104ca 0x1a4c16b81cd03d2) (w 0x253c35282ed05e6 0x25c45ef87a9098e 0x131401c8861095e 0x19bc105807511ba)) (q (w 0x4cc49542938eca 0x1ef626987b88f53 0x3bc29987190c29 0x2c7c25a835b01d6) (w 0x1d144db87eb05f6 0x20043fa87fd0efe 0x26944ce86a71d56 0x264c4518dff0dca))))))))) (q (q (q (q (q (q (q (q (w 0x21840328127126e 0x1ef44a781b50072 0xd403a88dd0f72 0x82c14989610eca) (w 0x722149c03910c2 0x20044ce883b0eba 0xe3c35382c717aa 0xb5c0e6803910c2)) (q (w 0x221408982ed05e6 0x1d446e866f0526 0x21843d989708527 0x7fc3f4466f8072) (w 0x4cc4b089870dcb 0x2374032894f098e 0x256c00347658fea 0x1dfc0ff82031baa))) (q (q (w 0x4cc27340078eba 0x12bc6b28007130e 0x20043a286a5126e 0x1d435382e30eca) (w 0xe4430820b11ba 0x4ce2278a82800f 0x1c340678711010e 0x2f540a5818d072a)) (q (w 0x2b431581b1035e 0x14342b08de10a46 0xea463b84fb0a3a 0x131c4a7846f1796) (w 0x228c3b2800712c2 0x19bc44286a50376 0x1ffc3e38aaf133a 0x82c4b880750d4e)))) (q (q (q (w 0x1e495803910c2 0x11401f867701a1 0x15b45bd8cd30b2e 0x127c3dd40878b96) (w 0x5c04383df0f4e 0xaca0c6c03910c2 0x293c0e88203850e 0x1640c689870f42)) (q (w 0x1d7405f82f51326 0x25844e580571002 0x1d435387f51cea 0xe4430865d18c2) (w 0x9a4101418d91ba 0x15c4c987a1149e 0x1dac221420380ca 0xfbc181878708c6))) (q (q (w 0x80c4c380870782 0x131c4a7818d00ca 0x2fc17a8e7512c2 0x20043ae865d18c2) (w 0x1ffc55787f51396 0x218446e80750d4e 0x1e9a0c6c56f0072 0x172c04383df1b7e)) (q (w 0x312415940878ada 0x293c13482890407 0x21c4c381ff0f42 0x127c263894f00ca) (w 0x6342958c7d12c2 0x1dfc3ae8a491256 0x318435388010fea 0x197416883950dfa))))) (q (q (q (q (w 0x264c33780bf000e 0x1d4442897105ea 0x237401c88610416 0xda44ea8104800f) (w 0x15b42e58d20810f 0xc5c6478960817f 0x378407684610896 0x14740d381a10346)) (q (w 0x6640c7819109f6 0x26940e2883b0126 0x21c0dd88a306ea 0x1fd43ff89cb0f8e) (w 0x82c4b880070d4e 0xa4c03a803910c2 0x2582003c8850226 0xd5c01c8861194e))) (q (q (w 0x1e9a043c4c50d4e 0x3b60b88dd711ca 0x4410c8651054d 0x20ec3d38095014e) (w 0x4b42b685290242 0x1d7435288dd07ce 0x1fac3ff8aaf1002 0x2c1c03a86a70ffa)) (q (w 0x212c4ce819302de 0x2f5413281130332 0x261c294883b0126 0x664352899d0ea6) (w 0x20043ae8087024e 0x1ff43f587ff155e 0x253c0b680750d4e 0x228c0c984d3025a)))) (q (q (q (w 0x82c26289611192 0x44c01c886111ba 0x41644280070a2a 0x5b4082870f1d29) (w 0x14540c988c91146 0x21c26289610226 0x82c03a8885000e 0x151c6ad8be0820b)) (q (w 0x2f5406480ec82e3 0x6e441d8fa7012a 0xe5413b81711146 0x64c08289a50dfe) (w 0x218408985150332 0x221400380870072 0x253a003c20b00ea 0x3fec30f40878f52))) (q (q (w 0x6d445140c992c2 0x3b6003803910c2 0x49c4ce8b551b2d 0x4140ee8926820b) (w 0x1444244856b0a46 0x3244c389611bc2 0x3e20b8c03910c2 0x5440f481ed007a)) (q (w 0x3eac0d780e10eda 0x2b423f85450816 0x2fc425858081c3 0xe1c4ea80cf03d2) (w 0x1294493856d01c2 0x11fc056856b094e 0x5f414982f50a8a 0x82c064898701da)))))) (q (q (q (q (q (w 0x1c0df883b11ba 0xe52070c03910c2 0x1adc37540f9858a 0x2c7c51783f082a3) (w 0x20043ff8745155e 0x15ac23086a700ca 0x5c428484990a7a 0x1d44b080ed01c2)) (q (w 0x6fc41d88dd0416 0x38601c8861000e 0x1c62076c35b067d 0x614076861515f6) (w 0x2c7c07580ef02fe 0x14cc3bf87450fd6 0x20043fb87fd0a6a 0xaf44d28105133a))) (q (q (w 0x264c07086ff0e1e 0x1c46e820b126e 0x21c01c886112c2 0x82c00380c9130e) (w 0xebc46e803910c2 0x1cc4003803910c2 0x34dc1f84007800e 0x3abc237878d0fca)) (q (w 0x1c6c31889f1133a 0x13544b88d4d1a9e 0x27ac1fb40879342 0x4b46a984fb06ae) (w 0x20ec0e088851676 0x27c44ce852b038a 0x21c26a89710e16 0x1947fd89870b7e)))) (q (q (q (w 0x1c4d0832b129e 0xe4430820b11ba 0x21845a687b2810f 0xcac04387bb0072) (w 0x13544b8803910c2 0x268426c80071342 0x1c4d08437000e 0x21e5b7880e800f)) (q (w 0x2a52064c6a112f9 0x137442a40e18a1a 0x1e0c2aa81ae820b 0xb144ea862a82e3) (w 0xc49f418d97aa 0x24bc09b8e908347 0x25e209bc2110612 0x6ec4a042878d3e))) (q (q (w 0xf5c4ea889309aa 0x213c195870b176a 0x2e046d9428989b2 0x13644a542a78226) (w 0x137400d82890567 0x14e2a480528513 0xcfe08880ff08cd 0x27541b8861d0cb5)) (q (w 0x1a8414443af870e 0xf5e1998d168513 0x1a0c344844f1e59 0xd8c30c850b0a36) (w 0x1c2c05785df0bfe 0xfc6264893e87df 0x2f5c65a43ef87de 0x253c1eb83ee886f))))) (q (q (q (q (w 0xa2615984d90512 0x3702110c29b0441 0x13641f8429b9956 0x80462282908567) (w 0x8061af828b0c76 0x266c145c31112b9 0x131c4a542918512 0x2f3c17942918522)) (q (w 0x6a21ebcc4713ca 0x6a1f7c1ad08b6 0x51c23343f18626 0xb9c7134443829e) (w 0x116e5f9801a85cf 0x253a231cc510035 0x326400d45098d32 0x18641b186888a7b))) (q (q (w 0xffa2cbc7070b96 0xfee383831307f6 0xa4a2dfcb5f058d 0x17da03cc96100f2) (w 0x1e416a8a210c26 0x1a6417a820b0626 0xe4430420b8036 0x4260f381088527)) (q (w 0x82c62584a707f5 0x255a0f3c2910036 0xc4a9420b8006 0x17de00189548627) (w 0xb0a309c69d03cd 0x157a30fc91103c6 0x2c1400d462b8952 0x20430f862a8c77)))) (q (q (q (w 0x206481862b03c6 0x187e38586fb0cb1 0x17342b68eb30abd 0x1174584462b83de) (w 0x196e12c8cf10cb2 0x240c337ce770bb9 0x19de2e684dd0992 0x6c2398c4d51209)) (q (w 0x196c21d47658096 0x209c447886d0596 0x2040e281bb0382 0x1f5437d83330e16) (w 0x17342b687311a52 0x132426e88490cbe 0x10ee33b863a8103 0x240a31dc3f7154d))) (q (q (w 0x1f1c31d465b8992 0x244c4868e0b102e 0x240c55a82150e16 0x1cc469486310992) (w 0x18ee21d85cd0ada 0x1dae21d85cd0429 0x11bc2e28d371795 0x17342b68d290c62)) (q (w 0x99416b8db28edb 0x1db448686451a42 0x204c40a8a790fd6 0x1943b589131c16) (w 0x44c42489011206 0x21b426e84d90992 0x19dc488863b0a0a 0x15b43988d290c62))))))) (q (q (q (q (q (q (w 0x10ec04088c50b9a 0x86c7ea8d3a8103 0x10ee26e88608437 0x4a0eac7cf03a9) (w 0x107435b8cf70b76 0x96c12c856d1622 0x124220ec0df0c56 0x1c74040463b889e)) (q (w 0x1dae3f5876c8cef 0x1e86409881514f2 0x104a3b5cad90ed5 0x102c69d8a87083a) (w 0x17342b6861f167a 0xc7c6a786fb0e06 0x2cac10d83e0883b 0x107410b86510546))) (q (q (w 0x85e18f84c909b2 0xc7c2e685a7026d 0x15b46948677042e 0x2c5a09bc0810b9a) (w 0x14ec0a8421781be 0x20409b821682a3 0x86e26a8952842f 0x132410b84dd0bba)) (q (w 0x206040813701be 0x75209bc6a11631 0x75634989fd0982 0xc8c76086e10612) (w 0x85e2ed8ced0422 0xc8c18481d5061d 0xe2a0eac5db0422 0xe2e2ed8ced0422)))) (q (q (q (w 0x7d220ec27b019d 0x3f1c06d841d1d6a 0x92c128803d0106 0x33c4108838b1a7a) (w 0x1a4c497817708ba 0x7541518b3d13fa 0x176c04084d9042e 0x57c10240838646)) (q (w 0x1a4c497808301b7 0x85c1518b3d13fa 0x13640ea85db0646 0xa1420e873c8107) (w 0xc8c06d838b0496 0xf8422b844b0422 0x12c26c85db0982 0x20c5208e191386))) (q (q (w 0x20e2ed83230422 0x244406dc0810f11 0x2c1c11940838106 0x1bec73e415f9f4e) (w 0x20e7e0808283ab 0x240a0facaed143d 0x244426484d9015e 0x816041808101b6)) (q (w 0x267210bc4491c15 0xdac5a842858d3e 0x23645ef896c8547 0x1d34142438b9c22) (w 0x25e42a189790716 0xa1626a80830102 0x21821c5c31f0409 0x130a20ec6a10bba))))) (q (q (q (q (w 0x13061ec84498aa2 0x6a29dc36f181d 0x1a844b045a797be 0x255405780c88c3f) (w 0x132404180810d46 0x32c40f40c989b2 0x2e0c01e80431852 0x2b741198bbf04ea)) (q (w 0x32641768101192a 0x32400d82d515a6 0x81404180810716 0x1a7c4b24043850a) (w 0x3243a689708193 0x20404184c912a6 0x214a021c04309aa 0xcbc2ee408389ba))) (q (q (w 0x248404080af09ba 0x244402184d90ba6 0xcb2065c65b01b6 0x291c00d80810bba) (w 0x10c69383250ba6 0x2043bb40db8196 0x13242e98a4701b6 0x6c35080cb0086)) (q (w 0x10c2e980cb148e 0x21e2021c0430e16 0x174c3b440818d3e 0x11642b185568197) (w 0x177416189a481b7 0xa1616c84f8840b 0x814192c32b05e5 0x81602f84dd0952)))) (q (q (q (w 0xe2e10682b50495 0x336a102c2050f29 0xcac16144f9815e 0xc9608983248aaf) (w 0x136427c45638036 0x157c4bf84c912c6 0xd7227cc05f040a 0x1374431854305c6)) (q (w 0x25fc26a897309f2 0x81602f82050abe 0xd7628e809b0331 0x81227cc1e3010d) (w 0x1a7c149454383aa 0x13e442a465b9f82 0x6a32dc5db0cb6 0x1324428865b083a))) (q (q (w 0x196e2ee8e0e883b 0xcdc32d86a10349 0x696111832f0036 0x6960d284dd0839) (w 0xcde35a82df1acd 0x364a041c4d50105 0x1734057441d8c9a 0x13244a9465b8bb2)) (q (w 0x1934225874a8cef 0x1cf652e88608dc3 0xedc420863b170d 0xaa45cd8d351192) (w 0x14ac10b8b270c16 0x3bac5b386310aba 0xbd41f384af1a9a 0x19742e6856d0086)))))) (q (q (q (q (q (w 0x137442285c508de 0x16ea31dc083034a 0xb84292c525081e 0x33dc10a862b04b6) (w 0x3c35f863b040a 0x20c6a68eeb0012 0xf9c2b684af034a 0x197402182f50b9a)) (q (w 0x21743b482c28107 0x173433788610106 0x1a7c430408389ba 0x6940418855015e) (w 0x277470783e709ba 0x2ab42af408389ba 0x436086801a834b 0x16ee359850b0d9d))) (q (q (w 0xe0e0558383035d 0xe0c0c7809317c1 0x18ee0938cea8707 0x2023a5c00d0749) (w 0x9dc05040818382 0x1d8a050c0d1019a 0x17244a940cd8022 0x1726040808284ef)) (q (w 0x692066c0130199 0x29f20d2c5cd0ada 0x3223a6c64d0a9e 0x298422347638b9a) (w 0x7dc37a44478b32 0x196c3b180068deb 0x3223b1c01b0bb6 0x274c19581cd010e)))) (q (q (q (w 0x1dde00d8763156a 0x2de2cd80b70b31 0x19409384af0dea 0x15b406446f58b8a) (w 0x32c4b687770dea 0x274c26c89410106 0x81455a88c9112e 0x10c00d8763042a)) (q (w 0x2ad434f89d28193 0x259237ac01b0ec6 0x32446786f509f2 0x3263b1801b0656) (w 0x1bd600d832b09f1 0x454080821308cd 0xe2c5b783211e46 0x135406486768717))) (q (q (w 0x1d7464880b68193 0x149c30686650fe2 0x1b5c1af88950a5e 0x171436c89bf0562) (w 0x25740e687a108de 0x8142648007010e 0x353410a87030c62 0x1942b685cd1a9e)) (q (w 0xbd41ce822317be 0x3242ae80830086 0x6c065832b07ce 0x2d9c01945279a82) (w 0x119c12f82b50d26 0x44c51183211b66 0x176c0ea838b03c2 0x337a019c32b0196))))) (q (q (q (q (w 0x176c7e084c90dea 0x20441041d58a4e 0x176c7e086f50066 0xce06480830036) (w 0xcac43482a71045 0xb5c66384468103 0xe3c6d982750d26 0xcac02182f5064a)) (q (w 0x22043b685c884eb 0x19458f80e904ea 0xd5c0e281c10102 0xe6c39f878d0fca) (w 0x814003852b1d5e 0x6c06582150cde 0x3240aa81d5024e 0x32e02180830066))) (q (q (w 0x21945a681c51039 0x32c354832b0376 0x70400d80c90106 0xeca0eac0c90106) (w 0x1aa40ea83251676 0xcac01980cb0b9a 0x1aac11f40338036 0x6a065c01b056e)) (q (w 0x443a541d58226 0xc862ed86f4854f 0x814192c2150035 0x17642e68a568717) (w 0x33221c5c0330716 0x176435486ad038a 0x111e04180330192 0x6c439811304e9)))) (q (q (q (w 0x111c0e084d90066 0xe2c464837b06ae 0x32602180830192 0x32419084d914ad) (w 0x32601982b30066 0x8142a1865b0429 0x3243cc82b30036 0x232422341138066)) (q (w 0xacc3cc81130cde 0xcc04181550086 0x13bc06640338192 0x1ac43788b970d9a) (w 0x22541ab81b28193 0x44e6e082f905fa 0xcc17180f30565 0xcb20d9c08302aa))) (q (q (w 0x55401982e301e6 0x3cec10e42158106 0x353c13acb2b046a 0x189436384550ca2) (w 0x146c69a855f1916 0x10c17a84a50a16 0x3cc26a89531a9a 0x20c0aa803305c6)) (q (w 0x194413a4321842a 0xb8c02182f508aa 0x197c3ec42758066 0x1962196c56d0012) (w 0x1acc6b3438b8146 0x188c64544478932 0x97c17084470b6e 0x8d44f0800f0716)))))))) (q (q (q (q (q (q (w 0x3d0413a832d03de 0x3cc02182f51a9e 0x20c0aa803305c6 0xf9c38185cd0ada) (w 0x254c2088d4d0366 0xb8c079821509aa 0xc8404181550066 0x2b640ab88cc846b)) (q (w 0x44c1d0877b0426 0x9940fb8347066e 0x117432882051656 0x10c67b845908aa) (w 0x10444ae846f1a9a 0x3cc26a89530366 0x20c0aa803305c6 0x15b42e68ae115fa))) (q (q (w 0x8d42af84a10752 0x1c0c3664113842a 0x6940898c8b0d66 0x3cc10a8321046a) (w 0x20c0aa803305c6 0x146c06641138992 0x6ce4f281a58a16 0x85640c877f1b81)) (q (w 0x258411ac6a10065 0x2d1a13ac4c90226 0x115429243218e16 0xb8412c8b2b1e46) (w 0x44c004862b04b6 0x3bac007803305c6 0x9d425784d90b9a 0x3e02182f50ada)))) (q (q (q (w 0x1dea170c7351fbd 0x3c0fb82fd0ed6 0x10c093822300ca 0x13644a780830cba) (w 0x8d458c8d4d04ea 0x84c0af400f8226 0x2dc442883b09f6 0x7040e288a3062e)) (q (w 0x1b4c75788c90f7e 0x173400788dd0a86 0x135432e80430ada 0x11bc0418275095e) (w 0x136411a894f1632 0xcc11a87ab0226 0xdd43dd400f8226 0x174c0418b190e92))) (q (q (w 0x2de089800f133a 0xd740498c7f1bc1 0xb4465280e113aa 0x22143dd81c51076) (w 0x23747a180e901e2 0x2dc102870b1cfa 0xcc58c894f133a 0x20c13a84d90226)) (q (w 0x3e11a800f0086 0x213a019c32f0035 0x1a3c6ee404389ba 0xc7c376825d0a46) (w 0xb54161408386de 0x19741448083024a 0x1c2c007836f11a6 0x20e18f812911ba))))) (q (q (q (q (w 0x321205bc4af1a81 0x26cc25c888b0a46 0x36c41ab8ca481e3 0x1dfc0e288230e16) (w 0x234c1e280f10f6a 0x49c32e8289001e 0x3c626a88cf119a 0x2342089c32b1825)) (q (w 0x3c4462871d0106 0x20e05b8fb5119a 0x350205bc32b0035 0x15bc46e83e7015e) (w 0x3dda078c65d0512 0xd8c3448683089e 0x23442ef8a150c32 0x3c638588dd01e2))) (q (q (w 0x232444585570641 0x234438e88c51a82 0x1a7c078808311be 0x3b1c6a0408381e2) (w 0x233c00788d31556 0x20e04188d909aa 0x233c26e884515ca 0x20416140f189aa)) (q (w 0x6ec4458375038a 0x23740e0808311be 0x233c26e884501e2 0x7a4175408189aa) (w 0xb5c1b38b588107 0x49610a8c0c81e3 0x1c52094c0810775 0x8161ba8553028a)))) (q (q (q (w 0x57a10acbc30035 0x8d628e80951746 0x233213ac4c50945 0x128a094c129098e) (w 0x64465742c3898e 0x23463380d50772 0x1ffc6cb408d8ae2 0xcae56f801a8323)) (q (w 0x6a196c5511cad 0x311433542d985b2 0x1c1c6be432f8c6e 0xd760978fa2866f) (w 0x6a194c3290035 0x2e7400d41db83b6 0xbae175801a86cf 0x6a177c2ef0035))) (q (q (w 0xc6400d42ed85da 0xbc6178801a8633 0x6a179c2f30035 0x40400d410f821e) (w 0x45608a801a8203 0x6a174c2e90035 0x78400d4327864e 0xc5618a801a83c3)) (q (w 0x6a16ac2d50035 0x78c00d42d785ae 0x7a60f4801a83c7 0xce20f6c1ed0035) (w 0xb8c0f7433985c6 0x7ce17181f283df 0x6a1c5cab70035 0xd1400d43b995ba)))))) (q (q (q (q (w 0xeee5c6801a868b 0x6a208cb6f0035 0x2ef400d4447893e 0x127e617801a88ab) (w 0x6a250cc4b0035 0x31dc00d44a397ee 0x1496646801a89df 0x6a293cc3b0035)) (q (w 0x22a400d452f998a 0x155e5d4801a8a87 0x6a2afcdb30035 0x2ad400d45719ada) (w 0x1736544801a8b93 0x6a122c2450035 0x12ec00d423f847e 0x174e33c801a8977))) (q (q (w 0x6a2eccb030035 0x394c00d45db8e76 0x196e599801a8c57 0x6a32fcbe10035) (w 0x393400d466b9cd2 0xa36146801a8cdf 0x6a33bcd030035 0x28a400d46799c6a)) (q (w 0x1aae73b801a8d53 0x6a15bc2b70035 0xb8c07946ad936a 0x37617180dc81e7) (w 0x45a255c4ab0035 0x81c00d411785c6 0x4b6096801a840f 0x6a090c1210035)))) (q (q (q (w 0x95400d45178a2e 0x177617185dc84ab 0x6a363cb390035 0x2a5c00d46d99692) (w 0x1c56512801a8deb 0x6a171c2e318dd 0x37c00d460f8c1e 0x16a62d4801a81bf)) (q (w 0x6a071c0e30035 0x148400d45958b2a 0x2d605a801a8a43 0x6a300c6010035) (w 0xfa400d4227844e 0x3f607e801a87d3 0x6a072c0e50035 0xf3c00d40398072))) (w 0xa4e149801a879f 0x1f9c3f30035 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,16979533911),(2,101715094208552),(3,138550613180540),(5,963870386419851397),(6,119860593524869),(7,2040039),(8,119860593524871),(9,119860593524883),(10,5756041750219114422297),(12,10920940892388331790341),(13,1474612),(14,59847953106113079178043527),(16,126034243265919892595023877),(17,62871669684270893469147278),(25,136901614182452),(27,16980385975),(28,138548733771828),(33,136902620020760),(38,77077913371533560258347208),(39,633901773822875877823205785652),(41,9445881515601102069975),(42,1157564203730337832),(43,1720444882952609847),(47,17047003262),(48,7674638255618497020039),(58,1134999473396588649),(60,9298122884637088776313),(63,8892362078356879253649),(64,16711483432),(65,1031425481885761709),(67,1044961019980849316),(69,1035927981531652233),(70,532376483951837459755289419909),(72,8707854109071897665669),(80,62871669594184056575164548),(81,140754603188444),(87,1139536063473451095),(88,61146779990770191806619566153929130000),(90,81922609283096),(91,16711622708),(93,421967749017621098016838501415330152333316),(95,1085494519158710445),(98,207262103035942),(100,9408979025202901672142),(101,139104932306996),(102,131956026753228),(106,1031445275376517253),(107,1860034479557697561),(108,1878015339741216787),(109,77682855932712290247983318),(110,619038332069011620116506787893),(111,127008962437172),(112,120407194837140),(113,8707894651364148551732),(114,828762947891413044),(115,544992733677674518),(118,15385156547615750807578),(120,1126002723327828125),(121,9335092916379678318617),(123,140203907539103),(124,140750240456849),(126,824256599887757364),(128,10000425012),(129,990878239953133701),(130,136904499298328),(132,99517413400709),(133,1116976830227726456),(134,10268876852),(135,86321663090740),(137,140204444623029),(138,10000310324),(139,5132036482521614609736888149540917),(142,1540282755445891091),(144,1062975421308510260),(146,4685968444011242053657),(148,13490257960),(150,8412706199492015398964),(153,9408839391622005768371),(154,9150301217023463555192),(155,138555175993397),(156,6789117975588439728263),(158,86321931657268),(159,8523224525002509590663),(160,1860043277261791305),(168,1153061707440677054),(169,70126220951332925597876375),(171,99136086532888357612363801),(172,14647106643980540108804),(173,812155164623856634980152320021),(175,8117283551094349283441),(184,9408771817283408576654),(186,1139513522008613011),(187,1144046262788145343),(189,981886983952621719),(198,8191151593282797183118),(200,235303609442377),(203,3837386676580274069545),(206,99135754586070623149301765),(209,1139528366891671624),(210,139104328851662),(213,8117364616987958976652),(217,140204713050318),(227,594257162724064806676216750104),(228,89464680084040120937947153),(229,1130507972424163494),(234,10537312308),(235,13577884560991651110985),(236,8053768216),(237,95119098552372),(238,8892371100950639263949),(240,92919806599220),(241,125905424130100),(243,824225259779063860),(244,125905692565556),(245,1697904891965784089),(246,125905155432500),(247,774711505958502453),(249,1026913085091250229),(250,11601929385437355783842170190130058251726380957737),(254,900805693891215385),(256,128462463042712374295846959),(257,51510160980015761200673883918822588432),(258,1148536113151058067),(259,51512270585850958307759349847665573910),(261,1139537163924217958),(266,101167016222772),(267,314470926191660845255535288400),(269,136903559741526),(272,1035932929870848134),(274,8855337961076086874140),(275,1031425481684066356),(281,80273342496881),(282,61963942261352250448420977),(284,7564070381167729320071),(285,12819292332),(286,89464347903039054343864345),(287,140754468184116),(290,123156644962356),(298,1148557009911996468),(299,1806001728584532012),(302,1148555360645005502),(304,8377090783557078043452415968731206),(305,1035941177416278183),(306,12483674284),(310,4868332962466785702914012541493383),(311,37480611392548597034950684),(312,314470925933356879279032705049),(313,111225344837124888237309997),(314,123706333405224),(315,68917036823248722171969561),(322,12148048019),(323,131956697178224),(324,16711024712),(325,131955757621360),(326,139103321792564),(327,6530863560755663478926),(328,16107044936),(329,138546787024920),(330,140754468700344),(331,39881343108278774493727936438749855888),(333,572010482681241625),(335,76775645027646455489872070),(337,1040432681274720431),(339,981900731069595794),(344,1720444884026351671),(345,16710811720),(347,139100570230836),(348,57732664949665607428669572),(350,206716306792489),(353,110512193871912),(355,16174760113),(356,7895909108658213396501),(362,12282388532),(363,12550823988),(364,12013690932),(368,262473514794756239832709087236),(369,92370050850869),(371,77380144821912175434457256),(372,101715899752500),(373,101167016476724),(374,101167016345652),(375,828760198978109492),(376,97867541938228),(377,101166076821556),(383,2292093043198753985496359578574870),(385,99136381680793537099407385),(386,4464440867097980248089),(387,1116978477548707865),(392,131949516423255),(393,1139533865389334624),(394,101717107875892),(395,12987079838376689066064),(396,136901614297140),(400,136905372401823),(402,140204444549172),(403,12416524340),(404,12416393268),(405,1121500773102043188),(406,67405658192317795200655400),(407,115465993148854618477428783),(411,139104395952301),(412,9150418326557834805301),(415,131951932645510),(417,136355548889175),(418,140200014692404),(419,124258908332187),(420,124807321968794),(423,11363433064927097757716),(426,37480611392548597035008028),(428,144295676237479092629783422816950273032236),(430,3800421132487614603295),(433,139104396026033),(434,99135717629532080812924953),(435,97867072217140),(436,17114325164),(444,140200551833772),(445,4685909891718998056985),(446,105015642783903),(447,1153061705090981983),(449,631416522096970065463357898897),(453,101167352021044),(461,572008833883758614),(462,1491011),(463,4464580491881843449881),(464,108311694327940),(465,92367097618472),(466,116008275722372),(467,124804368744580),(469,1085494519158989007),(470,1459221259950268420),(471,5192925804921125558695575288225951),(473,140749972111525),(474,140754468405405),(476,136901479923764),(477,828762948495392820),(479,8449545644995675234440),(484,1153060607593390253),(485,8892267487368790024334),(486,140204712960207),(487,1139528916379344948),(489,4685968447312595968073),(490,170982581846078),(491,77078356133923174164635796),(493,1843224),(496,963883583378350214),(497,1035941177416278150),(498,77380661420840224095264902),(500,9335083949869669654580),(501,12101681149487780249668),(503,932349587141902486),(504,12416639028),(505,1153060609002504244),(506,139104395632793),(507,106390158108042179981795401),(509,1139543211641331893),(510,4685981958111276752969),(511,77380587593326033039171752),(512,1116976278525452317),(513,8855486617253091852492),(515,71939646596776410226475208),(516,15053020595190753755202),(518,112709740839044),(520,124806919127092),(521,113809252466820),(523,2150098843603716468584700197396484),(524,120406322233476),(525,1148557009375387855),(526,9445881510652964102334),(529,2150098843603716459575852614696964),(533,129661279064764051601522700),(537,140754468577477),(539,21103644608692608973194863281422131204),(541,138555176222744),(544,111225344864155832655675433),(545,1080982120351064196),(546,8449595189539579863188),(547,968361341596360756),(548,7933045821429597331606),(554,7896012694752540540980),(557,140753663090740),(561,1148550411030290484),(563,131951194325124),(566,13208440776058034905161),(571,138549069291550),(574,9408852910117939150934),(585,1860056472676524126),(590,1139531116677685405),(591,104465886789684),(592,12282134580),(593,12282265652),(597,71335072983983904049627188),(600,77380144848943670346965168),(601,140204713058509),(603,136353803845685),(605,8486358058452586397748),(606,139104395952302),(608,8523364151436311257238),(614,138555109081141),(615,12987016787982040137801),(616,12618144960200965808201),(623,1031445274437066899),(624,84120693375048),(628,9150611998933997396054),(630,15495837029652341907482),(631,990910128676118580),(632,140203907031092),(635,99136086636478846428848196),(636,1044961019980849321),(643,307041169708493860410606764060),(644,138551887863880),(647,139104060399773),(651,1044961019980455988),(652,1010196854899879905402200621122),(656,8449626711987856973876),(658,1153022121733382196),(659,8412706204991721021492),(660,500950148459655933253254766961217501470737),(663,81922609283100),(664,76171182117838041390915780),(668,37480722248663321169739820),(669,9445881522744840347821),(670,12282208308),(673,1121500773101920308),(683,7932780077155946315804),(684,63476640706440619343634452076992585736),(687,136901144248372),(689,136900204798004),(696,8117513249519557460020),(707,13208364209916567281737),(708,4685968447862754230310),(711,140204713058488),(712,123709756571796),(713,594278926303840326245927731336),(714,72544109497576520995094580),(715,1139543212379906256),(722,9298194966416557285481),(723,8412152194057900466201),(724,125906900672564),(725,9298240003512342618217),(728,9298194951023394496617),(731,8707908163813708087502),(732,69219342092158518741409940),(733,16980476123),(734,93701159823486682300604441),(735,8892321532763476041876),(740,140754200363060),(742,828762947757178932),(745,1148541610306469940),(748,101167351889972),(749,101708449873944),(750,1139537709519003701),(757,77077913371533558110601384),(759,49186324434648203596249721397760565273),(760,12752191537),(763,1139536064412590180),(766,138548666638360),(767,139104396026076),(768,8449437529463264780340),(769,1135006621899997308),(770,100615985537171),(771,1139543212379906212),(772,500916415587240220985275169935878724730926),(774,309519165997544756919495245870),(775,140200014569524),(777,100613435031624),(778,539068416266718458408634578121970246172713),(779,1121476580557750358),(783,138552827101237),(784,5829828726513952628761),(789,1008887686834339892),(790,1135039063399170220),(791,633901471333153050184327233708),(797,963857185367072791),(798,140204712779959),(799,968374537145335967),(807,1148555909729673388),(809,138552894521440),(810,7895895594564756512854),(811,140203907473567),(812,1144046262788145326),(813,9445881510100389396532),(815,9408623198495705374772),(819,779206857906569349),(821,125906363686964),(822,140749770580121),(823,140754602500148),(825,70126220870269782511984775),(826,140203907686577),(827,1139534413132103732),(828,132506252140596),(830,125359358943328),(831,99135754491495030840434713),(832,77380624486820780614983845),(838,628933990896997336276363714585),(840,124809335308436),(852,1148557009375010868),(853,139104932921396),(854,11946631220),(860,140204713058535),(861,1135025313798914077),(862,1144052860663316666),(866,139104395452573),(867,90170222346292),(876,101167016386612),(879,1157563659545428159),(880,77380661335267432793235622),(882,15237474523478155927577),(889,89464311009554755215458329),(890,990907379897016372),(898,15301812311),(902,932341889620869256),(905,1751936540138848260),(906,12349235252),(907,1143997876692328477),(908,1787965337157812228),(909,136905372770488),(910,136905372770487),(911,1823994134176776196),(912,1842008532686258180),(913,34155954825249611298553864),(914,8449613206687204286623),(915,188574767759422),(916,31435871731111196889497625),(917,136349642825752),(918,3547445),(919,1337629569448730662),(920,136901412257846),(921,3514641),(922,14352044320389790793794),(923,139653278580857),(924,139654889193593),(926,138553767165976),(929,3514649),(930,3547417),(934,9445881522747994726607),(935,631424986754742959874925387929),(936,1589840493960421398),(937,4685981958108659130390),(939,1148518521434742934),(940,3481897),(942,3547433),(943,9298239987019668201577),(944,1148541614937571536),(946,8191250689517163757703),(947,1819512527466643500),(948,136905372795061),(951,1148557009844371481),(954,1139543212245418148),(956,1148554810352271544),(959,3547447),(960,990887036314665105),(961,140200551743647),(962,140754200436919),(965,136904230830152),(968,119688342123810798424244268),(969,104465954103441),(972,138555176222792),(973,1148554810351878313),(974,14610298737421724516418),(975,38387564205356124912148521),(977,1026900988382969956),(978,900800198816596040),(979,1134987379439861884),(983,3449175),(985,1134986279256858649),(987,1143994578694602878),(989,1134993975838253081),(995,3514721),(996,963850593599782998),(1000,3481959),(1003,819735405523927094),(1005,136905372197017),(1006,1035908187637710950),(1007,1153061707037786271),(1008,684627416702812184),(1009,623991300413729154540505931863),(1011,3121521),(1013,3481969),(1014,1008886589873487968),(1017,4847810366198719481694669007994928),(1020,3449209),(1021,4169450589554852831249),(1025,12148088985),(1026,8523251547150365327510),(1028,981885336094474395),(1029,6530854548608405086345),(1032,1117012568181407864),(1040,1134992876326625305),(1044,9150409303414520447096),(1057,140204713033911),(1061,138554573168781),(1092,7674561686727914750087),(1102,119989097659022580941733892),(1109,10921089541962360733732),(1111,8560329705974398574767),(1114,138003474841748),(1117,140204712960173),(1119,140203907080337),(1124,69824827285535),(1131,83571340443672),(1145,990900230454149253),(1151,572004986129932319),(1157,9297834622371274080308),(1162,1139543212245655772),(1165,9408668240540568223894),(1178,1116972980930379896),(1180,279807093712985176152765308945),(1182,140749837885585),(1188,828762948696899734),(1211,421971238626495623837783361260723659489286),(1222,59847953106111429574983815),(1224,684628510845075480),(1226,1720444882952626235),(1228,1148550411634647238),(1235,1540287703718486089),(1237,1338775222962880103470760982626308),(1239,1720444882952577055),(1240,108313439240333),(1243,3383639),(1244,31133308234815862091358230),(1245,3383607),(1247,1720444883153903647),(1248,1396185707164590121),(1253,3383679),(1254,4685896380920115945503),(1255,1148557009912430812),(1257,141303955292256),(1258,12819202207),(1261,10268639304),(1263,8053653528),(1266,17114833116),(1267,141303955308668),(1271,1153061709118423199),(1272,141295700902008),(1273,31133566520765789206003734),(1274,9408668240540568117398),(1275,1031445275041407124),(1279,101712878960664),(1283,9445881522748464226476),(1286,12483698857),(1288,77380661294714143680905388),(1289,1116976830227611700),(1290,1153060609002873052),(1291,140754468831411),(1294,77380661380308926490812592),(1295,262470492037476332793191841836),(1301,8892375605650314879142),(1304,855785096552300691),(1305,140754199961745),(1307,105015844151461),(1310,887296548303675526),(1311,1540300897656692758),(1314,1148557009912398008),(1316,3383655),(1317,7305586271207541497895),(1318,17114833121),(1319,89464975227449398050234376),(1322,227055460081686),(1324,227052842434582),(1327,138548666081304),(1328,12349464743),(1329,42207532655818064223487422192606650504),(1330,628941247698974383220349649038),(1332,1044961022799585444),(1333,1017933926738911410),(1334,125354526547992),(1337,210562785665094),(1338,76171182117838041390874820),(1340,3449161),(1341,257520848090887012944982867976),(1343,572008833883758630),(1346,900803498021822473),(1350,1116994974048518160),(1352,3514711),(1353,423386197419933718),(1356,115461677079162465094197310),(1358,139654889193525),(1359,140749837820071),(1361,139654687866952),(1367,3514697),(1368,2292169806059954773563903186337800),(1372,227059285286982),(1373,1116972980930379829),(1375,99136086609449551411879944),(1376,99136086609449551411879961),(1379,99136086640987943144570948),(1381,21103786612797236257140692157595197488),(1384,9408830389920510238877),(1388,3481929),(1392,9335097462319832473764),(1395,4685909874125201203225),(1397,257506036793989630105254789128),(1399,1148541614803255455),(1400,9408965508355296051359),(1404,1121513967375269942),(1405,1396163716931985415),(1406,1044961022799282309),(1407,1144000075715584025),(1408,1085493418036633764),(1411,120956950651027),(1412,7674638263315883761806),(1413,89464679944432381115809817),(1420,138555176222816),(1421,13614165527149926465544),(1423,84628017435285879810891796),(1424,99136086640974748803276808),(1428,77380661420845722727334094),(1430,990887036314615953),(1431,77077544414117043620905126),(1432,9150553435095270719608),(1442,1720444882482815007),(1443,140753663099039),(1445,1540300897387995167),(1446,140749837688977),(1451,1400679964231917606),(1453,140754468831457),(1457,1153060609606951141),(1459,1044962122310688903),(1461,1071983720276738214),(1466,99136086640974748669124625),(1468,9445881521095975510191),(1469,1085494519158849702),(1474,108202919607636519171989542),(1480,8191183131675536384150),(1481,990882638268104837),(1488,1153061709319626942),(1491,1153022671489171615),(1495,828762947891486873),(1496,140203907596460),(1497,1080973869852729385),(1498,140753663099053),(1499,1130533264211607716),(1501,8486322015906839584791),(1508,140204713058533),(1509,99136086640987943144554504),(1512,99139185734528572896911368),(1514,12483698833),(1516,108203546837467972772487209),(1518,139104060407987),(1524,1396149973036507155),(1526,968375087236792479),(1528,9335178533160573182100),(1532,1153025970493849753),(1533,124809201172684),(1534,8191322747111201710215),(1535,1153060609002873019),(1536,125356540370998),(1539,13208440776058102145062),(1541,13208337187766832390185),(1544,125358687854678),(1546,1153061709319979213),(1547,9445881522749135503480),(1548,9150589481488032718968),(1552,7674750854955835465861),(1553,140204712902846),(1554,5030552625516973389041000359534712),(1555,140754602557599),(1557,6494033123002691993736),(1560,140204713058495),(1564,17181311039),(1566,9150553421901131186296),(1568,136354743689336),(1569,138555109965944),(1570,210015244132399),(1571,17114833132),(1575,1153061704621752489),(1577,9298127387684947132540),(1581,9335137996364068413585),(1585,19932323944),(1587,120960709066900),(1588,99135754491495030974652441),(1590,99135754568056224505602065),(1594,3088713),(1596,1396146123605008409),(1601,140204713058524),(1603,141304223744096),(1605,981902380337037398),(1607,122060220711062),(1608,10921224649951181832200),(1609,1139540462862188716),(1613,711652309847171095),(1614,1040432681274671254),(1616,1139547059999326328),(1618,140753663148177),(1620,1153060609002799263),(1632,999917328870326343),(1636,9445633786824666365968),(1638,1026900988382969981),(1642,1540282755446136851),(1645,139654889193573),(1646,990904628500660369),(1650,633902378470284653271908081784),(1651,6493970066010503446663),(1657,936845489248256133),(1661,1148555360644874399),(1664,1035950524204638342),(1667,140204712591543),(1668,140203907670193),(1669,1080973873006977129),(1670,140204713033918),(1671,139104395657399),(1674,1396172513025007638),(1676,1139548160047939757),(1677,1139548159443607725),(1678,120960977502356),(1681,9335183037310225391812),(1686,1153058409979617464),(1687,1148554810352246968),(1688,6789108968389319204997),(1689,1062977070912282820),(1695,1139547611097505976),(1697,12618036868861838041110),(1698,1008923977698181241),(1699,17114833053),(1704,1085497268072390852),(1705,104466088394897),(1706,74962182511230070920511590),(1712,12618036865012607426579),(1713,1540278906014588953),(1719,8892253978219175354504),(1723,9445881505701604614294),(1724,1144046262788145329),(1727,2576128490155799620174094440783916),(1729,1139547611097506012),(1730,9445818456959444811921),(1732,8301967182757513912470),(1735,1153054008510062745),(1738,14161068164),(1739,206716307120201),(1740,981897982155882520),(1743,1080990362527146057),(1745,1116971880478941215),(1747,9445881514501254660255),(1749,139105000063133),(1761,8523395679382683246727),(1763,1540300898059345942),(1764,1855536379099578448),(1765,139654620758117),(1766,8191322758109539254407),(1767,101166882324639),(1774,3854113441943198152676959230550089),(1775,138555109965948),(1778,1153061706366836926),(1779,2292184663457153209615223741530137),(1783,140754602623135),(1784,1144031963700273247),(1786,1116979578671136865),(1788,138553498476640),(1789,138552827387990),(1793,31133418946813199529615377),(1799,16710811672),(1800,136905304703000),(1801,614073876825560952273103782008),(1806,8412679160296561352741),(1809,1008926177124515936),(1810,262470492037476332790507159556),(1813,136349643218968),(1815,4464607518978239553577),(1816,69825901027375),(1817,1067474069576982676),(1819,140753394712749),(1822,8560329705974398263431),(1832,1085493417432424617),(1836,111225344864159681416372293),(1839,8781695141208057848015),(1843,8117351106189076889745),(1848,125354929758238),(1849,9298172442926566744188),(1853,139104395649177),(1863,8264965591174996852832),(1865,77380587593330983257620649),(1866,140753663148218),(1867,9150409306713055330424),(1869,1116979577060335645),(1872,9150598490336890331256),(1873,9150598493085333971064),(1874,9408956492908697215096),(1875,1116971880478941209),(1876,9150337241971252297848),(1877,38387564205347329960124424),(1879,15237582615368918556697),(1880,1153060608197492910),(1883,139104932921527),(1884,9408956494009484279928),(1887,9445813959957289730238),(1889,9297983259302731743356),(1890,8117427667382742212756),(1891,4685981958111478079561),(1893,8560226109437797523465),(1895,7674777876553733906568),(1899,9445881522747994783951),(1905,963883583378350223),(1906,9187527987482803634230),(1907,140204712960191),(1910,235311528403038),(1911,140749300924575),(1912,684626314707312664),(1913,702645114417979416),(1917,1080995317645164711),(1918,1116979579476443233),(1919,9150666049822886010953),(1920,9150485859658302169097),(1922,837764099362381959),(1923,9445881522749135372408),(1931,1144019320927789214),(1934,7748727289405614060789395989651518),(1937,76775645027646455489609894),(1940,4058752127205888016406),(1944,140754468757724),(1948,70125372315538792245166215),(1950,1026906483659120665),(1951,111225640025578960065265737),(1956,1130507972356915350),(1957,633900261816956547207403921528),(1959,3023159),(1960,8117454696127331991696),(1969,136354743648309),(1971,136902620217416),(1976,136905304703072),(1978,9445561728686241882136),(1982,140754468831389),(1983,1035913686403563617),(1985,900803494867959837),(1986,1153060607593267345),(1987,900805697582407752),(1988,136352931709024),(1991,1116978477548118033),(1992,9408965504507206820030),(1993,140204713124023),(1996,1459221261091119108),(2000,3800421130838347161622),(2001,3800421132487614603286),(2003,120956816334981),(2004,8191286718314182787217),(2005,8301967182756440096913),(2006,127008962584740),(2007,62568921720526025079791752),(2008,1139536614974398628),(2011,628946084029563747881694118054),(2012,1860056471602651158),(2013,1116979577060335641),(2014,1116979577059778585),(2015,1116979579476443161),(2020,170437120548886),(2023,125908712800453),(2027,1117010368755073121),(2028,1117015866313211991),(2031,1747451636101980164),(2038,1040455772629491847),(2044,1080990367828746281),(2045,3800421132487614603289),(2046,8191250689517163823239),(2047,819740900598399001),(2050,711654509541310489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743080 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a39dc7690035 0x200c00d43f587ea 0x1e603c801a8e93 0x6a043c0870035) (w 0x42400d4285850a 0x180e301801a8213 0x6a1fdc3fb0035 0x13e400d43ff87fe)) (q (w 0x1e003801a89f3 0x6a05fc0bf0035 0xe0c00d43d787ae 0x9de13b801a8707) (w 0x6a089c1130035 0x3c400d40838106 0x3c62f589568037 0x3322f5c04f1bf5))) (q (q (w 0x254a3a5c50d0a3a 0x1d8e43a85130382 0x105e17e89c1082d 0x25743b4c5af180d) (w 0x2be40ff81cd0eea 0x3c4ab8333119a 0xa223b5c77b0fa2 0x7fc3b586f30ed2)) (q (w 0x1a8c4aa800f12ae 0xccc46680b715f2 0x1da63bd87d10eb2 0x2e845b180c90dd5) (w 0x1c0c4b186b11dce 0x18cc397822c8193 0x1a040f7472f8b5e 0x1cbc4ae87750bbe)))) (q (q (q (w 0x7fc00b81d300b2 0x1b4c381800f12ae 0x2be435189550192 0x1a0619988cd016e) (w 0x1cbe2ef8d2316c5 0x25641a58769082d 0x3c4ab81ff1232 0x1a8c4aa80c9069e)) (q (w 0xccc46680b715f2 0x7fc5ab434b8d02 0x1cbc4ae86330b5e 0x233405b86a312aa) (w 0x255c3818af90666 0xd3e4f28963001e 0x3624416893912a5 0x46c09189771f0a))) (q (q (w 0xd5c1ad88950232 0x256417c8c7905fa 0x182c4f289631232 0x16bc1a786818da2) (w 0x3ac4311895d1916 0x1acc35189550e5e 0x2dc28f86d10d9a 0xccc4668af903fe)) (q (w 0xd3e381800f12ae 0x13540328bcb12a5 0x360c4ae85af0566 0xea4466800f12ae) (w 0x147c397c77b15b2 0x1d8c397476b8666 0x2dc35189550ed6 0x34344b1472f8666))))) (q (q (q (q (w 0x105a3b5c6310c66 0x8ac11682ad00b2 0x9943408c8a80b3 0x1b3431286b30d6a) (w 0x25742d784330da2 0x1a8c4aa87031b06 0x23340ff80b70e5e 0x2be400789570666)) (q (w 0x8ac28f87628457 0x1a8c06489548457 0x8ac3b440c9816e 0xd2c17244338192) (w 0x5541a788750592 0xbe41ad89770456 0x24644ac811b0192 0x2dc21982fd0246))) (q (q (w 0x255c19988cd03fe 0x162115caf9001e 0x1d6437982890b5e 0x48c4bb822b0ee6) (w 0xbe417e835b0236 0x24644ac80c90866 0x233457c81ff016e 0x187c00789570666)) (q (w 0xaa46f34059816e 0x255c2d78059072e 0x105a064c703001e 0x74c0e782f906b6) (w 0x187a08dc63316ae 0x256408d41238e06 0x255c2d781ff1232 0x18c4064411b801e)))) (q (q (q (w 0x25843588ee704ba 0x24fc08d89630d42 0x16409186af0bca 0x3874007895703fe) (w 0x1c6c4ae411b8446 0x88c02c8e1d0236 0x258469f89548237 0x1644ae86a10d46)) (q (w 0xd5c3b580c88247 0x1bcc3aa89bb05f2 0x3c4ab81ff0566 0x32630f81230236) (w 0x1b9a08dc1c31071 0x27ca091c6b70a92 0x1a115c12f0a5a 0x1a7403c40078d3a))) (q (q (w 0x20e45468c2a8567 0x1bdc29d42c984b6 0xb3437e8c4e85f3 0xadc1c4823e8697) (w 0xcd4428434f92c2 0x78c2c1405980b2 0x37ec4af43358bd2 0xe3c14c825d1a1a)) (q (w 0x1a3c16b836904ca 0x43417982ed03d2 0x1ff46cb425d8652 0x18c2e182310eb2) (w 0x5540ec4417927e 0x105e15784168867 0x105c4ae83f51bf5 0xca408682f3039a)))))) (q (q (q (q (q (w 0xae434c834e87eb 0x20b432a80a70f26 0x99426d843307ea 0x7b40f482d70f92) (w 0x43417982ed0e2a 0x29e3a488cd0652 0x257a15cc707168d 0x13744af434f89c6)) (q (w 0x105e707895e87eb 0x2572271c69d07e9 0x170c2d984e901e2 0x2cba078c8cd0d4a) (w 0x9744aa44e985ae 0x9761fa84e30d36 0xb9a271c4db127d 0x37ea173c31d1b1e))) (q (q (w 0x225229dc95d0d52 0x379464581bb0a9a 0x1a7429d448b8916 0x1dfc2de83948a77) (w 0x214448186a71002 0x16f637e86870b42 0x122c32ac1c51059 0x254c243847c8917)) (q (w 0x39a23ec6ed0916 0xdd41b9863b01e2 0x240c37e847d06ae 0x318c2f740e790a2) (w 0xaec68480f112ae 0x16f223ec8cd1206 0x39e428847d01ce 0x7fc7948c270c75)))) (q (q (q (w 0x1904324895701e2 0x233423e80e70c62 0x257437e89030a76 0x12ea073c25d10a2) (w 0x3c61b786410d3a 0xdbc0788d0d1bf5 0x19245038dfa81e3 0x257437e80f104b2)) (q (w 0x2574073834b01ce 0x3c602c879a81cf 0x3c426a86a304ed 0x257c02c8d2f12aa) (w 0x257412e885101ce 0x233406484b681cf 0x135413b40c99206 0x3c64ae80591a5a))) (q (q (w 0x1a9a12ecc1112bd 0x255c2d981ff018a 0xa6c44a89d5017e 0x23344b1895304ee) (w 0x17ac4ae40c586ae 0x2574062834b92be 0x3164af80c91206 0x9dc1ca83631bf5)) (q (w 0x3c44af80c50696 0x2442062c95d0192 0x75422240c98d32 0x136c6cc8ef30932) (w 0x71434c883a81e3 0x120c23c869d01e2 0x195442840f1891a 0x131c26d80f10006))))) (q (q (q (q (w 0x1ecc43040f1891a 0xcd634e833484ef 0xa9e24d8499054d 0x131c189c3131bf1) (w 0x3c626980f10697 0x3ce21a5c4d30695 0x19c4578406f80de 0x7a42c144458fbe)) (q (w 0x86451544798c3a 0x1a6403a839e88fb 0xd2c2fe852b0c32 0x131c6fd84db0c32) (w 0xc9c03c40758c32 0x186403a86990d3a 0xec419a8075898e 0x8b4765858a866b))) (q (q (w 0x20043fa875d1492 0x255c2d981ff0d4e 0x7ac353439f919a 0x261a0f5c5b303fe) (w 0xc09481eb0d32 0xcd41cf80030bfa 0x1d46a88583039a 0x131c2f084db0762)) (q (w 0x1a64003407581e2 0x2f246fd40078006 0x4a6263807512c6 0x1bf43744007800e) (w 0x13e219ac6470d16 0x287420282470d3a 0x1bc26386e31a02 0xec400385e101e2)))) (q (q (q (w 0x117c15080b8848f 0xec42f0806f00fe 0x191c07883f9048e 0xec40038e510f06) (w 0x93433d83e480ff 0xcd4110807f080a 0xbd407884c700de 0x160c2b6868b000e)) (q (w 0x17f2037c5e10762 0xc3c184770376 0xc26d85fc80ff 0x11dc1a581bb0252) (w 0x160c0378bfb088a 0x1a2c00185e11602 0x1c728812900fe 0x1be1d884db0696))) (q (q (w 0x1bc03fc69d03c5 0xc03a8739000e 0x1fc534406f8252 0x1e03780070bc2) (w 0x131c48180030191 0x19741f381e7000e 0x11c06840078d3a 0x20e4168806b080a)) (q (w 0x25bc1f389df038a 0x13642f083b109a6 0x4541784047800e 0x1c0238285126a) (w 0x1784534869309b2 0xf9c75389de808f 0x134c26c800712de 0x3a9a023c047091a))))))) (q (q (q (q (q (q (w 0x14f4183406f891a 0x134c4b783e713be 0x268a03fc4d9000e 0x277c1ab837b06d2) (w 0x14ac5d889a28173 0xec42f084790a46 0x134c4b784c712be 0x3552064c4d9000e)) (q (w 0x114c54981f703fe 0x204405681af01b6 0x3094583816b0a3a 0xb4465288bf01c2) (w 0x7140dd88391142 0x3240e0888303aa 0x236c05c89df024e 0x1fc487804703c6))) (q (q (w 0x257c1d885e108f2 0x1c269896f098e 0x25bc03783e709b2 0x1c4ef84d309b2) (w 0x147c183404787ce 0x134c4b783e713be 0x1c26684d9000e 0x2282037c04709b2)) (q (w 0x133203fc9a31192 0x11c26c80070bfe 0xda4374400780de 0x236c1388984808f) (w 0xec420283bf0b9e 0x136c42f80071336 0x1be263895f1f12 0x7bc1388fad1309)))) (q (q (q (w 0x217c003899b11b6 0x131c4af8f8909b6 0x9ac71883548173 0x1dc43f282e50cd2) (w 0x18cc06e833b14aa 0x36ac4c2860b0ae6 0xe5438886bf01e6 0x2e4165824d039a)) (q (w 0x243c03784610806 0x524024804b09e6 0x7540d7852b0232 0x27544d181a901d2) (w 0xb24568816f13ee 0x8e403580cd054e 0x266c1d88009014a 0x20e42ae898f000e))) (q (q (w 0x220c0dd88a1038a 0x136c42f8f890382 0x243a05cc4c712be 0x5244c289a304e2) (w 0xa3c2e788db1d4a 0x309420283bf031a 0x1ac05c847b07a2 0xec40af80a50472)) (q (w 0x71441c80071336 0x70444181bb1142 0x257c26d885f1f12 0x14f448740b9898e) (w 0x268c17180c700de 0x3a942298581031e 0x2754316816d0692 0xb145ea82cb031a))))) (q (q (q (q (w 0x147c23d80ad184a 0x2e43a584a70a3a 0x71441c80070762 0x70444181bb1142) (w 0x2e626d885f1f12 0x6344d1845300dd 0x5ac16480d102e2 0x2b423d8605121e)) (q (w 0x220c05c84df0e96 0x71441c80070382 0x217c7c481bb1142 0x1c441ca406f89b6) (w 0x202c58489d502e2 0x147c23d80ad00de 0x3fc0b584df0e96 0x20e445088830172))) (q (q (w 0x15740e281bb0382 0x136c42f80071f12 0x2e67738c2280df 0x31e2d483f1061d) (w 0x127a064c11d0e41 0x188c26640db8886 0x228437b89ee81bb 0x152c19640f18d62)) (q (w 0x47628e8cdc81ff 0x4a63538c7518d9 0x8fa0a4c51f1f4d 0x23746cb869d00aa) (w 0x3fc5fe416f8d32 0x222c41183b7147a 0x342c0dd8b75025a 0x1c1c02a83a90712)))) (q (q (q (w 0x233c11f83cf056e 0x132c422851f04ea 0x1a6446e83a3119a 0x232c0b787ff155e) (w 0x70446740558d3a 0x15602a886904ea 0x233402a84cb1089 0x236a02ac2c30746)) (q (w 0xee202ac0550102 0xc641dd826503d2 0x3fe2378f3e8103 0x1fac3fa89cb065d) (w 0x7b4178412d8ffa 0x5c635a801a82df 0x15ac75081bf1071 0x220c0da88a11d46))) (q (q (w 0x1c2428984150816 0x1c8a0f3c69d09aa 0x266c2308ea11e02 0x261445086c51e96) (w 0x268c09380f31192 0x351c34e894d12be 0x105420584d303ce 0x1314384851309ae)) (q (w 0x350c4af41e789aa 0x13144284221929a 0x79c26a885f0006 0xcc402a41e789ae) (w 0xc262893e8473 0x93626a894c848f 0x24540574247848e 0x39c06242758a26)))))) (q (q (q (q (q (w 0xbd413a834f10a2 0x31632e84d30e12 0x1c2426a8e931ec5 0x13140f38513018a) (w 0x3bbc45040c58d3a 0x268c05788c9141a 0x188c35a84d512be 0x134c5ad8a4d0d9a)) (q (w 0x1c2428983c90d3a 0x33435986cc84eb 0x1c2428981e704ea 0x19da0f3c4c5018a) (w 0x9d60f38329021a 0x972153c44f1cbd 0x134c312825d815e 0x1354262828d16b6))) (q (q (w 0x972161c70903ce 0xa5c2a280cd0c46 0xb0c4ea83951f0a 0x8fc26984c509aa) (w 0x144c36686b316b6 0x9760f3828d0e12 0x245405b80af009d 0xa3412e83ff098a)) (q (w 0x144c0f384d30e12 0x21d40da8894809f 0x1c2411f827510a2 0x1fa0f3c04f03ce) (w 0x29340f3800309aa 0x2ba027c4c5009e 0x15203ec07b00fa 0x1a449a41e79c7a)))) (q (q (q (w 0x23212ec05500e6 0x1c0c395408d8222 0xdc0db88528223 0x20fc0888f7c84eb) (w 0x16a41b6884104ea 0x38aa088c23b0c4a 0x9d608888550e06 0xa3601b8f7510a5)) (q (w 0x215414686a307e1 0x217a088c11104ea 0x44439e42758d32 0xa5e35289de851b) (w 0x4441468a5f0b51 0xa3633580548223 0x21d2161c3fd09c1 0x1c0c1da42c98382))) (q (q (w 0x214202cc05905c7 0x254c35283f50382 0x240a02cc05910ea 0x164196c04f006e) (w 0xcbe1ea82fa80b3 0x132c1fa80a71821 0xcc62c783d6814f 0x36a129c25300a9)) (q (w 0x10e462340db8b52 0x1a4c176433593ca 0x78e0f180548697 0xbba1a7c13d0d8d) (w 0x8ec24f439f85b2 0xeee38383f28747 0xefe44081b7113d 0x28da1e4c5a9093d))))) (q (q (q (q (w 0xf461cc839305ae 0xf56194834f06ce 0x12b44c28fed0e95 0x29ec3df83a90282) (w 0xf964cd85c50ac2 0x13ec0cc89b10de9 0x148c4ed806307ca 0x266c38884750dde)) (q (w 0x1e4c15d8a8d0532 0x994053896f071e 0xdc403f413d827a 0x7a4132813d06e6) (w 0xd2c347869505ae 0xadc1b3834f07aa 0x29c509890f0652 0xaec6e788a080ff))) (q (q (w 0x4f64d187111192 0x4f41b487930235 0x220a09ec6bf0aba 0x1c5449a42998386) (w 0x373c0848a130272 0x2ba084c32905a2 0x91426d81390c02 0x4244cd87111426)) (q (w 0x29c194855d169a 0xca415b8298815f 0x3102057c0af1072 0x1c441638dcf03d2) (w 0x1b1c35682d70766 0x2bc4d0855d0652 0xe434c80af92de 0x2be05780a70006)))) (q (q (q (w 0xe42084c68f05d9 0xaee1b4826516f2 0xaec0f481db0be9 0x3c19286fb09ca) (w 0xf421a7c2d70652 0x220a1b3c6c70652 0x1804132807f027a 0xd9c4f88c4103d2)) (q (w 0x25bc487824500aa 0x29c16b82d5069e 0x174c36983290212 0xca436c865d0d8e) (w 0x1fc278899a80ff 0x1a6401c407f89ba 0x42415d86f7027b 0x1fc35682d70652))) (q (q (w 0x7a4198813c869f 0x1fc3638329069e 0x4f600180a680ff 0x4f426e8efd12dd) (w 0x13744cd413d8072 0xd9e1df896c869f 0xdce45089af121d 0x3c4848b451135)) (q (w 0x1374441437386e6 0x205c3e383f70a0a 0x29c2958ec706e6 0xb0c4b3437393b6) (w 0x25bc44b800f0a6e 0xd9c02f80a706e6 0xb0e09e807f0d8e 0xca416182d50db1)))))))) (q (q (q (q (q (q (q (w 0x1c4209ec13d0d32 0x4f41ea807f09ba 0x135c194813d056e 0x135c26e80ae827b) (w 0x2ba09ec07f027a 0x2be09e807f0fb6 0xb0e48089cd1125 0x12e41e2839b1211)) (q (w 0xd9c4d38bba86cf 0x1b6c40987af0586 0x2412161c4af1be2 0x28aa1b3c8971192) (w 0x29841b382c30b96 0xd5c78b838503e2 0x17c16b82c7071e 0xd2c12286ad0bb2))) (q (q (w 0x2bc09e832900fe 0x9e05386c7004e 0xb0c0f885cb02a5 0x12c1c783571e2e) (w 0x11540058367058e 0x1ab402f84a105ae 0x2bc0138165048a 0xca41a580a7095e)) (q (w 0x136c09e807f0d8e 0xecc16b86ac8017 0x1b1c09e800b0e1e 0x34cc4c2400b8652) (w 0x8a411881ff0b42 0x241403a8940804f 0x19bc32d407592e6 0x1b402a407f8dfe)))) (q (q (q (w 0x2e086800a80db 0x2f2053c80d0d85 0xb1433380d308a2 0x152038c07104b2) (w 0x112c34340af849e 0x2664320804d1a12 0x1a12026c5cb0dfa 0x388c3148337085a)) (q (w 0x3424686841b06d2 0x37e432086fd0246 0x25ba05ec00f12de 0x2f605e800f0626) (w 0x4362a8854b1c45 0x48e2d685c11309 0x66209ec00310e9 0x1ac460a415383aa))) (q (q (w 0x91600189028453 0x1f5a127cbb70d9d 0x1fb2161c037009e 0x137455d42c589aa) (w 0x119c3628620858f 0x543d382c30fda 0x563d382c30fda 0x3664161c2c70015)) (q (w 0x103420c8413002a 0xb1e00588d6802b 0x5d2079c15501e5 0x1504086417585be) (w 0x77620581dc821b 0x3f216fc70b0f09 0x113437040fd85aa 0x2600480708653))))) (q (q (q (q (w 0x2ac2038c1d30175 0x17b402a40bb8b8a 0xafe15f805486cf 0x152160c2c100a9) (w 0xad402a41db83b6 0xb2e1658054856b 0x152166c2cd00a9 0x178c02a43738bce)) (q (w 0xece2e88054870b 0x1521dfc5e900a9 0xc8c02a43d18bae 0xcce19980548647) (w 0x15218dc31b00a9 0xb3c02a4327864e 0x9061208054859f 0x15203dc07b00a9))) (q (q (w 0x1cc02a407780ee 0x1a6034805480e7 0x1520f0c1e100a9 0x90c02a4315862a) (w 0x82610480548487 0x152106c20d00a9 0x84402a42138426 0x77e0ef80548423)) (q (w 0x1520f2c1e500a9 0x83c02a4237846e 0xce0198054841f 0x152125c24b00a9) (w 0x94402a42498492 0x876111821c80ab 0x7c210fc223043d 0x88c0f741f18446)))) (q (q (q (w 0x7ce11181f283df 0x17ea128c22305a5 0x88c2fc42d38446 0xf9611185f487ab) (w 0xce2042c2230109 0x197429442238446 0xfce34c80148673 0x521fac1e30afd)) (q (w 0x8442cd43f98d42 0x540f18ccc87ff 0xb9a201c0150d42 0xe141fa42e786de) (w 0x103618d830e880b 0xccc35744138422 0x92a216c70b06ce 0x7dc341862f04fa))) (q (q (w 0x1c2c1e989f30c62 0x1edc29582cd0512 0xcc20287790f46 0xe84233823306ce) (w 0xfe400a86bf074e 0x1f84093800f0fba 0x13643d243a18586 0xb0c3f083a11ff6)) (q (w 0xb16162800f0fba 0xc6400a8d2d1999 0x119c16287d707f2 0xee410f84028743) (w 0x1b7c35e830904be 0x1be41d284190d2e 0x1f5c16a83190742 0x1afc1d38467058a)))))) (q (q (q (q (q (w 0xfe449a800f002a 0xfcc00ac9350c2e 0x644d5822e84bf 0x185200cc2f5073a) (w 0x3ac38c80ed09da 0xe74077818502fe 0x11bc4b842c585ea 0x56e0ad83a1898a)) (q (w 0x125c27784490e95 0x19fc18183a90782 0x464442899d0b86 0xe8408f88a312c2) (w 0x2abc0ae8b1f12c2 0x644032899d0e86 0x10942834191933a 0xc9c03c43a19796))) (q (q (w 0xfce1938390874f 0x100e00784dd10ad 0x106630d83b70b05 0x109649f80030a11) (w 0x1a22222c4d3098a 0x78a224c2cd0e1e 0x171c2d084190d3a 0x11142e0828b088a)) (q (w 0x12c402428b898a 0xffc11d831b07c2 0x188c26681e28097 0x266c2bd857f0b8a) (w 0x168420781dd0ada 0x134c145894d076e 0x186c22443ff89aa 0x48c2da899b090e)))) (q (q (q (w 0xa2c4a683ff130a 0xa2e26a84d30b42 0xb3438783850d11 0x268c318804687ff) (w 0x1332023c46d0b0e 0x133220cc68b0d92 0x3c0459044458e12 0x111420c44499072)) (q (w 0x1444207840b0b6e 0x1062226c4d5087a 0x106626a843d0a22 0x15ac1cb83690ab5) (w 0x90c12081df174e 0x103c20584190b02 0x10c428883b7098a 0x1354222844d087a))) (q (q (w 0x90e224894c8483 0xedc24480dd087d 0x35a20cc4d50a22 0x103448740d7878a) (w 0x163408c812703ee 0x26141e286330e46 0x268c55c8d76881b 0x10fc2b48565081a)) (q (w 0x35c45089d501ba 0x29242398985078a 0x2ca423689a2887b 0x10fc5db85690aca) (w 0x292421e862703be 0x102c32e82430f1a 0x20e44a68985078a 0x186c1ff443d9e02))))) (q (q (q (q (w 0x10442c043ff890e 0x10fc12081e3064e 0x11a120c3b70a22 0x16045db86930106) (w 0x1e340f183271492 0x3a842188243087a 0xa2c20782410ad2 0x26141e284d710be)) (q (w 0x14441db84c512be 0xffc4cd84d3129a 0x10344d1404789aa 0x35c45089d515de) (w 0x90c239878d1492 0x26141e288391e02 0x40425640d7929a 0x1cc034825f0936))) (q (q (w 0x35c165841901a6 0x10bc311884b0c4e 0x134c1ff899b008e 0xedc262895f0516) (w 0x135426b885f0a22 0x31c052821e808f 0x228474b8b910362 0x159c4d183fd0a6e)) (q (w 0xfc41c9807f044e 0x217c7fd890f05aa 0x2614269894d09ae 0x6ac030407f89aa) (w 0x2684350807e80c3 0x3fec487823b006e 0x134c4a684d710be 0x1354262895f130a)))) (q (q (q (w 0x7dc06e80fc81af 0xabc3cb875d1616 0x266c06b88390486 0xf14145861b0c4e) (w 0x217c0238ffb121e 0x2614269894d09ae 0x35e26a84c512be 0x160c3ae81cd0391)) (q (w 0x197412183d50f2e 0x14f404e42419072 0x3a52121c02d03de 0xac04e818b0692) (w 0x8ec12185810d22 0x26c7c7402b8e1e 0x266c243843f0056 0xf1414588390482))) (q (q (w 0x217c0238ffb121e 0x2614269894d09ae 0x14441db84c512be 0x3292015c0d709aa) (w 0x134c2c183d50e1e 0x1fc4cd409b89aa 0x8ec04d81ef0cf2 0x1224048843f012e)) (q (w 0x3fec48780d70056 0xedc262895f008e 0x253426b885f0a22 0xae26a898509a6) (w 0xecc2db80dd07e9 0x3cc26640478816 0xec067407f90be 0x193c375403b81a6))))))) (q (q (q (q (q (q (w 0x135c03f40918dda 0x135401584c512be 0x103c1db804680ff 0x18412f40478ada) (w 0x74406440618c0a 0x7e450f84090a46 0xcec7558a3f0362 0x268c01e8b0b047a)) (q (w 0x22244ea82a9151a 0x228401d80a515de 0x6d44db87591072 0x1cfc3a08035037e) (w 0x75458f825f1106 0x24cc4c780e90202 0x25e42f812700ca 0x26e256869505e1))) (q (q (w 0x228204bc115012d 0x6fc0da88391112 0x3240cc88828193 0x7b42ba825f16ce) (w 0x25c256809b0936 0x257c20f86231096 0x103c0ee899b129a 0xa2c26b885f008e)) (q (w 0x243c2b6852109a6 0x1354015807f01be 0x25e28883b7098a 0x3aac39a80011fbd) (w 0x28fc0608b750506 0x1ccc55782651346 0x1d6c00d8aef136e 0x6e40e488a10eaa)))) (q (q (q (w 0x22d441c82af08e6 0x15bc20f81d5012a 0x7744cd8933131e 0xa2c0238065081e) (w 0x49c29084d3129a 0x217c03f80df121e 0x1354262895f09ae 0xac2b68581039a)) (q (w 0x144404b843f0112 0x35e40684001876e 0x6c4024803d0b3e 0x358c25a83c10a46) (w 0xb1200dc0a5024e 0x1fac58f8049830e 0x1eb43d887af0e8a 0xe9401a801b0f6a))) (q (q (w 0x1d6411e401b8936 0x2c7c1c787410552 0x6c25680e905d2 0x2bbc4ea89a31d56) (w 0x220c04e81b51142 0x257c4c7840b0002 0x19420781dd1336 0x134c4a6828b008e)) (q (w 0x243c29084d710be 0x38c26284d501be 0x734288843f00fe 0xac2b680970b02) (w 0x54c4414001876e 0x3a842188839037e 0x103c42f807f0002 0x626a84d70a22))))) (q (q (q (q (w 0x34200dc1d505e5 0xc430402b807a 0xd5c3498f1c808f 0x295408c830f061a) (w 0x1fe4e589b70422 0x226107814f061d 0x2bf204bc0371091 0x26e1d9856d03ca)) (q (w 0x2761b0811f065d 0xb6c187820904c9 0x52060c91b06f2 0x6c40b5816d1e0a) (w 0x78c2e64015835a 0x25bc25783128193 0xf4402a40d789ba 0x26047800881bb))) (q (q (w 0x339a047c10104bd 0xd9c3bc40e380d2 0x388c1e6867c81e7 0x16ec2db4153866a) (w 0x18642b685cb0756 0x6b622584b08317 0x6e616682390731 0x1eea0e8c0f71145)) (q (w 0x6ec43041dd8336 0x169400385b083cb 0x1a3c25386cc83df 0xc9c17982eb0483) (w 0xf441068a2a8487 0x6ce3a681b28507 0x34008801304bd 0x261c7fd8910801b)))) (q (q (q (w 0x10740a880cc8023 0x18940ef857c8027 0x1b403b83f882a3 0x9e413e825280db) (w 0x77e0ed838a80ef 0x3920ebc1d7128d 0x39618a820f029e 0x254a0efc31503bd)) (q (w 0x9ac13940d781ae 0x1540f185f284d7 0x2a406640558492 0x2a601d80d1012a) (w 0x32066c1f71709 0xad432f4273815a 0xa2e1ba838f057e 0x228a04bc09710c1))) (q (q (w 0x8a400641e583ca 0xb1637b83cd00a6 0xa2a189c2cb071d 0x10bc248428b864e) (w 0x24c069870d0502 0x35e06b885281a7 0xa0642e85c1109d 0x84c034814b1319)) (q (w 0x3bec3ab432f87be 0xa7410f433b9086 0x321c0298152843f 0x2e4c17840538da6) (w 0xda4048410f821e 0x54e16b8a6a8123 0x53c221852f02dd 0x11410f416f85aa)))))) (q (q (q (q (q (w 0x4ec0d8874f1e92 0x87e1b78bf8808b 0x215214ec00b1091 0x52c6e643498016) (w 0x1a4039846686df 0x1ce285800c80d3 0xde6259841b1906 0x3412f809501c5)) (q (w 0x51412f408d811a 0x98c02080548717 0x1a64163405587c6 0xcc2131c6d30d3a) (w 0x6ec13143a5894e 0x1bdc1d280a2879b 0xf3445140a3858a 0xc9c05184c512e2))) (q (q (w 0xda437742c58d3a 0xb1634c82c4874b 0x1314131882112e1 0xb1414583270146) (w 0x57a051c6990d3a 0x1bdc0d9428b865e 0x84c1ef84e88367 0x15c40ed82ed0696)) (q (w 0x125c00d81d50e96 0x19341d242c5864e 0x75416281db0212 0x1a7419380a30036) (w 0xd2e0dd9004858b 0xb140d986991041 0x6cc1318df90146 0x2ed2051c4c50146)))) (q (q (q (w 0x28c37e8bb1064e 0x4cc67940a38d3a 0x67c0f68bd505e2 0xe0c119874b02da) (w 0x155c0a5814502b6 0x70426188850322 0x2afc19c83c11076 0x171c24b86a5133a)) (q (w 0x2abc400875d00ca 0xaf43fe87eb0ffe 0x169c05c88a306ea 0x28c25786d3058e) (w 0x2e44a781dd03a2 0x1b4c16384af0b4e 0x110a099c69d0146 0xfc423182d5044e))) (q (q (w 0x2e409989111216 0x1b4c25782c70b4e 0x1a64263869d0146 0xde40d980528147) (w 0x14e0518df90146 0x14a051c6a11109 0x3f3c6334053898a 0x152419a800c8173)) (q (w 0x792099c0530a9e 0x14fc09989710072 0xe634e80530aa6 0x14e2218a3107f1) (w 0x213a01cc6990071 0xdb40444133898e 0x56e38381b88113 0xb3c6b7827301a1))))) (q (q (q (q (w 0x8e41c7419180f6 0xe3c3478d1a833f 0x18dc15584408367 0x11c40c888388373) (w 0x1bc7b1419188c2 0x7761d9857c83a3 0xc2a119c3730d5d 0x8e61be826505b6)) (q (w 0x34a131c5510e49 0x5ac034825f0062 0x964733819501c6 0x25ba018c0930582) (w 0x2a7c0e540e3898a 0x3ac418f836b0d9a 0x2794489416b8e06 0x72e183885e832b))) (q (q (w 0x97a139c3710729 0x232160c33f01aa 0x1a401889d51f5e 0xc6583849d0596) (w 0xcfc12f88f318cd 0x22618d808880d3 0xb6c1048d1904c9 0x5345f6830f0d1e)) (q (w 0x319a046c31b06da 0x2f7403b80250052 0x84410485f30472 0x2fb4044830f00a6) (w 0x2042012c36d029a 0xdb40a68c191f52 0x26c12f4029893a 0x323a029c4971b86)))) (q (q (q (w 0x81461e825f1ffa 0x243a03bc55306ea 0x8ea044c04f006e 0x320a6c399057e) (w 0x143c649868b115e 0x2ac2c942058d9e 0x27540ba8faf04ca 0x15b404d815104be)) (q (w 0x25ba055c2cb0766 0x23401241cb8396 0x243c2638fbb0636 0x52c0188ea6804b) (w 0x22842638b0700d2 0x266c4c28633024a 0x25bc6a389a30a3e 0x228414588388063))) (q (q (w 0x266c01881bb038a 0x147c012896f0a3e 0x514261402592de 0x72c012885e8063) (w 0x3eec0e586c5099a 0x32012c85f12de 0x1332034c51d0a1a 0x32846414025804a)) (q (w 0x1c7b1408d8836 0x370c3cf8984824b 0xd5c4ea8781034e 0x69e17a8223071e) (w 0x18fc030842f17b9 0x243c0148235012a 0x30f4052828f034e 0x228441c814902be))))))))) (q (q (q (q (q (q (q (q (w 0x217c28f81bb038a 0x25342e2849712de 0x1d2c0d54025804a 0xa614780c3015a) (w 0x266c4d180250999 0x351c26640258396 0x960e881cb004a 0x72c26686c51f75)) (q (w 0x131442f896f004a 0x7fc58d8440804b 0x92030c5c50c66 0x6e2012c4af0866) (w 0xe6204ac9c11e9e 0x328419b40c3859a 0x6ae4ea8392834f 0x4e609c8d311269))) (q (q (w 0x6ae1cc82bf0355 0x8ba0e5c2b10161 0x8ca0fdc1fb188a 0x92104c3330df6) (w 0x22c12940258992 0x1d941f0408b8496 0xa7c0bb8659054a 0x9820bbc2a7080e)) (q (w 0xf143198a49019a 0x964328804a819b 0xecc1088f230b32 0x3b1c4b7404b8ada) (w 0x257c2ee8089130a 0x14040fa4223804a 0x25320fac52b09fa 0x266c4d0822303a2)))) (q (q (q (w 0x396427b42239346 0x1f4c5248aaf0fca 0x7e417f422f88d6 0x7e6155812706be) (w 0x2682111c6a10445 0x1a8442f82230ede 0x7762b681dc8447 0x9411ac08909cd)) (q (w 0x88e1118125099a 0x3c211cc6f71bdd 0x944af85230a5a 0x9940ba846681e3) (w 0x1674570820d0426 0x5d61d9809b0ada 0x167409a823702c9 0x8361d9809b02ea))) (q (q (w 0x14b44d182391141 0x3bb40ba42378a56 0xb946e381cd1522 0x26147b18a550ee2) (w 0xf044cd89a31d8e 0x5d64a6802512be 0x126c2568f511105 0x1b403d84fb030e)) (q (w 0x5443df816507ee 0x26c2b68a55026a 0x26144d082230766 0x3a4012895f1d8e) (w 0x8dc0ba82599ec6 0x944af89a31342 0xfaa0bac94d1336 0x15b42bf80af0752))))) (q (q (q (q (w 0x1a8c0e6897b0766 0xbf40fb825905ca 0x1ec43bf872d15b2 0x11bc0ba84b90f6a) (w 0x3b1c4c289a1046e 0x266c012895f1346 0x8445d74175929a 0x26141118175121e)) (q (w 0x944af89a31d8e 0x5920bac94d1336 0x1ec08182599052 0x220c41c81070a3e) (w 0x23240db81bd121e 0x88c4d181751142 0x5d6012895f1342 0x9866a382391df9))) (q (q (w 0x167407d82130585 0x3ee04d83b3041a 0x3640c084eb02d1 0x95c3b387470e3e) (w 0x2684130817481b3 0x299422b8ee282d3 0x88c002816882eb 0x335402b842282d3)) (q (w 0x6064db89cb14b2 0x1eb4393835b01b1 0x6043df83f71b8e 0x25429581cf03a6) (w 0xb9452a877081b3 0x60629583c701b2 0x1cb457d80d905c9 0x60425c87b50efe)))) (q (q (q (w 0x86400e40d98a56 0x40c0af8e67026a 0x20e427d81871106 0x1efc3f2833907ee) (w 0x3a42e287550f1a 0x6061e08fb9003b 0x243c06c8fa3130a 0x257c0cd8223063a)) (q (w 0x73e499898f004a 0x741ab816102e9 0x73c25c89b70e4e 0x14ac3698fa3130a) (w 0x88c18e890f01b2 0x257c4a6855d0336 0x3d8c499898f004a 0xdd478341619336))) (q (q (w 0x26840b089a313e2 0x604111416182d2 0x66c06c8fa3130a 0x24cc4c7802512be) (w 0x4d40a488828303 0xfdc0ba8839030e 0x1efc00e83570672 0x1c9c3ae8ad90fd6)) (q (w 0x12e43da87b1136e 0x26142e282230302 0x36429586d31f46 0x26844a6855d0336) (w 0x24cc4c7802512be 0x37ba00ec99b1ec6 0x5a400e89a313e2 0x36ac14c401d82c2)))))) (q (q (q (q (q (w 0x1a3c1c78279151a 0x261464e830b04b6 0x4ec1b689a31d8e 0x58400e890f1a0e) (w 0x944d0822312be 0x327200ec94d1336 0x2324487831d1052 0x6647638093130a)) (q (w 0x351c28f81031346 0x6f44418839020e 0x253400e88a1036e 0x944d0895f0446) (w 0x88a00ec1d11336 0x129425e40d982b6 0x35442e586830c8a 0x26147b183630c32))) (q (q (w 0x944af89b90277 0x39ec4874149929a 0x257c29582230292 0x882092c125004a) (w 0x2a444bd800701e2 0x243c68a877d0d46 0x268c35c898505ce 0x7438380d9024a)) (q (w 0x1a8411180251342 0x3c65968368803b 0x1141e28fa1121d 0x88c012895f130a) (w 0x20e4168821e808b 0xf147d0890f037a 0x944af894d0446 0xbe406041258dfa)))) (q (q (q (w 0x8e4450812f121e 0x6c2060c9a10232 0xe3c6bc845d08b2 0x5444ea817501f6) (w 0x46a07dc56d0766 0x42c0b2411b8596 0x3d8a085c07b04da 0x261409788a101f6)) (q (w 0x3044cd89a31d8e 0x157408c89a112be 0x5264a680250446 0x34a0a8c06d02c9) (w 0x1b441c888304fa 0x13ec0de81b70d9e 0x133c450868f05ba 0x1efc1b6830d057e))) (q (q (w 0x1fc1088413193a 0x3b1c4c28149121e 0x15744a681191336 0x3044d189a1046e) (w 0x306012895f0446 0x268406087070185 0x3061118005003a 0x41c0b28b0700d9)) (q (w 0x88c27d85051106 0x74435080c080db 0x16745b582d28183 0x298c7d7821d0cb2) (w 0x2b2a061c17504da 0x1b2c7c2860b09f6 0xaa45ea838d0d6a 0x268418e855d0186))))) (q (q (q (q (w 0x3b1c4c285c508de 0x25344cd895f1346 0x18941698f228187 0x2a620a4c6d11e62) (w 0x3444e586cb0896 0x1c3405687bf04fe 0x52427d8ca107ee 0x27541c3826d043a)) (q (w 0x30c1ab83710712 0x157444181c31072 0x4bc45080c10232 0x88c00e831d121e) (w 0x268c76389851342 0x25344cd802512be 0x182c7cc87fa8187 0xef4389824f0f0e))) (q (q (w 0x27a00bc017005a 0x14e2016c6230c4a 0x99c3c7842901da 0xea44d88bcb0ff6) (w 0x5c0168dab116a 0x20e403186a312f6 0x1714098812b1266 0x6644a680c1012a)) (q (w 0x74083819302ce 0x9428f822312be 0x298c73340d19342 0x3b44bb82308293) (w 0x1f2c3e0877f0eba 0x34403182af07ee 0x4ac4c789331072 0x3044a685c50262)))) (q (q (q (w 0x243c083819302ce 0x88c4af801d063a 0x3b64d080250a3e 0xa4733837114c5) (w 0x30c28f810701da 0x4bc45081190aba 0x257c00e831d121e 0x266c01289a10446)) (q (w 0x30e11181631346 0x1bdc45d8ce51aed 0x30c0adcf6301db 0x243c09788a10232) (w 0x2684111801d063a 0x65a061c02512be 0x3b3a0b0c3c50b6a 0x32944ea81a70902))) (q (q (w 0x20e40b1816785a2 0x1b1444182230386 0x228406187071342 0x88c18e890f025e) (w 0x944af89a1003a 0x2752061c6a103a2 0x1d642ac4169965a 0xb943b887731396)) (q (w 0x56402e81d301ea 0x14ac28184ff0f3a 0xf0c53986d681eb 0x2c1c09c41818c6a) (w 0x30c08c810701a2 0x257c00e812f1142 0x34627d8223004a 0x14ac2e2818101e9))))))) (q (q (q (q (q (q (w 0x263c49980d11106 0x304012895f003a 0xbdc45540d1929a 0xb9407486db02ca) (w 0x1cb44e5805700e2 0x1f2c3df877f0eba 0x14ac04a80d1099e 0x17140618119131e)) (q (w 0x7409580c1129a 0x346111802512be 0x2284068815b1345 0x7408c895f025e) (w 0x34601289a11336 0x6dc44181071659 0xdb445081bd1072 0x3d63128bdd0616))) (q (q (w 0x32741b681b30615 0x220c0f980d282b7 0x2a340db800900fa 0x157411181bd1072) (w 0x228412d802512be 0x327411180f502b6 0x257c4d18ec7130a 0x4644a6899b004a)) (q (w 0xc2c40483ee81a7 0x220c07ace9b06da 0x34c650850b0a3e 0x327419d415b8232) (w 0x243c0ad82f90c7a 0x46411189a101a2 0x1a8406180c1003a 0x34615c84cc8183)))) (q (q (q (w 0x944af812f1142 0x1a8468789a082b7 0x3040ad890f0303 0x760e8801d0186) (w 0x1fac1ad826b06a9 0x30625a87b10e4e 0x14ac00e898f0312 0x1404a85c508de)) (q (w 0x88c18e890f1336 0x268c012895f129a 0x944af875107ee 0x30e4a689a31336) (w 0x30a0adc6c103e9 0x5c41c40c38d42 0x25ec27d89330206 0x2ec1d488b4802f))) (q (q (w 0xb403182af1b56 0x1a8c00b40639072 0x88c0838199129a 0x2cc525401789f6) (w 0x3f3c0b1817514fe 0x9bc45a8389067a 0xb40318dab0da2 0x46429586a312f6)) (q (w 0x119c083819901c2 0x4ac09889a1002e 0x6244418b070186 0x13ec4c7899b012a) (w 0x157400288c91142 0x88c18e890f003a 0x268c012895f129a 0x5a403381488167))))) (q (q (q (q (w 0x5c23380b30052 0x6244418107160e 0x2324450801d09f6 0x144d1899b0aba) (w 0x30c098812b0232 0x257c111831d121e 0x1562014c9a1004a 0x1d9c038871f00ba)) (q (w 0x272c3f5805704d6 0x1efc3e2877f0eba 0x11bc29583f70f96 0x4c409580950b8a) (w 0x56c31a821680cf 0xa41a683510d82 0x11bc2e280c300ce 0x744c789331336))) (q (q (w 0x944af89a3129a 0x88c18e890f000a 0x165c0b089848053 0x3294240807d06ae) (w 0x88c012895f02ce 0x20e4701813a80e3 0x1c1c6548ca100e2 0x2324450894d0a56)) (q (w 0x268c002831d121e 0xa4111802512be 0x564ea80148053 0x2fc2014c0290999) (w 0x66404d802f116a 0x2c1c09a815080e3 0x164a03ec223020e 0x9940bd82a1082a)))) (q (q (q (w 0xc4c04981650682 0x22846d1807b0596 0x6640c9807100fa 0x13ec0c48883020e) (w 0xa42ae801d0446 0x257c4cd8ec7130a 0x26e4a689a3004a 0x2ce0128fb912bd)) (q (w 0x8436e81590f21 0x42c1c7883906ae 0x263c49988830236 0x9ac4bd852b00ae) (w 0x2cc08c80fb1dfe 0x272c5a588a10f82 0x261401487bf136e 0x11bc111855d1d8e))) (q (q (w 0xfdc3e287eb003a 0x268c4a6899b0136 0x1f2010c02512be 0x8428f810700e2) (w 0x1efc4db8b4b1142 0xa4111809b07ee 0x257c4cd8ec7130a 0x13344a689a3004a)) (q (w 0x13ec762806c8043 0x41c0708191062e 0x205c3e383531106 0x88c1c783570db6) (w 0x14ac014801d059a 0x253401080d91342 0x15e012895f1346 0x7dc4c2807b01b9)))))) (q (q (q (q (q (w 0x6f418082211072 0x1ebc02b88a1025e 0x1b6c40c88130efe 0x84166838f06ae) (w 0x257c4d1852b0446 0x384a010c029004a 0x41c5f880710d1e 0x5341c940578422)) (q (w 0x62444180570e22 0x1fc3df83f709f6 0x266c76389850096 0x268c295855d129a) (w 0x39ec4d0404b92be 0x1ec004825880af 0x22840de81071072 0x220c0cf836d0476))) (q (q (w 0x12c166805706a6 0x741118021121e 0x302004c029004a 0x2542e2846f0a56) (w 0x74004898f0312 0x268c012895f129a 0xcf43f9859e8043 0x25ec2b6806304de)) (q (w 0x10401f82af0d46 0x59400b8839010a 0x46409581310272 0x41c58381990042) (w 0x263c27d81891106 0x2284014852b003a 0x2542e282231192 0x257c76389850012)))) (q (q (q (w 0x26844a689a3004a 0xfdc0338750802f 0x744c78933002e 0x244d1802512be) (w 0x3444cd86a1129a 0x257c4d188c91142 0x4fa00bc029004a 0x264049808517ba)) (q (w 0x66464e81651c66 0x1a5415182508043 0xbc11d84ad071e 0x8441481030132) (w 0x62444181070332 0xa400e822309f6 0x261400b890f0012 0x25344d1899b1d8e))) (q (q (w 0x86012895f1342 0x34c650850b01e9 0xd540be8a550232 0x1fac4ca81b904d6) (w 0xfdc3df87c51396 0x744c789a10042 0x171423780290a56 0x944af899b0012)) (q (w 0x5c487894d1346 0x24f43368df48013 0x88c00486bf0e22 0x5c48780290aba) (w 0xa400b890f0302 0x3b408c80448013 0xdd47528ebf1dae 0x8a411180051d36))))) (q (q (q (q (w 0x305c6a38883188e 0x244d086d313e2 0x9844d04005929a 0x492002c009000a) (w 0x3644508985025e 0x243c00286570d72 0x26844f88c170c7a 0x24369802512be)) (q (w 0x88a002c1d10d42 0x16002896f09ae 0x2692004c0891341 0x26743cc89871d8e) (w 0x18b200bc00f12c2 0x76129857d057e 0x3c20181271211 0x221c76388728043))) (q (q (w 0x20aa014c88110f6 0x20cc41e882f1d8e 0x2672017c82d106e 0x1400786a10fc6) (w 0x10654e80250c3e 0x3dfa022c4dd0009 0x16401481c1038e 0x3e0c002800f004a)) (q (w 0x3c01280590052 0x3c0148717000a 0x12e002802500b2 0x241202bc3331699) (w 0x20bc02b8ffb1466 0x14dc44b81bf0e06 0x25cc4b3887707fa 0x12c06b896d1282)))) (q (q (q (w 0x14007802500b2 0x12c09b80410097 0x29b2020c045000a 0x15540d289cf022e) (w 0x6dc4208cfb0a9a 0x10435880050382 0x3fec7c9886c8097 0x714432881d00ae)) (q (w 0x12c41f887b0376 0x143788059001e 0x1147c380250082 0x20bc02b88968097) (w 0x1bc47fd81bf036a 0x241202bc00f12ce 0x250443b80571f26 0x9402c804b01ae))) (q (q (w 0x297a020c041000a 0x1040e0804b89ba 0x15e02080a3000a 0x15c0028041026d) (w 0x9402c861e8083 0x13640024057800a 0x19e26e886280c7 0x102036c4dd10b1)) (q (w 0x1a8c082404180c6 0x1426a804080e3 0x16602c89608083 0xccc0d581bb1135) (w 0x259c4c384030e06 0x274c1da407b801e 0x1f602c8ec71632 0x1f603e82e3129d)))))))) (q (q (q (q (q (q (w 0x1f44d289e70769 0x2c6203dc07b0666 0x351c19981ab03ca 0x10403d86fb09ba) (w 0x1426c8025000a 0xd5c7c2802e80f7 0x2424010839b038a 0x26242958295063e)) (q (w 0x100c28f87031a8e 0x1040078967130e 0x86002802500b2 0x3fec4828ec70329) (w 0x2544138890080fb 0x1aba03ec07d1282 0x1fe18f816b07ca 0x147c3818d4700fa))) (q (q (w 0x24f413b407d801e 0x3b1c00889e7063e 0x10403e8b19129e 0x3c03d802500b2) (w 0x1ee010800509ba 0x10ec7638d4700cd 0x8403d80d7109e 0x1402c804109ba)) (q (w 0xa52010c063004a 0x2432031c7030666 0x1c0c0318ffb00fe 0x38444ce83e70a3e) (w 0x3c01089830522 0x9400280590082 0x10626c89448043 0x82031c47b0019)))) (q (q (q (w 0x86350800509aa 0x326a03dc68d1311 0x210203ecfa309ba 0x1f44605407f89ba) (w 0x2561908894810b 0xc8204cc3230d5d 0x10b4010409b8666 0x1b1444d40a3800a)) (q (w 0x1b1444740b39efe 0x5540598ffb10da 0x42059c1c10376 0x3c05980bb8d42) (w 0x15c0518021000a 0x8432e80050512 0x259c06289088183 0x30e0108005001e))) (q (q (w 0x140618ffb0e61 0x30405d80a300ae 0x28c002800f00ae 0x8432e80050512) (w 0x28e26a896680af 0x25fa05dc4d50f15 0x250a060c951000e 0xb7c00240c389b2)) (q (w 0x28a02bc0570042 0x19d41cb40c5801e 0x1404d802081a3 0x137404c88488137) (w 0x1fc1e288ff0e16 0x15c20b840300ce 0x140108367004a 0x228c46489108133))))) (q (q (q (q (w 0x26604d809881a7 0x3c69683af1949 0x380c40d85df0e16 0x100c01086a3020a) (w 0x105c00280670a56 0x116022802500ae 0x84424871d00e1 0xd7426e8057000a)) (q (w 0x15c20b80050806 0x14022807f004a 0x3ca022c09900ae 0x8402b804513fe) (w 0x12cc0254071800a 0x195c1ba87df001a 0x100c01086f900fa 0x15c0128417000a))) (q (q (w 0x44406887788097 0x1be40258849063e 0x137402b80050042 0x277c0388005008a) (w 0x135406b402180ae 0x9402b8021008b 0x5140554005800a 0x14c6e1881d00a2)) (q (w 0xea413181291796 0xecc2b688650afe 0x221c43d82250536 0x8624b83e71102) (w 0x9602d801f1795 0x2212025c20b130d 0x11941814051827a 0xcb44b040538786)))) (q (q (q (w 0x13c01b891280af 0x1e7444e83ec806f 0xdd46d3405b85c2 0x370c12f40718dfe) (w 0x25c027886080fb 0x2660738962812f 0x26e4d2803912c1 0xc140fb83c116f5)) (q (w 0x35440e683a9045a 0x1942e386190c0e 0x2ae15e88010eba 0x3464a9803912e5) (w 0x244206cc00312e1 0xb744a440dd848a 0x146c03940e7828e 0x2e141bf814080e7))) (q (q (w 0x15c4a940ed9492 0xe401b897280af 0x2552079c09b00ae 0x267a07ac97f0072) (w 0x3ea207dc95d0072 0x121403141038aa2 0x41e309890080c7 0x354131836f04bd)) (q (w 0x2502085c4971f9e 0x7bc2d54117848e 0x97c03580a88237 0x18c5ea806b9842) (w 0x24fc01c89508153 0x221c01c8874824b 0x4d628085188253 0x1aa002c69d0009)))))) (q (q (q (q (w 0x474006406380c6 0x18cc717406b81c2 0x4e6002800a826f 0x99409dc00502a5) (w 0xeac14184051f9e 0x4f6002856d017e 0xb544fa82271d85 0x171c09e413f800a)) (q (w 0x46e4a7875f0236 0xfc301839f04bd 0xb3428b824b04a6 0x1419381e3070a) (w 0x6c35d8884827b 0x4e44b081e3064e 0x7141014147800a 0x7ec0ff877f1326))) (q (q (w 0x1bcc13487f51396 0x20043ae8065149e 0x52632e8653057a 0x221441d81d500d5) (w 0xa6c0e081c51146 0xeac329814d800a 0x253c08d8149130e 0x26c4b08861000e)) (q (w 0x4da08dc1470272 0x3eda0a4c99d0b86 0x97c1398cf3043a 0x2b42238dc3031a) (w 0x1c4445188850aa2 0x157414d81c1029a 0xbd401c84970d4a 0xce441d8653000a)))) (q (w 0x261c2b684c7129e 0x1d7455787eb0292 0x1a9c40087ff0ffa 0x1a9408d899d0b86) (w 0x4e44b0809b10c2 0x9b828e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125909182554232),(1,16979533911),(2,53),(3,16175112393),(4,136354542354552),(5,1253428),(6,14631420108),(7,2040039),(8,623991299749632836744430034969),(9,77380661375804778315612350),(10,67101729384731937764049016),(11,76776087826070365180756065),(12,49183545350829789199283866218092707848),(13,101166076895284),(14,41875550220003123967808211619362701352),(16,134944130322130298789734493733918096513369944597909262376464777241),(17,62871669684270893469147278),(18,812122821762973230238110261253),(19,402935533289476175374275104854427744632840),(20,628946083992553136999522557980),(21,7674638251220450525319),(22,9335119980312466137220),(23,628946083992661255283329335312),(24,8191322758108935348371),(25,136901613223976),(27,139654957113470),(28,17114521721),(29,936845489248239751),(32,136904633532488),(33,136902620020760),(34,136903559741464),(35,684615321202122776),(36,2574904578716223888894788862364394205864811656155064606726),(37,1035945570361876582),(38,9408924972111030304968),(39,16980385847),(40,963856090486743068),(41,812125239946608820127908831257),(42,41210936217151953591498793041642553384),(43,117656066457686),(44,136903559970902),(45,29961965646353113760892042185271097252591226126340),(47,17047003262),(48,2576145825246059492003441606467592),(49,72543592862614180508876945),(51,139654687866904),(52,14832746653),(53,927828944950034577),(54,16710983704),(55,136354811420792),(56,140203706294431),(57,16980353230),(58,628946386187222653195715870792),(59,77078171553854511421358200),(60,9298122884633263546420),(61,628943060570866151695617171481),(62,69823657405502941157277828),(63,136899801104408),(64,9187509975288888082484),(65,1031425481684394036),(66,15680200893643912306729),(67,1044961019980709940),(68,139104865755256),(69,574473698252265859756737200168),(70,9408979024653212901496),(71,81922609938484),(72,1153061707843354796),(74,9187564033877645901854),(75,123705259687960),(76,117656200806486),(77,9298190405642123657271),(78,572017629506822169),(80,62871669594184056575164548),(81,136904633532512),(83,1927609367239819324),(84,72543592862619678067015825),(85,626470506182461353400566358041),(87,8560118003803140194344),(88,61146779990770191806619566153929130000),(89,5132046386342757850132161285660697),(90,81922609283096),(91,16711622708),(92,8449599697538193670292),(93,16710893640),(94,1148550411634606176),(95,1085494519158644788),(96,1144046804959789128),(97,136904499298376),(98,16710942816),(99,1031424931123085364),(100,8449437548705657290792),(101,139104932306996),(102,8377090783555639134359324038193225),(104,1008875593884500054),(105,9297978755151737880663),(106,1031445275376517253),(107,123159664394264),(108,1008874494372872279),(109,8855468597905034608692),(110,963870384137904182),(111,127008962437172),(112,120407194837140),(113,136353871233120),(114,968374534258720808),(115,968375087236743315),(118,8377269068684285231402574584291366),(120,9408830374523790590097),(121,567521730890563670),(122,1026889992394014806),(123,140203907539103),(124,140750240456849),(125,1080933187922559062),(126,100616858026036),(127,111225640025578960065405001),(128,10000425012),(129,7933032301282249064593),(130,136904499298328),(131,900786453444362294),(132,138001058529332),(133,567043036956531768878223753362),(134,1004420928095117408),(135,990889785093562420),(136,105015642619928),(137,140204444622900),(138,10000310324),(139,139101643472968),(142,112710479151249),(144,1062975421308510260),(145,1117019159009239113),(146,900789202827526216),(148,702630819223224348),(150,13909417050859064918063),(153,118207701123096),(154,123315045764145496264917058),(155,38387859393794253418586153),(156,153),(157,124259512541371),(158,1135039612617457704),(159,77078319190871241521356924),(160,1860043277261791305),(171,99136086532888357612363801),(175,8117283551094349283441),(180,8117427667382742188177),(183,72543998754038044789473308),(184,1139513520733528116),(187,42207857218949957399025051988007649439),(197,1139543212379906263),(198,8191151593282797183118),(206,99135754586070623149301765),(209,1139528366891671624),(213,140749837688872),(214,9445818463005751959728),(228,89464680084040120937947153),(229,4259943249667243259201141412890353424165830672),(234,10537312308),(235,13577884612119143186529),(236,8053768216),(237,95118829191208),(238,1062976521021718568),(239,100616924201000),(240,90718635196456),(241,125905154768936),(243,8560329705974397984808),(244,125905692565556),(245,4464575984431777783833),(246,125905155432500),(248,1026915284114505769),(252,314470925342952964936547246105),(254,900805693891215385),(256,128462463042712374295846959),(258,5132034007548636241069082120913053),(259,51512270585850958307759349847665573910),(260,140204444524584),(263,100616522227752),(265,127004801294376),(266,101167016222772),(269,136903559741526),(275,1031425481684066356),(277,255046177048793809618980880415),(279,888875104420059277859792461897),(281,1153058409173942312),(282,9335169511665788190840),(286,89464347903039054343864345),(287,140754468184116),(288,140754468364437),(289,1153060603834040360),(292,6789194543930004275240),(293,8560118009300832780328),(294,123708480880712),(297,8560118009300698333224),(298,1148557009911996468),(302,9150242665829321605160),(303,9798992004),(305,1031446924644360351),(306,12483674284),(312,314470925933356879279032705049),(314,136349643415576),(320,8855337958877063618584),(322,11007057972),(323,131956697178224),(324,16711024712),(326,125906362728488),(328,16107044936),(329,138546787024920),(331,16710696984),(333,572010482681241625),(334,100059182432280),(344,1720444884026351671),(345,1135024766190583929),(346,11879702568),(347,139100570230836),(349,9445881521095707132076),(350,206716306792489),(352,72543998776573635515793542),(356,963856088674517017),(357,11879456808),(358,16174686248),(362,12282388532),(363,12550823988),(364,12013690932),(368,262473514794756239832709087236),(372,101715899752500),(373,101167016476724),(374,101167016345652),(375,828760198978109492),(376,97867541938228),(377,101166076821556),(383,2292093043198753985496359578574870),(386,4464440867097980248089),(387,1116978477548707865),(392,131949516423255),(394,101717106917416),(396,136901614297140),(397,12416639016),(400,136905372401823),(402,140204444549172),(403,12415565864),(404,9445881510651890360486),(405,1121500773102043188),(406,139103322161238),(407,8523364123394603802664),(408,9408979013654270869556),(409,16711622696),(412,61151141169391593008353158916802420753),(417,136355548889175),(418,140200014692404),(419,124258908332187),(420,125351036878872),(421,86871888371737),(423,131951663972464),(428,144295676237479092629783422816950273032236),(433,139104396026033),(434,99135717629532080812924953),(435,136905372803112),(439,8191322758109539328135),(441,136904835899432),(445,4685909891718998056985),(450,132506789388328),(453,968361341193601156),(462,1491011),(464,29962166365311062950629437164219163262216067842056),(465,100616857894964),(467,9298122851647712821288),(469,1085494519158989007),(470,1459221259950268420),(473,128108608659496),(476,136901479923764),(477,139104395657268),(479,128108474212392),(484,125906363531316),(485,8892267487368790024334),(487,1139528916379344948),(489,4685968447312595968073),(490,9150666052579047833641),(491,77078356133923174164365364),(493,1843224),(498,8855486620552901754921),(500,9335083949869669654580),(504,12416639028),(505,1153025970023071784),(506,8560320698773867495464),(507,106390158108042179981795401),(509,1139543211641331764),(510,4685981958111276752969),(512,1116976278525452317),(513,16710942744),(516,15053020595190753755202),(520,124806919127092),(523,117655797940248),(530,117661166936136),(533,129661279064764051601522700),(534,16712081448),(539,21103644608692608973194863281422131204),(547,968361341596360756),(557,140753663090740),(561,1148550411030290484),(566,13208440776058034905161),(574,8892375605650314879111),(585,1860056472676524126),(590,1139531116677685405),(592,12282134580),(593,12282265652),(597,71335072983983904049627188),(608,8523364151436311257238),(615,12987016787982040137801),(616,12618144960200965808201),(623,1031445274437066899),(625,117658012532808),(630,15495837029652341907482),(631,990910128676118580),(651,1044961019980455988),(658,1153022121733382196),(659,8412706204991721021492),(663,81922609283100),(664,76171182117838041390915780),(670,12282208308),(673,1121500773101920308),(683,7932780077155946315804),(687,136901144248372),(689,136900204798004),(708,4685968447862754230310),(712,123709756571796),(714,72544109497576520995094580),(723,8412152194057900466201),(724,125906900672564),(732,69219342092158518741409940),(735,8892321532763476041876),(740,140754200363060),(749,101708449873944),(760,12752191537),(763,1139536064412590180),(772,500916415587240220985275169935878724730926),(774,309519165997544756919495245870),(775,140200014569524),(777,100613435031624),(789,1008887686834339892),(790,1135039063399170220),(825,70126220870269782511984775),(828,132506252140596),(830,125359358943328),(831,99135754491495030840434713),(853,139104932921396),(882,15237474523478155927577),(889,89464311009554755215458329),(898,15301812311),(905,1751936540138848260),(906,12349235252),(910,136905372770487),(912,1842008532686258180),(916,31435871731111196889497625),(920,136901412257846),(923,139653278580857),(925,136905372794932),(930,3547417),(937,4685981958108659130390),(940,3481897),(942,3547433),(944,1148541614937571536),(959,3547447),(965,136904230830152),(972,138555176222792),(983,3449175),(995,3514721),(1011,3121521),(1013,3481969),(1020,3449209),(1021,4169450589554852831249),(1040,1134992876326625305),(1061,138554573168781),(1114,138003474841748),(1119,140203907080337),(1124,69824827285535),(1131,83571340443672),(1178,1116972980930379896),(1188,828762948696899734),(1224,684628510845075480),(1243,3383639),(1245,3383607),(1247,1720444883153903647),(1253,3383679),(1257,141303955292256),(1258,12819202207),(1263,8053653528),(1266,17114833116),(1267,141303955308668),(1272,141295700902008),(1274,9408668240540568117398),(1275,1031445275041407124),(1288,77380661294714143680905388),(1290,1153060609002873052),(1291,140754468831411),(1311,1540300897656692758),(1314,1148557009912398008),(1316,3383655),(1322,227055460081686),(1332,1044961022799585444),(1338,76171182117838041390874820),(1340,3449161),(1346,900803498021822473),(1352,3514711),(1361,139654687866952),(1367,3514697),(1376,99136086609449551411879961),(1379,99136086640987943144570948),(1388,3481929),(1395,4685909874125201203225),(1397,257506036793989630105254789128),(1405,1396163716931985415),(1406,1044961022799282309),(1407,1144000075715584025),(1411,120956950651027),(1420,138555176222816),(1423,84628017435285879810891796),(1432,9150553435095270719608),(1446,140749837688977),(1457,1153060609606951141),(1459,1044962122310688903),(1497,1080973869852729385),(1509,99136086640987943144554504),(1512,99139185734528572896911368),(1514,12483698833),(1516,108203546837467972772487209),(1524,1396149973036507155),(1535,1153060609002873019),(1536,125356540370998),(1544,125358687854678),(1548,9150589481488032718968),(1560,140204713058495),(1564,17181311039),(1566,9150553421901131186296),(1568,136354743689336),(1569,138555109965944),(1577,9298127387684947132540),(1581,9335137996364068413585),(1587,120960709066900),(1588,99135754491495030974652441),(1608,10921224649951181832200),(1618,140753663148177),(1632,999917328870326343),(1636,9445633786824666365968),(1645,139654889193573),(1657,936845489248256133),(1678,120960977502356),(1686,1153058409979617464),(1698,1008923977698181241),(1705,104466088394897),(1712,12618036865012607426579),(1727,2576128490155799620174094440783916),(1730,9445818456959444811921),(1738,14161068164),(1739,206716307120201),(1743,1080990362527146057),(1749,139105000063133),(1761,8523395679382683246727),(1764,1855536379099578448),(1765,139654620758117),(1767,101166882324639),(1774,3854113441943198152676959230550089),(1775,138555109965948),(1799,16710811672),(1800,136905304703000),(1810,262470492037476332790507159556),(1819,140753394712749),(1848,125354929758238),(1849,9298172442926566744188),(1863,8264965591174996852832),(1867,9150409306713055330424),(1872,9150598490336890331256),(1873,9150598493085333971064),(1876,9150337241971252297848),(1877,38387564205347329960124424),(1879,15237582615368918556697),(1883,139104932921527),(1884,9408956494009484279928),(1891,4685981958111478079561),(1906,9187527987482803634230),(1912,684626314707312664),(1923,9445881522749135372408),(1950,1026906483659120665),(1971,136902620217416),(1976,136905304703072),(1983,1035913686403563617),(1992,9408965504507206820030),(2001,3800421132487614603286),(2005,8301967182756440096913),(2006,127008962584740),(2008,1139536614974398628),(2013,1116979577060335641),(2014,1116979577059778585),(2015,1116979579476443161),(2020,170437120548886),(2027,1117010368755073121),(2028,1117015866313211991),(2044,1080990367828746281),(2045,3800421132487614603289),(2047,819740900598399001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743080 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf241f8822718a5 0x258404d891105aa 0x16fc1ca409b800a 0x329441d411b8a2a) (w 0x1c3c08d8051037e 0x2c7c4ea897101d2 0x26943a280d31d5e 0x2fc02688010fea)) (q (w 0x1c4a78011057a 0x1e41f88911074e 0x4e4430809b095e 0x1b94488411b800a) (w 0x1a9c3fa807907e2 0x218425783a70b86 0x19cc6ca4147800a 0x72421c883b13ee))) (q (q (w 0x7b42bd853114ea 0x3eb42e781cd05d2 0xec40a3804b0ada 0x1a9c400875d00f2) (w 0xe9c08d899d0b86 0x4e4430809b095e 0x7041d0404b800a 0x14c03285c307ee)) (q (w 0x3eac0c6802a828f 0x5a47398545015a 0x1454070806b02be 0xac02480508057) (w 0x34c51f814712e2 0x1fe43fb8993126e 0x2bec3fe87eb0f8e 0x14c3bf87f5136e)))) (q (q (q (w 0x2c7c07487ff155e 0x170c35388010e8a 0xfc44888127074e 0xae00284af00f2) (w 0x12bc02586a51fad 0x4a029c09b0272 0x34e28a811d01e2 0x242028c6ff00a2)) (q (w 0x228c2a3837501f2 0x25c437f8051036a 0x20ec01589a500a6 0x4458f833901d2) (w 0x2abc3f5804b129e 0x1ffc3fe87450eba 0x26742e186a71002 0x1e41f889110236))) (q (q (w 0x1a9404d84af074e 0xae002813910c2 0x78c025c7070485 0x70c0584051800a) (w 0x272c319812d0562 0x11bc3fe87eb0fea 0x215c1d981e680a7 0x104405a883f00a6)) (q (w 0xc9c42982f3056e 0x21741408d97012e 0x218c42c81e300a2 0x2144263884f0072) (w 0x1409c802b0006 0x39405a80c880a7 0x21440298849062a 0x1401580030272))))) (q (q (q (q (w 0xc9c15b81fc80a7 0x131c029802b022e 0x141424079800a 0x2440f385948123) (w 0x78c2d08d9f0ada 0x11bc0e54091800a 0x8444086330402 0xc9c15b81c50382)) (q (w 0xe40f1855d03ae 0x272c400877f098e 0x1fac3ff8aaf0fea 0x1404886a70ffa) (w 0xfa415a82648043 0xdbc26184a900aa 0x27444b810d0296 0x125c35289670c66))) (q (q (w 0x10447d8896d098e 0x45412f82eb05ae 0x78c142832705e6 0x2d9c0574055800a) (w 0x97c02a83b30426 0xa1420882f3022a 0x131400281e3064e 0x1e401580510042)) (q (w 0x704094402180a6 0x3cc19382b700a3 0x14c01580030042 0x89c0474021800a) (w 0xb5418a80e50192 0xadc7ff4055800a 0x1542628327120a 0x14029802b0042)))) (q (q (q (w 0x29a419384108043 0x840f181a3077e 0x139a029c0050056 0x1a940108139065a) (w 0x14c1f3802b0006 0x14e09c81328043 0x15441b7838b0985 0x1a2c0398121035a)) (q (w 0x1c1c1b186cb142a 0x30403a829b1126 0x15bc2628619000e 0x1417a8039092e) (w 0x1d62638bb280ab 0x147c0ea810b079d 0x1e60028285093a 0xe743a984370925))) (q (q (w 0x98c03e408f85ea 0x7f203ec497077a 0x49414d889300f2 0x40a048c4c70006) (w 0x111c160806b0296 0x25e002851f03aa 0x15440818dc30715 0x20ac04b81fc8137)) (q (w 0x7340f481c913aa 0x49414d88930122 0x2004148875d098e 0x15403a80030d4e) (w 0x13144a04055800a 0xac0298055098e 0x197408340538042 0x36a02ac053098e)))))) (q (q (q (q (q (w 0x1542508075822a 0x1402984c71202 0x27546528a8480a7 0x21040e681e9045a) (w 0x20fc34581b70956 0x8fc50a8b63142e 0x62c42b81ff0e0e 0x20043ae83e70c32)) (q (w 0x15600285c70d4e 0xe44318bd910ad 0x217435387f51492 0xc2048c5c700aa) (w 0x26fc420807d04c6 0x125c1d48ac70782 0x2be1a381788063 0x275405681af028a))) (q (q (w 0xf6429188410986 0x142c03984cf036e 0x1ffc3e3849709f6 0x2ba058c83f0d4e) (w 0x370c057c1a90a96 0x21044ea80a50296 0x319c08080b5036e 0xf3c1f4883f0162)) (q (w 0x206c048856d0062 0x1a9402a885d0672 0x1d7401c8863092e 0x2abc3fa89cb1002) (w 0x1a9c3fe87eb0ffe 0xe42018c0050b8e 0x44438383630bb6 0x15601880051092)))) (q (q (q (w 0x212402a80751321 0x84029802b0062 0x214a018c0050272 0xc609c8031098a) (w 0x73437981c110f5 0x2d8c50b868b0956 0x1d74383823f142a 0x18642e386a71002)) (q (w 0x12044134055800a 0x99432585250d0a 0x1cc0e284ab03d2 0x2d8c50b86d10d16) (w 0x1864383836317fe 0xc40558055000a 0x15601580530042 0x1e41d48bcb113d))) (q (q (w 0x23a03cc005079e 0x2f2c01280ff084e 0x73403c88810c66 0x1d743fa80650de6) (w 0x200414d87ff155e 0x1ff43f581d70382 0x961f385c70d4e 0x21ec5e583a9079d)) (q (w 0x812047c0051306 0xedc2bb827b0af2 0x7541e7819900f2 0xbc203cc0050a3e) (w 0x40c0f68119040e 0x125c63380730136 0x2940574091800a 0x155c29784c30137))))) (q (q (q (q (w 0xfa44ea80910202 0x2b045e583c10752 0x1e44408865103a 0x94047856d038a) (w 0x19424b829b0382 0x1ffc55788010efe 0x9600285c70d4e 0x14f41e78bd11219)) (q (w 0x5bc1e44079800a 0x1e40e0800510da 0x1ffc5578065004a 0x142012c5c70d4e) (w 0x3ec5e583a9079e 0xac0018055004a 0x1a9c3ff8aaf00ca 0x8402985c70062))) (q (q (w 0x1a2c2554025800a 0x1c1c5b18a170da2 0x20043ae86f3039a 0x1430c85c70d4e) (w 0xfc42d4839080a3 0x144482870706c6 0x9426280ab12ce 0xac01080530062)) (q (w 0x198400c4051800a 0xd8404e815d17d2 0x20bc04b8897023e 0xe241d4833902ae) (w 0xadc11f83cf12da 0x194352817d098a 0x20043ae87450efe 0x1ff43f587ff155e)))) (q (q (q (w 0x6600285c70d4e 0x330202ac5c7026d 0x98c03e8305028a 0x370a03cc4970752) (w 0x57412f81190136 0x125c0748101022a 0xf64039408f800a 0x2754047809118ce)) (q (w 0x259c2b6807907d2 0x6d4417889700aa 0x13c4b688770672 0x19401586a50032) (w 0x20043ae87450efe 0x1ff43f587ff155e 0x14c2e380310d4e 0x1402880250042))) (q (q (w 0x241403a862a8033 0x9400c84c5000a 0x1314068401980a2 0xac00180250032) (w 0x6400384e68033 0x862ae81390d4a 0x18c34a810f0059 0xe344fb81991b56)) (q (w 0x8fc26f8d1d116a 0xec428f82b703aa 0x214401082c9000a 0x4e401580030032) (w 0x642ae86a509ce 0xc00c80570272 0x1402540198056 0x6426489a08043))))))) (q (q (q (q (q (q (w 0x111c24e810a804b 0x220c28f81d5079e 0x25bc0dd88a10382 0x9409c885f0112) (w 0x9626480050032 0x4e44d0806f0469 0x5a015c0250032 0x2c64012813d0412)) (q (w 0x1e64015402d8056 0xc6409f88a28063 0x16401880110376 0x2c6409c8861004a) (w 0x14016802b001e 0x1c7400882888097 0xc2027c00f0cba 0x2694027899d1d8e))) (q (q (w 0x2c644c3802d0096 0x164007813910c2 0x34b2016c0250056 0xc60028701016e) (w 0x215c025cec713bd 0xc4025885c809f 0x16400788570032 0xac26a80d70272)) (q (w 0x4e446b8025005a 0x12e00286aa8033 0x1b4c028c1c10051 0xac1b9804a80a7) (w 0x9c41484055805a 0xc6415b805080af 0x12c77285e500a3 0x1b4c007856f00ae)))) (q (q (q (w 0x1e2c0078041000a 0x144486404189aa 0xf9c36983fd1ff6 0x146002852b001e) (w 0xbc05b87031699 0x1400783e7038a 0x3c02881bb1136 0xddc040402f8da6)) (q (w 0xc641138e8f0656 0x14dc482889705aa 0x25b44b383fd1ff6 0x1540188041005e) (w 0x9402c8019001e 0x14016802b09aa 0x1bc411f81fc805f 0x2ec00284d912a2))) (q (q (w 0xadc5228afe8063 0x147fd803306e6 0x17c25189128083 0x8fc7ff4051800a) (w 0x10402886f104aa 0xb400c802f0062 0x14015802500b2 0x3fec01982328083)) (q (w 0x25cc3788255120a 0xbc01884d50082 0x9402c802d0032 0x3dfa00cc0050056) (w 0x26244b386f1047e 0xb426a802f0032 0x1409c802b001e 0x2e00582748033))))) (q (q (q (q (w 0x62012c6990031 0x2bf2005c0050016 0x34a015c00503da 0xb600286ff03aa) (w 0xbe16c810105dd 0x6e00283270035 0x78c005896f060e 0x257c2628005004a)) (q (w 0x5547ec4031804a 0xbe002802e8083 0x145c1298ea90495 0xc9c0178385059a) (w 0x72028c00503c6 0xfd42ca843516ce 0x1afc2b683b303ba 0x78c193802f0032))) (q (q (w 0x974124401d800a 0x1ca441c81f70596 0x48c4c283c5037e 0xbc441899b003a) (w 0xc4193801b00a2 0x78c012806f129a 0x97a00ec0050016 0x4ec0b9826508fa)) (q (w 0x75403480b90326 0x15b42e5802b017e 0x992018c0050756 0xf74049845f0ca2) (w 0x151423f80ad02da 0x1ac0c9815f0332 0x14600281d50a2a 0xf2c6798c3d0029)))) (q (q (q (w 0x1ac60c80ad0902 0x71441c82d1023a 0x25bc0ea8ae71142 0x140ff8883098a) (w 0x268c07b8fba802b 0x56262896f002a 0x7400a80311309 0x56012800b1106)) (q (w 0x1c441548c390b11 0x1afc36980610c66 0xc60ff85c500ca 0x7b457e869305e1) (w 0x268c0dd88a100ee 0x642c283d50062 0x25bc0ea894d003a 0x266c037800b098a))) (q (q (w 0x140128883002a 0x63c0d08e368063 0x30f4090884b0c5a 0x13bc034851d0982) (w 0x1c44450844700fa 0x125c35f86d30376 0x5400c800b03aa 0x15b444184c512de)) (q (w 0x140128031130a 0x1a43478f90802b 0x154c0f680d505e2 0x6ec450837500ee) (w 0xc44c280151346 0x220c0ea84c512de 0x56002800b004a 0x257c00a81c10015)))))) (q (q (q (q (q (w 0x944af80e3004a 0x12bc0aa8fd6802b 0x94037800b002a 0x13d4321800c8063) (w 0xb442478d850d0e 0x1c3c0c98199013e 0x15b405f85cb0056 0x2c00a8ffb130a)) (q (w 0x1454037894d003a 0x94018896f0002 0x35fa02ac00503aa 0x1dfc4db82fb147e) (w 0x1fec3cb878d0c22 0x99c2dc83a90cfe 0x14441c809f08e6 0xe744648eab1142))) (q (q (w 0x49c032898f05ea 0x212c090899b0b8a 0x75400085150332 0x1afc02a803112de) (w 0x3fec4c2856d0032 0x253400e800b002a 0x146002802500de 0xd5c15781f705fd)) (q (w 0x4c41c84950652 0x3ae437f802d0ec2 0x1544cd80511346 0xc44b785150002) (w 0x547fd8985024e 0x1bc4a6801d0016 0x329441c402d804a 0x7044b7870f037e)))) (q (q (q (w 0x2fc46488a113aa 0x3fec4c2802d1106 0x74037894d002a 0xc600280250016) (w 0x12bc018804d1345 0x2c00a8ffb130a 0x94037894d003a 0xe741ac82fa8063)) (q (w 0x10ac053404d85ea 0x3892028c61108d6 0x26ec4db8afb147e 0x19fa02ac2f5073a) (w 0x1e34361823d0cc6 0x14402a88070eaa 0x3bc0c18187030a 0x194755812701d6))) (q (q (w 0x11ac02640518b8a 0x295456c8a3f0cfe 0x1d0415689bb136e 0x14458f8aeb0e7e) (w 0x19475581f9024e 0x5dc01d404d8b8a 0x18b41428279126a 0x1340e6857d1096)) (q (w 0x29d41d481bf1072 0x12bc4c786bf0056 0x1b4c7fd89850ada 0x6d445080011d46) (w 0x266c00c81c112de 0x5401688830062 0x2c00e806f129a 0x8a015c005004a))))) (q (q (q (q (w 0x2f540528d7f04ce 0xa1416b893505f6 0xe741de857705e2 0xac755898f05ea) (w 0x1cfc4db8a3f1376 0x6d4450846108d6 0xce441c812700ca 0x1d6456c85c50fd6)) (q (w 0x7044b780010e82 0xb444180311336 0x74037894d002a 0xee00280250016) (w 0x572011c2a90045 0x1d143f78afb0092 0x1e3c5578a790efe 0x19475581270f2e))) (q (q (w 0x1f9c33240498b8a 0x1e1c1d686110d86 0x3bc0c381850e26 0xac4304404d81d6) (w 0x26dc4e587eb147e 0x13458f873f0e82 0x34056845f0c62 0xf041e385911d42)) (q (w 0xe740ab8c690752 0x3aac0fc812705ea 0x20e475185c500ca 0x1ebc276404d837e) (w 0x5fc0c3805b147e 0x9a028c0eb01de 0x7340f485750046 0x9e40674023800a)))) (q (q (q (w 0x8c2c0884b0c5a 0x1d642c8800d015a 0x14458f87410076 0x124026846108d6) (w 0x401581bf1072 0xbd41ce86bf0ade 0x3fec4c2856d131e 0x25bc45085c51d56)) (q (w 0x266c03281b50382 0x220c00e80190062 0x544a68127005a 0x36005802500de) (w 0x183433286d50969 0xbd41ce82fb06b6 0x17140328eab03f2 0x6c2011c127147e))) (q (q (w 0x1184050803d1f92 0x2940008ea30046 0x2b643f583391072 0x1d044dd89b70eb2) (w 0x45458f89350e7e 0x25bc00680e90202 0x17140da88a10382 0x7400c80311336)) (q (w 0x2534093802d1106 0x94005806f002a 0x4009400d800a 0x25bc45086ff06ea) (w 0x344d181c1036a 0x261401688830062 0x1bc4a680151ff6 0x6005801d004a)))))))) (q (q (q (q (q (q (q (w 0x92c28b803f04bd 0x53c12f400d84a6 0x20c1d180e7044e 0x1416a887507e2) (w 0xe14166800c8027 0x3600281e3005e 0x217a00ac0050519 0x54487401d8272)) (q (w 0x2cc2011c0250002 0xfc40418949044e 0x9448782d512be 0x19e2013c0050002) (w 0x3244063402b800a 0x3a5c21082e1003e 0x1e34450836518d2 0x33429985370eaa))) (q (q (w 0xac4cd83fd1d56 0x263c2b781c112de 0x8c2da80651266 0x253401383c50016) (w 0x220c06f898500de 0xb541f882270a7a 0x140008025121e 0xd1474b8fbc8047)) (q (w 0x220c11380231346 0x243c16a853d07e2 0x1400580250002 0x2005ce0f0003) (w 0xcc00640238992 0x252006c0050002 0x2dc26a895315ce 0x240c4ab809903fe)))) (q (q (q (w 0x3c32e800d0046 0x96002800b0002 0x78c0198373010d 0x182013c0050002) (w 0xd5c49f80650be2 0x7fc2d786330b12 0x42416b82ba8057 0x7542b181e90abe)) (q (w 0x1400086fb016e 0xac4b182c9005b 0x2dc26a84d912a6 0x8c481895712ba) (w 0x3c0058025004e 0xfb2011c0050002 0x1d5402e822d003e 0x2143d8401f8f1a))) (q (q (w 0x1584234840909a2 0x1efc00f8721026a 0x14ac1e981410c72 0x4c42da81ff078a) (w 0xc94033401f8256 0x10c0068fa3003e 0xe7400c80070bbe 0x4201806d0046)) (q (w 0x3b1c0334007800a 0x137426c884f0412 0x2006c0010806 0x2d34778401f852e) (w 0x2dc01686fb107e 0x3e8c097807f09ba 0x3400f8ec700ce 0x8c20180071c22))))) (q (q (q (q (w 0x1cea003c0050002 0x3600280010bbe 0x7f200fc4d90001 0x15c00f807b005a) (w 0x1c000800f1ff6 0x96013800d0046 0x7542af82d71aa5 0x7141ab88331efe)) (q (w 0x3c05b815506f6 0xb47bf402b800a 0x554012802b1312 0x8c000800f000e) (w 0x12bc0228000800f 0x3fec00f8f66804b 0x9c01180250002 0x3c00380a3000e))) (q (q (w 0xc8444740078002 0xa7400080b70376 0x3ffa012c005000e 0x24047638913005a) (w 0x8c012890d003e 0x1c14e800f1212 0x1c39880050002 0x150c12f40078002)) (q (w 0x14f40e080128047 0x2e00280070016 0xe044fa81430045 0x4e002831905aa) (w 0x97c0a181bb1125 0x10c2d483c90a86 0xc6400f82d5044e 0x3722011c0050002)))) (q (q (q (w 0x14140fb80ed0a46 0x20fc18486fb1422 0x14f4088808300ce 0x100c7088ec708de) (w 0x547fc82d50032 0x137418c801f001e 0x5600280230002 0x150c12f81430695)) (q (w 0x5429e85a90792 0xb54113800d0016 0x1400380010632 0x4264821b0017) (w 0xff429b8896802b 0xf244a089731d1e 0x31400a801f09aa 0xb54113800d1ee2))) (q (q (w 0x4003800b0632 0x6d443b400d800a 0x135400988970a7a 0x2c2648045001a) (w 0x1c16a8319044e 0x5c2000c0050002 0x22fc4504007800a 0x2e0e281bb1072)) (q (w 0xbb2006c00505d5 0x1405b4013800a 0x6600283f0802b 0xbca00fc00505e1) (w 0x140ea4023800a 0x9e0028114804b 0xb5a015c00505a9 0x141dc402d800a)))))) (q (q (q (q (q (w 0xc60028344805f 0x1282019c00508b5 0x14251403b800a 0xfe0028526807b) (w 0x169a021c00508c5 0x1410a4045800a 0x13600285c88093 0xc92028c005047d)) (q (w 0x143154055800a 0x16e00280ca80af 0x183a02ec0050e29 0x1407e4061800a) (w 0x196002829280c7 0x14ba033c0050775 0x141fd4069800a 0x1b600283d680d7))) (q (q (w 0xada037c0050a79 0x140894073800a 0x1de002833080eb 0x78203cc005064d) (w 0x140ed407d800a 0x20600283a680ff 0x77a041c00507e5 0x140724085800a)) (q (w 0x2260028348810f 0x43a047c0050539 0x3fec4a64005800a 0x2c644d0409192be) (w 0x256068896e8127 0x404bc6991881 0x414d8c008137 0x12412f409d9ce2)))) (q (q (q (w 0x1c1c041404980ba 0x1fc4ea4083859a 0x8a010c0210106 0x27e12f807d80fa) (w 0x1e401580870091 0x28634d8088810f 0x21c04e40a38002 0xb346e7409d8002)) (q (w 0x6c0d5807f0e22 0x22a052c079110a 0x17cc1b889d500fe 0x2074165832f071e) (w 0x22e0008079038a 0x840458069013d 0x1e402e80a500e6 0x9c03e4021810e))) (q (q (w 0x704010402784be 0x28c04e86d3098e 0x9400940218d32 0x9e02e80268027) (w 0x8600080210cf9 0x125c28f84c7007d 0x114050405d8002 0x433e80010042)) (q (w 0x310a010c0011822 0x1f601080698002 0x1f4010805d12bd 0x25bc09c840080bb) (w 0x86010805d1106 0x1a7c02c405d8992 0x8402e800112aa 0x16634f80648043))))) (q (q (q (q (w 0x9a02ec0010e09 0x377a03ec31b041e 0x406140878002 0x11e023885e8117) (w 0x19c040c0811341 0x19e01084af00f2 0x261a028c70700a1 0xc1a04ec9a103d6)) (q (w 0x11c04e800300a2 0x316c41c409d8272 0x71404380031142 0x11c464809d0baa) (w 0x374487409d8272 0x1ac253803a813f 0x27404f86131342 0x12bc1f3829100ce))) (q (q (w 0xacc4d0403b8042 0x12bc01d84e680cf 0x404b80210272 0xd9c0ff822a8077) (w 0x206c5a6804b1082 0x4e4028883f0386 0x1c2c0448403002a 0x404480590002)) (q (w 0xac0888ddc80a3 0x38440448051011e 0x5409c852b0806 0x14a028c0010512) (w 0x3c216899d00b6 0x14e028828907ce 0x1c0c44d8b4d1065 0x447fd88c9038a)))) (q (q (q (w 0xa2400a800f00a6 0xec010805105ea 0x14e00082868023 0x3fec46483211135) (w 0x540078053085a 0xec00880510512 0x21403140118042 0x14e216890d00fa)) (q (w 0x3c01980b31221 0x3adc48640338e16 0x14c019899d07ca 0x14414483e7001e) (w 0x44010803b0002 0x241c0378f3c8067 0xcc028869f0002 0x46010803b0022))) (q (q (w 0x25f2019c00313bd 0xee000897b0bee 0x3c4ba8ec70115 0x137402740518002) (w 0x142027c6a5001e 0x13641f240518d3e 0xc039830680a7 0x8425780470102)) (q (w 0x5a02cc0790272 0x5e32e84af0da6 0x136466481b70051 0x71400b870300b6) (w 0x1e432e86d31d8e 0x3dfa014c04f001e 0x4e4014898700b6 0x440108059001e))))))) (q (q (q (q (q (q (w 0x2c1c07080a88053 0x220c012851f000e 0x2324450865d0382 0x139c0e280031072) (w 0x11c2578011010e 0xc1a003c0210272 0x6403780670006 0x12bc0238007013e)) (q (w 0x12a001c1390042 0xc007801700a6 0x4432e80210052 0x404b80038002) (w 0x44010800300a2 0x15c253806a8007 0xa242168ffb120a 0x25c425780d712da))) (q (q (w 0x3644b7800f12ce 0x1c82003c0030042 0x2a44204819d1ac2 0x1f4c1178035155e) (w 0xf1401385350a66 0x25041f283fd08da 0x274c00a804d09b2 0x1c32e86330b46)) (q (w 0x3644b7800f12ce 0x8425780d712ca 0x40018969123a 0x400189650d3e) (w 0x44aa84c50007 0x12bc26a803a800f 0x1e34c8003000e 0x25ec008c4d50005)))) (q (q (q (w 0x1e34d8001000e 0x1400f827b03e1 0x1a5400080250332 0x42698515007e) (w 0x5634f8092800b 0xa00bc0071881 0x400b80070012 0x1c1407a40038022)) (q (w 0x1e001800112f6 0x105c4cd808d1345 0x1a6c00340118006 0x40018736800f) (w 0xc34d80f4802f 0x7e00087050002 0x400187371345 0xe438280988043))) (q (q (w 0x9600180010042 0x268403684a713c9 0x1a3c03f82ba804f 0x6e03c80130036) (w 0x266c0348c310105 0x9a012c021004a 0x25ec010869f0002 0x7c00080790cba)) (q (w 0x904006401f804a 0xccc4f389a50046 0x1a7c001805f003e 0x36000800312fe) (w 0xccc4f284a700ed 0x6a010c001003e 0x1bec1998013005a 0x3cf44b24013803e))))) (q (q (q (q (w 0x34009801f020a 0x1a7c46b401b8002 0x2082011c0030272 0x6c01180130042) (w 0x5400d869f001a 0x3435280210036 0x3600f84d5003e 0x25fc43184dd1b95)) (q (w 0x42009c0030002 0x2142008c4af0072 0x194008803309c6 0xa5c04d82970026) (w 0x5c26c89a28023 0x11200ac00312a2 0x400680110e0a 0x11200bc0010cfa))) (q (q (w 0x2a00dc00d0002 0x2e008801509b2 0x5c00584d91335 0x2c26c896e8017) (w 0xa244a6400b802e 0x134c005c00b002e 0x93401c84248023 0x2e008800b002a)) (q (w 0x11403d800f1b95 0x25cc4bf83e70026 0x400680031226 0xc005805f007a) (w 0x28c03a801c8023 0xe46a240158022 0x6a00bc3e702aa 0x6e1f380750082)))) (q (q (q (w 0x259c2648ffb0131 0x6c482896f017a 0x440058015002e 0x10a00bc00d0006) (w 0x1d42738031097e 0x4400b801502aa 0x112008c00b07ce 0x56000800d1ff6)) (q (w 0xc4400180fb03b1 0x4442e834f0022 0x260c0078342802f 0x2c00b8045002a) (w 0x4006801112da 0x6e09c885c802f 0x6c03781c11101 0x444b68017121a))) (q (q (w 0x7200bc3db0023 0xdc66d401b8d36 0x44000800312fe 0x243c0488984803b) (w 0x7e00683e709aa 0x190403880051f7d 0x26402e801f001e 0x74001800d098a)) (q (w 0x1600b80110016 0xac00c80610091 0x3ea002c005003a 0x1426a899b0e0a) (w 0x1600080030022 0x25cc48980151311 0x11404a400b8006 0x4600680010006)))))) (q (q (q (w 0x56000801b0111 0x400a87050021 0x27c478389a08023 0xdd434f80031346) (w 0x25bc4bd81bb1142 0x400a80111346 0x310400440118006 0x1e00080070022)) (q (w 0x3c009800b1545 0x17c0178003000e 0x152001c003000e 0x3c002865d00a6) (w 0x60068001000e 0x1c00084d50005 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  intro h16 h28 h44 h58 h59 h64 h81 h94 h96 h106 h108 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have good : Claims4 f s2743080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,Z954,(R u108 Z1859 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z187,Z3957,Z187,Z187⟩,(R Z1128 u94 94),Z2047,Z2906⟩,⟨⟨(R u106 Z495 106),Z4053,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1367 u25 25) u59 59),Z2343,Z3301⟩,⟨⟨(R u16 Z675 16),Z4149,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1598,(R Z2592 u122 122),Z3591⟩⟩,⟨⟨⟨Z61,Z3898,Z61,Z61⟩,(R Z988 u81 81),(R u37 Z1906 37),Z2794⟩,⟨⟨(R Z298 u69 69),Z3978,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R u108 (R u106 Z2145 106) 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z519,Z4087,Z519,Z519⟩,Z1428,Z2375,Z3327⟩,⟨⟨Z762,Z4165,Z762,Z762⟩,(R u101 (R u65 Z1692 65) 101),Z2647,Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1028,Z1958,Z2837⟩,⟨⟨Z376,Z4015,Z376,Z376⟩,Z1220,(R u108 Z2205 108),Z3178⟩,⟨⟨Z548,Z4105,Z548,Z548⟩,(R u85 Z1487 85),Z2415,Z3436⟩,⟨(R u16 Z790 16),Z1765,Z2664,Z3759⟩⟩,⟨⟨⟨Z159,Z3938,Z159,Z159⟩,(R u85 Z1068 85),Z2011,Z2869⟩,⟨⟨(R u65 Z443 65),Z4034,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1282 u81 81),(R u108 Z2267 108),Z3246⟩,⟨⟨(R u108 Z601 108),Z4131,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1572,(R (R Z2456 u44 44) u64 64),Z3519⟩,⟨Z923,Z1813,Z2685,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z247,Z3961,Z247,Z247⟩,(R u21 Z1133 21),Z2052,Z2911⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,(R Z1389 u123 123),(R u106 Z2356 106),(R u96 Z3306 96)⟩,⟨⟨(R u16 Z687 16),Z4153,(R u16 Z687 16),(R u16 Z687 16)⟩,(R u96 Z1639 96),(R (R Z2616 u49 49) u59 59),Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1010 u28 28),(R u37 Z1913 37),Z2799⟩,⟨⟨Z333,Z3983,Z333,Z333⟩,Z1182,(R u108 (R u106 Z2158 106) 108),(R u108 Z3095 108)⟩,⟨⟨Z525,Z4092,Z525,Z525⟩,(R u96 Z1432 96),Z2387,Z3335⟩,⟨(R Z771 u80 80),Z1712,Z2651,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3924,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,Z1983,Z2841⟩,⟨⟨Z395,Z4021,Z395,Z395⟩,Z1224,(R u108 (R u106 Z2252 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z555,Z4109,Z555,Z555⟩,(R Z1496 u94 94),Z2420,Z3469⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2671,Z3763⟩⟩,⟨⟨⟨Z173,Z3943,Z173,Z173⟩,(R u21 Z1077 21),Z2022,(R Z2883 u64 64)⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,Z1328,Z2276,(R Z3259 u123 123)⟩,⟨⟨(R Z642 u5 5),Z4135,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u96 Z1583 96),(R u108 Z2478 108),Z3525⟩,⟨Z927,(R Z1839 u44 44),Z2689,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,Z971,(R u101 Z1892 101),Z2767⟩,⟨⟨Z286,Z3968,Z286,Z286⟩,Z1154,Z2058,(R u121 Z2942 121)⟩,⟨⟨(R u106 Z503 106),Z4063,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1393 u123 123),(R u106 Z2366 106),Z3311⟩,⟨⟨(R Z719 u80 80),Z4157,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 (R Z1654 u94 94) 96),Z2630,Z3654⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1015 u28 28),(R u101 Z1935 101),Z2806⟩,⟨⟨Z343,Z3997,Z343,Z343⟩,(R Z1203 u32 32),Z2188,(R u121 Z3132 121)⟩,⟨⟨Z532,Z4096,Z532,Z532⟩,(R u96 Z1437 96),Z2392,Z3384⟩,⟨(R Z775 u80 80),(R u106 Z1752 106),Z2655,Z3721⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z1040,(R u101 Z1988 101),Z2851⟩,⟨⟨(R Z404 u80 80),Z4026,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1228 96),(R u108 Z2259 108),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z562,Z4113,Z562,Z562⟩,Z1518,Z2426,Z3500⟩,⟨Z895,Z1798,Z2677,Z3789⟩⟩,⟨⟨⟨Z178,Z3948,Z178,Z178⟩,(R u21 Z1083 21),Z2029,Z2887⟩,⟨⟨Z471,Z4044,Z471,Z471⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2310 101),Z3291⟩,⟨⟨Z650,Z4139,Z650,Z650⟩,(R u96 Z1587 96),Z2571,Z3563⟩,⟨(R Z932 u81 81),(R Z1844 u44 44),Z2693,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u101 Z1898 101),Z2790⟩,⟨⟨Z290,Z3973,Z290,Z290⟩,(R u85 Z1159 85),(R u121 (R u106 Z2096 106) 121),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z512,Z4083,Z512,Z512⟩,Z1424,Z2371,Z3321⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4161,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u96 (R (R Z1658 u80 80) u94 94) 96),(R Z2642 u123 123),Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1020,(R u101 Z1939 101),Z2823⟩,⟨⟨(R Z347 u69 69),Z4006,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1216 96),(R (R Z2195 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z543,Z4100,Z543,Z543⟩,Z1444,Z2406,Z3422⟩,⟨(R u16 Z782 16),(R u106 Z1756 106),Z2659,Z3746⟩⟩,⟨⟨⟨Z155,Z3934,Z155,Z155⟩,(R u85 Z1060 85),(R u101 Z1998 101),Z2856⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4030,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u121 Z1271 121),(R u108 (R u106 Z2263 106) 108),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u16 Z570 16),Z4127,(R u16 Z570 16),(R u16 Z570 16)⟩,Z1565,Z2430,Z3512⟩,⟨Z906,Z1808,Z2681,Z3816⟩⟩,⟨⟨⟨Z183,Z3953,Z183,Z183⟩,(R u85 Z1106 85),Z2043,Z2896⟩,⟨⟨Z488,Z4048,Z488,Z488⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2325,Z3295⟩,⟨⟨(R Z669 u69 69),Z4144,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1592,Z2586,Z3575⟩,⟨Z941,(R u108 Z1853 108),Z2698,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,(R u108 Z1861 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z189,Z3958,Z189,Z189⟩,Z1129,Z2049,Z2907⟩,⟨⟨Z496,Z4055,Z496,Z496⟩,Z1372,Z2344,(R u96 Z3303 96)⟩,⟨⟨(R u16 Z682 16),Z4150,(R u16 Z682 16),(R u16 Z682 16)⟩,Z1599,(R Z2593 u122 122),Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3900,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R u37 Z1908 37),Z2796⟩,⟨⟨(R Z326 u5 5),Z3979,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R u106 Z2152 106),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,Z1429,Z2382,Z3328⟩,⟨⟨Z764,Z4166,Z764,Z764⟩,(R u101 (R u65 Z1698 65) 101),Z2648,Z3670⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3920,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1030,(R u37 Z1959 37),Z2838⟩,⟨⟨Z382,Z4017,Z382,Z382⟩,Z1221,(R Z2222 u123 123),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z550,Z4106,Z550,Z550⟩,(R u85 Z1488 85),Z2416,Z3437⟩,⟨(R u16 Z792 16),Z1770,Z2665,Z3760⟩⟩,⟨⟨⟨Z160,Z3939,Z160,Z160⟩,(R u85 Z1073 85),Z2016,Z2875⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u108 Z2268 108),Z3247⟩,⟨⟨(R u108 Z611 108),Z4132,(R u108 Z611 108),(R u108 Z611 108)⟩,(R Z1574 u32 32),Z2464,Z3521⟩,⟨Z924,Z1814,Z2686,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,(R u101 Z1889 101),Z2753⟩,⟨⟨Z258,Z3963,Z258,Z258⟩,(R u21 Z1141 21),Z2053,(R u121 Z2939 121)⟩,⟨⟨(R u106 Z500 106),Z4060,(R u106 Z500 106),(R u106 Z500 106)⟩,(R Z1390 u123 123),(R u106 Z2361 106),(R u96 Z3308 96)⟩,⟨⟨Z702,Z4154,Z702,Z702⟩,(R u96 Z1641 96),(R (R Z2618 u49 49) u59 59),Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3906,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1011 u28 28),Z1931,Z2802⟩,⟨⟨Z334,Z3985,Z334,Z334⟩,Z1189,(R u106 Z2161 106),(R u108 Z3097 108)⟩,⟨⟨Z528,Z4093,Z528,Z528⟩,(R u96 Z1433 96),Z2388,Z3337⟩,⟨(R Z772 u80 80),Z1728,Z2652,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3926,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,(R u101 Z1985 101),Z2842⟩,⟨⟨(R Z400 u80 80),Z4022,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1225 96),(R u108 (R u106 Z2253 106) 108),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z556,Z4110,Z556,Z556⟩,Z1506,Z2421,Z3470⟩,⟨(R u21 (R u1 Z842 1) 21),Z1788,Z2674,Z3764⟩⟩,⟨⟨⟨Z174,Z3944,Z174,Z174⟩,(R u21 Z1078 21),Z2023,(R Z2884 u64 64)⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,(R (R Z1336 u94 94) u122 122),(R u37 Z2285 37),(R Z3260 u123 123)⟩,⟨⟨Z645,Z4136,Z645,Z645⟩,(R u96 Z1584 96),(R Z2485 u80 80),Z3540⟩,⟨Z928,(R Z1840 u44 44),Z2690,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,(R u101 Z1894 101),Z2768⟩,⟨⟨Z287,Z3969,Z287,Z287⟩,(R u85 Z1156 85),Z2059,(R u121 Z2943 121)⟩,⟨⟨(R u106 Z504 106),Z4064,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u96 Z1421 96),(R u106 Z2367 106),Z3317⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4158,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2636,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1016,(R u101 Z1936 101),Z2811⟩,⟨⟨Z344,Z3999,Z344,Z344⟩,(R Z1206 u32 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z533,Z4097,Z533,Z533⟩,(R u96 Z1438 96),Z2394,Z3397⟩,⟨Z776,(R u106 Z1753 106),Z2656,Z3722⟩⟩,⟨⟨⟨Z150,Z3931,Z150,Z150⟩,Z1041,(R u101 Z1995 101),Z2852⟩,⟨⟨(R Z405 u80 80),Z4027,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1231,(R u108 (R u106 Z2260 106) 108),Z3211⟩,⟨⟨Z564,Z4124,Z564,Z564⟩,Z1519,Z2427,Z3505⟩,⟨Z897,Z1799,Z2678,Z3791⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,(R u21 Z1085 21),Z2030,Z2889⟩,⟨⟨Z473,Z4045,Z473,Z473⟩,(R (R Z1340 u94 94) u122 122),(R u101 Z2316 101),Z3292⟩,⟨⟨Z651,Z4140,Z651,Z651⟩,(R u96 Z1588 96),Z2574,Z3568⟩,⟨(R Z933 u81 81),(R u108 Z1846 108),Z2694,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3895,(R u1 Z39 1),(R u1 Z39 1)⟩,Z982,(R u101 Z1901 101),Z2791⟩,⟨⟨Z293,Z3974,Z293,Z293⟩,(R u85 Z1166 85),(R u121 (R u106 Z2100 106) 121),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z515,Z4084,Z515,Z515⟩,(R u96 Z1425 96),(R u106 Z2372 106),Z3322⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,Z1659,(R Z2644 u123 123),Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3916,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,(R u101 Z1940 101),Z2824⟩,⟨⟨(R Z349 u69 69),Z4009,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1217 96),(R (R Z2196 u41 41) u59 59),(R u121 Z3150 121)⟩,⟨⟨Z544,Z4101,Z544,Z544⟩,Z1447,Z2411,Z3424⟩,⟨(R u16 Z784 16),Z1757,Z2661,Z3752⟩⟩,⟨⟨⟨Z156,Z3935,Z156,Z156⟩,(R u85 Z1062 85),(R u101 Z1999 101),Z2858⟩,⟨⟨(R u65 Z434 65),Z4031,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1274 121),(R u108 (R u106 Z2264 106) 108),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u16 Z576 16),Z4128,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1566,Z2434,Z3514⟩,⟨Z920,Z1809,Z2682,Z3817⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,(R u85 Z1108 85),Z2044,Z2900⟩,⟨⟨(R u106 Z489 106),Z4049,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2329,(R u96 Z3297 96)⟩,⟨⟨(R Z670 u69 69),Z4145,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1595,(R Z2588 u122 122),Z3577⟩,⟨Z943,Z1854,Z2699,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,Z959,Z1867,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z190,Z3959,Z190,Z190⟩,(R u21 Z1130 21),Z2050,Z2909⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,Z1375,Z2345,Z3304⟩,⟨⟨(R u16 Z683 16),Z4151,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1605,Z2594,Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3901,(R u65 Z63 65),(R u65 Z63 65)⟩,Z995,(R u37 Z1910 37),Z2797⟩,⟨⟨Z331,Z3980,Z331,Z331⟩,(R u85 Z1171 85),(R u108 (R u106 Z2154 106) 108),Z3052⟩,⟨⟨Z521,Z4089,Z521,Z521⟩,Z1430,Z2383,Z3330⟩,⟨⟨Z765,Z4167,Z765,Z765⟩,(R u101 (R u65 Z1703 65) 101),Z2649,Z3677⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3922,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1031,(R u37 Z1960 37),Z2839⟩,⟨⟨Z385,Z4018,Z385,Z385⟩,(R u96 Z1222 96),(R u108 (R u106 Z2250 106) 108),Z3186⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,(R u85 Z1490 85),Z2417,Z3439⟩,⟨(R u16 Z795 16),Z1773,Z2666,Z3761⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2017,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4037,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1309 u25 25) u28 28),(R u108 Z2269 108),Z3252⟩,⟨⟨(R Z612 u80 80),Z4133,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u96 Z1580 96),(R u108 Z2466 108),Z3522⟩,⟨Z925,Z1817,Z2687,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u101 Z1890 101),Z2764⟩,⟨⟨Z284,Z3964,Z284,Z284⟩,(R u21 Z1143 21),Z2056,(R u121 Z2940 121)⟩,⟨⟨(R u106 Z501 106),Z4061,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1391 u123 123),(R u106 Z2362 106),(R u96 Z3309 96)⟩,⟨⟨Z706,Z4155,Z706,Z706⟩,(R u96 Z1650 96),(R Z2619 u59 59),Z3652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1013 u28 28),(R u101 Z1933 101),Z2803⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,Z1195,(R (R u106 Z2168 106) u122 122),(R u108 Z3098 108)⟩,⟨⟨Z530,Z4094,Z530,Z530⟩,Z1434,Z2389,Z3339⟩,⟨(R Z773 u80 80),(R Z1737 u42 42),Z2653,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3927,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u101 Z1986 101),Z2849⟩,⟨⟨(R Z401 u80 80),Z4024,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1226 96),(R u108 Z2255 108),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z557,Z4111,Z557,Z557⟩,Z1507,Z2424,Z3488⟩,⟨Z883,Z1791,Z2675,Z3784⟩⟩,⟨⟨⟨Z175,Z3945,Z175,Z175⟩,(R u21 Z1080 21),Z2025,(R Z2885 u64 64)⟩,⟨⟨Z462,Z4042,Z462,Z462⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2299 u41 41) u61 61),(R Z3262 u123 123)⟩,⟨⟨Z647,Z4137,Z647,Z647⟩,(R u96 Z1585 96),(R u121 Z2516 121),Z3545⟩,⟨Z929,(R Z1842 u44 44),Z2691,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3884,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z979,(R u101 Z1895 101),Z2769⟩,⟨⟨Z288,Z3971,Z288,Z288⟩,(R u85 Z1157 85),Z2060,(R u121 Z2944 121)⟩,⟨⟨(R u106 Z505 106),Z4079,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1422,(R u106 Z2368 106),Z3318⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4159,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2639,Z3658⟩⟩,⟨⟨⟨Z88,Z3913,Z88,Z88⟩,Z1017,(R u101 Z1937 101),Z2814⟩,⟨⟨Z345,Z4001,Z345,Z345⟩,(R u96 Z1213 96),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z539,Z4098,Z539,Z539⟩,(R u96 Z1439 96),Z2399,Z3403⟩,⟨(R u16 Z778 16),Z1754,Z2657,Z3724⟩⟩,⟨⟨⟨Z151,Z3932,Z151,Z151⟩,(R u21 Z1044 21),(R u101 Z1996 101),Z2854⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R u121 Z1265 121),(R u108 (R u106 Z2261 106) 108),Z3231⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,(R Z1524 u32 32),Z2428,Z3508⟩,⟨Z898,Z1800,Z2679,Z3792⟩⟩,⟨⟨⟨Z180,Z3951,Z180,Z180⟩,(R u85 Z1103 85),Z2031,Z2892⟩,⟨⟨Z476,Z4046,Z476,Z476⟩,Z1341,(R u101 Z2317 101),Z3293⟩,⟨⟨Z656,Z4141,Z656,Z656⟩,(R u96 Z1589 96),Z2580,Z3570⟩,⟨(R Z934 u81 81),Z1848,Z2696,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3896,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z983 u81 81),(R u101 (R Z1904 u69 69) 101),Z2792⟩,⟨⟨(R Z294 u69 69),Z3976,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1167 85),(R u121 Z2102 121),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z516,Z4085,Z516,Z516⟩,(R u96 Z1426 96),(R u106 Z2373 106),Z3323⟩,⟨⟨(R u16 Z730 16),Z4163,(R u16 Z730 16),(R u16 Z730 16)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3917,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1022,(R u101 Z1941 101),Z2829⟩,⟨⟨(R Z352 u69 69),Z4011,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1218,(R u108 Z2201 108),Z3155⟩,⟨⟨Z545,Z4102,Z545,Z545⟩,(R u21 Z1449 21),Z2412,Z3427⟩,⟨(R u16 Z786 16),(R u106 Z1758 106),Z2662,Z3756⟩⟩,⟨⟨⟨Z157,Z3936,Z157,Z157⟩,(R u85 Z1064 85),(R u101 Z2000 101),Z2859⟩,⟨⟨(R u65 Z440 65),Z4032,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1277 121),(R u108 (R u106 Z2265 106) 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4129,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1569,Z2435,Z3515⟩,⟨Z921,Z1810,Z2683,Z3818⟩⟩,⟨⟨⟨Z185,Z3955,Z185,Z185⟩,(R u85 Z1109 85),Z2045,Z2902⟩,⟨⟨Z491,Z4051,Z491,Z491⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2332,(R u96 Z3299 96)⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1596,(R Z2589 u122 122),Z3578⟩,⟨Z944,(R u108 Z1855 108),Z2700,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3873,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z962,(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z191,Z3960,Z191,Z191⟩,(R u21 Z1131 21),Z2051,Z2910⟩,⟨⟨(R u106 Z498 106),Z4057,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1384,(R Z2354 u42 42),(R u96 Z3305 96)⟩,⟨⟨(R u16 Z684 16),Z4152,(R u16 Z684 16),(R u16 Z684 16)⟩,(R u96 Z1637 96),(R (R Z2615 u49 49) u59 59),Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3902,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R u37 Z1911 37),Z2798⟩,⟨⟨Z332,Z3981,Z332,Z332⟩,Z1180,(R u108 (R u106 Z2156 106) 108),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R u96 Z1431 96),Z2385,Z3333⟩,⟨Z766,(R u101 (R u65 Z1704 65) 101),Z2650,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3923,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,(R u37 Z1971 37),Z2840⟩,⟨⟨Z391,Z4020,Z391,Z391⟩,(R u96 Z1223 96),(R u108 (R u106 Z2251 106) 108),Z3198⟩,⟨⟨Z554,Z4108,Z554,Z554⟩,(R u85 Z1493 85),Z2418,Z3446⟩,⟨(R (R u16 Z798 16) u32 32),Z1774,Z2667,Z3762⟩⟩,⟨⟨⟨Z172,Z3941,Z172,Z172⟩,Z1076,Z2019,(R Z2881 u64 64)⟩,⟨⟨Z455,Z4038,Z455,Z455⟩,Z1322,(R u108 Z2274 108),(R Z3258 u123 123)⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,(R u96 Z1582 96),(R u108 Z2467 108),Z3524⟩,⟨Z926,Z1818,Z2688,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u101 Z1891 101),Z2765⟩,⟨⟨Z285,Z3965,Z285,Z285⟩,(R u21 Z1144 21),Z2057,(R u121 Z2941 121)⟩,⟨⟨Z502,Z4062,Z502,Z502⟩,(R Z1392 u123 123),Z2365,(R u96 Z3310 96)⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4156,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u96 (R (R Z1653 u80 80) u94 94) 96),Z2627,Z3653⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1014 u28 28),(R u101 Z1934 101),Z2804⟩,⟨⟨Z336,Z3993,Z336,Z336⟩,Z1201,Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z531,Z4095,Z531,Z531⟩,Z1435,Z2390,Z3341⟩,⟨(R Z774 u80 80),Z1750,Z2654,Z3719⟩⟩,⟨⟨⟨Z139,Z3928,Z139,Z139⟩,Z1039,(R u101 Z1987 101),Z2850⟩,⟨⟨(R Z403 u80 80),Z4025,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1227,(R u108 Z2257 108),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,Z1517,Z2425,Z3491⟩,⟨Z894,Z1797,Z2676,Z3787⟩⟩,⟨⟨⟨Z177,Z3947,Z177,Z177⟩,(R u21 Z1081 21),Z2028,Z2886⟩,⟨⟨Z470,Z4043,Z470,Z470⟩,(R Z1338 u122 122),(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨⟨Z648,Z4138,Z648,Z648⟩,(R u96 Z1586 96),Z2541,Z3547⟩,⟨(R Z930 u81 81),(R Z1843 u44 44),Z2692,Z3831⟩⟩⟩,⟨⟨⟨⟨Z35,Z3885,Z35,Z35⟩,Z980,(R u101 Z1896 101),Z2778⟩,⟨⟨Z289,Z3972,Z289,Z289⟩,(R u85 Z1158 85),(R u121 (R u106 Z2093 106) 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z506,Z4080,Z506,Z506⟩,Z1423,Z2369,Z3319⟩,⟨⟨(R Z722 u94 94),Z4160,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u96 (R Z1657 u80 80) 96),(R Z2641 u123 123),Z3660⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1018,(R u101 Z1938 101),Z2815⟩,⟨⟨Z346,Z4003,Z346,Z346⟩,Z1215,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z541,Z4099,Z541,Z541⟩,Z1440,Z2401,Z3417⟩,⟨(R u16 Z781 16),(R u106 Z1755 106),Z2658,Z3737⟩⟩,⟨⟨⟨Z154,Z3933,Z154,Z154⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z2855⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1268 121),(R u108 (R u106 Z2262 106) 108),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u16 Z566 16),Z4126,(R u16 Z566 16),(R u16 Z566 16)⟩,Z1553,Z2429,Z3510⟩,⟨Z903,Z1801,Z2680,Z3795⟩⟩,⟨⟨⟨Z181,Z3952,Z181,Z181⟩,(R u85 Z1105 85),Z2033,Z2893⟩,⟨⟨(R Z484 u42 42),Z4047,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1358,(R u101 Z2322 101),(R u96 Z3294 96)⟩,⟨⟨Z657,Z4143,Z657,Z657⟩,Z1591,Z2583,Z3572⟩,⟨Z936,(R u108 Z1852 108),Z2697,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z985 u81 81),Z1905,Z2793⟩,⟨⟨(R Z296 u69 69),Z3977,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z518,Z4086,Z518,Z518⟩,(R u96 Z1427 96),(R u106 Z2374 106),Z3325⟩,⟨⟨Z761,Z4164,Z761,Z761⟩,(R u37 (R u1 Z1672 1) 37),(R Z2646 u123 123),Z3666⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1026,Z1957,Z2832⟩,⟨⟨Z353,Z4013,Z353,Z353⟩,(R u96 Z1219 96),(R u108 Z2203 108),Z3158⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,(R (R Z1470 u25 25) u61 61),Z2414,Z3432⟩,⟨(R u16 Z788 16),Z1761,Z2663,Z3758⟩⟩,⟨⟨⟨Z158,Z3937,Z158,Z158⟩,(R u85 Z1066 85),Z2009,Z2865⟩,⟨⟨(R u65 Z441 65),Z4033,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1280 121),(R u108 Z2266 108),Z3241⟩,⟨⟨(R u108 Z600 108),Z4130,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1571,(R u16 Z2444 16),Z3517⟩,⟨Z922,Z1811,Z2684,Z3820⟩⟩,⟨⟨⟨Z186,Z3956,Z186,Z186⟩,(R u85 Z1112 85),Z2046,Z2903⟩,⟨⟨(R u106 Z492 106),Z4052,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1366 u28 28) u59 59),Z2333,(R u96 Z3300 96)⟩,⟨⟨(R u16 Z672 16),Z4147,(R u16 Z672 16),(R u16 Z672 16)⟩,Z1597,(R Z2591 u122 122),Z3579⟩,⟨Z945,(R u108 Z1858 108),(R u37 (R u21 Z2710 21) 37),Z3863⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
