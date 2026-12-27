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
private def s2722803 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16913031292) (lf 155653) (lf 155653)) (lf 16040468655) (lf 2040023) (lf 17249050849)) (node (lf 87420906365063) (lf 12416622761) (lf 17248821471) (lf 3490121)) (node (lf 118209782210711) (lf 17248493745) (lf 136904835670185) (lf 125353990062096)) (node (lf 1368103) (lf 13758931085) (lf 9445818464107210014896) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 16174686383) (lf 16846135515) (lf 3547567)) (node (lf 10134659219) (lf 2056379) (lf 1612349146718330950) (lf 3277149)) (node (lf 120407194837147) (lf 125907840311429) (lf 62129722466349) (lf 125354526933016)) (node (lf 819750800968704134) (lf 14966972559) (lf 1024053) (lf 15771959336))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 12550824083) (lf 15101305037) (lf 3227941)) (node (lf 10537312403) (lf 12148121757) (lf 66528037642343) (lf 3441009)) (node (lf 999903581552459918) (lf 1646665) (lf 69826438291535) (lf 117658213859356)) (node (lf 128105521160329) (lf 123709085573265) (lf 208915598770268) (lf 136351522422836))) (node (node (node (lf 110510650499205) (lf 139654083887216) (lf 110510650499205) (lf 110510650499205)) (lf 105015777091751) (lf 140202833862875) (lf 3522869)) (node (lf 47830836371475) (lf 12819226783) (lf 128108608659657) (lf 3391869)) (node (lf 24741763391493) (lf 1794253) (lf 1974385) (lf 117658348077086)) (node (lf 3288703013) (lf 14430134419) (lf 1153061709118554302) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 1843401) (lf 9482770506747171700960)) (node (lf 113811198713999) (lf 136901614280873) (lf 15504023779) (lf 3244363)) (node (lf 1253401) (lf 581699) (lf 893035) (lf 139647641436176)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 9445818463007429755056) (lf 16643981347))) (node (node (node (lf 7231862348606289805445) (lf 139652339056726) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030833321) (lf 1810525) (lf 3162391)) (node (lf 14161240211) (lf 16845856923) (lf 128108608413863) (lf 3490145)) (node (lf 1286173) (lf 47834058006599) (lf 132507057823917) (lf 131951596797976)) (node (lf 26940786663433) (lf 62127843434569) (lf 17249018089) (lf 139649252048936))) (node (node (node (lf 40134925950981) (lf 136354877866086) (lf 40134925950981) (lf 40134925950981)) (lf 12148170917) (lf 14832738461) (lf 3424553)) (node (lf 12147957909) (lf 1564735) (lf 66527500754985) (lf 3539313)) (node (lf 6509813789) (lf 12101532530700077023240) (lf 132507192058031) (lf 10469859356)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 16980484317) (lf 13087719478))) (node (node (lf 110512261177481) (lf 855785096552431766) (lf 140202833862815) (lf 3473719)) (node (lf 47832446984199) (lf 140200551866527) (lf 132506789404841) (lf 3441023)) (node (lf 99517413531813) (lf 1925327) (lf 13577312605488242360368) (lf 15771877406)) (node (lf 15906250925) (lf 120960373522580) (lf 141304359002361) (lf 15033983072)))) (node (node (node (node (lf 106662426886276) (lf 131954818023496) (lf 106662426886276) (lf 106662426886276)) (lf 1450033) (lf 1646745) (lf 3227907)) (node (lf 783713206245908614) (lf 16711622809) (lf 125909316706469) (lf 3359055)) (node (lf 1261021641035644936) (lf 1859779) (lf 1925347) (lf 92369177608216)) (node (lf 96218610196615) (lf 14027448519) (lf 1859795) (lf 100066832859176))) (node (node (node (lf 9597689991) (lf 131956428636256) (lf 9597689991) (lf 9597689991)) (lf 11879653521) (lf 53332555702301) (lf 3408153)) (node (lf 29138736029715) (lf 12550840477) (lf 1071984270166999206) (lf 3424615)) (node (lf 10537312397) (lf 127007486189767) (lf 130307497500845) (lf 86871887822876)) (node (lf 10920940892388331929608) (lf 62128917192781) (lf 17114833147) (lf 109963242962996))) (node (node (node (lf 40134926082057) (lf 16643981419) (lf 40134926082057) (lf 40134926082057)) (lf 828761849185206420) (lf 69825498701915) (lf 3195179)) (node (lf 1237015) (lf 69823216672799) (lf 66527500738601) (lf 3424633)) (node (lf 6509797401) (lf 13490512009) (lf 140203773452495) (lf 138548935098396)) (node (lf 10994736881380318609442) (lf 132506252353681) (lf 210015244632158) (lf 125356540198966))) (node (node (lf 86321394720901) (lf 101717107974297) (lf 140202699579551) (lf 3309887)) (node (lf 87421443301511) (lf 140200551768223) (lf 136905372803301) (lf 83572547584016)) (node (lf 125905424130181) (lf 1679437) (lf 132507192107217) (lf 139648580960286)) (node (lf 1417357) (lf 188022327394326) (lf 141304358969585) (lf 15436636262)))) (node (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 11879702697) (lf 1117015867253129368) (lf 3350935)) (node (lf 936845489248256136) (lf 172627486793754) (lf 1044961022799544484) (lf 3473751)) (node (lf 1269787) (lf 15369576645) (lf 62129722662989) (lf 13087473688)) (node (lf 127004935774343) (lf 14966972615) (lf 1024121) (lf 117659019165736))) (node (node (node (lf 13355835527) (lf 126459138850916) (lf 13355835527) (lf 13355835527)) (lf 12550840499) (lf 139103322218715) (lf 3277083)) (node (lf 29139004465157) (lf 2072757) (lf 1908841) (lf 3211631)) (node (lf 4228112407) (lf 118211393151111) (lf 1957999) (lf 100066027552796)) (node (lf 101716705222823) (lf 62128917192721) (lf 17114816699) (lf 126455917625396))) (node (node (node (lf 92919001325703) (lf 17046683755) (lf 92919001325703) (lf 92919001325703)) (lf 170428463505430) (lf 69825498701855) (lf 3375413)) (node (lf 47830836387863) (lf 17114325179) (lf 62129453998121) (lf 3539321)) (node (lf 303139) (lf 745549) (lf 9372026984762366017742) (lf 98966650126366)) (node (lf 1532079) (lf 1761491) (lf 141304358985951) (lf 136351656640566))) (node (node (lf 112711552868493) (lf 16711622839) (lf 9371950412022486253726) (lf 3375433)) (node (lf 118208171532435) (lf 12819308721) (lf 136904835899561) (lf 13087408144)) (node (lf 810742502202318980) (lf 14027432133) (lf 141303419347121) (lf 1597475)) (node (lf 3288719399) (lf 14430036119) (lf 141304224751857) (lf 16107724912))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 1761433) (lf 17249018097)) (node (lf 96216999387271) (lf 12416622745) (lf 141302345474257) (lf 3539273)) (node (lf 118209782145159) (lf 140750240546992) (lf 8855486620552901755048) (lf 15771762704)) (node (lf 30239724216359) (lf 15906611405) (lf 8892402629997261095088) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 131955757547606) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 14967070875) (lf 3383707)) (node (lf 10403111059) (lf 12819325083) (lf 1612349146718330918) (lf 3318163)) (node (lf 102815008776339) (lf 15369543813) (lf 110016824868412175078228012) (lf 126454038577176)) (node (lf 1035923583082487942) (lf 16040714383) (lf 827445) (lf 131952670539816))) (node (node (node (lf 40133852209159) (lf 139653278580836) (lf 40133852209159) (lf 40133852209159)) (lf 837769598330101906) (lf 16980386013) (lf 3211559)) (node (lf 12147925139) (lf 16980025517) (lf 62129454243913) (lf 3457393)) (node (lf 999903581552427150) (lf 12101532530700077023300) (lf 110621361574202983892762670) (lf 123155772080156)) (node (lf 6789194545579406164104) (lf 132505178595473) (lf 16980599021) (lf 138550545711156))) (node (node (node (lf 92919001325701) (lf 138555109113976) (lf 92919001325701) (lf 92919001325701)) (lf 855785096552530086) (lf 123710025195679) (lf 3359031)) (node (lf 47832446984211) (lf 17114325167) (lf 128108608659625) (lf 3416479)) (node (lf 29139809902597) (lf 1925325) (lf 62129856913489) (lf 123155906297886)) (node (lf 7315267629) (lf 1728709) (lf 1153061709118423230) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 2040033) (lf 3162371)) (node (lf 96217938911367) (lf 136901614280857) (lf 1053968771944571074) (lf 3260747)) (node (lf 1677910037) (lf 1614019) (lf 909419) (lf 85772107743256)) (node (lf 88859811084653856798556166) (lf 1695823) (lf 2056419) (lf 16912449571))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 11879686289) (lf 68725987057755) (lf 3211543)) (node (lf 7748434236364146507923) (lf 1532085) (lf 127008828350631) (lf 3514795)) (node (lf 1946378261) (lf 56630687899719) (lf 139104396091597) (lf 136349643374616)) (node (lf 26940786647049) (lf 62128917192783) (lf 17249018041) (lf 100067638165556))) (node (node (node (lf 22541666230281) (lf 138553901154406) (lf 22541666230281) (lf 22541666230281)) (lf 12416622757) (lf 16980353181) (lf 3457321)) (node (lf 12147990677) (lf 69823216705591) (lf 57731273269289) (lf 3252619)) (node (lf 6509813785) (lf 12101532530700077006856) (lf 140203907735759) (lf 15771861020)) (node (lf 8560118009301034123400) (lf 123709085556881) (lf 1153060609606910172) (lf 109963377180726))) (node (node (lf 7379382255801213173892) (lf 855784546461073558) (lf 122610245099679) (lf 3506487)) (node (lf 84022336846697872777953286) (lf 105015642808479) (lf 136904835915977) (lf 3473791)) (node (lf 125905692598437) (lf 1794243) (lf 13577312604388730732592) (lf 131951999451166)) (node (lf 1417381) (lf 1761367) (lf 141304359002353) (lf 15301640259)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 2039961) (lf 3252619)) (node (lf 792713258540826760) (lf 136901614182553) (lf 130307766132901) (lf 3359063)) (node (lf 10268893321) (lf 1613893) (lf 2056427) (lf 98966247473176)) (node (lf 127005338443943) (lf 14966989007) (lf 1859763) (lf 11274838056))) (node (node (node (lf 10134560903) (lf 136354475212896) (lf 10134560903) (lf 10134560903)) (lf 16174686377) (lf 68725987057693) (lf 3473689)) (node (lf 15944596496389) (lf 16980074677) (lf 1044962122311188646) (lf 3457383)) (node (lf 14832345229) (lf 113812943986823) (lf 8855504637150434525356) (lf 10469269532)) (node (lf 10920940892388331913224) (lf 62128917192777) (lf 16980599003) (lf 117659824472116))) (node (node (node (lf 84122371432583) (lf 16644923512) (lf 84122371432583) (lf 84122371432583)) (lf 1499191) (lf 69825498701911) (lf 3244331)) (node (lf 30238247673875) (lf 11732412989545260630046) (lf 57731139051561) (lf 3449251)) (node (lf 6509797393) (lf 128106595147913) (lf 140203773452463) (lf 139648446742556)) (node (lf 1433773) (lf 8855446076609906966728) (lf 210015244632126) (lf 126456051843126))) (node (node (lf 112709673787525) (lf 136901614297269) (lf 140202699514015) (lf 3178821)) (node (lf 100615985504407) (lf 1564857) (lf 132506789388489) (lf 85771570872336)) (node (lf 125906229502117) (lf 5436448837) (lf 141303419363561) (lf 11274616867)) (node (lf 1941677) (lf 1540282755446259734) (lf 17249067257) (lf 1597547)))) (node (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 1794139) (lf 3449251)) (node (lf 936845489248239752) (lf 1564859) (lf 1062975421309026468) (lf 3490135)) (node (lf 10404369013426501156891) (lf 125907571875973) (lf 62129722662957) (lf 109961363914776)) (node (lf 100617059360903) (lf 16040714439) (lf 991333) (lf 123156577386536))) (node (node (node (lf 11208417415) (lf 15772450916) (lf 11208417415) (lf 11208417415)) (lf 12148170899) (lf 16980353243) (lf 3178785)) (node (lf 99516071190675) (lf 1417373) (lf 62129454243941) (lf 3285391)) (node (lf 855771350710796430) (lf 127008023044231) (lf 69826572574823) (lf 10469531676)) (node (lf 128104984289445) (lf 132505178595529) (lf 16846119099) (lf 12080472116))) (node (node (node (lf 110512261111943) (lf 17047576702) (lf 110512261111943) (lf 110512261111943)) (lf 170427993604118) (lf 69825364451415) (lf 3391797)) (node (lf 30238247673863) (lf 12819292335) (lf 66527500509225) (lf 3187075)) (node (lf 319523) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 100066161770526)) (node (lf 1925295) (lf 1794259) (lf 141304358887615) (lf 138550679928886))) (node (node (lf 112711552966797) (lf 101717107875993) (lf 1843297) (lf 3408201)) (node (lf 118209782145171) (lf 17248542897) (lf 128108474212521) (lf 109960827043856)) (node (lf 1026919682631073957) (lf 15906513101) (lf 132507057660081) (lf 13422362659)) (node (lf 7449600047) (lf 999917328870719638) (lf 17249050873) (lf 16643981379))))) (node (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 11745419407) (lf 16711950551) (lf 17249018081)) (node (lf 96217938927759) (lf 16711622837) (lf 17248821457) (lf 3162443)) (node (lf 7896026202252887867526) (lf 1597507) (lf 9150666052579047833768) (lf 136349106503696)) (node (lf 30239321546759) (lf 14832738445) (lf 9445818464107209818288) (lf 1925155))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 16846119067) (lf 3391763)) (node (lf 14161207443) (lf 16845889723) (lf 1612345848116068390) (lf 3375457)) (node (lf 120407194820755) (lf 8412634141899923931268) (lf 139104396091621) (lf 10201423896)) (node (lf 1035927981531652230) (lf 8781650092566125265038) (lf 2039929) (lf 136350717116456))) (node (node (node (lf 22541666164741) (lf 15772467302) (lf 22541666164741) (lf 22541666164741)) (lf 1482805) (lf 139103322218701) (lf 3309863)) (node (lf 10537345173) (lf 16980025501) (lf 62129454243881) (lf 3482023)) (node (lf 8191210140077751713934) (lf 12101424440460528091144) (lf 140203907735783) (lf 125354795368476)) (node (lf 8560118009301034123428) (lf 132505178579145) (lf 141304224653533) (lf 139650057355316))) (node (node (node (lf 110512261111941) (lf 139654620758136) (lf 110512261111941) (lf 110512261111941)) (lf 855785096552530070) (lf 140202833862863) (lf 3408183)) (node (lf 47830836371463) (lf 17114325151) (lf 136905372803303) (lf 3359103)) (node (lf 55528894308389) (lf 1695939) (lf 13577312605488510992464) (lf 125354929586206)) (node (lf 1450157) (lf 1810629) (lf 1153061708313116862) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 1843353) (lf 3187075)) (node (lf 113810124955783) (lf 12416524441) (lf 1876069) (lf 3293515)) (node (lf 1677910025) (lf 1630403) (lf 1941739) (lf 86871619387416)) (node (lf 88859811120685952352403462) (lf 5302181903) (lf 2056403) (lf 17046683683))) (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 16174686381) (lf 53332555816989) (lf 3277079)) (node (lf 1220629) (lf 1532061) (lf 131407143297191) (lf 3539297)) (node (lf 6241361947) (lf 47833655336967) (lf 139104127590605) (lf 138548666662936)) (node (lf 10920940892388331929636) (lf 53331750395977) (lf 16712016057) (lf 12080144436))) (node (node (node (lf 40133852274697) (lf 139653412798566) (lf 40133852274697) (lf 40133852274697)) (lf 101716973625493) (lf 9298167940976811278492) (lf 3506473)) (node (lf 12147925125) (lf 69823216705567) (lf 62129454227529) (lf 3375481)) (node (lf 6509813777) (lf 13490512069) (lf 140203907735727) (lf 131951865233436)) (node (lf 8560118009301034107016) (lf 132505178579089) (lf 2089087) (lf 117659958689846))) (node (node (lf 7379454313395251101828) (lf 12416639157) (lf 140202699612319) (lf 3522871)) (node (lf 87421443301523) (lf 140200551833775) (lf 136904835915945) (lf 3506559)) (node (lf 99517145063557) (lf 1925339) (lf 132507192107241) (lf 136350046027806)) (node (lf 11611185293) (lf 188022797295686) (lf 141304359002337) (lf 15302418532)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 16711950537) (lf 3293443)) (node (lf 936828446616682632) (lf 9150418326558640242840) (lf 1062977070778040516) (lf 3408215)) (node (lf 12416393353) (lf 11953940561512599404548) (lf 1941613) (lf 100065759117336)) (node (lf 100616656707719) (lf 16040730831) (lf 1728691) (lf 13087604776))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 16174686353) (lf 12839492372788972978204) (lf 3490073)) (node (lf 29139004497941) (lf 1482925) (lf 1071984270166769830) (lf 3506535)) (node (lf 990878240020267148) (lf 127007083520135) (lf 9298240007368015970476) (lf 92369446043676)) (node (lf 101716168335525) (lf 53331750363153) (lf 16980598971) (lf 123157382692916))) (node (node (node (lf 92918464454791) (lf 16912449643) (lf 92918464454791) (lf 92918464454791)) (lf 34638307581975) (lf 53332690001951) (lf 3260715)) (node (lf 47830433718291) (lf 12819325111) (lf 66528037642313) (lf 3473785)) (node (lf 6509764625) (lf 14027399365) (lf 131407143362735) (lf 10603487262)) (node (lf 1532077) (lf 8265082710607389065360) (lf 210015244501054) (lf 15772074038))) (node (node (lf 95118293082253) (lf 12416639145) (lf 9371954918371161194702) (lf 3195205)) (node (lf 100615582834823) (lf 1564849) (lf 132506789388457) (lf 98965710602256)) (node (lf 125905692565637) (lf 6241755205) (lf 132507192074417) (lf 12080021539)) (node (lf 15906218125) (lf 1540282755446259734) (lf 17249067249) (lf 1925315)))) (node (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 132503030849705) (lf 6241869851) (lf 3482023)) (node (lf 1543675923) (lf 1532083) (lf 1062977070777794724) (lf 3539287)) (node (lf 87421711769747) (lf 15369609413) (lf 68727060930637) (lf 117657945423896)) (node (lf 127005875364007) (lf 13893165199) (lf 991285) (lf 125355600674856))) (node (node (node (lf 13355901063) (lf 131956697071716) (lf 13355901063) (lf 13355901063)) (lf 12550856883) (lf 14832853149) (lf 3211553)) (node (lf 10268876947) (lf 2072749) (lf 57731273498697) (lf 3375473)) (node (lf 999886538786652302) (lf 7896134315035445444742) (lf 69826572574799) (lf 13087506460)) (node (lf 101716168319113) (lf 114912858284177) (lf 9372081034554964132026) (lf 15772057652))) (node (node (node (lf 84122371432581) (lf 136355548954736) (lf 84122371432581) (lf 84122371432581)) (lf 1396149973036613654) (lf 69825364418639) (lf 3473717)) (node (lf 47830433718279) (lf 12819292319) (lf 132506789404901) (lf 3219847)) (node (lf 1351717) (lf 1695949) (lf 9372026984762365821102) (lf 13087522846)) (node (lf 1925307) (lf 1728659) (lf 141304358756543) (lf 139650191573046))) (node (node (lf 774704907479523460) (lf 136901614297257) (lf 1585320401457348688) (lf 3424585)) (node (lf 100615985488007) (lf 1515697) (lf 136905372803241) (lf 117657408552976)) (node (lf 1026915284316102788) (lf 14027432077) (lf 141303419314385) (lf 14362001443)) (node (lf 11879702695) (lf 1843415) (lf 141304224686305) (lf 16644595832))))) (node (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 16711868617) (lf 17248952545)) (node (lf 113810124972175) (lf 101716973658265) (lf 1153045214564942032) (lf 3195211)) (node (lf 7896026205551422750854) (lf 565315) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 56628540153895) (lf 15906480269) (lf 9445818464106941382832) (lf 16107044899))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 9224371956933029675162) (lf 3490067)) (node (lf 12013756563) (lf 12550824091) (lf 13208364209916567142438) (lf 3473761)) (node (lf 981886983818403986) (lf 1630279) (lf 132507057823949) (lf 15771828248)) (node (lf 1384489) (lf 1712209) (lf 25233924200) (lf 138549740404776))) (node (node (node (lf 40133852209157) (lf 131956831289446) (lf 40133852209157) (lf 40133852209157)) (lf 169328347742228) (lf 16980353229) (lf 3375401)) (node (lf 99516071190661) (lf 1135009372759752860) (lf 66527500755017) (lf 3506545)) (node (lf 2080612377) (lf 12101532526851584983048) (lf 132507192058063) (lf 126454307012636)) (node (lf 8560081976655523119240) (lf 114912724066449) (lf 17249050861) (lf 12214362166))) (node (node (node (lf 92919001391241) (lf 139654889193596) (lf 92919001391241) (lf 92919001391241)) (lf 828762948696850582) (lf 123710025097375) (lf 3424567)) (node (lf 47832447049751) (lf 140200551866551) (lf 132506789404873) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 13577312605488510992432) (lf 126454441230366)) (node (lf 11879686285) (lf 1810581) (lf 1148555359906676926) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 15772221512) (lf 1597587) (lf 1597587)) (lf 8781505959783715618958) (lf 2040009) (lf 3195139)) (node (lf 113811198828687) (lf 16711622825) (lf 128108474425509) (lf 3342667)) (node (lf 1677893641) (lf 1728707) (lf 1958123) (lf 10200834072)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 2056371) (lf 98967321215016))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 132503030833297) (lf 68725987057741) (lf 3375385)) (node (lf 15944596496403) (lf 2072763) (lf 1071984270166999238) (lf 3359079)) (node (lf 6241361941) (lf 98531217785703672605851654) (lf 139104127590573) (lf 139648178307096)) (node (lf 10920940888539839889416) (lf 62127843418185) (lf 140754200363192) (lf 13087703092))) (node (node (node (lf 40134926016521) (lf 16108052592) (lf 40134926016521) (lf 40134926016521)) (lf 12148056213) (lf 1826911) (lf 3522857)) (node (lf 6641530511650192507012) (lf 69823216672815) (lf 66527500738633) (lf 3408249)) (node (lf 1946361873) (lf 110514274869385) (lf 132507191861423) (lf 136349911810076)) (node (lf 385069) (lf 132505178546321) (lf 69826438225983) (lf 123157516910646))) (node (node (lf 7379454317793297612932) (lf 101717107974313) (lf 122609976598687) (lf 3391803)) (node (lf 100615582834835) (lf 140200551833759) (lf 128108608430249) (lf 3539327)) (node (lf 125906229469349) (lf 1053962173398220994) (lf 141303419363565) (lf 138549069316126)) (node (lf 15906218149) (lf 188022797295638) (lf 17249067261) (lf 15435874371)))) (node (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 62125695639569) (lf 16711950489) (lf 3326211)) (node (lf 936845489248256140) (lf 1531963) (lf 1062977070778040484) (lf 3424599)) (node (lf 828746454143238280) (lf 125907840344261) (lf 68727060930661) (lf 10201096216)) (node (lf 127005875314855) (lf 14027448463) (lf 137454121795762) (lf 109962437656616))) (node (node (node (lf 13355786375) (lf 139653010145376) (lf 13355786375) (lf 13355786375)) (lf 12282405043) (lf 15101305051) (lf 3522841)) (node (lf 29138736029701) (lf 1482909) (lf 1071983720075411622) (lf 3309933)) (node (lf 1302559) (lf 127008023109831) (lf 9298226494919463764140) (lf 98966515908636)) (node (lf 92919941079177) (lf 62127843385361) (lf 17114816731) (lf 125356405981236))) (node (node (node (lf 110510650499207) (lf 16913358972) (lf 110510650499207) (lf 110510650499207)) (lf 170428463505446) (lf 69825498701903) (lf 3309867)) (node (lf 30238650343447) (lf 12819325087) (lf 66528037642281) (lf 3506553)) (node (lf 1297053187236364304) (lf 8560226109437932765320) (lf 140203773255855) (lf 92369580261406)) (node (lf 1925293) (lf 8855378520966094717072) (lf 1720444884026638398) (lf 131953610063926))) (node (node (lf 112710479126669) (lf 12416639129) (lf 8265145767599913156766) (lf 3227975)) (node (lf 100615985488019) (lf 2105535) (lf 136904835899593) (lf 100065222246416)) (node (lf 125906229436549) (lf 7315628109) (lf 141303419347177) (lf 12214255651)) (node (lf 1433647) (lf 14967038151) (lf 17249067233) (lf 16107044931)))) (node (node (node (node (lf 10000375941) (lf 14362173526) (lf 10000375941) (lf 10000375941)) (lf 11879702673) (lf 1558297154291458074) (lf 3514795)) (node (lf 1234000593027235859) (lf 1532059) (lf 1892455) (lf 3440987)) (node (lf 102815008792731) (lf 13758931077) (lf 68727060930605) (lf 123155503644696)) (node (lf 127005875298439) (lf 16040845519) (lf 1024101) (lf 126455112319016))) (node (node (node (lf 13356032135) (lf 136354743648356) (lf 13356032135) (lf 13356032135)) (lf 12282388627) (lf 139103053766813) (lf 3178789)) (node (lf 99516339626131) (lf 2072733) (lf 57731273498665) (lf 3408241)) (node (lf 999903581552459926) (lf 8486466157489704943750) (lf 69826572574767) (lf 109961632350236)) (node (lf 128105521160357) (lf 132506252353743) (lf 2072701) (lf 131953475846196))) (node (node (node (lf 92918464454789) (lf 138554572243056) (lf 92918464454789) (lf 92918464454789)) (lf 101717107957911) (lf 69825364418591) (lf 3506485)) (node (lf 47832447000599) (lf 17114325175) (lf 136904835916005) (lf 3375485)) (node (lf 29140078370853) (lf 1679555) (lf 9372022478413690945710) (lf 109961766567966)) (node (lf 128655344124076) (lf 14698602707) (lf 1153061709118554334) (lf 13422362691))) (node (node (lf 918828892453707908) (lf 136901614297241) (lf 15101321425) (lf 3457353)) (node (lf 118208171532423) (lf 2105521) (lf 132506789159081) (lf 123154966773776)) (node (lf 1026919682631049348) (lf 15906480325) (lf 9445818464107210014928) (lf 15033172003)) (node (lf 12819243183) (lf 1761481) (lf 17249050865) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x992434c32b07d9 0xb442ea486b846e 0xb6417181de90db 0x21be22a83f285b3) (w 0x1292438c6e70d25 0x187634c861d0d66 0xcac265818707e6 0x21d6373866290e7)) (q (w 0x1b8243bc45910d9 0x60c12b46e18dc6 0x59c0e88879859e 0x1834309863f0ca6) (w 0x18fe001860b0c22 0x174a43dc5930961 0x1ba42ea487d8a76 0x96243fc6970c36))) (q (q (w 0x16c42e5488181ce 0x221637386e49107 0x49a443c6e10d7d 0x21ba444c23f047a) (w 0x17a4441486f81b2 0x1f043e187c51117 0x1f0c29287b6911b 0x181441a488f8f7e)) (q (w 0xb840ef48918bf6 0x103c3d8489385ae 0x204a44bc7c1112b 0x1c6a44cc4130822) (w 0x2264395889b881e 0x227e20887b0913b 0x22862f985fb10cd 0x228e148828d0f49)))) (q (q (q (w 0x1e92452c6e70d49 0x2192145c2870516 0x229e45088630bde 0x22a635986c50d31) (w 0x1a4a455c2ef04c9 0x65c25948a5914a 0x1aa635586a8915b 0x228c388828f0e55)) (q (w 0x22c630f86ec915f 0xa2c3c782930f81 0x18ae31580ea8517 0x1cda459c16903bd) (w 0x8940ef48b58192 0x22e637386bc916f 0x1a3245dc0c90f81 0x7441ad86570d46))) (q (q (w 0x22fe2a681de917b 0xfb2460c0c30021 0xb94181438d871a 0x31606288b49187) (w 0x4232dc6e30cb5 0x65c25a47fd8ffa 0x23160c78268916b 0x1c82173c2e703bd)) (q (w 0xa242d748c78a2e 0x1b4636986d09193 0x742465c6e70d5d 0x22e437246578cae) (w 0x23360cc81ca9173 0x233e311869307dd 0x202a3aec75d0021 0x198c12d48d18b3e))))) (q (q (q (q (w 0x168c40548d38c46 0x230606688c09017 0x11d246ac5a10e59 0x4ec1cc88d78846) (w 0x188434e48d98286 0x126246dc66d07ea 0x168c39048dd8632 0x238604c86f091bf)) (q (w 0x1ba4471c6d30d2d 0xfb2473c3ed11cb 0x23ae31188e98d26 0x177a476c6d30cf9) (w 0x1b4c33348ef8b62 0x199e2ea82570dd2 0xd24020804f11c1 0x39c38648e18cf2))) (q (q (w 0x198c12d80d10286 0xecc26c88e10c46 0x80c0fe85870e52 0x69c13c81a10e2a) (w 0x6042d285ab115e 0x3440a1870c91e3 0x1a4c37283f310ee 0x1c5426c88e10c46)) (q (w 0x7f40c9819d0e22 0x23ce1d984530406 0xd24115804f0de1 0x23ac47ac67911c2) (w 0xc9c132823d03be 0x231a475c4530e4e 0x14d4189856b092a 0x238447a83430422)))) (q (q (q (w 0x158439386790d7a 0x231e26c872d0766 0x175406882c911d5 0x188c34986e507e6) (w 0x69c26c81a1118e 0xecc229803f064e 0x238622988e8918f 0x1834339859f0629)) (q (w 0x10bc215835b0d0a 0xd241a1847d002a 0x238431186790d4a 0xecc22987170e4a) (w 0x12640f7853491c3 0x7bc0e648e9892a 0x77a475c53503d2 0x23ac24b816b055a))) (q (q (w 0x10cc38583450082 0xecc33c86a508fa 0x158447483130e5a 0x16f42cb48eb8e4e) (w 0x1c340a280a70246 0x175443b80d10592 0x188c34986e507e6 0xf8c191801111d6)) (q (w 0x2384266872111d2 0x231c38881970e2a 0x1c9c2fd872d11e6 0x16bc1c5836706ba) (w 0xe741c8839911e2 0x103c38d830d067a 0xc9c01f84ad0956 0x1c7422985cd0952)))))) (q (q (q (q (q (w 0x77a091c5610802 0x940bc42c38586 0x1b0436986488717 0xace15982c2899b) (w 0x16bc09186030e51 0xe741c8839911e2 0x100438e830d067a 0xfc256840f0e36)) (q (w 0x942091c4a9064e 0xc8c47442c39166 0x1b9611b82508c93 0x16bc09185f30e5d) (w 0xe741c8839911e2 0x1c6c200871d067a 0xfc193830d081e 0xfb2091c4ad0952))) (q (q (w 0x17c0e648b388a6 0x48421f8426918f 0x238611c81de887f 0x125a475c52d0929) (w 0x186430b48f18a5a 0x186611d80aa8c2f 0x116437686a908f9 0x1aac34d48f390ee)) (q (w 0x41247bc66b11eb 0x8f40ef48f98146 0x1164168866691f7 0x1dac43788228ccf) (w 0xfde1fb85e491fb 0x68414485a10f65 0xe642f2820304c2 0x10042d7840f067a)))) (q (q (q (w 0x179247fc03f061a 0xc3419e839905ca 0x103c47f83eb007e 0x11da480c4a9095a) (w 0x17942f083990b6e 0x241614781a09207 0x16bc481820304c2 0x11ec47f83eb1202)) (q (w 0x23fe25684a9007e 0x6e60fe81b90341 0x2412480c5b903bd 0x5943d9490384f2) (w 0x57424b82851036 0x1a0430f864d035e 0x14426c83b30692 0x161c3cc88230a6a))) (q (q (w 0x240c0e981fd0326 0xcf4403835d0722 0xc9c1868821081e 0x12ac256803f0302) (w 0x1d6a481c4a90b7e 0xfcc06880df11b2 0x19e4311869310de 0xecc02884d90692)) (q (w 0x96a482c47b064e 0x37c1f988f791ee 0x242620787ca920f 0x114c4838791120a) (w 0x1884341490b864e 0x14426c866d0692 0x37c40b825b0766 0x242c3d487dd081e))))) (q (q (q (q (w 0x114c482490b864e 0x1f5c2298906920b 0xcf41c8858710c2 0x80c0fe890b081e) (w 0xc3413c81a1040a 0x243601f8181064e 0x1a02487c40f0679 0x12b448649118d56)) (q (w 0x240e14789030952 0x240a31bc6210c6d 0x23fe47f81230802 0x240e18182bb1125) (w 0x23fe25488ff0b5d 0x184630986110005 0x14da1eac3d50afd 0x184e2c0858706f6))) (q (q (w 0x243602884d3068d 0x244e0ce88fb04c9 0x19b2327c6210c9d 0x64c0ef466d8c42) (w 0x145c30187be922b 0x13641a449178f6e 0x246e02889198766 0x1b92310c6210cc1)) (q (w 0x194c0e8466184e6 0x247602883468ca7 0x24641a384d31079 0x1a241ad483d80a2) (w 0x247e15581de8d13 0x24863e586670ebd 0xac616082b103bd 0x144c2c782a10585)))) (q (q (q (w 0xb0e36286c28583 0x16dc2368121084d 0x1b0e14785ae884f 0x1b1433f49238bf6) (w 0x90a493c633124b 0x9cc43540a7814e 0x24ae29784969253 0x18fa496c0d704b9)) (q (w 0x182c001492f82c6 0x594497460b8c1a 0x192e362864a8c1b 0x1a6e34d88b10ba1) (w 0x37c458c8f707e1 0x24062898900925f 0xac2498c46d0bcd 0x16c42f04933833a))) (q (q (w 0x20a44378770926b 0x24e613c87cc926f 0x243e200830d121d 0x161c20783910679) (w 0x114c430493b861a 0xcf41cc890711de 0xc9c186840f0fae 0x208a483c3eb1276)) (q (w 0x1832483c9071276 0x34c06d82cb042a 0x96c12b81b1035e 0x188c30f86630c9a) (w 0x136448c86790d02 0x1ecc403882900a2 0x1df440f87990f9a 0x103c483890b0fc6))))))) (q (q (q (q (q (q (w 0x80c49a83270802 0x9e40dc81a1040a 0x6042d78923050a 0x48c25684a9007e) (w 0x18362d187d08373 0x203a30fc4011051 0x17ec0dc464d881e 0xfa400e80108373)) (q (w 0x9440e685950476 0x1a06460816903ca 0x165c0b683dd0021 0x1a0447088c104a2) (w 0xd9c1b482b1089a 0x1004207833d06ba 0x12a40c982890582 0xc3401f88c10956))) (q (q (w 0x24cc0a887348583 0x1a063d0803f0342 0x440bb859f0f39 0x2386186859707ba) (w 0x2384483c5f30b79 0x1e9c18688c104a2 0x50c3ab48e18f42 0x1a5c30d86e910ee)) (q (w 0x4143d4845307e6 0x23842c7823b0bce 0xe641ce8367064e 0x1e4406f830d067a) (w 0x764101819d0f32 0x12ac25684010d02 0x23fc207803f0246 0x6e423d82c10f4e)))) (q (q (q (w 0xb043d388ff0b56 0x12622d5c47b0372 0x248440b461b8646 0x199c48287608d03) (w 0x188c349893711fa 0xc9c340883d0cf2 0x217c48288a08ccf 0x199a340c827102a)) (q (w 0x49c0a083e90626 0x14dc2c182b7089a 0x8ec2f380110c36 0x11ec128858f0b2a) (w 0xe441b3835d1182 0x199e186833d0732 0x22cc43f82d10ed5 0x1a5e1938453120a))) (q (q (w 0x1d841d9843311e5 0x1a5e34b88230e82 0x234434b81510ea5 0xadc09381410d02) (w 0x440bb85370b06 0xd742cb85e707ba 0xcf41cc839106ce 0x199c12485af061a)) (q (w 0x7f40ce840f050a 0x7640ed82050406 0x48c0dc85ab03a6 0xfc25484ad0956) (w 0xa142d789070302 0xd9c0ec81b90952 0x76c207830d067a 0x24143ee44ab807e))))) (q (q (q (q (w 0x1f5a29bc7cd0be6 0x1f2c47f85370c06 0x6e409184ab0fb6 0x67410182050b56) (w 0x247a255c401081e 0x1004207833d06d2 0x12ac0d0866103d6 0x11ec18688c10582)) (q (w 0x1f6a160c1b9007e 0x14de0dc84ab8b42 0x1684200892f104d 0x6e40918181064e) (w 0xb740a145378a6e 0x21bc1f9876f01a2 0x246c33c86230d26 0x2054229839d0732))) (q (q (w 0x10042078827067a 0x22843d3860310be 0xfc193830d0b42 0x14dc0cb81b90246) (w 0x16ae2d188408b07 0x165a311c0d10285 0x2aa333c3dd047e 0xf7411f80c1023a)) (q (w 0x3440a187588d03 0x17541f9886f0592 0x1b4c36286e90d32 0x114c48d867d0cfe) (w 0x17cc30187c50f7e 0x160c3d987b10f1e 0xe641608123064e 0x160e1988337073a)))) (q (q (q (w 0x1d640a088f90285 0xfcc43f814b0592 0x37c2f987c508a6 0x65c29b87b30f56) (w 0x48c01f83270b06 0xcdc1ce83990582 0x60449787da8583 0x23fc2d78279104e)) (q (w 0x12a419383370582 0xfc48781b90246 0x6e62cf87b68247 0x45a091c4130245) (w 0x1b9c32342c181a2 0xd2229bc663066f 0xa9c2cb45838082 0x229423e42a98552))) (q (q (w 0x34402081168cc7 0x1a4e06883f08cff 0x50c0a080ed024d 0x1d5e15a891e8d2f) (w 0x84c2e888b90acd 0xe64487476b8a7e 0x68410185e5107b 0x16843da486f807e)) (q (w 0x102c41a48a58816 0x16c4452c8a511a3 0x238441e85de91c3 0x48c43788c9007e) (w 0x20d241ec4a9095a 0xcf420a87b50b42 0x24d41fb85e50732 0xc3441e826104e6)))))) (q (q (q (q (q (w 0x16bc09184ad007e 0x102c41b42618952 0x986091826107ef 0x219a41ec2730b5d) (w 0xdfc24b486f8b42 0x17cc09183f69193 0x1440d8426184c2 0x87c3ab48e189b2)) (q (w 0xedc1a448f38606 0x23f6042809891f3 0x15a247fc53b0ba1 0x12ca482c5d11172) (w 0x49a483c4df0912 0x12c37d490b87b6 0x215c3ab490f80a2 0xaec0ef491f8572))) (q (q (w 0x1b7433a4921855a 0x248e1cd855c8ceb 0x12c2460c30d1181 0x1b4c360492f8912) (w 0x128c35885670d83 0x21b22b3c53b0a2e 0x88418146b188be 0xc0c16d89208da7)) (q (w 0x21b4110892090db 0x24de06482509267 0x1aca49dc69907d9 0xcdc35746b38d8a) (w 0x19f6360867c866f 0x224c357c1fd0605 0x83a360c2b50eae 0x224c10f86c5810a)))) (q (q (q (w 0x1b0615a87570d82 0x24f60c083270965 0x1b3249fc19d04c5 0x250e1f7894190e2) (w 0x12ca4a2c2df04c5 0x122425b4947806e 0x252e17f88fc9293 0xd2a4a6c58b0bc1)) (q (w 0x164c128494f8626 0x185e30b800292a3 0x254e24484dd0965 0x1d5a4aac04f0695) (w 0x1abc13149578442 0xb6c3ab46af85b6 0xcac25349598606 0x2576042814292b7))) (q (q (w 0xb9a4afc0810131 0x5dc12842e785da 0x2586103826285db 0x8dc435820304cd) (w 0x15a433e834892c7 0x94233ec3b70a76 0x8140a1496583d6 0x9a24b3c2eb04d2)) (q (w 0xb9c435496983fa 0x25b619584a492d7 0x1ca2472c8e507dd 0x21aa4b7c6f1042e) (w 0x24042f0486b85be 0x25ce449830292e3 0x77a4bac03b04c5 0x1d624bbc2bd055e))))) (q (q (q (q (w 0x764163497988be 0x80449a42c783a6 0x1224257497b92ee 0xb6c4b4830292fb) (w 0x25fe16e826892d3 0x17942f1854d1201 0x136c26b88109303 0x255e4ab89589307)) (q (w 0x172c4acc58b0935 0x77c17485e2930b 0x8ec08349879202 0x144c2de4107846e) (w 0x157e287855e8b7b 0xcfa2acc50f0ab1 0x143c2ad433f861a 0x122e188848a8ab7))) (q (q (w 0xc9219ec30d0679 0x143c2ae43258616 0x14ce28685328abb 0x29a29ac50d0a69) (w 0x9b443540a7854e 0x21ae2878922854f 0x632291c5090a45 0x56c0c5418d82b6)) (q (w 0xc5618383148317 0x150a197c309065d 0x5640b345438a16 0x248e25e896c82cf) (w 0xe322b3c4bb0acd 0xbfc4bd438d88ba 0x19f6261867c92f7 0xa31fc1590c7d)))) (q (q (q (w 0x183c00146158c2a 0x183e312809e8007 0x74204fc627013d 0x19540e846258ca2) (w 0xa66337829883a3 0xd6a313c68506b5 0x1a2c1ad46518d0e 0x19be346835a8cab)) (q (w 0xe3a1adc68f06b5 0x1a7c20f438f8d22 0xe3e373838e883f 0xa62307c6e30c1d) (w 0x1aac31a42998dc6 0x27e355809e8c6b 0x189a314c6db0c51 0x1b7400146278db6))) (q (q (w 0x189636e86248007 0x1902328c6dd0ca1 0x1b2c33b46418d96 0x74635d81d08cef) (w 0x185232ac6bb0ca9 0x1a8c33746158d46 0x1a163fa80108cdf 0x421b2c3650021)) (q (w 0xc2c008430f861e 0x1a1e3bc80108617 0x42345c7f30021 0xc340084305860a) (w 0xc461888010861b 0x421afc35f0021 0x1e54008436b86d6 0x1a3e3f680108d1b)))))))) (q (q (q (q (q (q (q (w 0x42348c7e10021 0x2014008469f9002 0x1aae3fc80108d47 0x4235dc7e50021) (w 0x1fc400846cb8f92 0x1b7638c80108db7 0x42371c7e90021 0x1be400846e78f5e)) (q (w 0x4639e80108df3 0xdba007c00f06dd 0x341b740098012 0xdbe4898268801b) (w 0x5f238cc2f512f5 0x1cf612889650036 0x24006800f0ff9 0x3bc3fe477990a6))) (q (q (w 0x19b412c479581ea 0xb4435887af8dde 0x7cc29946b181ce 0x1f2616888808a67) (w 0x1f860b7823b04a1 0x1ee23f2c2e704c9 0x9423f4c7b10656 0x14cc2e547ed82da)) (q (w 0x1fc62cd88408a67 0x16743db47f38b32 0x13342b547f58b36 0x85c02583b90366) (w 0x1c641718302899b 0xb6c181471992ee 0x20064bb821f0ff3 0x24a402c31307d1)))) (q (q (q (w 0xd2a440c1ff0412 0x16c42f149138766 0x8ac10f81de92f7 0x262e06986109313) (w 0x263629d81870945 0x10fa4c7c4510ba9 0xf7e2d9846b07be 0x8ec1f080f90155)) (q (w 0x1c12055c0bf023a 0x148a05fc8531312 0x99207cc66f0d6e 0x192c36a43e185ba) (w 0x1f74172875a887f 0xb7416f87708a47 0xb944bd45238a46 0x11c62f784710d6f))) (q (q (w 0x210a1c0c38100fd 0x14ec25149918b36 0x26560c384a49327 0x96a4cbc53d0ba1) (w 0x343514999830a 0x26a4cdc85b0012 0x25ea4cec07100c2 0x15c4af499f8bde)) (q (w 0x1d603a80929343 0x17524d1c26d04c9 0x36c4c542cd859a 0x1ade2f786b69317) (w 0x17524d2c0d704b1 0xae43f949a7910a 0x26744d087fc9353 0x26862cf883e933b))))) (q (q (q (q (w 0x26ae15c89a910c6 0x2432362c2eb0d89 0x1a7a486c309060e 0x1d424d6c10301f6) (w 0x6ba4d7c2b9056e 0x142c2e849b180a2 0x192c36a85a69367 0xf641f449b5835e)) (q (w 0x26e60288348936f 0xc2a4d1c2371345 0x3434749bb804e 0x1a7a4dec009001e) (w 0x244436b49bf819a 0xf6406583e89383 0x35e06b825a9387 0x271604383c3012d))) (q (q (w 0x271e2a4819d0961 0x3c004800d0d75 0x6040d749c99042 0x88416c89709397) (w 0x1de24b8c5f5045a 0x61c0d749cd888e 0x274629c85d0939f 0x26a40a882b70e9d)) (q (w 0x95a4e9c4011353 0x3c4cd49d58cda 0xe441e9499b90b6 0x23cc105875693af) (w 0x8840ef46c18d82 0x177c42d422d845a 0x9424ecc50f0a26 0x167c34749db8b1e)))) (q (q (q (w 0x12bc10381a093bb 0x144424549df8966 0x17662ec85968917 0x16f24f0c20b0ab5) (w 0x167c41349e38842 0x111c44149e59036 0x167c40d49e78a56 0x1b0437e49e993a6)) (q (w 0x27b629b81ae93d7 0x52c0aa89eb0ec1 0x27be1ca855c93d7 0x209c2fd882113d5) (w 0x26a44e9828513d2 0x262c0c4825a9353 0x62632b86530c2a 0xc2418383430fbd))) (q (q (w 0x26400c809693a7 0x27ae0c7826293d3 0x173425782610961 0x26400c807e84c3) (w 0x3441344019812e 0x27ce2fe85ca93e3 0x1fe24fac5250b95 0x27de1578977045a)) (q (w 0x19f24fcc54512e1 0xd44a3467d8656 0x24d42a68976928f 0x1c662f7871893f7) (w 0x27da4fec5ef1269 0x113c23e49f78bfe 0x28064a8849893ff 0x5f6128896502f9)))))) (q (q (q (q (q (w 0x1e3a501c3db07d1 0x5cc24b4a058b3a 0x13543d14a078a52 0x282e27285ae9413) (w 0x283625781230961 0x16ba507c489092d 0x122424a4a1189e2 0x285628a8a1389be)) (q (w 0x241a4b0c20b12c1 0x25d44944a17833e 0x17e45084929846e 0x2866200879892eb) (w 0x240a50dc03b0345 0x283250ec2ad1312 0x16ba50fc4df0912 0x37430b4a2189be))) (q (q (w 0x3761ad83ef01aa 0x14f4194838d071d 0x22a4250438d90e2 0x22e42b2438f87e6) (w 0x178c4b089009173 0x24a511c2e70bca 0x17cc2f14a258042 0x28a643883f0944f)) (q (w 0xfc2515c6790691 0x12242cb4a2d81be 0x28c62cf87ea945f 0x13f43f789950f25) (w 0xd0c1d987f709ca 0x249418383090972 0x14e450f4a338d66 0x28de2098716946b)))) (q (q (q (w 0x50a51cc54d0bc9 0x169a51dc5e5041a 0x121a4a0ca2d1282 0xcc42574a3d87a2) (w 0xd160208344947f 0x49a520c4650bc9 0xd1a521c29f056e 0xc1e183830909b6)) (q (w 0x2652522c1ef02f1 0x27042d34a478612 0xc1e02884db060e 0x27062a584730bc9) (w 0x1c5a524c4010fc5 0x25ea525c29102a2 0x104c3fd4a4d8bd2 0x1fbc5238792949f))) (q (q (w 0x291e2658a4694a3 0x1ffa529c40b0ff5 0x37c1fa4a319462 0x269616889a487eb) (w 0x295635a88f51459 0x24ea52bc53102f1 0xc2427587df1466 0x292c15f873a9277)) (q (w 0xa143d685a10ffe 0x1f9c229893b0b5e 0x125a39dc7e30816 0x27842f1424b8496) (w 0xc6424a493b8bbe 0x292e1848a2c93c3 0x114c47f4a37946e 0x296e1d989d294b3))))) (q (q (q (q (w 0x49a19cc33907f5 0x169a212c5b5084a 0x11a42434a5d8d9a 0x1ffc15c87ac94bf) (w 0x298e2cc8a618b3a 0x14d2532c3dd061d 0x122424c41f583ea 0xe4c1ca85e494cf)) (q (w 0x39c46d87c894d3 0x236e0f985348f93 0x296a529ca6314a5 0x12e452987e70682) (w 0x13ac5284a5b924a 0x1acc52d87df0a02 0x1f8a280c4b90f8e 0x1a643e38401146e))) (q (q (w 0x28da280c6c30a02 0x13644e9867910e2 0x1e4c20787df0766 0x294c3f387c70a02) (w 0x287c51845019492 0x29642e887ef0a72 0xc241f688f50dda 0x200c52987e708a6)) (q (w 0x292428085fb0be6 0x1a6451985ae8a03 0x14043fb86031496 0x294c3f3840f0fbe) (w 0xa3c20987170f8e 0x151439d88028d87 0x24343f787eb143e 0x1acc3618793148e)))) (q (q (q (w 0x180c5258699124a 0x14043fb87c707d6 0x103c3ef84130e2e 0x16ba280ca530fce) (w 0x140452446c3850a 0x140453087fa8a03 0x140628087fb0b32 0x160239dc5990ff5)) (q (w 0xe6c2ef47938a9e 0x29a42c243998732 0x126452284948bbf 0x65c0e447c78b22) (w 0x14942f585ca8fbf 0x17e42d747e78b62 0x1fbe16f82688fd7 0x17b622185ed1105))) (q (q (w 0x1cea3fbc19704cd 0x1cee5278a610826 0x1a4a401c4e50fd5 0x2ec128469390e2) (w 0x5bc37240bb82de 0xc1c38b46e584de 0x8042ae43078e76 0x22de10c88b6921b)) (q (w 0x28c616582cf1179 0x7ac519c02702f1 0x125c522c495146f 0x1494523c5cb0b16) (w 0x12244564a498bf2 0x43608683489497 0x1b72527c4d50b4d 0x1c9c004800d001e))))))) (q (q (q (q (q (q (w 0x49e151812694a3 0xa8e26384d5108d 0x21d4529c0df04b1 0x49e093813c94b3) (w 0x292a09ec5310935 0x26640b34a4b89c6 0x194c30a864101d2 0x114c1f741678cae)) (q (w 0x296e352847c8c83 0x1e02530c5a10ee9 0x22a41f94a638b3e 0x98a535c32b1246) (w 0x102c3bf4a6d832e 0x284066868694df 0x238419b84a294e3 0x29ce27b8a62866f))) (q (q (w 0x29d63c184df14c5 0x298e15c8a630f15 0x1a1c07b81470ea9 0x1ccc01d8a6302ee) (w 0xec5388661056e 0x1d540a58a6e8cc3 0x8dc330826305ba 0xb6c4f5466184e6)) (q (w 0x258c3c287568d0f 0x1df2330c66104e6 0x104c38747558802 0x25b2330c6610f0b) (w 0x25b653a896382b6 0x5660ac815b1361 0x1e223f6c0cd0fd9 0x198633089b18b32)))) (q (q (q (w 0x198633082b90f15 0x1fb613782370fd9 0x24ba4f5c44f07dd 0x114c2e8492f833a) (w 0x19a435984a294df 0x29d62ca825094e3 0x96a53bc87514b9 0x13e42d74a7981be)) (q (w 0x29f653b825a94f7 0x29fe29c844f0bc9 0x1e2a540c5f10b5d 0x25b2539c2b914e6) (w 0x25b625c86690d66 0x1e1612d80df0f09 0x1df4330877702b6 0xae43c5896d0802))) (q (q (w 0x29cc3bd84010efa 0x29ce0ad8a7892db 0x56c377866d0f09 0x10043be86610eee) (w 0x19862f986c282b7 0x25b453787858f1a 0x1df4205877f02b6 0x14ec3c2415b8802)) (q (w 0x298a3bec15b12da 0x14e43be8783143e 0x56e205877f02b6 0x1e1c3bec6030b5d) (w 0x56e4b6828502b6 0x1b4a21fc43f035d 0x1b4e15a875705b2 0xae43c5815b1361))))) (q (q (q (q (w 0xcf23bfca6102b7 0x1e3625887858736 0xfa24b6c059022d 0xcd425949b18632) (w 0x298e469864694c3 0x12523c4c59d0f11 0x15141304a7986f6 0x2a1611e82629507)) (q (w 0x2d4524844b0e65 0x134c08887870f02 0x1dec0ac805109b2 0x19ac3258635081e) (w 0x1dcc53980df0cd2 0xa4414787770e1e 0x1e2c0ad877504f2 0x1e2c2fd85af0efe))) (q (q (w 0xf9450944d38efe 0x1dde2d187808e67 0x134c0ad877509f2 0x1e0c26f87768eff) (w 0x56432388cb12c6 0x1dfc3b9840f0ef6 0x134c25c815b0eea 0x23f20acc4130e1e)) (q (w 0x5643c444d38436 0x27f20acc15b0eea 0x3441f7470f85be 0x2a0a3b9c45304d2) (w 0x5643aa477789ca 0x16241ca855e82b3 0x1040d7455f8b02 0x14ac1e485888eab)))) (q (q (q (w 0x1dd40ac87888a57 0x1cec38b415982b6 0x7d61c381f482b7 0x2ea38bc2731251) (w 0x13144c640bb850e 0x1dd613689568e77 0x1b4a07cc50901f1 0x180440046d38bea)) (q (w 0xe3622e838c8ef7 0x2ea3bfc5ef13f5 0x13c452440bb8476 0xe361d4838c8f03) (w 0x1faa3c1c27d0b5d 0xcac250478789fa 0x1e2e06f81108f13 0xfba400c83b1379))) (q (q (w 0x6540e440d581aa 0xcac1f848fd80b2 0x23041a683e89253 0x255e071825a869b) (w 0x214a4b1c7f310c5 0x13d40fa498d8b32 0xc8c30d849b0052 0x254415c84131356)) (q (w 0xa0c064806302da 0xc2c22683e88053 0x215a0b6c35f06d6 0x104c4d549bd8b3e) (w 0x22dc4c6891e9357 0x5b401d81c30432 0x2ec0b782510b2a 0xa0c06481131356)))))) (q (q (q (q (q (w 0xaac15c84130052 0x25b40b6498d856e 0x2ec0b782510b2a 0xae401482830192) (w 0xa64d5898d056e 0x5b6347859b0ff9 0x214a4b6c5530bcd 0x534382498d8b36)) (q (w 0x26ae219874e829b 0x27ee073845f07dd 0x209a524c5991069 0x262437d4a738b32) (w 0xee61d983b9101e 0x34004800f0df1 0x9d413446fb8e06 0x78c07c470385ba))) (q (q (w 0x17420f1c5650ad2 0x16441f44a8388b6 0x182e0ac860a8b23 0x185a001c1590005) (w 0x564308461782b2 0x18560ac86148c23 0x194a32bc1590cad 0x564312465382b2)) (q (w 0x7460ac81d08c4b 0x262a45ec1591179 0x5640c4498b82b2 0x3760ac80dc8313) (w 0x59a518c1591461 0x100c412415982b2 0x104c38e41678e56 0x59e0b38a878802)))) (q (q (q (w 0x62a544c4130e51 0x1a820c5c6150c8a 0x21ec13346458caa 0x65c27184b08d43) (w 0x5943cc4a8b8912 0xecc2b44a8d9036 0x2400686e2951f 0x1c2a548c82f001e)) (q (w 0x1c340a48a93857e 0x72c00d81c4952b 0x2a6054890a952f 0xfb20bac1750939) (w 0xc315490b8652 0x9940c788fa8c57 0xbb247dc27d04d2 0xfa2063c0c704e2))) (q (q (w 0x26a45484a99819a 0xde01b833c9537 0x12ba54ec4dd0961 0x143c54fc4b1007e) (w 0x19dc1974aa18a22 0xb9423b432f8d12 0xdb41b4885b13b2 0x27662ce87bc8cef)) (q (w 0x1a12551c41310a5 0xf5207ac0ef01ea 0xda41b1850f046a 0x61c49643d58a1a) (w 0x144428689e08d0b 0x278620089c8925b 0xf52552c405105d 0x12542bf83550816))))) (q (q (q (q (w 0x1434287860309e2 0xae43de43558a22 0xf562cc859d10ae 0xd561aa8aa790a6) (w 0x6040c382630fa9 0x169418c85049553 0x16a44294aab893e 0x57424b849b1556)) (q (w 0x1314288850d035a 0x1412555c7a1109e 0x2abe18c8aad8b52 0x2944028892d101d) (w 0x2abc24b802701ea 0x14341b6836906c6 0x1f54134849f0a22 0x9e0c087a1030e))) (q (q (w 0x75c0bc82371551 0x3d63d081870faa 0x214c07a817713b1 0x125424d8aad09ee) (w 0x127c288850d004e 0x1da408089c8804f 0x14ec482845908a6 0x17cc548885b0772)) (q (w 0x77410885050c0a 0x127c1b6836906c6 0xc643d0884f098a 0x6cc0ae84970936) (w 0x61c3ea8269004e 0x14341088aab0302 0x213c26282f50a22 0xc043d0883b06aa)))) (q (q (q (w 0x272420383b8804f 0x216c29d856914de 0x214c30285f31522 0x221436a86c90b4e) (w 0x9c323864b0c9e 0xda41b181dd0422 0xd5442784c506da 0x24b2013c7a11076)) (q (w 0x114c48283b909ee 0x77410884011042 0x77628f88bc81eb 0x2a9c3d084c501e9) (w 0x20ec1aa884f0a76 0xd56205882e81eb 0x216a07acaa701ea 0x144c01380f50bc2))) (q (q (w 0x1782013c2f50a1e 0xbd44c680f58be6 0xee601385130a1e 0x6c2203c1a304c5) (w 0x166c013451f830e 0x24b62d187bc8ed3 0x9924ecc027050a 0x2782554c2631436)) (q (w 0x27861b1836906da 0x101a555c76910a6 0x247a203c717046e 0x298c0d84aad83b6) (w 0x61c25f80df0096 0x298e2098726897f 0x213c11a86fb097e 0x1f540c38aad0ace))))))))) (q (q (q (q (q (q (q (q (w 0xd8c0ed8211080e 0x127c17a836d06d2 0xee442d80270f42 0x286c13143b99556) (w 0x2632203c2371346 0x9c49680270772 0x27643b48852804f 0x3d45534027804e)) (q (w 0xbd617a850f0a26 0x20821dcc3d51545 0x203c02684010cfa 0x214c1dc8a51081e) (w 0x8c437d821107aa 0x216c1b1836d06d2 0x9c119884f05ea 0xbd61958342804f))) (q (q (w 0x24b21dcc0b5048d 0x137c400859f155a 0x21141b6836906c6 0x2a9419e4363804e) (w 0xd8c2578aa1141a 0x211428883690a1e 0x10544174363804e 0x143c1b184eb141a)) (q (w 0x9e01388450a22 0x2a9a1b1c0df11a5 0x28cc24a4027804e 0x14340eb8369892e) (w 0xc9c48c41d78a22 0xf56191849a86db 0x6c220ac0e307dd 0x75c41d44bf809e)))) (q (q (q (w 0x8dc13889368acf 0x1da64ea86d88df7 0x6ca400c87110d1 0xb244f8482180a2) (w 0x159c41e892c90a7 0x17822b3c83d04fa 0x24b6289850f05e6 0x21142588aa10341)) (q (w 0x91c32c88cb0e76 0x1d2c41d80b502ca 0x1ef40eb87a10e4e 0x2ab41478291057e) (w 0x1604427851103b6 0x1f54286850f004e 0x215c496885b0ace 0xa142d087bc804f))) (q (q (w 0xfca013c5af004e 0xecc19584c3021a 0x1ba447188ed0c9a 0x216c229853b14de) (w 0x28344228a630be6 0x180c42785110a1e 0x27840138605105e 0x4360ae8246804f)) (q (w 0x1c9c1aa81510e95 0x3d20ebc2bf0826 0x143c289885b0cee 0x75e0eb89bc83b7) (w 0x23b4209891b0e4d 0x76c29d8a6f0dd2 0x13e43d083eb0656 0x13dc40784df108a))))) (q (q (q (q (w 0x20ec278884f08f6 0xd544f0802703ae 0x1ba4471886883af 0x75a0edc45314de) (w 0x11f2013c0270b52 0x22f20ebc3b308a6 0x23fa1aac51b0a32 0x194a286c32b11ce)) (q (w 0x114c1fa450f9316 0x101e136840687eb 0x1446195845b07d9 0x1842289c0510695) (w 0x194a28cc653030a 0x250c2d3451b8a7e 0x181613a83028acf 0x1812326c32d0c21))) (q (q (w 0xd3c24e460585ba 0x221447f434f86a6 0x2a9a33bc6cd06a7 0x3a43084027804e) (w 0x1cee1d9847c8e4f 0x6bc0d981f90319 0x7e602581b2831b 0x1f6c3b7826d12fd)) (q (w 0x1e8608f813a8e97 0x1cb23dec2770fdd 0x1f6a3eac7130572 0x12ca3f7c867054e) (w 0xb6c0ef480f833e 0x996013826505aa 0x20be0b2815f0c7d 0x25f241dc2b90e25)))) (q (q (q (w 0x1ce2422c4dd0a8a 0x9c173484f857e 0x854109865285cf 0x1494279849c8ca7) (w 0x216e15c883490af 0x17dc52f492d8f6a 0x262e15c87c492fb 0x436292810d1309)) (q (w 0x2604477829b117d 0x215e013885703d6 0x20da45fc2df133d 0x27a477c5ef0c02) (w 0x151454e409f81c6 0xb7c2f149818912 0x1f143d585b1130b 0x267e2c58494931b))) (q (q (w 0x26363e285ef1319 0x6ba4dec4dd0929 0x255c30b8017002a 0x255e2978178802b) (w 0x1efc4dec4891379 0x27563db87b9111e 0x77a16cc02705b1 0x9c44941df804e)) (q (w 0x192601386489127 0x240a1b7c02706dd 0x9c3094903804e 0xac601382b08c27) (w 0x1d5a474c02711d1 0x9c4904757804e 0x21b6013886c9243 0x25ca3bac0270ee9)))))) (q (q (q (q (q (w 0x9c4bb4973804e 0xace01382b292ef 0x25aa4c3c027130d 0x9c479496b804e) (w 0x1f9601387e491e7 0x2622004c0270011 0x9c0064989804e 0x3e013800e801b)) (q (w 0x1dfa4b8c02712e1 0x9c360477f804e 0x8b6013822c8d83 0x27e2369c0270da5) (w 0x9c4fb49d9804e 0x1c66013871893c3 0x288a499c0271265 0x9c50e49f1804e))) (q (q (w 0x1dee013877a93ef 0x23ea45bc027116d 0x9c48a48fb804e 0x1d6435b87c4804f) (w 0x56c04e862a8d6f 0x150c109856a813b 0x154c48f462b8aca 0x24562fb82e50bca)) (q (w 0x2aa24fcc0ed0d3d 0x8dc16f8a1b8d5e 0x1dd63038774943b 0x1a7a511c0090dcd) (w 0x3436d4a5f801e 0xb62531c009001e 0x1d5a54ec303056a 0x288a54eca9d0432)))) (q (q (q (w 0x1272511c00f001a 0x2a8627a816b0a52 0x230c551c2af116d 0x2a9614685ef0eb2) (w 0xabc4bb88b70ff1 0x28e61788a388ff3 0x50a553c2f103bd 0x236078808d024e)) (q (w 0x299a093c4fb1401 0x3452f4a0189c6 0xbc451d4a5f8012 0x160e1d385829477) (w 0x25b242bc5eb10ad 0x28ec4c3496d85e2 0x28ee0b78a00930f 0x77a533c0850125))) (q (q (w 0x181210ec21d0452 0x1fbc3e146059546 0xcfe1cc833e8fdf 0x25ec49a839f08ed) (w 0x3c00680108733 0x5bc0934aa38012 0x2aae1bd8356824f 0x77a556c23f0fed)) (q (w 0x164c4564aaf85aa 0x98a558c4ef0fee 0xb740cb88ad0b26 0x2ad615c87509567) (w 0x181255bc21d0395 0x22dc4b946058c02 0x2aba55cc2bd055e 0x13d42c04aaf85b6))))) (q (q (q (q (w 0x223e3df87b7111e 0x2aee07b80fd0dc5 0x2af6525886b1515 0x2afe23184671445) (w 0x2ada560c5710969 0x2ac43fb8351047a 0x121a27fc4ff032e 0x267a558c5fd077e)) (q (w 0x267e4fa84f50a4a 0x2ade07e80f70ff9 0x1e36276878d0965 0x24a2561c86b0961) (w 0x1ee43f484a11152 0x1e544b548a98682 0x2b160a4876c92d7 0x1a1e11b86870ead))) (q (q (w 0x13fc563c0370395 0x21ac1cd81df0452 0x13b443d88ad0416 0x99c11e859304d2) (w 0x99e27685ae8453 0x23fc2e88a350f71 0x28d60b5892a89ff 0x3b607680f10ff9)) (q (w 0x2b261e083cb0ef1 0x28b2565ca290d79 0x119c3bc461d8c3a 0x2b3e2338ab0959b) (w 0x1ff22a7c54f0b09 0x11b43bc4ad180b2 0x2b5601a87fc95a7 0x2b5e1c683291455)))) (q (q (q (w 0x125a56cc5fd13e9 0xaca56dc52509ea 0xace0e481cd03fa 0x2b7624b837f0a69) (w 0x712159c16f0565 0x213210dc1930436 0x17ec2d74adf8be6 0x77628e81dc95c3)) (q (w 0x49e09387e10615 0x1e320bfc00502fd 0xb9451347e1928e 0x2b8e15f8736944f) (w 0xc422f3c5570bcd 0xacc56d806300b2 0x1660b780bb09ea 0xace29383170939))) (q (q (w 0x119623084650ef1 0x2b4a56dc48915b5 0x15343094ad388e6 0x27e2572c9210576) (w 0x65c3c649f981e2 0x9a42ed887a95cf 0x13b4574c1970fee 0x3dc07e869e95d7)) (q (w 0x1f7e27187de95db 0x28ae1958a291455 0x198e1d9866310d1 0x21a62b283131429) (w 0x2a1250ac4530a19 0x9aa17dc8b705f6 0xc9c1ab42eb85d6 0xd440e54aef8082))))))) (q (q (q (q (q (q (w 0x20ca578c197115a 0x16fc453860108a6 0x2bd61d3834295e7 0x219257bc33d096d) (w 0x22fe227845f117e 0x20ba3fcc2750ff1 0x23dc1f7482f82c6 0x60419388b091ef)) (q (w 0xcf257cc4b1095e 0xaf416c40398072 0x15d62ba897095f7 0x16c42f0839f12f5) (w 0x25ee3c289de92e3 0x1d1257ec6ed13a1 0x1c06380876513ee 0x26223b2c77b121d))) (q (q (w 0x243e16e8303055e 0x2bfe14282790f55 0x156a580c77f0a05 0x151c25a4b03840e) (w 0xaf415c8a32960b 0x25da519c495092e 0x1262583c9fd0aa6 0x12624abc49512ae)) (q (w 0x1742584c31b02ee 0x1a94376847d0ac6 0x1e5a2b1c87111ea 0x22dc0e54b0b9306) (w 0x2c3e2a989fc961b 0x1e3a588c5530961 0x1e3a589c7b709a2 0x2b6a58ac7bf09ae)))) (q (q (q (w 0x135c4234adb82de 0x5c45004b178f3e 0x3cc4b4431b8636 0x280656184b292d3) (w 0x2222561caaf04c5 0x22260a1813b08c6 0x25dc15e82d9161d 0x2c66538825a961f)) (q (w 0x3c004800d0d21 0x2c7630287589637 0x512582c3311609 0x9c588414581a2) (w 0xc5c4754b1183be 0x15142a3899a91d7 0x28fe2a38a3e963f 0x2a9a590c00502f1))) (q (q (w 0x13745074aa785d2 0x156e2ad8934941f 0x14e429d8a1f0e45 0x172c2c583689647) (w 0x156e4b8855a86d3 0x24aa175c19d05d5 0x7ac24d4b2583d6 0x2ca61898956964f)) (q (w 0x2bda595c553125d 0x22e047808b041a 0x31a011c0230701 0x13cc159408f846e) (w 0xace2738b04818f 0x14aa1c0c27b11f9 0xa14570452b8bfa 0x28fe2738a3e91fb))))) (q (q (q (q (w 0x275228fc4c90a3d 0xa0434349d58b7e 0x2ace13a8ab28d0f 0x2baa54ec2811539) (w 0x17cc3c14ae184fa 0x2bde1468ab895d7 0xcba02cc28700b1 0x2c04642878612)) (q (w 0xcbe1368a1c811b 0x2bc217dc30105f5 0x14240ee430189de 0xd56284835483bb) (w 0x2b5a045c2050115 0x17bc3fc45098752 0x2b5e2fa8ae4943b 0x2ae2046c3670119))) (q (q (w 0x11a448a4ab98c02 0x2b5e15f8ad6922b 0x211a572c0510f15 0xd5a423c4d90996) (w 0x118c5664af18666 0x2c1613b89e0959b 0xbc623982f10bcd 0x8dc047896512d5)) (q (w 0x1544130427184e2 0x19a2130c48909be 0x13243d145e78586 0x2824585496b8982) (w 0x291450749839306 0x3f43514a098912 0x3c0048310941f 0x8f45884a45801a)))) (q (q (q (w 0x65c17382630b26 0x2af61058abc9617 0x2c4640884c11019 0x1f04596c5a3107d) (w 0x202e40587b0965f 0x20aa598c40b1011 0x102c3da4b338b46 0x1e7259bc7c1166b)) (q (w 0x102c418479d8b46 0x20aa59dc85d1673 0x1e0259ec5a30816 0x2822399c5250e66) (w 0x25c259fc4dd0a4a 0x168c3804b4185be 0x54430685fb04f2 0x1ada306c14b02aa))) (q (q (w 0x1ade227845308aa 0x5543ac890f0de9 0x1eac13c85fb0296 0x9e43e7460d8c1a) (w 0x16fc44885af0816 0x183459e8b348e03 0x9e40a8884e8c1b 0x137c38085fb0b5e)) (q (w 0x54c385460d8c1a 0x2a5448786f1057e 0x16bc26f88de8e03 0x1c4c38a82790bf6) (w 0xafc3a7460d8c1a 0x1cac59ec151152b 0x10244094b438c1a 0x6744e886c4968b)))))) (q (q (q (q (q (w 0x22143bd897705fa 0x2a42cb4b478c5e 0x50407b825f084a 0x25dc22780850286) (w 0xb745a382bf055e 0x1dec58788650eda 0x1024419425f9066 0x22c44482ea884b)) (q (w 0x44415f897701a2 0x14441983eb04be 0x97e3b682dd1026 0x2d1e382814f1529) (w 0x97e244842504be 0x2cb412f81471529 0x1cac3d28b430fb2 0x1eaa12fc60d0f82))) (q (q (w 0x7cc441460d8b3a 0x275418c87b09687 0x27562cd859d0fea 0x27525a4c59d0e6d) (w 0x1a3a5a5c5a709ae 0x16743e24b4d8b46 0x169c26d8b4a969f 0x2d462ce87be9697)) (q (w 0xfba5a9c3410831 0x5445a44b558d6e 0x77a5a4c25f057e 0x16743894b57833a) (w 0x2d2612f8b4916b3 0x28125adc4090f61 0x21c0a14b4b9696 0x138446e4b5d88ce)))) (q (q (q (w 0xe4c04c4b5f8912 0x1ed25b0c0870286 0x97c5a48b638b3a 0x2224204808a9693) (w 0xafc4bb82eb0b26 0x34406c875905ba 0x1445ad42eb87d6 0x28142ce82eb0222)) (q (w 0x127c5a586d90c6e 0x97c306825f1692 0x1e0a12fc25f16b2 0x2b84114488989da) (w 0x22b2114c19704fa 0x2b862768ae7007a 0x77a4e6c43b1399 0x13bc20c41ff83fe))) (q (q (w 0x22262fd888895cf 0x8f445b8ae7152d 0xb743818263156e 0x1db2381c19704ea) (w 0xfac41987030296 0x51c3b647039112 0xafc55c874f15cf 0x1c0e13a88890e06)) (q (w 0x2d2614785fb04cd 0x1c0e12f87030fb2 0x2d9621d84471545 0x2d9e24481710c35) (w 0x2da6188830d1159 0x2d6a55ecabd1515 0x116c20f4b6b949e 0x2db64388640883f))))) (q (q (q (q (w 0x22ca5b7c6010ff1 0x2a2c19385390d36 0x1adc3e287f51496 0x28745b7859d0f6a) (w 0x1c0c306870304be 0x1caa34dcb590c1b 0x183438a869b1112 0x14082425f84be)) (q (w 0x2afc03f8143000e 0x21426980930796 0x8c415f82bd12ee 0x134e5aa87b4820b) (w 0x1bd452c82c9020a 0x27ec020804d0eb2 0x1b3431b88710f16 0x37c12983eb0db2))) (q (q (w 0x25da082c25f0b3a 0x8cc447860d8a92 0x166c52787bf0bfe 0x5443da459b8b7e) (w 0x1c0e58787c48d37 0x4162ce859b020a 0x1b34438840909a5 0x14e457c44d381be)) (q (w 0xfbc47a86ed0ba2 0x122420487b50d6e 0x1ec427780df0fea 0x1c0c082825f0b3a) (w 0x134c3d841058b3a 0x16743c78ae50b3a 0x4145a586d90c6e 0x233a082c25f093e)))) (q (q (q (w 0x27ac52644d381be 0x1e2e22984d289df 0x57441f84e3038d 0xabc12380270b46) (w 0x1bbc2ea4889857a 0x46404f488f8cda 0x224c042818b0282 0x134c3b6825b089e)) (q (w 0x196432f814710ea 0x25dc444874f03ee 0x1c1411882bf057a 0x69c1298501093e) (w 0x27e06f81110082 0x27a0c5c28f04cd 0x4440218047009a 0x10e300818b01be))) (q (q (w 0x23c400781250281 0x20fc2aa844f0912 0x168c10787fd07de 0x7040de805500be) (w 0x8c44bb8889010a 0x11e300818b1572 0x2d1a04fc14f0e9d 0xb240c0876d008e)) (q (w 0x21c4529825b13f6 0x18c4317865b10ea 0x18040c580df0086 0x10e300818b168a) (w 0x10c023cb3d1065 0x6f658788648087 0x97c0828b490086 0x10c5a487c08087)))))))) (q (q (q (q (q (q (q (w 0x2b945a24043820a 0x7063d2866b0c6a 0x2fa318c40f1011 0xafc157874f029e) (w 0x70452982c90606 0x94c14a80470c02 0x11e12f8043020a 0x223c52941c18816)) (q (w 0x54415f87348c6b 0x2ca2335c79b0cbf 0xcf426c8347000a 0x2cec25883270736) (w 0x122426f8733120e 0x2182444c3411056 0x210c399890706da 0x604444864109de))) (q (q (w 0x168c529825b0592 0x18cc43a8871124a 0x19ac57280510c5e 0x10c08280df07d6) (w 0x10e0e0804704be 0x103c12fc2bf0e7d 0x18ba277c15106db 0x13bc318466b96da)) (q (w 0x10e0e080470086 0xafc023c1510e6d 0x102c277c7b50383 0x41402187c10c63) (w 0x96c01783f28087 0x1674395402f81d2 0x210e02181058e26 0x168c39089d1143d)))) (q (q (q (w 0x210c205871f08a6 0xda2444c0430e26 0x10a428a888f964a 0xecc26c81d70aca) (w 0x287c39985390e52 0x168c390848909be 0x1bac37682c30d52 0x1c44207871b1112)) (q (w 0x1c7c3898b490bf6 0x210e02188430816 0x10c4218b0f0e5d 0x71c01b84b48087) (w 0x121c558857b0ae2 0x5fc19e457189d2 0x121c5608ab10ae2 0x3419e417f89d2))) (q (q (w 0x15ee26a85648ae3 0x12cc258839b0ae1 0x16cc1f48027063a 0x138c244858d0b6a) (w 0x210e2ce88328ae3 0xc74006800f0615 0x168c3a248898646 0xc2618483ec91e3)) (q (w 0x6324f5c03d04d1 0x11ec20c418d82ca 0x294e1f58418943b 0x10c05a859d1529) (w 0x2afe33983149517 0x1adc22f8b1d0f69 0x3644a1859a9583 0x181420487590f62))))) (q (q (q (q (w 0x2b060a887b51582 0xf2c1f483db1445 0x144c37a83130782 0x113c24383a7029e) (w 0xfba57cc4430c02 0xbae3d88af905d6 0x244434d878f0812 0x2c5436686d710e2)) (q (w 0x2b424f8ac11696 0x2a2c3e087ab0086 0x1ed40a587589583 0x2a2c5608ae295f3) (w 0x2c762ff87f89583 0x102458982eb0e6d 0x1e3c0568b3f057e 0x1b5c48886cd10e2))) (q (q (w 0x13bc24f8b1d1696 0x2a2c3e087ab1582 0x57c0ac42eb8086 0x2964366415982ca) (w 0x172c2b887b682cb 0xe9c2bd851506aa 0x113c22d85cf090e 0xb2c3d8844307d6)) (q (w 0xaf44bb81f702ca 0xb0c269845d0812 0x18045b586cd0daa 0x1efc1298501015a) (w 0xf7453086e682cb 0x12244d8831b0302 0x1ec43fa84b911ee 0x1b3218dca4f0b4e)))) (q (q (q (w 0x158c1f743558f16 0xd542d3831b0852 0x1efc0b287b50d6e 0x5fa0b2c0df015a) (w 0x16cc01389f315b2 0x2b3c51182bd055e 0x27ec22787590812 0x17fc1f5887109a6)) (q (w 0x13a4119852b0886 0x127c2cd89d482ff 0x1e2c0bf87b48637 0x5942b0831b0d9a) (w 0x26240a786f482cb 0x1cdc15e82af12e6 0x7043da8601057e 0x1b3443889fb0eb2))) (q (q (w 0x1f040b282951696 0x127c17582531516 0x8a43c141658086 0x2d240b2417f89da) (w 0x190c0c683148453 0xdd430580030ce6 0x246c48981d7065a 0x19e4323805109b2)) (q (w 0xafc3a1418d8d4a 0x2db4175c40b052b 0x1cd2085c0b50216 0x12e415f89d3031a) (w 0x17ec24f82790b5e 0x1e4218dc3b30cf2 0x127c18d8501031a 0xc6e15f874c831b)))))) (q (q (q (q (q (w 0xbac085825f031a 0x103c05880b7016a 0x200c13c884e8217 0x10c05a81650216) (w 0x2d414a410b8452 0x6360b2840b0086 0xb2c41786530365 0x184434e887f0cda)) (q (w 0x19e448d832d07de 0x94c28080df0c8e 0x233c02884d908a6 0x1cd43a4845301be) (w 0x2c405b80b5057e 0xdb405a831b1692 0x10c05a8165031a 0xafc47840b18216))) (q (q (w 0x5940588b490e66 0x144a058c043016a 0x18c40b240b789b2 0x14040ac40b18162) (w 0xfac5a9410b84a6 0x59615f875282b3 0x6360588043016a 0x8a61ae836108ed)) (q (w 0x288a0c6cb0f0319 0x2c4381425f888e 0x52c3da40b1831a 0x97e21d825e852b) (w 0x146a175c45b07dd 0xebc2b585690a42 0xfba1aac6890ca6 0x412072c61101ca)))) (q (q (q (w 0x9e438041058162 0x414205871f0bf6 0xb2c1aa436d8162 0x1c845918a830bae) (w 0x75c35382c30b46 0x114c392815b025e 0x2e40ad861109b2 0x3a40c288d2893f)) (q (w 0x105415f870b093e 0x114c4388885071a 0x616205871f0e52 0x1a940eb812f1525) (w 0x1cbc5a48711030a 0x1c54394840b0e3e 0x2c4389804306da 0x4142d2889d020a))) (q (q (w 0x1ccc46f40438162 0x41438980431692 0x210a021cb0f0162 0x2ab2058c043081a) (w 0x10a077c27b01de 0x85c25f4105881a 0x2c408287b4830b 0x41604080948163)) (q (w 0x1ff21b6c06315a1 0x3a44cc449f8b3a 0x13a60568804897f 0x2c2277caaf06dd) (w 0x25da058c0430826 0x220a28dc3030406 0x11cc56989cd0a5a 0x17242ef84768a43))))) (q (q (q (q (w 0x11d2295c5e50876 0x4fe09f813b0742 0xed41a488010cf1 0xe8619584cb009e) (w 0x2d8409d88d70285 0x1f9c3fa43b5810a 0x8b40ef854d0a56 0xae415e82af05b2)) (q (w 0x1d4a295c3eb08f6 0x15363e282c50292 0x288c0ef846d1471 0x270415c82bd055e) (w 0x1efa2b1c9e705ca 0x262c2b1c5630572 0x15c6562874e8ad3 0x136382804d1025))) (q (q (w 0x15ee15e82d90efd 0x1c422cdc3db0b2d 0x1c322e4c73502a2 0x1c8a2ebc73102a2) (w 0x1c6a2efc74702a2 0x190e39f863182a2 0x175c07385df10e6 0x52439c45c98b92)) (q (w 0x1c622e4c5c90eb6 0xa3c53d45d784f2 0x103c2eb85c90ca7 0x8a421d8b0f0a66) (w 0xfac5268399089e 0x104c15f85b108f6 0x37c386422995f6 0xbbc121439981ce)))) (q (q (q (w 0x54452842e985d2 0x237c0a888f08b93 0xfa2353c413057e 0x24006830f019e) (w 0x1ade2968889001e 0x104c15f88830d4e 0xb94526846d12e2 0x111c2e48b648e03)) (q (w 0x25c420982bf0e02 0x17261728a4d08da 0x1eac06f88a9112d 0x1adc3db84bb0bae) (w 0x111c58788830f72 0x17243ea87bf1446 0x3d44b8846d0a72 0xb9415f8413149a))) (q (q (w 0x12ee2d885a50b7e 0x1d122e4c5a31071 0xe54004470182a2 0xbf40bc85890b02) (w 0x111c1f2849d057a 0x149427889750876 0x1cba353c6a70f02 0x2222381c7710296)) (q (w 0x1cce4fa899f0b66 0xf9444485b313e9 0x149450f8a130a8e 0x37c3358ae48e93) (w 0xcac0c388b08cd7 0x1dfe16482588eb7 0xefc558839f0b09 0x126c1c583e89007))))))) (q (q (q (q (q (q (w 0x25dc116854e900b 0x61c491454f855e 0x210e17289c09073 0x28d410e879303bd) (w 0x13d4292858b0b6a 0xb8e1718a40843b 0x1cca3c9c45f0f91 0x1674496421d843a)) (q (w 0xae43fa47c98b7e 0x1fa40c3861c9153 0x1e3c4c68b0f0f72 0x17342df859d0faa) (w 0x1adc204898308c2 0xae415f85ed081a 0xcac30e48d78886 0xae45a848f1830e))) (q (q (w 0x25dc2ab82e29237 0x248e15c8b4e85c7 0x24b62df859d0fa9 0x179429c8a550941) (w 0x2c3c16c87b90fd2 0x128615c8b430b3a 0x1734250859d1319 0xa8c58844a18572)) (q (w 0x24b42508b0f0547 0x22a435b84610812 0x17b415f82b9081a 0x28406744a18886) (w 0x1e042c5824a8143 0x13c429289f512ea 0x2044262880c8497 0x130c3cf480d908e)))) (q (q (q (w 0x1e5e40687a30f2e 0x25da3cfc4cb11e1 0x158c29547a38442 0x15a42a687708a57) (w 0x4541da454d8ac2 0x83c0c0825b01a2 0x74c11180188ac7 0x24b60a887388ad3)) (q (w 0x914295c5610a55 0x26660a88730931b 0x28120e0c1c10e25 0x14ac3e249c18572) (w 0x26342a6452b8b3a 0x2bd2295c52b048a 0xc4c2c287b10fd2 0xda4402822d09e6))) (q (q (w 0x149415c82bd167e 0x27d42da858d0b16 0x114c2e885390b3a 0x244436688850a56) (w 0x621b4c5a70dae 0x288a0f8c09703e2 0x14942a6c2b90a9e 0xe9c2ce84470876)) (q (w 0x1aa41b4842908fa 0x14ac22985a70dae 0x27d42c58a3286d3 0x28243dc452b8a4a) (w 0x13242ce85250572 0x22a44e083690972 0x88c0ef43698f92 0x262404480188447))))) (q (q (q (q (w 0xb642ab85e48113 0x25da2a7c2bd12ee 0x22615e82af0112 0x1c2c2abc1530de1) (w 0x25a613b89688b0b 0x16744c6c2b915c5 0xae42a78a22939b 0x29a420883d28a9f)) (q (w 0x25dc4c480850032 0xae437a875915f6 0x220c2968b43055e 0x5440a981490faa) (w 0x16fc2ce898d0252 0x11cc3ac41299246 0x52415c854f1446 0x111c21d859d131a))) (q (q (w 0xb841c986968a9f 0x1c243b880850112 0x5440a981490e5e 0x1d4c4cd82af12ee) (w 0x112c21d84470a9e 0x22645483690252 0x4a610f82770605 0x25fa2a7c19d0ee5)) (q (w 0xfac2b1469781e6 0x1b6433680850b9a 0x1b34442845313a2 0x25a418187ab0b4e) (w 0x1bd43ac821f05c2 0x54c0a489770e26 0x16744c68b1502a2 0x2261b480890572)))) (q (q (q (w 0x2c621b4c4111305 0x104440b4563830e 0x220e06483e88ee7 0x158a044c0890f91) (w 0x21c42a745638a76 0x3922a7c2f712ee 0x10d2070c3ef01c2 0x16940ac40e58c8a)) (q (w 0x17fc044415988f6 0x1eac13b854e886b 0x14c08b454f8f72 0x19b401786168c8b) (w 0x21c420a83090db2 0x10c423e402f8d9a 0x26cc42c43098762 0x1f2620888108763))) (q (q (w 0xfb41f7802d050d 0xd0c0248314805b 0x3e2143c3b31232 0xcac3158543039e) (w 0x194433986b9050e 0xecc0f1850b0c4e 0x73e2f7877281f3 0x1b5c488830701f1)) (q (w 0x3e62d386d50586 0x1cfc162859d0f61 0x17fc48d41e38822 0x10b448580f8860f) (w 0x11f436688710612 0x169c36b86a90766 0x1d4c1628b4e81f3 0x3e624685bf01f2)))))) (q (q (q (q (q (w 0x244c00a8255134d 0xd6c336802f0092 0x1b5c488838d07de 0x1b3443886d90c9e) (w 0xa0c2a740158b4e 0x3242a7402f822e 0x244c020859d005e 0x540758001062a)) (q (w 0xa1c19683ef01a2 0x189c32a86730c5a 0x21c41848149085a 0xec4084815b1222) (w 0xecc23e88850bde 0x1b341c686d70d52 0x6c200ac50d0b4e 0xc3128049042a))) (q (q (w 0x18f40c281568007 0x105412a82cb0006 0xba001c13902b6 0x167448980c50082) (w 0x18a40758001062a 0x55c31e863b0cea 0x609c80d10212 0x126c24e84890a09)) (q (w 0x6cc189851502ba 0x85c02789550ad6 0xc3b4404f8682 0x1b3443886d90c9e) (w 0xb34070835481d7 0x91c062802e81c3 0x12407580e1013a 0x14fc0d581a90082)))) (q (q (q (w 0xdd42b2856b1226 0x1b6431080e506ee 0xfb4196850d02b6 0x11f41c683ef01a2) (w 0x17bc1d886a90766 0x244436a82c30212 0x21c42df88850dae 0x2017c5a70d9a)) (q (w 0x263c54181fb0006 0xcb4027802f06b2 0x143400a83ed07de 0xec418383b301f2) (w 0x193c454848d0b4a 0x1b3444288710db2 0x1b5416186d71222 0x17bc4e081090b4e))) (q (q (w 0x623d80890bfe 0x17bc00084531245 0x60ac847b0112 0x11ec04485ff0f91) (w 0x265c01640038002 0x1b344428871085a 0x169c36b86a90612 0xb2408c813e802b)) (q (w 0xb420d898f083e 0x11ec1f5847d0756 0x541f780d10762 0x21c4368875f06a6) (w 0x22142f783b10292 0x1b5c35483090d9a 0x16743dc40158b4e 0x73c2088014805b))))) (q (q (q (q (w 0x11ec04480010006 0xc22981ce8007 0x78c23d80890002 0x114c1a940018002) (w 0x5615c80428007 0x1ca439780030e46 0xe2ff85ef02a2 0x11ec04485ff0635)) (q (w 0x2242f78164805f 0x2ad4021409d88f6 0xafc2df83530bbe 0x224001802f013a) (w 0x169c366800108f6 0xbc2298164805f 0x11ec04485ef0006 0x600085a70d9a))) (q (q (w 0x25ac1b48015162d 0x423d80890bfe 0xe57b87588003 0x423d80290fe9) (w 0x17fc2ce8002802b 0x524000801500b2 0x72c0c989768007 0x1f1428687b909c6)) (q (w 0x1bd4552823100ce 0xa4146859d0f7e 0x52400a800108f6 0xe4e6800302a6) (w 0x11ec014859d113d 0x1b9a001c0030002 0x38c39340158026 0xa455287c4805f)))) (q (q (q (w 0x114c000847b0b3a 0x2632000c00308aa 0x16fc2ce87d502a2 0xadc3e240018002) (w 0x134c36640038ea6 0xc641ab40598b4e 0x3dc507408989f6 0xdec1bc8494813b)) (q (w 0xafc2ef40c587a6 0x2c3416a8a8481c3 0x3ae195891c81cb 0x153207cc00116c5) (w 0xc7444483bf0b3a 0x14942fe82bd100a 0x2b642d9858d0b16 0xae421a87f50886))) (q (q (w 0x4e659388048233 0x42df885b01f1 0x4fe29d878881f3 0x291a0abc2e311ad) (w 0x121c1d385650a2a 0x246c29d8677089e 0x2d3c2d386d50586 0xb4221898302ae)) (q (w 0x169408c85050fea 0xae407c860101f2 0x36606c8a288233 0x3e20abc44f06a5) (w 0x2b6208cc1190812 0x12820acc443043a 0x17f40ac415b85c6 0x1c7c01487b482b3)))))))))) (q (q (q (q (w 0x103400081190b3a 0x262a0b2c59d1076 0x4477815902b6 0x464454859d01f2) (w 0x1434302897882b7 0x250415c87bf0f56 0x167407c81590656 0x61415c8b5a830b)) (q (w 0x59407c859d02b6 0xa8a0adc1191152 0x3e40ac815b0812 0xb207cc1191152) (w 0x277a016c0f90572 0x85c0fc40f98b26 0xb400080b08233 0x5dc1ea40018572))) (q (q (w 0x2c610081c6805b 0x56e0008413165d 0x14320b2c001165d 0x204c424885d15e6) (w 0x17ec2ff85bf114e 0x132c47888de830b 0x56c3ce880b0b92 0x1ec43cf878e8353)) (q (w 0x56c0d487b90e26 0x16bc35385028353 0x12ec11441ab84f2 0x6140ad8a530af6) (w 0x2c042d741b18002 0x20cc3e782df04f2 0x6a400081850362 0x6ce0008b2c8363)))) (w 0x73e3eb8a150fb9 0x140c0e782790b5d 0x40c281b30d4e 0x6c659981b10352)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,139646432870428),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,810728206268530693),(12,62871669684270893469147278),(17,108313439338637),(19,1040433780048076967),(20,123157450399897),(22,1062975421308903557),(23,14647106643980540108804),(27,963883583378350217),(28,963883583378350223),(33,1139537711398584407),(35,810733701343641625),(38,9150485859658302169097),(39,33618195383758859511485768336414239308130097111057),(44,4464580491881843449881),(58,6494033123002691993736),(68,8449545644995675234440),(69,69823804974946434722029711),(70,8191286701271551254663),(71,1031424932129742981),(78,9371770235597569949822),(79,1116978477548118033),(80,6641530511650326749316),(83,100067639189659),(84,116010960257179),(85,968373436358566035),(88,72241877799447149084442760),(91,99136086532888357612363801),(93,1031423831812808851),(95,1116994974048518160),(98,594281345004146902877802709192),(99,1085493418036633764),(106,1540282755445891091),(107,1396146123605008409),(108,1860034479557697561),(110,56826646987983072070380302455355416580),(112,1139537159763312737),(114,8560118013149324820616),(117,812120101642940573180854870041),(118,9150301217023463555192),(119,1040432130579177619),(122,1148555360645005502),(124,70126220825223339737153670),(130,7674561686727914750087),(131,7896021713497137275014),(133,421967749017621098016838501415330152333316),(134,6247616059698279057990599152410644),(140,89464680084040120937947153),(145,1121523314164293729),(147,567037293304356864596162691204),(148,9445588750285550067857),(156,584376917884791655969253130408),(158,8449626711987856973988),(159,108203546837467972772749385),(162,8191210140077751648279),(166,1116971880478941215),(171,1860109250174263399),(172,1139543212245655721),(173,1139536062131150935),(178,1139547060468875351),(179,8053768216),(182,1117018061712441476),(186,8707908163811694452869),(190,68915560935102388437680260),(191,9187518997881305768086),(194,9482765991049694216279),(196,421967749342159459622661945971799740268548),(197,140754200354985),(198,76473081297118850762317849),(212,626467181525646376780853600311),(213,348491185613297197194464631318777091072053),(216,344403975253812588579394359456422850797621),(220,125356406186036),(222,1139547060669759608),(224,1139509671972577332),(232,1806001728584532012),(235,106390158108042179981795401),(237,4685968447312595968073),(238,309519165997544756919495245870),(239,12483674284),(248,7674764365754650468494),(250,138554573168781),(255,105015844151468),(269,70126220762169095992148113),(273,1085469776657350801),(278,16174760113),(293,77380587629366377950445736),(303,1139532215585505332),(304,1148554809681158351),(306,828762948696899734),(307,1153058409308160169),(312,631424381885793091214239760504),(325,833250051756556328),(330,1008905276067405849),(332,229252335624218),(339,140200014946454),(340,124258908332187),(344,12148129949),(345,1085494517682479270),(352,828746454008922135),(353,3481969),(355,138550546129052),(364,17114325164),(371,140200551833772),(372,9408699764088759378066),(373,1540300897656692758),(374,8449437547608159715461),(376,1148555357825917087),(378,99135754595085519656919108),(381,1157525721427812518),(384,69823804916390844010201257),(386,80273342496835),(389,108311694327940),(390,109411205955716),(391,116008275722372),(392,124804368744580),(394,1459221259950268420),(402,1026932878649892996),(407,9445881510100389503144),(411,2292184663457153209615223741530137),(412,8191322758109539254407),(414,963883583378350214),(415,77380661420840224095264902),(418,12101681149487780249668),(422,8117513258868225253510),(423,8707894637619850805385),(426,4416048466056957611287766147088211074752135209),(429,15053020595190753755202),(431,112709740839044),(433,1860034478551121945),(434,113809252466820),(437,120406322233476),(438,9150346253019401756792),(439,8523251547150365327510),(448,8560113501852780404871),(453,810742502202318997),(455,33249297426092078395867158),(460,711652309847171095),(464,31133418946813199529615377),(474,42207532655818064223487422192606650504),(476,1387137824704405529),(495,1139531116677685405),(496,828762948696793238),(506,103367843486942513972305945),(507,139654687866976),(515,8486358058453056209064),(522,1540282755446136851),(527,15495837029652341907482),(530,136352931709024),(531,9408830389920510238877),(543,13909313428480787251208),(562,9408956494009484279928),(568,140204712845471),(581,15436906723),(591,1116972980930379829),(597,138550679355445),(607,1396163716931985415),(614,279807093712985176152765308945),(628,120960372482069),(631,1040432681274671254),(639,7748497031952146794148087038984244),(640,1491011),(644,38387564205347329960124424),(646,4685981958111276752969),(647,2150098843603716468584700197396484),(648,12618144960200965808201),(649,99135754491495030840434713),(652,17613609726801645310645872814238875652),(653,1153060605177233575),(655,89464975227449398050234376),(656,633902378470284653271908081784),(657,105011816611870),(661,77380587593332633129156776),(665,77380587633869427754893516),(666,1135039063399170220),(667,2548009),(683,684626314707312664),(684,1144046262788341966),(685,77380661434356521609183406),(686,1144046262788145326),(687,633902075796053850299794063534),(689,38387564205356124442271766),(691,544992735825420310),(692,72845455396146612670701710),(696,1116979579476443233),(698,140203907686577),(701,17114833137),(705,12102005439999112716358),(706,702645114417979416),(712,124809335308436),(717,137454121869490),(725,138553766936629),(734,1144052860663316666),(747,140204713124023),(748,9482774996051469942962),(751,1035913686403563617),(755,3023159),(758,140204713017569),(773,1751936540138848260),(774,139104396108007),(775,1878015339741216787),(776,1787965337157812228),(777,633901471333153050184327233708),(778,1823994134176776196),(779,1842008532686258180),(780,7748447747163028619411),(781,1044961022799282309),(782,31435871731111196889497625),(783,139654687866966),(784,3547445),(785,999903581552361495),(787,14352044320389790793794),(792,900803494867959837),(794,4685896380920115945497),(795,3547417),(799,3456788386828941772213592848973544889067290628),(800,1540300898059345942),(801,900805697582407752),(802,6789090952341408063623),(804,76171182117838041390874757),(805,3481897),(806,119989097659022580941733892),(807,3547433),(809,140754200338601),(811,1819512527466643500),(813,3416373),(815,1139503071211356185),(816,140204444549301),(817,34155954870293305429254217),(819,137454121574547),(821,314466089639674506419445637140),(822,3547447),(823,14942340130748496445506),(830,314470925933311835585707646984),(831,828746454007996425),(832,824246153520529555),(834,93695551328666361425813529),(835,12282405033),(836,14610298737421724516418),(837,80273342496875),(838,756685010740740136),(839,1026900988382969956),(840,900800198816596040),(841,227059285286982),(843,828762947891486873),(845,1008905276067389465),(847,1134987379439861884),(848,71939646596753318401589398),(849,1143994578694602878),(852,3514721),(853,1080944183911415920),(855,1153022671958982831),(856,69824827285535),(857,3481959),(859,5132036482521614609736889760186520),(861,963850593599782998),(864,1153022671824609425),(865,140754200363189),(866,71937838568131166416920721),(869,819735405523927094),(872,3449209),(873,140203907285173),(877,1035908187637710950),(878,684627416702812184),(880,3416445),(881,1008886589873487968),(882,1031424932129874068),(883,810728206269186100),(892,657604719426961424),(893,100617461989529),(896,1026906483659120665),(897,1144001176972279905),(903,140204713033911),(907,1121500773102297223),(908,17114833080),(921,77380587593330983257620649),(925,12987016787982040137801),(926,68915560935102388437680265),(932,77380587629366378084737121),(933,76169005104756330701701150),(938,10921089541962360733732),(939,1482926),(941,3800421132487614603286),(942,711649014467035166),(946,626465669335282134413356507145),(949,38387564223371075324862505),(954,132506252140725),(955,1148554810352263394),(956,1117012568181407864),(957,1139534413132390545),(958,136905372795064),(959,170437120548886),(960,76473745654667421699965096),(961,1153058409375260841),(962,1076477972109123718),(963,1139547611097137321),(964,13208364209916567281737),(965,15237582615368918556697),(966,616563963369094323334083297414),(969,572004986129932319),(970,9150409303414520447096),(971,1080990367829262441),(975,3800421132487614603289),(976,7010605008561659625614),(977,16980517041),(983,210560637919254),(990,1148518521434742934),(995,70126147096801536703266948),(1002,83571205636120),(1007,69823915520293541906776200),(1008,5050894465311299326956853083291785),(1010,9408668240540568223894),(1011,1148557009375502556),(1012,8486403092793753395252),(1013,1139547611097530552),(1014,100617462030469),(1015,9297834622371274080308),(1016,138553766936697),(1017,16913301625),(1019,8523224525002509721750),(1020,140754468397225),(1022,1116972980930379896),(1024,1860043277261791305),(1025,633901773564598942793538855088),(1026,4787215711312213245700121644335272),(1030,1080990367828746281),(1031,8560329705973257527431),(1040,89464347903039054343864345),(1047,421971238626495623837783361260723659489286),(1052,108202661339699891323461673),(1054,1153058409375260853),(1057,1153061708514320543),(1058,1148550411634647238),(1059,1080990361453142057),(1063,139100435169308),(1065,828762947890700311),(1067,77078356138427326098120900),(1076,7464543298107294035887320063410245),(1077,1144046262788087982),(1078,1153022671958966429),(1079,139654889193525),(1080,3383639),(1081,31133308234815862091358230),(1082,3383607),(1083,1720444883153903647),(1084,1396185707164590121),(1085,1071984270166614182),(1086,1720444884228038718),(1087,188574767759422),(1088,860283745827127432),(1089,990907379897245849),(1090,3383679),(1091,3121521),(1092,125908712800453),(1093,1148557009912430812),(1094,71334740735372763992096820),(1095,5192923327529889708911492072898728),(1096,141303955292256),(1097,12819202207),(1098,136901277843508),(1099,98964100153396),(1100,10268639304),(1101,136899398795288),(1102,8053653528),(1104,141303955308668),(1105,101715094208552),(1106,138555176681568),(1107,141295700902008),(1109,9408668240540568117398),(1110,8560329705973257527465),(1111,101712878960664),(1112,391851654179504150),(1113,1540300898059345990),(1114,8781695141206178586793),(1115,12483698857),(1116,14130714927699797540944),(1117,1116976830227611700),(1118,262470492037476332793191841836),(1119,76473708499910564120289311),(1120,109413554888838),(1121,1153061704688861343),(1122,7010591510958125162646),(1123,70124486732194071404748933),(1124,8560320698774472663204),(1125,3383655),(1126,70126220762169645747732615),(1127,227055460081686),(1128,138555176222816),(1129,227052842434582),(1130,138548666081304),(1132,628941247698974383220349649038),(1133,138554573168844),(1134,1044961022799585444),(1135,125354526547992),(1136,89464679944432381115809817),(1137,3449175),(1138,210562785665046),(1139,210562785665094),(1140,76171182117838041390874820),(1141,9335097462319832735945),(1142,3449161),(1145,1153025970560999569),(1146,3514711),(1147,423386197419933718),(1148,99136086640974748803276808),(1149,9187334333253415149718),(1150,139104932921525),(1151,1720444884228038750),(1152,140204578291884),(1153,1153022671489065117),(1154,38387564232378274579873840),(1155,1121523316177813670),(1156,136901412061238),(1158,1144046262788145329),(1159,9445872477612367143057),(1160,3514697),(1161,99136086640987943144554504),(1162,9408879932813000040572),(1163,77682671415708311308050484),(1164,99136086609449551411879944),(1167,12148129916),(1168,1425565),(1170,3481929),(1171,2695449),(1172,1540287703248609302),(1173,9335097462319832473764),(1174,819740900598399001),(1175,8781695141208258961583),(1176,9408965508355296051359),(1177,1153054008107524253),(1178,1153061709319880894),(1179,828761849185206425),(1180,1121513967375269942),(1181,77380661420845722727334094),(1182,1044962122310148135),(1183,8523251547150365376687),(1184,4464580488032411901977),(1185,207264250781718),(1186,1148519072331612326),(1187,1044962122310688903),(1188,1071983720276738214),(1189,9482563298827141521544),(1190,1153061708313157822),(1191,12101951378660031799304),(1192,1022418282630906004),(1193,1085494519158849702),(1195,626467786025566774630070681732),(1196,1130533264211607716),(1197,108202919607636519171989542),(1198,8191210148874180280465),(1199,7674638255618496987271),(1200,1076461478293684399),(1201,138555109965948),(1202,828761849185280148),(1203,8191183131675536384150),(1206,9408965504507206557855),(1207,8855121781692070961176),(1208,1153061709319626942),(1209,1153022671489171615),(1210,1139547611097505976),(1211,2072750),(1213,4848070369274782622717381442863238),(1214,1148541614803255455),(1216,1148550411634647206),(1217,1080973873006977129),(1218,1153061709118423223),(1219,9445881505701604614294),(1220,12483698833),(1224,139653278580857),(1225,13208440776058102145062),(1226,13208337187766832390185),(1228,711654509541310489),(1230,5030552625516973389041000359534712),(1231,77380587593330983257538729),(1232,136354743689336),(1233,104465887043734),(1234,1396185707164459033),(1236,1026920227353051161),(1237,9150287690829337993309),(1238,9298127387684947132540),(1239,12147720220),(1240,1031445275041407124),(1242,4464580462741496823816),(1243,120960709066900),(1244,99135754491495030974652441),(1245,108312969494662),(1246,1085497268072390852),(1247,9297974246605583335548),(1249,990910128676315293),(1250,8892262985418564313228),(1251,8892375605650314944687),(1252,981902380337037398),(1253,10921224649951181832200),(1255,89464348038150891455676424),(1259,8855446076609772716231),(1260,140203907670193),(1261,1130504673687797908),(1262,1026900988382969981),(1263,70126220951332925597876358),(1264,139104395657399),(1265,1144052860663341242),(1266,138553767673942),(1267,1153061709319905485),(1268,936845489248256133),(1269,7342659926432953974919),(1270,11474343210751126437896),(1271,1144046262788169902),(1272,77380661294714143680905388),(1274,9445872513900143747292),(1275,1153022670348198033),(1276,9297875169613139968124),(1278,140204713033918),(1279,1585389670891225168),(1280,76775645027646455489609894),(1281,120960977502356),(1283,8892375604550803300525),(1285,1153058409979633848),(1286,9187550532977523703905),(1288,1153058409979617464),(1289,1121526065091354820),(1290,4685981958111478079561),(1291,9187519006128649724039),(1292,136900472651816),(1293,77379738813395270127468712),(1294,1117010368755073121),(1295,1121527164602982497),(1296,1153058409308528824),(1297,981897982156111924),(1298,6493997087608401887365),(1299,1148555360644874399),(1300,227054990180374),(1301,31435871731116695655464968),(1302,1540278906014588953),(1303,1126026915805282482),(1304,2576128490155799620174094440783916),(1307,108313976307877),(1308,9445881516150320652447),(1309,1040457421158785193),(1310,9445818456959444811921),(1311,1085494518957596873),(1312,9445881514501254799550),(1313,119858915401874),(1314,124809201172684),(1316,138553498476640),(1317,1040457421293019305),(1318,1148557009912316094),(1319,206716307120201),(1320,981897982155882520),(1323,71637304344289428509073540),(1325,1855536379099578448),(1326,27649843304),(1327,1135026966690889852),(1329,1035947774888738918),(1330,14161068164),(1331,6494042131301458346120),(1333,31133566520765789206003734),(1334,8523251547150365376681),(1335,1720444884026662999),(1336,1400679964231917606),(1337,138552827387990),(1338,950360688592978068),(1339,20871848040),(1340,8560320698774741164228),(1341,1153058409173942441),(1342,544992733207773206),(1343,1153061705090981983),(1344,1148554810352271544),(1347,16710811672),(1348,136905304703000),(1350,8412679160296561352741),(1351,111225344864159682557190192),(1352,1008926177124515936),(1353,139098421690392),(1354,139104864895004),(1355,8560118009301034123397),(1356,990907379897245829),(1357,564568365803740094410720460825),(1358,140754602598569),(1359,1071984270166999175),(1360,1085493417432424617),(1361,981897982155915292),(1363,140200551743647),(1364,69520245219352135872135336),(1365,71637415024765417651994760),(1367,12819292332),(1369,8560329690579087990943),(1371,9150409306713055330424),(1372,1139534413132275871),(1373,8264965591174996852832),(1374,76775645023141754001875113),(1375,1747451636101980164),(1377,828762948696899750),(1379,4706048928651060985213798170566822),(1380,9150598490336890331256),(1381,202865734369302),(1382,9150598493085333971064),(1385,9408956492908697215096),(1386,9150337241971252297848),(1387,9408924972660718698653),(1388,9335178533710396661980),(1389,9335137995816191828137),(1390,623994323909329235073576566948),(1391,1157562008867946598),(1392,616563963369094323335022846103),(1394,84628017435285879810891796),(1395,1116979577059778585),(1396,636378257774015576790543966358),(1397,1148554809747890345),(1398,9297983259302731743356),(1399,8560226109437797523465),(1400,70125372315538792245166215),(1404,1008905283181117465),(1405,17114833087),(1406,235311528403038),(1407,136901613240372),(1409,1080995317645164711),(1410,139104395649177),(1411,140204712976574),(1412,8560320698774204096645),(1413,77077581330115492394139817),(1414,8560127020898335375496),(1421,981897982156275784),(1423,8892407130847169839230),(1424,810742502202318983),(1426,1139538264443338925),(1429,9408884439714383716527),(1430,136354743648309),(1432,136902620217416),(1434,136901278040116),(1435,98964100350004),(1436,136905304703072),(1440,1153061709319626935),(1441,1153061709319733421),(1444,139104932913321),(1446,1026900988382969909),(1447,139650057355385),(1451,1040433780786299047),(1454,8301967182756440096913),(1455,127008962584740),(1456,62568921720526025079791752),(1459,1044962122512277637),(1460,70126220757662196286144644),(1462,1860056471602651158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722803,get4 s2722803 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722803 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212441681ab0fa5 0x6a400081850362 0x20240d587ca8363 0x40c281b11026) (w 0x7043da41858352 0x1ca20adc15b030a 0x102c5964185942a 0x102c39541a98002)) (q (w 0x6a40ad41ab881a 0x6c620587c08353 0xae4000815b0352 0x6a60a8874e82b7) (w 0x54439f41b39066 0x73e206872a8383 0x10a0b2c2b902c9 0x59415c81e38826))) (q (q (w 0xb2c2ea416582b6 0x7ee06682ec83f3 0x1d22100c27907c1 0x10043d9421d8bf2) (w 0xa1e0c185188453 0x2052151c4d9151d 0x8b2166c8350812 0xad44b9822d8556)) (q (w 0xb7e13a88c485ab 0x2092171c08512ed 0x11844c243078b3a 0xc6e20588248613) (w 0xd4e15c87b30b3a 0x84433e435987fa 0x2784181870510ba 0x21943b28aaf0ef6)))) (q (q (q (w 0x102c20488131092 0x188c51543698c02 0xe9c1eb82e306eb 0x113c45f84870eda) (w 0x144265885d0a1a 0x10240ad881313ea 0x9e4179884910ca 0xc241b0836706d2)) (q (w 0xae40848043057a 0xd6430085b30872 0x1fe43d242e3834e 0xb8c184c6010816) (w 0x6ae1ac80010356 0xae4021840902b5 0xb8e30087f902b7 0x1db41d3839706e9))) (q (q (w 0x14422788bf090e 0x212442e88650a1a 0x102c40981cf0f2e 0x1adc5578b410812) (w 0xc244fa85cb057a 0x10c0008443057e 0x1fe40d582e30572 0x200c28241cf8c02)) (q (w 0x223c13c82fd1112 0x25dc2e186af100a 0x162c3fc81ab057a 0x102430082b90b1e) (w 0xae4021858d0886 0x18043fc815b039e 0x6ae2d1881a82b7 0x72a0adc15b06b1))))) (q (q (q (q (w 0x12da0e7ca9700d6 0x56a171c48916ae 0x130c17a415b881a 0x275c1ca84ae85eb) (w 0x224a184c37907a6 0xfc4c04359857a 0x254430d403f908a 0x10ac1ad436982ee)) (q (w 0x1b6c56d868c86eb 0x131c26d86ab0d3e 0x169c52785990dce 0x166434f43778b3a) (w 0x13e1db804e86f3 0x45a1c6c4df0931 0x82c350439780da 0xdbe0e9819d06de))) (q (q (w 0x7241c0806316d1 0x18e077827b032e 0x1b9a077c0010f65 0x168c373427b8b42) (w 0xeae2f4855a8703 0x28a21d8c1dd0ac9 0xefe442887d10a6 0x1aea1eac59d0dcd)) (q (w 0x16643fe43e18802 0x43c4a789b68837 0xb2c2e9410f815a 0x60425b86da886b) (w 0x174c12e85390a76 0xfec06881010d96 0x1286187830d0622 0x1de225dc40314a1)))) (q (q (q (w 0xff454844d38802 0x43c22583788a07 0xdac08881511546 0x1b6431b835f06ca) (w 0xddc36b89110766 0x1ff434884030dba 0x85400b863e8a17 0x36c06988e1035e)) (q (w 0x1a2c165850b04aa 0x193c336848d060a 0x244402889130db2 0x1b7434883770dae) (w 0xf52182c7fd0806 0x1b2c3fe80d11346 0x10a44ff83fa8a17 0x52c3ae810f0202))) (q (q (w 0xc14365850b0222 0xb24187830d0766 0x244436c863700a2 0x1a441bb86d70d52) (w 0x140c3fe84030dba 0x138426f84e30d1a 0xd7c1b583650972 0x12bc103855c8203)) (q (w 0x4045a6410f8966 0x1734188830d021e 0x2a6a182c56106ca 0x1b9c0b683eb080a) (w 0x17340878101060a 0x1b742b08311061a 0xdac1b2835f0806 0x1b040aa86f88203)))))) (q (q (q (q (q (w 0x1b2c168875d02db 0x100c36e82810d0e 0xd7c1b283fd1522 0xa140b6430586d6) (w 0xff454884030dba 0x1d741b5835f06ca 0x55c1fd416d85a2 0x158c2d380d10d9a)) (q (w 0xc3c186816d0ffa 0x1b6c182868d098a 0xae42de41578202 0x8dc203859703b2) (w 0xc4418281570d96 0xb242e6836b061e 0xae430441018202 0xff42e685610b4a))) (q (q (w 0xd7c1b284d30202 0xd9426983d506d6 0x23fa080c35f06d6 0x17520abc66d0dde) (w 0x12e453b416d8f5e 0x1d7436d84af0942 0x113c22c85390a76 0xc3418885d50ba6)) (q (w 0x1ff41fe8a910202 0xdac1b2835f0802 0x130408786da8203 0xc3418885610972) (w 0x10043fe85cd06ca 0x1b344428100860b 0xc1420087fd0b4e 0x1d7423883788203)))) (q (q (q (w 0x1a8c20087fd0296 0xdac1b284bb0202 0xd941af850306be 0x13dc474410186d6) (w 0x1ff40008378860b 0x1de418289dc86f3 0xc2c18885610b32 0xd7c1b2836b1636)) (q (w 0x103c3bc43058b7e 0x2724182869f0002 0xd941b58b1b0202 0x13e4474430586be) (w 0x460a8801087ab 0x2a440a882b71545 0xd9420986dd0816 0x9ec1fdc36b06be))) (q (q (w 0x1a3c1fd838084f7 0xc2c1af85bf07aa 0x198a1c0c5610622 0x29ec22785330852) (w 0x1a8c2d885e91276 0x15842058a91142a 0x27241fd81e30db6 0xdac1af83650202)) (q (w 0xe0434f828f060a 0x43c26f8b4c8703 0x15843518a150db6 0xfec373830d0622) (w 0x102c54881011392 0xc141b5835f06ca 0x7642eb824287ab 0x24ec23b82e90756))))) (q (q (q (q (w 0x17a44ab859709be 0x9ec34f81650b62 0xfec1c0840b07aa 0xc3c18583110ac2) (w 0xd7c1b281011392 0x9ee182834106d6 0xd7c08089c906f2 0xbb2080c36b06ca)) (q (w 0x166a174c23704da 0x136442e43058b6e 0x9bc0ca81c286f3 0xeae53c88e88703) (w 0xdec0bc801b06ad 0xf56474849503de 0x4121fdc5990e59 0x544001440580ae))) (q (q (w 0x101e02a88cc8007 0x1cbc2058003106d 0x21ba001c8650826 0x168445344598896) (w 0x116622c875288e3 0x5e223bc9ed04b5 0x1286122802503d6 0x284225dc1510e5d)) (q (w 0x134e13c84c18c06 0x137c2448b1f11d1 0x12ec22c4503943e 0x192222cc40b106e) (w 0x27426086af0b52 0x148c10082791552 0x1e7c0a587030fba 0x16541ed8503109a)))) (q (q (q (w 0x1cbc3d483e90b22 0x1004414840f102e 0x125204ec837146e 0x140e27882018a4e) (w 0x26c285c21f1241 0x8428a84cd0e12 0x1f1c24a80c50036 0x218426c883702ba)) (q (w 0x286a062c8170f52 0x1e7c0a587dd0a46 0x16a42d684df109a 0x16442ca8503018a) (w 0x2741ae831d07d2 0x205c41b872f0f52 0x2762008829081e 0x1d4c04e81eb02f5))) (q (q (w 0x102c41b82450976 0x1c2204ec4590942 0x1a0c487864f0232 0x1c0c3ee891904f2) (w 0x211c430879f0656 0x10c0b2824b109a 0x14422c809d0bf6 0x103c20088171052)) (q (w 0x574397840b106e 0x104c3d4824510ca 0x104c432409d90ca 0x1c2414789f6818b) (w 0xfdc0a881550ea6 0x214490417b8e5e 0x8c400d80210126 0x314238817a8037))))))) (q (q (q (q (q (q (w 0xe0018865013a 0x1dc4205814b106d 0x219406280030e5e 0x1ea40b78b4e8007) (w 0x169c1ff881709b6 0x1664433409d8006 0x5ee02889ce818b 0xafc3e283b90ea5)) (q (w 0x1b64310815d0572 0x314201872f013a 0x27600189910006 0xd5a0f5c4371405) (w 0xf3c1dcc33500ae 0x20a400080c487ef 0x8a001c003013a 0x12241c6402383da))) (q (q (w 0xe362358888813b 0x113222cc2b911b5 0xfca235c35d06ce 0x37c4388363127a) (w 0x1af4434851288e3 0x1e3c57f84710cf2 0x137c24485af0ca6 0x11c650f85390766)) (q (w 0x1eaa250c1e30f71 0xe3c06880df11f6 0x10c3dc87e9097a 0x103c20981650e26) (w 0x14e412f8b43112e 0x293449a8971089e 0x1ecc3e185e90b4a 0xb6212fc7b70802)))) (q (q (q (w 0x112c023438f9686 0x104c3da8713071e 0x97c3e185e90816 0x1e3c3cf889684bf) (w 0x169420986530e26 0x1ecc12f81e30f72 0xe3e3e185e90802 0x110c22580470f69)) (q (w 0x11b457c45038e26 0x29344b88a2308c2 0x22345a1852d05ce 0x1eac20987130a06) (w 0x17342d2825f071e 0x77a12fc7c30bd2 0x55c12d438f8416 0x28542504157830e))) (q (q (w 0x97c3e289750f7e 0x1efa281c7c3112a 0x78c3dc8a150f0e 0x1f0c12f87c5112a) (w 0x78c281816483c7 0x78e3e188950682 0x104c22580470e25 0x28543df85f90496)) (q (w 0x1f0c0b2825f0f8a 0x1f0c25088950682 0x11e11481e3051e 0xfe41b7886b0d41) (w 0x33e00280ce83c7 0x2cd2125c4030e25 0x2bfc2d74047808e 0x161c0f9838e84bf))))) (q (q (q (q (w 0x1f0a1b7c29b0b12 0x8c4463438f8b32 0x8a650a82288943 0x22142cf84ff0f6d) (w 0x11c0eb84ff8d4a 0xc94248878c8a07 0x248403b80270436 0xfa409a82bb055a)) (q (w 0x9ec1ee80c1023a 0x1bd43ac8231080e 0x10cc39b81550296 0x1ecc38985030852) (w 0x8a43dc84010826 0xc0a09ac0470682 0x1b1210dc23505ba 0xa5c4c48921033a))) (q (q (w 0x29bc2ea853905a6 0x136448b876b11ca 0x10cc39b8a150f72 0x11c30187bf0a06) (w 0x11a114c7590f56 0x6c414a427b89fe 0xab62098712852b 0x1c4a14ac7c1052a)) (q (w 0x27dc37a841302aa 0x6c43da82950eb2 0x6e20d8c7c10be6 0x13643cf87b908e2) (w 0x1f042f98895008e 0xa44389828f0f1e 0x248214ac7c115fe 0x1ec43cf87b90aa6)))) (q (q (q (w 0x1d6417285e5081e 0x17cc14a844f08aa 0xa44389828f0f1e 0x1f040d88aff0f66) (w 0xb4e4a68a0c852b 0x2b5a14ac295166d 0x1ddc4ec84e50912 0x1ee43cf8894864b)) (q (w 0x1ecc14a87bf064a 0x1e3c148871315fe 0x10043e081b1051e 0x10043e041b18f82) (w 0x1cdc205869a852b 0x1f0420987130362 0x6bc12a85d48363 0x6e627881b8864b))) (q (q (w 0x1f0427e828f0ef9 0x1e7c0dc825e88e3 0x180c0238a0b0f72 0x104c38984710f1e) (w 0x6e63e084010f66 0x248415d85490c25 0x97c2a48a1e84bf 0x1bd439b82351242)) (q (w 0x1e7c3dc815502a2 0x1c4c0dc8aff0b5a 0x16fc20084130f66 0x1e3c3e08603008e) (w 0x15aa0dcc89708e2 0x1af40ee825f842a 0x1e2c16582cf1462 0x1424217842b02da)))))) (q (q (q (q (q (w 0x1ecc229850301be 0xecc26c80510802 0x2bfc3c78713112e 0x1eec3d6828f0522) (w 0x1f0402381b10f8a 0x97a0b6c1b90f7e 0x6c250425f89b2 0x1af412f878f026a)) (q (w 0x1bd44fb85a90f16 0x10cc0aa8a310e6e 0x1c4c2298503085e 0x1eec20084130f66) (w 0x774168875902da 0x1f0402382cf0f5a 0xecc0d887c50596 0x6e44b81b90f7e))) (q (q (w 0x9ec23e83b3112d 0x1f04023842b08a2 0x1c4c19483f4826b 0x225c20084130f66) (w 0x115c2e886e911c6 0x6a12fc7c10a7a 0x6e43df825f026a 0x18d200dc1b10f8a)) (q (w 0x104c3d9871308a6 0x6c43e2801b0802 0x67c00a401b8f82 0xca4134868101ba) (w 0x1eb41f783ed01a2 0x238c3ac82dd0f76 0x1ee437487370296 0x175421784330856)))) (q (q (q (w 0x1ecc2298503142a 0x1eac0b687c1008e 0x6c43e288970036 0xa5415681b90f7e) (w 0x3f43c240158f82 0x48c131826910f6 0x19241ae810e81bb 0x3dc11486e70912)) (q (w 0x19c42df80d101fa 0x136402885090cde 0xd0406e8ab30f1e 0x6c3d580150592) (w 0x27dc2d48a150f72 0x10cc39b814b0eb2 0x1c4c0aa86f502da 0x1eb421587bb0826))) (q (q (w 0x6e43df8503085e 0x1f1414a87b308a6 0x563e080470362 0x1cdc00a82bb09dd) (w 0x140c50a84330f72 0x1f1414a87b308a6 0x6e43df80470362 0x1f0400d87ab02da)) (q (w 0x142c4364015912e 0x1f0400a8b348037 0x11e077838e802b 0x222406ec5271379) (w 0x1ed40a8824a81df 0x211401f833c8247 0x4d629489bc807f 0x5b610f808503e1))))) (q (q (q (q (w 0xfa20d8c5eb13cd 0x30618c83dd0182 0x48a067c00b019d 0xafc1c7412387fa) (w 0x48c39b84010f82 0x6e619189b68247 0x1cb20f8c20b0ab9 0x7fa114c7a70526)) (q (w 0x10120f2c29b03ca 0xb5c3d041ff878e 0x136c2d3424b9312 0x1c7405a874084bf) (w 0xc7c039838884f7 0xa5619a880e80e7 0x14d42108a3f14bd 0x12540b983e90706))) (q (q (w 0x2d7c1ee80c30cce 0xa54584869f0632 0x9aa156c4e10912 0xaee0ce892f0416) (w 0x12241ee82a10b2d 0x7cc24b42d1846e 0x6740ef81f382e6 0x3a16bc2d10912)) (q (w 0xd3218fc8eb0b66 0xcf42cb831f13c6 0x2cac15d80fb014a 0x12c41cd81f303be) (w 0x2c16882d70966 0x32052c2370912 0x165c1ed88890402 0xcf401e826b054a)))) (q (q (q (w 0x281c0ef8237095a 0x8062a38489138e 0x67c0bb841b0d3d 0x126430d830a854b) (w 0x15bc41e82a485a3 0x12cc0cf82d10a4a 0x125424480a50402 0x12cc0cf82d11376)) (q (w 0x80605284890402 0x67c186817705a1 0x29424484b1095e 0xb5e08086aa854b) (w 0xb9a18fc2d102ee 0xaec135886b03e6 0xc7c0cf84b3007a 0xa9405282370912))) (q (q (w 0xab441e841a83e7 0xc6424a85250ade 0x7cc10082951612 0x7ce0528489054a) (w 0x10fc1bb420187fe 0x14441e87fd09b6 0x12bc36e856f0302 0x1a44201849512a6)) (q (w 0x5dc4dd868d061a 0xb4418f815d02de 0x80424481f3014a 0x29419d880e814b) (w 0x126a052c48903e6 0x217a0f9c1770642 0x1d5a100c0010b32 0x9b4131829585b6)))))))) (q (q (q (q (q (q (q (w 0x16643d342a5846e 0xaee3d282ad8002 0xa9605284a90549 0xb8a168c38311b5) (w 0x2594155875712c2 0xb8e152823704da 0xd9c2ae430d8186 0x16643b743218b7a)) (q (w 0xdde15687988677 0x1d5a09ec1730279 0x12240cf84b70416 0x9b413142a5854a) (w 0xa960cf8237054a 0xc162a883050019 0xa9416b80cd05d1 0x29618680a509ba))) (q (q (w 0x1252152c5a110c5 0xde440942e99112 0x272186c9830f4a 0x122444482e914ae) (w 0xc6409a437989be 0xd741b08474826b 0x3c60788644871f 0x2d0208fc11f0281)) (q (w 0x17d442143c78bde 0xfd62718b6687db 0x4a216fc2db05bd 0x3341b4412985b6) (w 0xfde27383f686d3 0x4fa075c4cb01d5 0x7941b7413f8986 0x10162ff852a86df)))) (q (q (q (w 0x5ea16ac60705a9 0x130c515417b8996 0xd5626c83548837 0x212a027c1a7009d) (w 0x217a215c815098e 0x29b221fc7a709ae 0x372238caaf04ea 0x13443d340dd862e)) (q (w 0x7f425844759082 0xb5a248c58b1202 0x136c3d344a18012 0x180c36144a9902a) (w 0x131e1368ac2895b 0x1e003800b00dd 0x7fa037c1eb1485 0x9e449941ff80ee))) (q (q (w 0x139e2cf87d089a3 0x44227fc59d0f85 0x154c4804503924e 0x146620788148a27) (w 0x976470853704b9 0x712291c5ab0f85 0xaac140852b916e 0x1e9c299c16f09f6)) (q (w 0x1f0c53e8181030e 0x14aa29bc59d0fe6 0x14ae140816f0556 0x1f0a2a1c1550e0d) (w 0x151e2ce87f302de 0xda2a6c14b0edd 0x2c341cd830103c6 0x8f443d88ad116e))))) (q (q (q (q (w 0x65c575827d0b26 0xc060b881cc83c7 0x82c19e803d11b1 0x153e435839b0116) (w 0x55a2adc33d13bd 0xb4a0abc0df08a6 0x178a169c5f10a8a 0x20522b1c5b708da)) (q (w 0xa22b5c84b142a 0x8dc39e459b881a 0x54c38342e385c6 0xe161c280968b5b) (w 0xc4c1d388830ad2 0x200433c83470692 0x212c134832b040a 0xb8c14a84530c12))) (q (q (w 0x1f6c3f78129054e 0x12a440a85a5048a 0x247c10f83dd0082 0x16b4029805d0d3e) (w 0x103441a8411022e 0x50a094c7510b36 0x5b44498085071e 0x1b4c43386b10ede)) (q (w 0xfac1d383b310be 0x220a171c91f106a 0xd2c23e83130852 0x169c36b89110d52) (w 0x1dbc449895c8853 0xb8c214844f08aa 0x8ec4b2891f0252 0x174029869f07ba)))) (q (q (q (w 0x12a408b80410b5a 0x103441a8411102a 0x218a02ec59b0ea2 0x17602e81298826) (w 0x1822171c5ad0ea1 0x12dc2b9891f0aa6 0x1b64336825b0302 0x3e417186c10b4e)) (q (w 0x16941f5846b067a 0x164c00288350952 0x20543d3875b1096 0x1fc207cc2370fb6) (w 0x41c07c83e90646 0x1406883eb0b2a 0x41e0fd87f281f3 0x103402e859b01f2))) (q (q (w 0x27e40a4876e81f3 0x1d44206883501f2 0x176208812900ba 0x10f40c082b314bd) (w 0x114c0a8875111ee 0x20d442280df10ce 0x10241a887db104e 0x30c05289b107fe)) (q (w 0x18434f817907ba 0xfdc06e813516be 0x10fc25484750632 0x3e63d384c91096) (w 0x1a7c210823b145d 0x122458488c11406 0x1d42094c3db0632 0x26c421e82b382a2)))))) (q (q (q (q (q (w 0xf6c0948179004a 0xb341ab833114be 0x4d406e83f701f2 0x11d425c8b5f0632) (w 0xf3c264884b09b6 0x1cb43d3843f0952 0x28ba07cc4a90822 0x297c11e85bb07b6)) (q (w 0x12244e38a3f03be 0x150a09ac0dd026a 0x12a4208872d01f2 0x3e4204883481f3) (w 0x1e2c52e40f98952 0x10443968409106a 0x4d43ed83ff104e 0x4d607c884510ce))) (q (q (w 0x13fa166c43d1361 0xcd406e8a5f0252 0xe2a06ec1350662 0x13fa094c9b1069a) (w 0xe0c09483dd063e 0xc6424a88e903de 0x374244833516be 0x2d7c18c83d48253)) (q (w 0x4d609480dd0912 0xb8e18b8aab0929 0x1334383805713bd 0x1044204872d106a) (w 0x1254474851505c6 0x2945af831902ba 0x37442f8129026a 0x37607c87a70912)))) (q (q (q (w 0x100c41382b700b9 0xe0202ec2830192 0x4a616f869f0066 0x270a09ac54711b9) (w 0x65c07242df8896 0x11e1f5804681cb 0x52111c22f0445 0x136c4dc40158b4a)) (q (w 0x138c0b58062845f 0x1ac00e817480c7 0x1f7c11381e9069e 0x2c2c0b58063038a) (w 0x65c52584e3007a 0x5402387c0803b 0xf3c0348088802b 0x5409187b2808f))) (q (q (w 0x18e0328300802b 0x1d5a032c3630d99 0xe4c04640699296 0x264049837d07a6) (w 0x1fa029c08100a6 0x87c440809906fa 0x8b4181408d83a6 0x1a143b041238c06)) (q (w 0x520bac2c905ca 0xae400a41e98eae 0x8b62d08014844f 0x1fb448f80c30251) (w 0x4a615588b70dca 0xb8e00085330fe5 0x151c09489410fb5 0x10ac02e872d0fe6))))) (q (q (q (q (w 0x212c17188150656 0x138c29541298002 0x64c3ab42e38252 0x22c4195884b0603) (w 0x1cb406f82e30302 0x1fca18bc00100ba 0xb8c3f943318002 0xc42171c0010602)) (q (w 0x4d403181270186 0xcc418b881509f6 0xa0400082190322 0x18e3ab82e30252) (w 0x18c3ed818f0ead 0x18e00082e30252 0x1024093c1511069 0x2bb43a54129902a))) (q (q (w 0x159a09ac7db0ede 0x1fcc0fd813508be 0x2514134886701a2 0x4d63ed823704da) (w 0xed2171ca2515d9 0x12c40a87070812 0x17439687a700a2 0xc5e0c089b48603)) (q (w 0x10416d8aed0601 0xc0451287068603 0x57418b80410096 0x3e402e872d0f4e) (w 0x26fa180c1fd040a 0xb8c15343318186 0x1040fe82050602 0x57418b804b0e0e)))) (q (q (q (w 0x8dc0cd833104a2 0x174396826d01f2 0x52c41a404b8f4e 0x1dbc02e872d0812) (w 0xc5c02888150096 0x66c198825102ba 0x3e43ab82db026a 0x9b402e872d0f4e)) (q (w 0x12e1f587db046e 0x12c431840b024d 0xadc3a8805d0e5a 0x26a41fe88348097) (w 0x1cb44d681fb026b 0x66e413823700ba 0x12c0cd82951345 0x49a025c7db04da))) (q (q (w 0x1740cdc72d07fa 0x1dbc170875683fb 0x26bc02e872d028e 0x6e426e82d085c7) (w 0x212c09a8369005a 0x95c06f8187104e 0x4d602e872d04b2 0x78416580d30311)) (q (w 0x5ec28f886704b6 0x212c2f08051030e 0x13742bb856d102a 0xe0c0fb88db09e6) (w 0xda40168a99123e 0x193c09a87f30646 0x4c2d386d90cda 0x164c2ca823b0d3e))))))) (q (q (q (q (q (q (w 0x1cb43ff88550b1e 0x41c009c33100ba 0x37627080dc805b 0x37c06e85371095) (w 0x17439683ff104e 0x120c034410781f2 0x20d4383876f11e6 0x1cb40a8814f028e)) (q (w 0x41c00389af00ba 0x174016869f02fa 0x12c07c82e30026 0x299a016c3310f4e) (w 0x51c383876f1312 0xfa40038023029e 0x7ec34f83dd020e 0xaac4d7805d0e5a))) (q (q (w 0x4c48f8251056e 0x1e9c02580f905c6 0x1e3f9802d0662 0x4e02e81270e59) (w 0x1fca011c3fd135e 0x1024009402d81ba 0x116c308835480d3 0xfbc16580af0166)) (q (w 0x21c4161825915ca 0x1b3436a866d0c6e 0x217c2d385090db2 0x1dbc48a82d510ce) (w 0x14406f87ff10aa 0x174396879f1096 0x4c0348815028e 0x1c01580f90f4e)))) (q (q (q (w 0x1cb40258023104e 0xd8a003c9af00ba 0x13745034013830e 0xb440a40238912) (w 0x209c3cf8128805b 0x1cb40a3876e80d3 0x293a06ec9af00ba 0x41e06f885f1286)) (q (w 0x113c08380ef0fe1 0x297c22083cb090e 0x1cb4034884b104e 0x28c037412980ba) (w 0x21c2338b5d0282 0x8c0fa849a80df 0xbe4449809702e6 0xf943f8848900de))) (q (q (w 0xf04043848707ce 0x212c06e800708ce 0x1c1c3d3804b00d2 0x17439689af029e) (w 0x1be2db85e28047 0x244457284e90695 0x14436c86d70c6e 0x118c24383a70b4e)) (q (w 0x8c094843707b6 0x12c07c882701ba 0x26bc0a787070f4e 0xa62011c05d0e5a) (w 0x12fc30840a38596 0x2cc09580a306aa 0x18dc1618ae5015e 0x1b5422e845b0cda))))) (q (q (q (q (w 0x41c42f86d90d9e 0x17dc303825f10ce 0x12c3ff88550046 0x1cb441389af0f4e) (w 0x1a4425802d00ba 0x174396804b135e 0x17439681270f4e 0x8e4d781fd135e)) (q (w 0x102c41a8151135d 0x174396802310c6 0x24842858a668047 0x1a62d08840805b) (w 0x47a06ec4130e41 0x41e4c4822b1126 0x98c3fb801d1579 0x52c404401d832e))) (q (q (w 0x48c449875f0816 0x103c38d8285056a 0x48e2078810823f 0x47e2098015023e) (w 0x224c17085290abd 0x168408f412785f2 0x4a61478786823f 0x16042c483951635)) (q (w 0x1e8c292843b088e 0x180c0b284f1080a 0x5062008806826b 0x47c40a8129026a) (w 0x69208fc123081e 0x103c0a041238406 0x4d610088228253 0xb603080710059)))) (q (q (q (w 0x9a2030c26d0029 0x2052038c0350066 0xadc00a41418b32 0x209c031800682fb) (w 0x94c343804a800f 0x1cb2025c0150b32 0xae4025406380ba 0x440e404b802a)) (q (w 0x69600088188313 0x520f0c0011035 0x17cc2ae41f78956 0x2b7404e41fd8c06) (w 0x8060bc84df0912 0x1f34101c8fd0085 0x8ae26f84130802 0x2482136c40b0f9d))) (q (q (w 0x8c4203878d040e 0x5540a886f70e72 0x12241368a0d051e 0x103c209871509be) (w 0x8ac0fb42998802 0xae60eb890883ef 0xae2168c4010f99 0x1f5c53786ed0d52)) (q (w 0x1b0c33086030fba 0x283429c84010f9a 0x7dc26f848904da 0x7dc26f86608573) (w 0x1364434891285ab 0x122450685390766 0x152415842e189be 0x23b416182e10fae)))))) (q (q (q (q (q (w 0x1f7453786e90dd6 0x1f2c3e6805105aa 0x104c20784010e2a 0x1f6c15c84330e72) (w 0x9b450685390456 0xa643c884df0912 0x27ac50b41f783ee 0x104c396419f833e)) (q (w 0x5fe570817e8457 0x16dc1308379001d 0x74c24486670642 0xa66052820103aa) (w 0x7da15cc39507a5 0xb0c17042d589a6 0x1ba437588ed05c7 0xb8e49282e285f3))) (q (q (w 0x285c324829906c9 0x12240fe886b06ba 0x28842f985fb09be 0x67c19e41fd84f2) (w 0x6742aa820b120e 0x9e4200840f03fa 0x137c0f1801c833b 0x283416a819d04f2)) (q (w 0x760fb84df0912 0x1ba0cec0a51149 0x740ce406f88c2 0x102c40c419d83ee) (w 0x10040ce84130086 0x760fb801d014a 0x5fa0cec5a111a1 0x5fe2c988ad07f2)))) (q (q (q (w 0x9f457485db04c6 0x67e2768783032e 0x9f4131817f04d1 0xbea0bfc4ed032e) (w 0x78e2768783032e 0x77a0f6c1ed012d 0xcc03581ed0536 0x78c54b81c50396)) (q (w 0x7c41d189ef032e 0x21ac45685930fee 0x103c0cf817f0416 0x392035c27d09da) (w 0x1fdc03580e58226 0x82c43588ad0b26 0x5fc276827d033e 0x7b4238406b881e))) (q (q (w 0x3940f181c5039e 0xe741c8819704fa 0x103c27683f9067a 0x22d4350887b007a) (w 0x13b413e819700d6 0x1ae00e84e6807b 0x62a01ec03d0fb6 0x2d2401e40e58be6)) (q (w 0x103c0b287cc807b 0x7403587db0802 0x22e45374113807a 0x67e16d893e82ff) (w 0x1cb20e5c2790225 0x1d5a0e7c5a10086 0x209a0f1c237033e 0x59403441ed8b42))))) (q (q (q (q (w 0xf400e85a31036 0x5201ec40f0802 0x44c0e5803d03c6 0x1a62cf882a807b) (w 0x10a089c4130e3d 0x740b284130512 0xf420784e50fd6 0x1ae168806b0fb6)) (q (w 0x5400e80430355 0x282c13f84e5107a 0x148a0e5c06b007a 0x139441e81cb003a) (w 0x1684035803d0802 0x1394035883d002a 0x7601e8603007a 0x12b201ec59f0e89))) (q (q (w 0x8b4433406b89ca 0x5443a982b70086 0x102c41b84130e5e 0x152450f86128397) (w 0x187a0f1c4e503a6 0xc7446d41cb8396 0x7c62448497013a 0x3940e541f782de)) (q (w 0x2d242cf806281cb 0x15bc2e388da80c7 0x28ec0b7831d092e 0x18c3908489143e) (w 0x102c38f826709da 0x18c0e7801480c7 0x2a1a031c4010e3a 0x168411441cf8086)))) (q (q (q (w 0xa2400a8293039e 0x104c03141cf834e 0x9045174063839e 0x2c425841cf8b6a) (w 0x44a058c02703be 0x154452041138816 0x13ac26f816483fb 0x8a620088188417)) (q (w 0xc7438682b912bd 0x8444b78a130d62 0x114c0bf89050a2a 0x25ec4a3853908f6) (w 0x94c1a083eb143e 0x158426f8489003a 0x104c38884d90766 0xde2120c11300c6))) (q (q (w 0x90c133c30506c2 0x984330820103aa 0x2c2df82410396 0x44c50f897b000a) (w 0xd0424483eb00c6 0x158400e825309be 0x1ca4256822c8227 0x137c101872d0226)) (q (w 0x167c39641138826 0x18c089872102ca 0x226c54383410826 0x232404e40638826) (w 0x32606480148227 0xf2120c009061d 0x79c03f403d82a2 0x128204ac099012a))))))))) (q (q (q (q (q (q (q (q (w 0x26a440c41e7801a 0xa4e01e806284ff 0x44a0f3c00f03cd 0x1a2089c4df0912) (w 0x60423b429989be 0x82c14c80228537 0x1a2105c01509da 0x424101815d03e2)) (q (w 0x82c36180631122 0x12c214cc01500d6 0xa6c15cc4b30a9e 0x136402880df07d6) (w 0xa6c24480688537 0x18c03588310532 0x1d8c448840f1012 0x19840e586c30d62))) (q (q (w 0x1a600e80150416 0x82c361859f1121 0x7dc4154299802a 0x1ac034879b0532) (w 0x4241058203002a 0x1ac0fb406980c6 0x1a411441f7802a 0x272c15c40698816)) (q (w 0x7742b286c90c9e 0xb3c3b0845708a2 0x174c43b84350ba2 0x57417c83b309b2) (w 0x100401181f11046 0x19842fd85390396 0x122426f8a21143e 0x14040d389a900a2)))) (q (q (q (w 0x11ec031801d04a6 0x1ac142834100d2 0x27920f8ca19002a 0x13b45a4840103ee) (w 0xf415941f183e2 0x13b45a481f7056e 0xf60348063002a 0xa4a0fbc2b70e69)) (q (w 0x14415b874d05c2 0x19e435e815103ee 0x80c0e580230f16 0x7c400a806b0cc2) (w 0x18c01e80690212 0x554379403d803a 0xa140a587310d82 0x1a4031803d0b52))) (q (q (w 0x1a40318151002a 0x5201ec015056e 0x32c00a406b858a 0x7c600682408197) (w 0x1cfa101c6610029 0x103c01e8015056e 0xf6031806902a2 0x96c3b082c90289)) (q (w 0x4a2034c9a504ae 0x42401e8245031a 0x6340d5414580c6 0x18c084803d048a) (w 0x6d459081a08357 0x1554510820b920e 0x272429785c50736 0x10ec2238a13013a))))) (q (q (q (q (w 0x287c00e825307ca 0x9140c6840b1032 0x6ac0318109007a 0xe6c2aa820a8453) (w 0xf4122801d04a6 0x141fa855a8417 0xa7418242418912 0x77c2ae888b0a5a)) (q (w 0xa4e26f8489164a 0xa661ed85b3145d 0xa64174852d1391 0x2c14981d90486) (w 0x9040bc81b50f1a 0x94c5108b250416 0xf4122818d003a 0x137c24480630212))) (q (q (w 0x43c1038ac6836b 0x6d2087c55d121a 0x287c0a283410bf6 0x6ac2058819043a) (w 0x42401e8245031a 0x1e620dac22900c6 0x19a40cc8925016e 0xaa40e780690616)) (q (w 0x72c48381df0302 0xe7c1cd83a30aaa 0xecc50f801d04c2 0x20640a2821d1046) (w 0xf4122818d0816 0x24ac30d80630212 0xf8c189848909be 0x1a60d581b5013a)))) (q (q (q (w 0x156c00582af0485 0xf4122801d04a6 0x27626f84890682 0xa7401387e10161) (w 0x1a44e48299013a 0x137c0da81131256 0x9140c681ab0912 0xd040318109007a)) (q (w 0x79a013c401028a 0xf2034c43b088e 0x9c413809d8b42 0xe6c13340b18802) (w 0x90c0e989071402 0x9c002820103aa 0x25ec005803d048a 0x2c41f5840f09be))) (q (q (w 0x2e00e82530912 0x19a2089c627157d 0x2c0c0825b05c6 0x7406f81a700a2) (w 0x103c40a80630ac2 0x2744688a1f0162 0x1554490400b804e 0xa3c0a8810f0ea2)) (q (w 0x2c3d380e50b9a 0x158424484df143e 0x234403180b107d6 0x16ac013840f013a) (w 0x2e013803d013a 0x234416982e50a99 0x2c42f84e500c6 0x78c49040e5804e)))))) (q (q (q (q (q (w 0x1d440aa8707046a 0x62c3d3866b016a 0x217c07281cb0c06 0x9c01e88d1102a) (w 0x7403180b1081e 0x52005c09d0016 0x104c38d401d8512 0xf611189e8804f)) (q (w 0x16f2031c2850029 0x197c388409d8542 0x2c6205879b0826 0x1e9c0a881f70459) (w 0x1e6c20987110162 0x39615d80b18816 0x1e62087c3fd06ed 0xc0a072c0e507fe))) (q (q (w 0x8ec00a41458f46 0x6ae073875a8317 0x520dac2830029 0x94400a416982d2) (w 0x73e13980148397 0x520e9c2ab0029 0x30c00a41d9856a 0x33606680148187)) (q (w 0x520f1c24d0029 0x9bc00a41f78502 0x81e11b80148403 0x52105c2490029) (w 0x5bc00a421d8472 0x5ce0b9801482df 0x5e20bbc1770029 0x93c00a4179848a)))) (q (q (q (w 0x8a615880148447 0x52053c245014d 0x259400a422d854e 0x8e61768014846f) (w 0x5211dc8f30029 0x914163424192a2 0x2ae05580148487 0x52124c9a30029)) (q (w 0x1b0400a424d935e 0x94638b8014849f 0x1e02130c9370029 0x186400a4267848a) (w 0x2ee05d801484df 0x52014c0290029 0xcbc00a408f811e 0xa0654e801484e7))) (q (q (w 0x52141c7750029 0x9140c6427184e2 0xa1612286b6831b 0x5209cc2450271) (w 0x914021428986d2 0x28612280a08087 0x52149c4590029 0xa5400a40a5814a)) (q (w 0x7ce0f98014852b 0x5214cc31f0029 0x914067413d827a 0x7ee0fd8014819f) (w 0x52122c4c70029 0x276c00a405d80ba 0xa7616f80148537 0x52150ca750029))))) (q (q (q (q (w 0x12b400a42a78df6 0xaae2cd80148553 0x52003c0070029 0x8c00a42b18662) (w 0x5613f80148047 0x222a13fc22714e5 0x79a159c97100d2 0x206215ac43d0892)) (q (w 0xade3a0844302a2 0xae612d88790a1d 0xaee41184c51325 0x18c08482bf04f5) (w 0x1444898818858b 0x208c26281290816 0x1e64005881d04ce 0xb1e33489250626))) (q (q (w 0xb4614780630896 0x206c16882b7058d 0xb1e14780630b46 0x14e429d89fd1051) (w 0x158c1bf81e685a3 0x20a444585b105e2 0x85402282b885a7 0x192c022c1ad035e)) (q (w 0xb2c41782470cba 0x1f8c40f897705a6 0x1d8412b82c90bf6 0x96c06d80d301ae) (w 0x208c2628187058e 0xb142d1881b04ce 0x2c40e893900c6 0xada0d6c28f0f32)))) (q (q (q (w 0xaca0d6c1ad0896 0x2a42cb848b0a5a 0x15ec106813b014e 0x272415f8977055e) (w 0x3444b889350ac6 0x35c12d81750ec2 0x24e40c3806304f2 0x2c40e828f0f32)) (q (w 0x29e41485b10bf6 0x208c29c84c50945 0x1acc57d857b126a 0x61c41480a70cd2) (w 0x207414787991272 0xaea053c5fb0016 0xafc13d82b7021a 0x168c32d86b31036))) (q (q (w 0x18c08486650cd2 0xa3c3cc8939030e 0x6b42fd800b103a 0x9ec12340d7814e) (w 0xb2c4178109057e 0x207c06980a704ae 0x35c12d80db0fc6 0xa3c3cc818700c6)) (q (w 0x43649c800b103a 0x5ec08f84c50089 0x20bc086865d0c96 0x96c16580d301b6) (w 0x207c05380d704ae 0x24e40c380630fc6 0x2c40e828f0f32 0xcda022c06303da))))))) (q (q (q (q (q (q (w 0x131402283030422 0x29e2fd800b103a 0x57c12b82cb0571 0x34e29d8a7102c6) (w 0x34a06bc5fb03d9 0x13140c387e3103e 0x29a069c00b103a 0x16c457d80f50a72)) (q (w 0x34c41485a1104e 0x35c2d784f7100e 0x2c40e8187008a 0x208a069c1a7151a) (w 0x11454680d30982 0x25d440d40d3834e 0x208c2d085a3104e 0xb4405340d7808a))) (q (q (w 0x191c43a82570592 0x20740c3812902f6 0x7b406b80d30016 0x16e410e8596814f) (w 0x35e0b681e881a7 0xcac33c88cb1329 0x212414582f50986 0x127424482410626)) (q (w 0x1f642cf883f092e 0x1c1206dc5a1054e 0x19fc49440f582a6 0x1ad448888f50692) (w 0xcac26183b3132a 0x4a61208498821b 0x43443282710fb1 0x167c41f85a1142a)))) (q (q (q (w 0x8a44d585c0821b 0x219435f85530dc2 0x2a7c29c817f0aca 0xe0c1f483dd061e) (w 0xc7414484950a2a 0xfc403682c082db 0x19e40be88710032 0x12c419382050686)) (q (w 0x154c24884af153e 0x5cc10581df145e 0xc4c14488db01b6 0xc340b688e90612) (w 0x168406985bf0766 0x1e9408688490912 0x167c41f885d1066 0x16fc0b688e907c6))) (q (q (w 0x104418683b30b42 0x21242cf883f0912 0x103441987a5021a 0x217444c810902ce) (w 0xfa41c1849a8033 0x1b618e85950416 0x1de411089c5072d 0x47409281df00fe)) (q (w 0x1ff4076826f053e 0x20fc047879480ff 0x218c557859f04d2 0x6041038227046e) (w 0x132c4ca84a50fb2 0x1acc19580290f4a 0x167401140298d32 0x1c1405f80748047))))) (q (q (q (q (w 0x17fc0a2407583aa 0x114148871c811f 0x13ec0b7849c808b 0x209c2cc816681a7) (w 0x59a06dc109044e 0xd640a2411d8212 0x105c41241258bfe 0x59e2098824828b)) (q (w 0x1bf20b6ca871049 0x29c183417382aa 0x52053c7cd0f32 0x208c0228a110816) (w 0x5413f8824802b 0x14941744015814e 0x1f6a022c44d148a 0x32c16640a78b32))) (q (q (w 0x1044528858507b6 0x5542cc870682eb 0xf141dd859d02ea 0x5cc38e4175879e) (w 0xffc20881750002 0x150c3964173879e 0x112c21d804482eb 0x34e2ce80d2808b)) (q (w 0x5ee1ee83db03e1 0xffc0bfc1a51491 0x5ce2048173034b 0x2bc20d2c4090349) (w 0x15bc498405b80b6 0x3e402c41ad8ac6 0xfec22985250b32 0x29cc2088525034a)))) (q (q (q (w 0x1a02cc52507fe 0x1642cc859d03ee 0x34c02cc3ff0a4a 0x2bbc25240d38632) (w 0x1b3432788cb035e 0x13240c385a70db2 0x169a07cc799103a 0x196264818700ca)) (q (w 0x39403285991095 0x3e400083fb0002 0x26f424e815d01a6 0x13cc208831900b2) (w 0x8a02cc17307fe 0x112011c0010b32 0x17ac3f3857f073e 0xc6429281b110ae))) (q (q (w 0x5cc539840909e6 0x1161ff80591052 0x17d42f040238046 0xdba032c54b0b16) (w 0x34e27981730bba 0x11c1d282090121 0x34c18c84f300b6 0x2a9c2a5817306a2)) (q (w 0x11e18c80231542 0xd5c0e38579067d 0x16c0328123008e 0x8c129817307fe) (w 0xc6424e84890b16 0x52c1fd404789e6 0x16e0008aa70676 0x114000841107f5)))))) (q (q (q (q (q (w 0x6b419d81a50296 0x31c24e8047148a 0x16c2c5800109e6 0x6940118aa1008a) (w 0x5ba023c3190822 0x8c023805b8b3a 0x1140008059018a 0x13cc02d88dc808b)) (q (w 0x29a011c0450046 0x8c1ff87cd0002 0x6a2011c59d0096 0xd0444e883302fa) (w 0x11620780230812 0x6a2023c17d0e9d 0x20cc1a0889d0896 0xa9420780230812))) (q (q (w 0x12e022840f0046 0xa9420285ff133d 0x103c01184f30632 0x1782011c04b008a) (w 0x2d7c424404585b2 0x21743d2817902ae 0x1094208872b0046 0x24a025c3ff104a)) (q (w 0x1f6402582310262 0x219409d80cb01fa 0x109c09089b11126 0x15c0f3817b00ea) (w 0x8c002808103fe 0x52c3b681550e0a 0x1cac21281510e9e 0xb416b40058822)))) (q (q (q (w 0x21940ab87d8805b 0x1e9456980fd1092 0x224083824b09c2 0xef4199899d06ae) (w 0x2040ff8057000a 0x8c42e8319005a 0x52c3b681550e0a 0x1cac21281510e9e)) (q (w 0x161ff88250822 0xad41de850b1339 0x5543828023000a 0x5443a7814b0eda) (w 0x16208872b084a 0x21c2858133012d 0x1406082b5077a 0x544382876d0e9e))) (q (q (w 0x8c21281550296 0xe12002c4110e56 0x7a406b821f010a 0xa540308268805b) (w 0x15e06a86168097 0x1aa02cc52d0549 0x16e2cc87a70b3a 0x1cd408781510f35)) (q (w 0x100c388405b80b6 0x16e156879900b6 0x16e02d80b10f49 0x2d413d80010e9d) (w 0x1ae0a7870480cb 0x1db456684871592 0xd9c1ae874f028e 0x167420586010886))))) (q (q (q (q (w 0xff438e4075857e 0x1d4205872b0002 0xa3402d4075881a 0x41fe88068113) (w 0x24420588128123 0x56441140918812 0x16c1fe800103c2 0x24426d84cf09aa)) (q (w 0x1de40058a628127 0x21242068042814f 0x217441284c30163 0x24c1fe80910816) (w 0x111421c80a6816b 0x12e402d84050996 0x12f405840a782b2 0x29c2058825107e))) (q (q (w 0x24404983fd016a 0x222409c409180ea 0x2b642c5858d0b66 0x24e22181650a4a) (w 0x24c0a280150e39 0x1d4204860104a6 0x1ccc59640158ac2 0x110c00a86010816)) (q (w 0x562ce83fd00ea 0x121c0888ac90099 0x1434514844f0c5e 0x217403288490656) (w 0x102c02184431026 0x54204860101be 0x19615f83610b3a 0x21942f6852d1659)))) (q (q (q (w 0x167418d840b00ca 0x1962ce840b0e56 0xe9c29c8acb0ac9 0x24e23284870bca) (w 0x113c04283d7090d 0x83c0a3850d0eda 0xbcc049855910ca 0x18740c080df10ba)) (q (w 0x24e42488130656 0x22dc0498ab915cd 0x1d3c424879f00b6 0x24420488130e56) (w 0xafc2ce831b0086 0x25dc15785cb0a2a 0x1d403281e70b66 0x102c00a86010886))) (q (q (w 0x10e113840d07fa 0x16c02f80550ff9 0x56c0a4871e80cb 0x1d616e870d1526) (w 0x2272048c5990e55 0x235414a40938b4a 0x5443a0407580ea 0x59c0a8871c814f)) (q (w 0xafc3a088190b4a 0x100c06d40b186a6 0x3060e6805a816b 0x72a062c16f00b5) (w 0x2abc12440c78316 0x35614a824881a7 0x5bc27a836d0399 0x3b40a140bb8176)))))))) (q (q (q (q (q (q (w 0xfac06b803d071e 0x2140e9817d016a 0x6d411d860903d2 0xa2403f403d844e) (w 0xf0c1e6857d02f6 0x22ec20880f1007a 0x2fc11d86090176 0x224c0da847b0e0a)) (q (w 0x1d3a01ec22703a6 0x268203fc17d02a6 0x764431807f007a 0x166402e403d844e) (w 0x2162b8883280ff 0xc0a03fc22700fd 0x2ee0ec82d9036a 0x104c2cc817d0109))) (q (q (w 0x36e206822700ba 0x1fc41980f50e9d 0x2624206817d0826 0x20ca05dc0bb03a6) (w 0x104c2cc803d807a 0x2ec206822700ba 0x5f403f80848177 0x21620980bb081a)) (q (w 0x6205dc5070031 0x90420880bb091e 0x89c02e82ab036a 0x103406d803d0bea) (w 0x176200cc07f010a 0x22c09d81430152 0x22c08688488117 0x1411c881301da)))) (q (q (q (w 0x16c10589a107d6 0x141c2ad88488117 0x226420880531072 0x1b7c46581530e0a) (w 0xfac41f85170b82 0x1d3c21987d900b6 0x64045829b05e2 0xbdc15585f510ba)) (q (w 0x89c02e808505fe 0x6d405a817d03a6 0x103403f803d03d2 0x25b428240a981b6) (w 0x1b41498ad3092e 0xa6c13080a9000a 0x6d405a80190116 0x89c02e81d302fa))) (q (q (w 0x21740f482ab05ee 0x103406d803d0bea 0x66209807f010a 0x64209807f1065) (w 0x1fc44c4019881a 0xc01488b2807b 0x1742cf883f04e2 0x212419582a7044e)) (q (w 0x6d40f4819f0826 0xf403f8019040e 0x1fc2098833016a 0x17dc14082728007) (w 0x32420680028033 0xa60e4805a8007 0xfc4ec83910b0d 0x13742fa88450a8a))))) (q (q (q (q (w 0x130c26a8848807b 0x1760008740807f 0x1b60ad80430d95 0x127a03fc40b0dc5) (w 0xafc34f40858826 0x1a7c03686e30022 0x1b604280028023 0xdac1b2801114a2)) (q (w 0x2c56f401186be 0x22e084818c810b 0x1342054c35d01dd 0x81c12240b58c06) (w 0x236104808c8177 0x35a016c17d0059 0x58c08540c982fa 0x36e27e805a81af))) (q (q (w 0x16a072c22500b5 0x86402d40ef82d2 0x3d6118805a81e3 0x16a07cc23300b5) (w 0x13d402d40fd89f2 0x42e271805a820f 0x16a086c27d00b5 0x9d402d410f851e)) (q (w 0x48e0fb805a8243 0x16a099c1bb00b5 0x17c02d406780ce 0x15602a805a80bf) (w 0x16a09cc20100b5 0x63c02d4145837e 0x5660c8805a82af 0x16a0b2c19300b5)))) (q (q (q (w 0x65c02d41678332 0x5ae0b5805a82d3 0x16a0b7c17100b5 0x65402d4171836e) (w 0x7600e805a82e7 0x16a0bdc1c500b5 0x69c0d0405b8386 0x63e0d381a2831b)) (q (w 0x141a0bcc1a702f1 0x69c2824191834e 0x13e2b0804e8327 0x12620cac5990021) (w 0x16840084197818a 0x67e08381968333 0x16ba090c12104d1 0x68630180db021e))) (q (q (w 0x160430981ef02f5 0x76c53585390302 0x114c07c811f0c06 0x67c540868f0d46) (w 0xb5c08080db003a 0x442df83110616 0x37c00586db0332 0x1a42080c06d0dba)) (q (w 0x1b74080879f081e 0x1fc00586db00da 0x4450889dc80ff 0x1fc3658199039e) (w 0x2742cb410185ae 0x4042f8830f06d6 0xb5c03f86cb040e 0x1ff400885bf0622)))))) (q (q (q (q (q (w 0x463fe83e10332 0x107c1aa407f832a 0x4ac05786110146 0x27612985010166) (w 0x1c8a051c123000d 0x2a52080c00b0826 0xc7424e419582a6 0x40a041998a4e)) (q (w 0x620483fd100e 0x50607c86070b11 0x12e40cc859d0189 0x135409a800109b6) (w 0x312000c3fd0002 0x126426c852d054a 0x2a4244885d092a 0x204c18e84b906c2))) (q (q (w 0x4d620584090002 0x21741e485270281 0x4d4424803f0996 0x102425c80011026) (w 0x41c2c440018816 0x11209ac0f90c0e 0x4fc3c488650a72 0x162c2e582a4808b)) (q (w 0x66630082a48283 0x67e382804d11f1 0xd7417481990281 0x102c1c3844106c2) (w 0xe1c22081408347 0xb6423c41418816 0x5ac4b984870606 0x50424d81450266)))) (q (q (q (w 0xc741fe836106ba 0x68c1c3837d0882 0x204a099c40b0332 0x1641c44141833e) (w 0x102c220831d0796 0x36619580d8828b 0x37c0c081210fb1 0x14ec20d84a701a2)) (q (w 0x261a090c8490656 0x11fc09088650d26 0x224c02c8389090a 0x212419580d90eda) (w 0x21920ccc8cb076e 0x121423f893b027e 0x14c40b5838912b2 0x50433c88cb0332))) (q (q (w 0x2124195835d0ac2 0x4fe02687051026 0x4d61e485270269 0x4404180550131) (w 0x5f406180f100fa 0x9040ec81fb03d2 0x314091849b0b26 0xc7422083890266)) (q (w 0x25640ec80448023 0x4fc33c80c51196 0x1214564837d0282 0x1cac00083610022) (w 0x2094424832b081a 0x204c220831d07fa 0x102c09a885d0812 0x25f409088648023))))) (q (q (w 0x232c06c876d1126 0x1340a083b70cf2 0x204c424832b0e0a 0xf7406183e8808b) (w 0x26c02f805500fe 0x14c402280f5028a 0x441bd852d03ea 0x4204813510ba)) (w 0x110418e83fd104a 0x46205840d0e56 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125909182554217),(1,1253428),(2,136354811420792),(3,9298122884633263546420),(4,119860593524869),(5,2040039),(6,119860593524871),(7,119860593524883),(8,8486533721929878011944),(9,15237474523478155927577),(10,1139543211975827509),(12,1148544363917664308),(13,1153022671958810769),(14,136901613223976),(17,16175112393),(19,136902620020760),(20,8560118003803140194344),(22,995409877529665588),(23,14647106643980540108804),(27,963883583378350217),(28,963883583378350223),(30,9408924972111030304968),(31,1117019159009239113),(33,16980385847),(35,136347495333916),(37,100616455241780),(39,61151141169391593008353158916802420753),(41,4868332962466785702914012541493383),(43,1012738318761397850972459417604),(44,9150652539579464089653),(45,6789194543930004275240),(46,1139528363938881564),(48,12416639028),(49,16711622708),(50,9150242665829321605160),(51,84122371432488),(52,139104328851662),(53,1116971880478384153),(54,84122438516868),(55,1153061707440677054),(56,855785096552194183),(57,8707854109071897665669),(58,105015642619928),(63,9798992004),(66,141303955308646),(68,12416393256),(69,1139537705156648985),(70,7047444451863477420164),(71,139104395706552),(72,136349643415576),(73,16710696984),(74,62871669594184056575164548),(78,21093618308843306097826111191439168771290898290865266160214022),(79,1116978477548118033),(80,5756068781163868618805),(81,9298122851647712821288),(82,127008962437172),(83,963856088674517017),(84,1085494519159013581),(85,968361341596360756),(88,139104932773974),(90,136905372393629),(91,99136086532888357612363801),(93,100616858026036),(95,1116994974048518160),(96,8560118009300698333224),(97,10000425012),(98,125905154768936),(99,828752501322965044),(100,936860883350593588),(101,10537312308),(102,10000310324),(103,702645114753835061),(105,100616857894964),(106,12282150964),(107,51509734987502575441508606129801043986),(109,136905372803112),(110,136904499298328),(112,1139537159763312737),(114,11879686184),(117,99135717629532080812924953),(118,9150301217023463555192),(119,95118829191208),(120,11879702568),(122,11879456808),(124,16174686248),(126,136904835899432),(128,16710942744),(130,7674561686727914750087),(131,132506789388328),(133,128108608659496),(134,136901614297128),(135,16711622696),(137,262473514794756239832709087236),(140,89464680084040120937947153),(142,10268639318),(143,16711024712),(145,12415565864),(146,139104395657375),(147,5192925804921125558695575288225951),(148,70126147029240944149037108),(156,101717106917416),(158,8449626711987856973876),(160,6653244428708837631189820144926745),(166,1116971880478941215),(171,100617059360808),(172,96218475716648),(173,16980385975),(178,127005338427432),(179,127004801294376),(180,127005875298344),(181,125905692565544),(182,117655797940248),(183,125905155432488),(184,91820295004200),(185,100616522227752),(186,1134990678645768289),(187,125905155432500),(188,774709854475821097),(189,8560118009300832780328),(190,1286196),(191,123159664599136),(194,594257162724064806676216750104),(196,1139537163924217958),(197,12013690932),(198,819750800901324841),(199,1035923583015108649),(200,9150666052578913615913),(201,9150666052579047833641),(202,1139547053220438033),(203,8560320698773867495464),(205,1135025313798914077),(206,138555175993397),(208,16712081448),(212,1116978477548707865),(213,3800421132487614603295),(216,140204713058509),(217,1117015863360159769),(220,1031445275376517253),(222,1139547060669759608),(224,900805693891215385),(229,828760198978109492),(231,136901614297140),(232,1806001728584532012),(233,1531956),(235,106390158108042179981795401),(236,1417268),(237,4685968447312595968073),(238,309519165997544756919495245870),(239,12483674284),(241,101715899752500),(242,1564849),(243,131956026753228),(244,1425460),(245,123709756571796),(246,138552827101237),(249,8707894651364148551732),(250,138554573168781),(252,1720444882952609847),(253,1031425481684066356),(254,9445881510652964102334),(257,140204444549172),(259,12282388532),(269,9445818434416838697105),(273,11074183220),(275,2072628),(277,138555176222744),(278,140200014692404),(279,99136381680793537099407385),(285,1153025970560704564),(288,1022418281489924148),(289,138550210428981),(294,8321925148),(295,1153022670348099636),(296,1121500773101920308),(302,2292093043198753985496359578574870),(303,206716306792489),(306,828762948696899734),(310,136901412257846),(321,132506252140596),(322,5132036482521614609736888149540917),(323,2150098843603716459575852614696964),(324,1044961019980455988),(330,12819292212),(332,72544109497576520995094580),(334,1139528916379344948),(336,950360687451996212),(337,111225344864155832655675433),(338,138555109081141),(340,136905372794932),(344,1134989028707237940),(353,3481969),(364,17114325164),(371,140200551833772),(372,8707908163813708087502),(373,1540300897656692758),(391,116008275722372),(394,1459221259950268420),(402,63476640706440619343634452076992585736),(412,8191322758109539254407),(418,12101681149487780249668),(428,16980107423),(429,15053020595190753755202),(442,1010196854899879905402200621122),(454,8449613206687204286623),(460,711652309847171095),(464,31133418946813199529615377),(469,76171182117838041390915780),(472,500916415587240220985275169935878724730926),(474,42207532655818064223487422192606650504),(476,70126220870269782511984775),(479,8377090783557078043452415968731206),(483,140204712779959),(495,1139531116677685405),(502,140203907473567),(522,1540282755446136851),(527,15495837029652341907482),(538,1720444884026351671),(605,1143997876692328477),(607,1396163716931985415),(617,136905372770487),(631,1040432681274671254),(640,1491011),(641,1481698022776799240),(644,38387564205347329960124424),(646,4685981958111276752969),(648,12618144960200965808201),(649,1148555909729673388),(652,138555176222792),(653,1153060605177233575),(656,633902378470284653271908081784),(666,1135039063399170220),(683,684626314707312664),(686,1144046262788145326),(689,1153061707037786271),(693,623991300413729154540505931863),(696,1116979579476443233),(698,140203907686577),(701,17114833137),(705,12102005439999112716358),(712,124809335308436),(747,140204713124023),(751,1035913686403563617),(755,3023159),(773,1751936540138848260),(774,139104396108007),(775,1878015339741216787),(778,1823994134176776196),(779,1842008532686258180),(781,1044961022799282309),(782,31435871731111196889497625),(784,3547445),(792,900803494867959837),(795,3547417),(800,1540300898059345942),(801,900805697582407752),(805,3481897),(806,119989097659022580941733892),(807,3547433),(811,1819512527466643500),(822,3547447),(836,14610298737421724516418),(843,828762947891486873),(856,69824827285535),(857,3481959),(872,3449209),(896,1026906483659120665),(903,140204713033911),(908,17114833080),(925,12987016787982040137801),(938,10921089541962360733732),(941,3800421132487614603286),(959,170437120548886),(965,15237582615368918556697),(969,572004986129932319),(975,3800421132487614603289),(977,16980517041),(990,1148518521434742934),(1002,83571205636120),(1010,9408668240540568223894),(1022,1116972980930379896),(1024,1860043277261791305),(1030,1080990367828746281),(1040,89464347903039054343864345),(1063,139100435169308),(1079,139654889193525),(1080,3383639),(1081,31133308234815862091358230),(1082,3383607),(1084,1396185707164590121),(1087,188574767759422),(1090,3383679),(1091,3121521),(1092,125908712800453),(1093,1148557009912430812),(1097,12819202207),(1102,8053653528),(1104,141303955308668),(1105,101715094208552),(1109,9408668240540568117398),(1111,101712878960664),(1118,262470492037476332793191841836),(1121,1153061704688861343),(1125,3383655),(1127,227055460081686),(1128,138555176222816),(1129,227052842434582),(1130,138548666081304),(1132,628941247698974383220349649038),(1133,138554573168844),(1135,125354526547992),(1136,89464679944432381115809817),(1137,3449175),(1139,210562785665094),(1140,76171182117838041390874820),(1142,3449161),(1146,3514711),(1153,1153022671489065117),(1158,1144046262788145329),(1159,9445872477612367143057),(1160,3514697),(1168,1425565),(1170,3481929),(1173,9335097462319832473764),(1174,819740900598399001),(1187,1044962122310688903),(1188,1071983720276738214),(1197,108202919607636519171989542),(1201,138555109965948),(1203,8191183131675536384150),(1211,2072750),(1214,1148541614803255455),(1219,9445881505701604614294),(1226,13208337187766832390185),(1228,711654509541310489),(1232,136354743689336),(1240,1031445275041407124),(1244,99135754491495030974652441),(1253,10921224649951181832200),(1264,139104395657399),(1272,77380661294714143680905388),(1288,1153058409979617464),(1290,4685981958111478079561),(1294,1117010368755073121),(1299,1148555360644874399),(1302,1540278906014588953),(1308,9445881516150320652447),(1310,9445818456959444811921),(1325,1855536379099578448),(1330,14161068164),(1343,1153061705090981983),(1344,1148554810352271544),(1347,16710811672),(1348,136905304703000),(1354,139104864895004),(1367,12819292332),(1371,9150409306713055330424),(1373,8264965591174996852832),(1380,9150598490336890331256),(1382,9150598493085333971064),(1385,9408956492908697215096),(1386,9150337241971252297848),(1394,84628017435285879810891796),(1395,1116979577059778585),(1398,9297983259302731743356),(1406,235311528403038),(1409,1080995317645164711),(1410,139104395649177),(1411,140204712976574),(1430,136354743648309),(1432,136902620217416),(1436,136905304703072),(1455,127008962584740),(1456,62568921720526025079791752),(1462,1860056471602651158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722803 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x50c0258081031d 0x117c3b68ab712ce 0x7ec24088650a1a 0x81c030823b0032) (w 0x1034395879f0fb2 0x102c42484091026 0x56c43185a10033 0x1cac3cf87d9155e)) (q (w 0x21242048813081a 0x11620583fd104a 0x23840c080590175 0x50410b86830c9e) (w 0x14c442e80450e0a 0x1f6419580010a4e 0x103439580110f3e 0x209442484091026))) (q (q (w 0x462022c40b07fa 0x1a0c24e864f02ba 0x1c142b081410326 0x5e40be807c809b) (w 0x4c403e40218042 0x8424d8591003e 0x7c03d809e803f 0x13442e83c90712)) (q (w 0x4419580010e0a 0x1024409840d0e56 0xc741fe88251092 0x7e022840b0882) (w 0x33c1358243031d 0x164c2c882830142 0x103424e849b0326 0x860ad840b0812)))) (q (q (q (w 0x5e4141801910b9 0x1dc03c8aaf0042 0x7c1e580730712 0x443cf87d9008a) (w 0x110418e83fd104a 0x1024409840d0e56 0x65a008c40b1092 0xd7408582e900b2)) (q (w 0x1cac04582a48033 0x83410284b6803f 0xbf404d8097006e 0xc404b402183d2) (w 0x144c2f140318136 0x103400f40378bca 0x102c00883fd104a 0xd8418e8018803f))) (q (q (w 0x58402b40198912 0x60c45e835b089e 0xa5c28482eb0286 0x219401988e11042) (w 0x4144498211017e 0x1db4018808112fa 0x51c438864b0e0a 0x18bc319802b029e)) (q (w 0x32c572807f0e9e 0x1fec42880ad0186 0xc639580df00a2 0x5f4010806b0e9d) (w 0x8639583e90542 0x1db2018c0cd0061 0x53c0a38705020a 0x124c03f8947008e))))) (q (q (q (q (w 0xfa401083dd02ee 0xd7429681f50062 0x2174409882506e2 0x1cac00c83610152) (w 0x4f42048001081a 0x7c05287d90912 0xc741fe840b0022 0x7c0be40218882)) (q (w 0x12dc48680988063 0x113c0a1803b0066 0x37c51683ef064e 0x4bc04e403b8102) (w 0x18dc1618ae5008b 0x1a7434a869911c6 0xf74187802b0076 0xac11183e88057))) (q (q (w 0x25f444988650a12 0x1d3c03e81470eda 0x2094428835d0062 0x1441b080a910ba) (w 0x102440980010032 0x1f6409e840d0e56 0x7cc1fe840b014a 0x126c2208389003e)) (q (w 0xc7400884890042 0x1c140a780468003 0x1cac00f80011592 0x6205840d06c2) (w 0x42c244816f0c35 0x9a40ab81de8023 0x663f282e7047a 0x104c41983eb02fd)))) (q (q (q (w 0x8606d8a80803f 0xd40ef80ef0181 0x52c396402b82b2 0x34007807e8063) (w 0x1e7c3ed40098012 0x1bc0f3400d9096 0xac0bd400f83fa 0x14bc0b584968057)) (q (w 0x7e00f88188077 0x1dba023c18112b5 0x7c38f40318062 0x1c3c58187bc803f) (w 0xde16c8036809b 0xce202ac0030e29 0x52c4cc405781fe 0x17e0a8824c80b3))) (q (q (w 0x492035c5a10ea1 0x84c151406f8112 0x1459640738a7e 0x1e6085849680ef) (w 0xe3203dc0fd0b5d 0x6a4395407d88de 0x10c0ad87d88107 0xafc04188328087)) (q (w 0x8c5964083854a 0x4741fe80828113 0x179c039408387d6 0x94046407390f2) (w 0x23c08b805b12ee 0x9607c80670a36 0x1ea045c279121d 0x20a046c10f0be6)))))) (q (q (q (q (q (w 0x11c1df40838802 0x11e195853b1196 0x37c167818304b9 0x10c0d9408f8426) (w 0x16843958863057e 0x1e62448078812f 0x25da04cc0430831 0x17bc461809b81e2)) (q (w 0x59415781de813b 0x42c24484b51256 0x3b40b88116813f 0x42c008809f096a) (w 0x219404e876c8143 0x27a054c45308aa 0x19040ae88f515fa 0x2cb44678659048e))) (q (q (w 0x21744328a151092 0x204c0418825064e 0x19c0ca8704813f 0x25c00880ed022e) (w 0x209450a884910c6 0x19e59680ad0106 0x219443180a9013e 0x204c42e8083104a)) (q (w 0xa41898344813f 0x20fc08584890932 0x19c12385a302ba 0x1884492825b0302) (w 0xfcc34e86990cda 0x218c05483b3013e 0x20944328a151092 0x19e409885d0106)))) (q (q (q (w 0x19c3ec81690d2d 0x219450a8849012e 0x204c42e8083104a 0x1db40a48a9480cf) (w 0x19e4318067013f 0x2a615f809d0ae1 0x12d405e816700d9 0x46008810b0142)) (q (w 0x183c096841d0235 0x74432b86390c2a 0x218c054806680db 0x23641ce803880cf) (w 0x25c45180668073 0x10540fc828680cf 0x286438888511a6 0x1a5443f82cb00d9))) (q (q (w 0x28435281d70c82 0x1cc229815f02c6 0x91c467865880db 0x286229832d00da) (w 0x188425f806d048d 0x2841f9869d0cda 0x4bc54a406d88a6 0x1b45b686a503ae)) (q (w 0x25c13b87d900db 0x20c4128863026e 0x217440987fb10a2 0x21941728b068143) (w 0x1f643ad88490142 0x204c431809704ee 0x2860338083104a 0x2094431813700d9))))) (q (q (q (q (w 0x204c3fd88510106 0x1d6c42481bd10ba 0x20c412881310c6 0xaf4277406780ce) (w 0x219450a884900db 0x1f6438c80f30153 0x25c41280a100ce 0x204c42e808310c6)) (q (w 0x19e03b8863013e 0x27e04b806f013d 0x149426e860d0b01 0x21cc4248b2d0f46) (w 0x2864098083104a 0x25c0508b050fb1 0x224041882508a6 0x2242bd88648113))) (q (q (w 0x218c03385ff013e 0x240c078892080cf 0x19e2d080668113 0x39c3ec82bd0031) (w 0x218c068809d0eda 0x26e04d83028033 0x50c09d842305d1 0x25dc2e3820d0aaa)) (q (w 0xe4008809b0912 0x1224085803b1126 0x2124073876d165a 0x6442e8865142a) (w 0x11ec0688863104a 0x464098083012e 0x2124008806d0fb1 0x204c068885d142a)))) (q (q (q (w 0x209400c886510c6 0x940a640118106 0x17fc03782bf0eda 0x19c06888630022) (w 0x1dc2d080971146 0x12d44a481908023 0xed45b0818d0aba 0x11ec17e803900a6)) (q (w 0x219450a884904ee 0xbcc409885d104a 0x3443a781530e0a 0x1f64073876d0022) (w 0x209404b806704ee 0xafc43140198106 0x25c08a8019004b 0xaf429089868033))) (q (q (w 0x6401ccb2d0bde 0x1f64073876d01a2 0x218c04b806704ee 0x25da00cc083104a) (w 0xd6401dc235076a 0x25c0a98705022a 0x218c15f874f08f6 0x28e44bb40538106)) (q (w 0x17fc02981b115a6 0x39c3b680d10032 0x19c04b82770fb2 0x1dc041882510c6) (w 0x192c19240198b42 0x91c32c865d110a 0xbc02481630172 0x114c218842d0d12))))))) (q (q (q (q (q (q (w 0xca447385d0805f 0x114c26c802f0a7a 0x21443fd80250e9e 0x44041882500ce) (w 0x9543aa40259026 0x91c05685d5022e 0x188444281f901ae 0x1ab4352866d0c9e)) (q (w 0x114c03980250e76 0x136400c80d110a2 0x19c07180111026 0x4604b8083104a) (w 0x1db4008803910c9 0x19c068882501ce 0x46041886310ba 0x217404180a91049))) (q (q (w 0x132012c0d11026 0x9415e83c709de 0x25c43180110fb2 0x168400c806701a2) (w 0x1db409282a48023 0x96041882501ce 0x1f642d089e110c5 0x19c00c8011004a)) (q (w 0x103404b401180ee 0x219a008c0111066 0x217c28c884b142a 0x14d200cc00b104e) (w 0x96060849701ca 0x1d1c3a98a150e7d 0x15ac42f402f8e9a 0x7b4008800b0b42)))) (q (q (q (w 0x4201cc86f0106 0x6142ef404d8826 0x20c058802f02a2 0xbc31880110016) (w 0x4400580830162 0x2c4005802f0976 0x26a029c0110106 0x1f3a033c10f06b2)) (q (w 0x1bfc033879f0116 0x117c3b1814f0bf6 0x20dc41687430a1a 0x14c00f88311012) (w 0x4400580830162 0x14c0ce803900a7 0x237a01cc04d0022 0x11cc034888b050a))) (q (q (w 0x5243868a2708da 0xe42d8801102a2 0x1e7c2eb873880a7 0x1d1c0a5873100ce) (w 0x2c400580530e16 0x20c01c80110bd2 0x1d8a029c04d0c86 0x17a43cf814700ce)) (q (w 0x1f3a034c00b105a 0x20243a180690bae 0x20c0588053003e 0x235201cc0390022) (w 0xe40a880538826 0x1a601c806b0022 0x1a400880390339 0x20c05881ec8073))))) (q (q (q (q (w 0x103c00840698022 0x1b6209872e80d7 0xe2037c4130e49 0x168c06e403980d6) (w 0x44205803880e7 0x1de05888268073 0x43c044814b0ecd 0x20b442581010bf6)) (q (w 0xafc468408b8016 0x205204bc077142a 0x219a04bc097057e 0x22e0458097057e) (w 0x43c044803111a1 0x22c2f98413057e 0x103c04180110072 0xafc42540318022))) (q (q (w 0x22600880390016 0x228413c801b02e9 0x234440a8a15001a 0x20c03b8039057e) (w 0x44209800b0062 0xafc115401b8112 0x1ac00880390036 0x6c15f885e8037)) (q (w 0x1684008840b0072 0x1d6c20983988037 0xe6209870c8063 0xd22035c6b31329) (w 0x4342d740898a06 0x440d0801a8117 0x3843cf884e812f 0x3204dc1510212)))) (q (q (q (w 0x2c04d809d8b42 0x47c03480970022 0x26e00d85610022 0x2c41680150fa5) (w 0x9b200ac01b0022 0x1a400880150f3e 0x1a404d809d012e 0x47c04b80110016)) (q (w 0x5600d85610022 0x2782034c40b1059 0x6c008801504f2 0x1bcc10d8730812f) (w 0x9e40aa8151016a 0x5400d80110c06 0x25c0ce40158296 0x1a200ac011002a))) (q (q (w 0x15d418140978016 0x6c30180108137 0x1684033822a813b 0x19e00a8011013a) (w 0x180c209808b0e29 0x1b401c832b0f26 0x20c00a816d0202 0x22e008801b01b6)) (q (w 0x2763b786b10fb5 0xea033c0670115 0x149409385890b06 0x13c4301800b1422) (w 0x1bc433c8053046a 0x1d6c1d0880101a2 0x168c06e84d30e2a 0xcac265847b0036)))))) (q (q (q (q (q (w 0x4403684530202 0x134041801502da 0x1c5426980728077 0x104c00a80110036) (w 0x5b400881010356 0xec01c8083002a 0xee03380150022 0x5401d88af0041)) (q (w 0x14a010c0110036 0xb942b180090362 0x6c2f8803107da 0x20c0b680110202) (w 0x26c5404031802a 0xc438a827900ea 0x54008801b0be2 0x84008803b0826))) (q (q (w 0x7a00dc015113a 0x5400d801f8816 0x212a008c0110106 0x1743a840158312) (w 0xca41d4822e8037 0x1a2432683468043 0x8fc13240318226 0x29fc400403b81f6)) (q (w 0x1fa026c8cb12b6 0x22240dc807d00ae 0x10bc1ba405387b2 0x462ce801080af) (w 0x7ec576405d8006 0x19e00882071156 0xd415880c700fd 0x3e4144817b0182)))) (q (q (q (w 0x4409180c5020e 0x5f40cd875080e7 0x1f6008805d104e 0x5f202fc01100bd) (w 0xb451e40838022 0x6c0a7870707a2 0x20d422786070106 0x219c04e878b119e)) (q (w 0x3412f803d0d9a 0x37c0518023102a 0xfac00380610fb6 0x4402e872d00fa) (w 0x18400987da805b 0x135c2d386cd000e 0x4439683eb0146 0x26c41dc8a648027))) (q (q (w 0x23a408c83830e0e 0x78c0bb84950756 0x12245af84e102ba 0x1c18c8013002a) (w 0x135c2d386d90c9e 0xfac051802d10be 0x4402e872d00fa 0x20c022801a8027)) (q (w 0xb0c36886cf10aa 0x8433684bf0daa 0x18dc57286d71222 0x28c26b85a70db2) (w 0xfac00380610fb6 0x169450e40158022 0x1f402e83eb0026 0x86008824c8037))))) (q (q (q (q (w 0x1dbc23481d9006d 0x20d42fb8021028e 0x3400a88670036 0xb442f8013102a) (w 0xfac051800700c2 0x4402e872d00fa 0x4e0088226800f 0x1e0088227000d)) (q (w 0x56003840110c5 0xa7405583df00a5 0x5443a7844b0196 0x10c419814b0eda) (w 0x1c00a805d0e56 0x26200ac4010022 0x1c02e8863000a 0x1040144007802a))) (q (q (w 0x23400c401b8302 0x1c468801500e6 0x8628c80068033 0x52c0e780670edd) (w 0x5403b8021001a 0x2c468805d0e5a 0xb60088019000e 0x1584269800d023d)) (q (w 0x2854010400d8016 0xb4433800d10be 0x1cb4468884b0032 0x1c03b800b00ba) (w 0x5440174007802a 0x4c003400d8b9a 0x4400e807a800f 0xe0018090802b)))) (q (q (q (w 0x1a00cc599000d 0x72a001c0110006 0x6a2010c18b0186 0x6400188330106) (w 0xb600c882507fa 0x5ea010c0110041 0x3e414480c115aa 0x3140918021020e)) (q (w 0x251c012402f8022 0x1e40cb829906fe 0x1c2df84890216 0x4406281230042) (w 0x3d4032805a804b 0x53c30e87050302 0x9401f88490656 0xbc010874f10ba))) (q (q (w 0x204c01681230106 0xc0628019000a 0xf4406440258022 0x544419814f0e0a) (w 0x20c3a786b10eda 0x4400c8003005a 0x1d3c0a888330002 0xbe00c80030106)) (q (w 0xfac017803d10c9 0xc016879f1092 0x640028813004a 0xde46d8496805f) (w 0x51c3b683a70191 0x1364161804f0e0a 0x4319864b124a 0xbc42e81511066)))))))) (q (q (q (q (q (q (w 0x1440980830e9e 0x4400c8003004a 0x12fc0228110807b 0x23b433686370d8e) (w 0x37c341867b1222 0xfe26c80510a12 0x14742e088870ac9 0x4bc3058673062a)) (q (w 0xec2020c0af0166 0x221416182eb086a 0x2b94317863310e2 0x21c1d285390082) (w 0xcb40f58ac90012 0x2dc4dc8313064e 0x23c06f82530a02 0x2b3426c80510a12))) (q (q (w 0x107a004c14f0e0a 0x4bc01882eb11c6 0xc605780b30256 0xebc018803d15c9) (w 0x1234000803f0012 0x142442882530a02 0x544419876d09b2 0xbc42e8051028e)) (q (w 0x20c3a78025000e 0x14016881301be 0xfba004c0030032 0xb2c0ee85650b9e) (w 0x23c129850104b2 0xbac26c80510a12 0x1dfc0a1403181be 0xc41d380950066)))) (q (q (q (w 0x1c140408001159a 0x192c49282c3009e 0x18bc319887510e2 0x30c0668ae50ffa) (w 0x5444198009015a 0x217426c81470eda 0x1d3c0128007005e 0xb440980df0106)) (q (w 0x4400c8003000a 0xb94000800e8013 0x51c419876d0bee 0xbc004886502a2) (w 0x1e7c42480830e9e 0x640028813005a 0x1fa000c003004a 0x3040bd8289006a))) (q (q (w 0xa40f280708013 0x440b9813902f6 0x7ec081807e801f 0x1840ec80d30076) (w 0x9600882070e82 0x8408380f90011 0x16a004c011018a 0xa540f4807101e2)) (q (w 0x1ff40088173018a 0x31409c802103f6 0x6400087d9040e 0x4414140298022) (w 0x5c4e5804a805f 0x26e455b83730226 0x191c33c876d01d6 0x1424023845b08be))))) (q (q (q (q (w 0x20cc017885d0a1a 0x1fec428848d02a2 0xc01484cb00a2 0x14409802d0656) (w 0x5f43a780a51092 0x1f64103806103f6 0x1600880010032 0x21941168ab715cd)) (q (w 0x1843a781fb000a 0x43ec820702fa 0x600880030032 0x10040004003950e) (w 0x90418e8036800b 0x4400385bf0252 0x400e80088033 0x3c401540098022))) (q (q (w 0xa2403f81d303d2 0x31400e80fd0042 0x29a014c0110002 0x102c40c801102fa) (w 0x160008003000a 0x1240d78017068d 0x1a6200bc6790c8e 0xeb41ad851100d6)) (q (w 0x5c30b805708fa 0x76c40085410d4a 0x132c0c3832b08a6 0x1b200bc0e301d2) (w 0x243ad80170406 0x1c01184f1004e 0x40403780050a02 0x1b2004c0110002)))) (q (q (q (w 0x103c38d808d142a 0x5e00081010826 0x155a011c0930001 0x20c2f9870b049e) (w 0x39c01c841300c6 0x8c50a806d0eb6 0x4040048a89002e 0x260088001000a)) (q (w 0x4400084f10551 0x240be81c0802f 0x8e0088001081e 0x222015c08d10c1) (w 0x130c1d9861d0036 0x8c195800d0056 0x1400480df0016 0x6406580ad081e))) (q (q (w 0x31407e801d002e 0x21200dc0110002 0x32c00a801b001a 0x7407e840f0032) (w 0x24000800b018a 0x360088017000a 0x70200ac40f0001 0x243cf80150106)) (q (w 0x177a006c00d000a 0x24084800d0106 0x2004c0010016 0x2cc2006c3eb003e) (w 0x34000879f002a 0x1a40048029000a 0x26000800b0012 0x2402a80831259)))))) (q (q (q (q (w 0x4004826d0022 0x84007807e8013 0x73c10381fb018a 0x407e80110002) (w 0x3e128807e801b 0xc0be81510049 0x3a001c0110012 0x81c17788ab01ee)) (q (w 0x1d7a007c011039e 0x94403f80f70296 0x7ec013829501aa 0x40e78015040e) (w 0x113c52d40198022 0x27c42198181009a 0x1b438582630be6 0xecc0be807503b2))) (q (q (w 0x1c0808a89142a 0x2c006880d040e 0x420981cf002a 0x162003c0110032) (w 0x354128807f01ee 0xc003817d052a 0x73c10381fb002e 0xe00880090002)) (q (w 0x2aec286845f0ec5 0x102c06a8809106e 0x2ce404b8005002a 0x73c10381fb002e) (w 0x4400080090006 0x5f40a38742800b 0x14205800f0ec6 0x7ec0018401003e)))) (q (q (w 0x40048207039e 0x443ea40018022 0x1646888628007 0x258a003c5991341) (w 0x400380130002 0x162cf8004800f 0x1c06e87011055 0xa000c0010106)) (q (w 0x402f805d0b3e 0x400280010b3e 0x102c00385a50026 0xe) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2722803 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),(R u108 (R u106 Z2252 106) 108),(R u96 Z3306 96)⟩,⟨Z331,(R u96 Z1431 96),(R u108 Z2467 108),Z3658⟩,⟨Z557,(R u96 Z1650 96),Z2693,Z3910⟩,⟨Z936,(R u101 Z1938 101),Z2907,Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1217 96),(R u101 Z2310 101),Z3339⟩,⟨(R u65 Z434 65),(R u94 (R u85 Z1482 85) 94),(R (R Z2615 u49 49) u59 59),Z3746⟩,⟨Z648,Z1757,Z2769,Z3932⟩,⟨(R Z983 u81 81),(R u101 Z1999 101),(R u58 (R u57 Z2953 57) 58),Z4029⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,(R u121 Z1280 121),(R u106 Z2366 106),Z3491⟩,⟨(R u106 Z492 106),(R u94 Z1543 94),Z2652,Z3828⟩,⟨(R Z774 u80 80),Z1818,Z2823,Z3951⟩,⟨Z1035,Z2046,(R (R (R Z3182 u30 30) u61 61) u64 64),Z4047⟩⟩,⟨⟨⟨Z180,Z4164,Z180,Z180⟩,Z1372,Z2411,Z3570⟩,⟨Z525,(R u96 Z1587 96),Z2676,Z3874⟩,⟨Z895,(R u101 Z1891 101),Z2859,Z3971⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R Z3259 u123 123),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),(R u108 (R u106 Z2260 106) 108),Z3311⟩,⟨Z336,Z1435,(R u121 Z2516 121),Z3665⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨Z956,Z1957,Z2911,Z4011⟩⟩,⟨⟨⟨Z87,Z4132,Z87,Z87⟩,Z1221,Z2329,Z3422⟩,⟨(R u65 Z450 65),(R u85 Z1493 85),Z2630,Z3762⟩,⟨Z671,Z1770,Z2792,Z3936⟩,⟨Z995,Z2017,(R u108 Z3095 108),Z4033⟩⟩,⟨⟨⟨Z157,Z4151,Z157,Z157⟩,(R u94 Z1319 94),(R u106 Z2373 106),Z3510⟩,⟨(R u106 Z501 106),Z1553,Z2656,Z3832⟩,⟨(R u16 Z781 16),(R Z1843 u44 44),Z2839,Z3955⟩,⟨Z1039,Z2051,(R u94 Z3204 94),Z4052⟩⟩,⟨⟨Z186,(R Z1392 u123 123),Z2418,Z3577⟩,⟨Z532,Z1595,Z2680,Z3883⟩,⟨Z920,(R u101 Z1896 101),(R Z2884 u64 64),Z3976⟩,⟨(R u85 Z1106 85),(R (R u106 Z2168 106) u122 122),Z3291,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4110,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1182,(R u108 (R u106 Z2264 106) 108),Z3321⟩,⟨(R Z347 u69 69),(R u96 Z1439 96),Z2577,Z3680⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3922⟩,⟨Z968,(R u101 Z1985 101),(R u121 Z2942 121),Z4018⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4137,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1225 96),Z2344,Z3433⟩,⟨Z462,(R u94 Z1532 94),(R Z2642 u123 123),Z3787⟩,⟨(R u94 Z714 94),Z1797,Z2798,Z3940⟩,⟨(R Z1014 u28 28),Z2025,(R u121 Z3132 121),Z4038⟩⟩,⟨⟨⟨Z161,Z4156,Z161,Z161⟩,(R Z1338 u122 122),Z2385,Z3519⟩,⟨Z512,Z1572,Z2662,Z3860⟩,⟨(R u16 Z790 16),(R u108 Z1853 108),Z2849,Z3959⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2057,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4057⟩⟩,⟨⟨Z284,Z1423,Z2427,Z3611⟩,⟨Z543,Z1599,Z2684,Z3895⟩,⟨Z925,Z1905,Z2888,Z3980⟩,⟨(R u94 (R u85 Z1110 85) 94),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3295,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u96 Z1213 96),(R u108 Z2274 108),Z3328⟩,⟨(R Z404 u80 80),(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2591 u122 122),Z3721⟩,⟨Z618,(R u106 Z1752 106),Z2765,Z3927⟩,⟨Z972,(R u101 Z1995 101),(R u58 (R u57 Z2947 57) 58),Z4024⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1268 121),Z2358,Z3446⟩,⟨Z476,(R u96 (R u94 Z1539 94) 96),Z2647,Z3820⟩,⟨(R u16 Z730 16),Z1809,Z2806,Z3945⟩,⟨Z1020,Z2031,(R u121 Z3144 121),Z4043⟩⟩,⟨⟨⟨Z175,Z4160,Z175,Z175⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2392,Z3563⟩,⟨Z519,(R u96 Z1583 96),Z2666,Z3864⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1875 37),Z2853,Z3964⟩,⟨(R u85 Z1066 85),(R u121 (R u106 Z2093 106) 121),Z3240,Z4062⟩⟩,⟨⟨Z289,(R u96 Z1427 96),Z2434,Z3652⟩,⟨Z551,(R u96 Z1637 96),Z2688,Z3905⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),Z2900,Z3990⟩,⟨(R u21 Z1130 21),(R u108 Z2205 108),Z3301,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4101,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1166 85),(R u108 (R u106 Z2253 106) 108),(R u96 Z3308 96)⟩,⟨Z332,(R u96 Z1432 96),Z2475,Z3660⟩,⟨Z558,(R u96 (R Z1657 u80 80) 96),Z2696,Z3913⟩,⟨Z941,(R u101 Z1939 101),Z2908,Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4129,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,(R u101 Z2317 101),Z3341⟩,⟨(R u65 Z443 65),(R u85 Z1487 85),(R (R Z2616 u49 49) u59 59),Z3756⟩,⟨Z656,(R u106 Z1758 106),Z2778,Z3933⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),(R u58 (R u57 Z2955 57) 58),Z4030⟩⟩,⟨⟨⟨Z150,Z4147,Z150,Z150⟩,(R Z1282 u81 81),(R u106 Z2367 106),Z3500⟩,⟨(R u106 Z495 106),(R u94 Z1544 94),Z2653,Z3829⟩,⟨(R Z775 u80 80),(R Z1839 u44 44),Z2832,Z3952⟩,⟨Z1036,Z2047,(R u94 Z3193 94),Z4048⟩⟩,⟨⟨⟨Z181,Z4165,Z181,Z181⟩,(R Z1389 u123 123),Z2412,Z3572⟩,⟨Z528,(R u96 Z1588 96),Z2677,Z3875⟩,⟨Z897,(R u101 Z1892 101),Z2865,Z3972⟩,⟨(R u21 Z1080 21),(R u108 (R u106 Z2145 106) 108),(R Z3260 u123 123),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u108 (R u106 Z2261 106) 108),Z3317⟩,⟨Z343,Z1436,(R Z2537 u81 81),Z3666⟩,⟨(R u16 Z566 16),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),Z3918⟩,⟨Z959,Z1958,(R u121 Z2939 121),Z4013⟩⟩,⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R u96 Z1222 96),Z2332,Z3424⟩,⟨Z455,(R u96 (R u94 Z1527 94) 96),Z2636,Z3763⟩,⟨(R u16 Z672 16),Z1773,Z2793,Z3937⟩,⟨Z1001,Z2019,(R u108 Z3097 108),Z4034⟩⟩,⟨⟨⟨Z158,Z4152,Z158,Z158⟩,(R u94 Z1325 94),(R u106 Z2374 106),Z3512⟩,⟨(R u106 Z504 106),Z1566,Z2657,Z3854⟩,⟨(R u16 Z784 16),(R Z1844 u44 44),Z2840,Z3956⟩,⟨Z1040,Z2052,(R Z3205 u122 122),Z4053⟩⟩,⟨⟨Z189,(R Z1393 u123 123),Z2421,Z3578⟩,⟨Z533,Z1596,Z2681,Z3884⟩,⟨Z922,(R u101 Z1898 101),(R Z2885 u64 64),Z3977⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2170,Z3292,Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,Z1189,(R u108 (R u106 Z2265 106) 108),Z3322⟩,⟨(R Z400 u80 80),Z1440,Z2580,Z3716⟩,⟨(R u108 Z600 108),Z1712,(R u101 (R u85 Z2746 85) 101),Z3923⟩,⟨Z969,(R u101 Z1986 101),(R u121 Z2943 121),Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1226 96),Z2345,Z3436⟩,⟨Z470,(R u94 Z1533 94),(R Z2644 u123 123),Z3789⟩,⟨(R u94 Z717 94),Z1798,Z2802,Z3941⟩,⟨(R Z1015 u28 28),Z2028,(R u121 Z3137 121),Z4040⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,Z1341,Z2388,Z3521⟩,⟨Z515,(R Z1574 u32 32),Z2663,Z3861⟩,⟨(R u16 Z792 16),Z1854,Z2850,Z3960⟩,⟨(R u85 Z1060 85),Z2058,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4058⟩⟩,⟨⟨Z286,Z1424,Z2428,Z3632⟩,⟨Z544,(R u96 (R u94 Z1633 94) 96),Z2685,Z3896⟩,⟨Z927,(R u37 Z1906 37),Z2890,Z3981⟩,⟨(R u94 (R u85 Z1111 85) 94),(R (R Z2195 u44 44) u59 59),(R u96 Z3297 96),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,Z2276,Z3333⟩,⟨(R Z405 u80 80),(R u94 (R u85 Z1475 85) 94),(R Z2592 u122 122),Z3722⟩,⟨(R Z642 u5 5),Z1754,Z2766,Z3928⟩,⟨Z979,(R u101 Z1996 101),(R u58 (R u57 Z2948 57) 58),Z4025⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4143,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1271 121),(R u106 Z2361 106),Z3469⟩,⟨Z488,(R u96 (R u94 Z1540 94) 96),Z2648,Z3823⟩,⟨(R Z771 u80 80),Z1811,Z2811,Z3947⟩,⟨Z1028,Z2043,(R u121 Z3150 121),Z4044⟩⟩,⟨⟨⟨Z177,Z4161,Z177,Z177⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2394,Z3564⟩,⟨Z520,(R u96 Z1584 96),Z2667,Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),Z2855,Z3965⟩,⟨(R u85 Z1068 85),(R u121 (R u106 Z2096 106) 121),Z3246,Z4063⟩⟩,⟨⟨Z293,Z1428,Z2435,Z3653⟩,⟨Z554,(R u96 Z1641 96),Z2689,Z3906⟩,⟨(R Z931 u81 81),(R u101 Z1934 101),Z2901,Z3993⟩,⟨(R u21 Z1144 21),(R Z2222 u123 123),(R u96 Z3303 96),Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1167 85),(R u108 Z2255 108),(R u96 Z3309 96)⟩,⟨Z334,(R u96 Z1433 96),(R u108 Z2478 108),Z3661⟩,⟨Z562,Z1659,Z2698,Z3915⟩,⟨Z944,(R u101 Z1940 101),Z2909,Z4006⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1219 96),(R u101 Z2322 101),Z3403⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R (R Z2618 u49 49) u59 59),Z3758⟩,⟨Z657,Z1761,Z2790,Z3934⟩,⟨(R Z988 u81 81),Z2009,Z3052,Z4031⟩⟩,⟨⟨⟨Z155,Z4149,Z155,Z155⟩,Z1288,Z2369,Z3505⟩,⟨(R u106 Z498 106),(R u94 Z1545 94),Z2654,Z3830⟩,⟨Z776,(R Z1840 u44 44),Z2837,Z3953⟩,⟨Z1037,Z2049,Z3198,Z4049⟩⟩,⟨⟨⟨Z183,Z4166,Z183,Z183⟩,(R Z1390 u123 123),Z2416,Z3574⟩,⟨Z530,(R u96 Z1589 96),Z2678,Z3880⟩,⟨Z898,(R u101 Z1894 101),(R Z2880 u64 64),Z3973⟩,⟨(R u94 (R u85 Z1104 85) 94),(R u108 (R u106 Z2154 106) 108),(R Z3262 u123 123),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),(R u108 (R u106 Z2262 106) 108),Z3318⟩,⟨Z344,(R u96 Z1437 96),Z2541,Z3668⟩,⟨(R u16 Z570 16),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101),Z3919⟩,⟨Z962,(R u37 Z1971 37),(R u121 Z2940 121),Z4015⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1223 96),Z2333,Z3427⟩,⟨Z459,(R u96 (R u94 Z1529 94) 96),Z2639,Z3764⟩,⟨(R u16 Z675 16),Z1774,Z2796,Z3938⟩,⟨(R Z1011 u28 28),Z2022,(R u108 Z3098 108),Z4036⟩⟩,⟨⟨⟨Z159,Z4153,Z159,Z159⟩,Z1328,Z2379,Z3514⟩,⟨(R u106 Z505 106),Z1569,Z2659,Z3858⟩,⟨(R u16 Z786 16),(R u108 Z1846 108),Z2841,Z3957⟩,⟨Z1041,Z2053,Z3211,Z4055⟩⟩,⟨⟨Z190,(R u96 Z1421 96),Z2424,Z3579⟩,⟨Z539,Z1597,Z2682,Z3885⟩,⟨Z923,(R u101 Z1901 101),Z2886,Z3978⟩,⟨(R u85 Z1108 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3293,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,(R u108 Z2266 108),Z3325⟩,⟨(R Z401 u80 80),Z1444,(R Z2588 u122 122),Z3718⟩,⟨(R u108 Z611 108),(R Z1737 u42 42),Z2753,Z3924⟩,⟨Z970,(R u101 Z1987 101),(R u121 Z2944 121),Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1228 96),(R Z2354 u42 42),Z3437⟩,⟨Z471,(R u96 (R u94 Z1537 94) 96),(R Z2645 u123 123),Z3791⟩,⟨(R Z719 u80 80),Z1801,Z2803,Z3943⟩,⟨Z1017,Z2029,(R u121 Z3138 121),Z4041⟩⟩,⟨⟨⟨Z173,Z4158,Z173,Z173⟩,Z1358,Z2389,Z3522⟩,⟨Z516,(R u96 Z1580 96),Z2664,Z3862⟩,⟨(R u16 Z795 16),(R u108 Z1855 108),Z2851,Z3961⟩,⟨(R u85 Z1062 85),Z2059,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4060⟩⟩,⟨⟨Z287,(R u96 Z1425 96),Z2429,Z3633⟩,⟨Z546,(R u96 (R u94 Z1634 94) 96),Z2686,Z3901⟩,⟨Z928,(R u37 Z1910 37),Z2892,Z3983⟩,⟨(R u85 Z1112 85),(R (R Z2196 u41 41) u59 59),(R u96 Z3299 96),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1215,(R u37 Z2285 37),Z3335⟩,⟨(R u1 Z408 1),(R u94 (R u85 Z1478 85) 94),(R Z2593 u122 122),Z3724⟩,⟨Z645,(R u106 Z1755 106),Z2767,Z3930⟩,⟨Z980,(R u101 Z1997 101),(R u58 (R u57 Z2950 57) 58),Z4026⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1274 121),(R u106 Z2362 106),Z3470⟩,⟨(R u106 Z489 106),(R u96 (R u94 Z1541 94) 96),Z2650,Z3826⟩,⟨(R Z772 u80 80),Z1813,Z2814,Z3948⟩,⟨Z1029,Z2044,Z3155,Z4045⟩⟩,⟨⟨⟨Z178,Z4162,Z178,Z178⟩,(R (R Z1366 u28 28) u59 59),Z2399,Z3568⟩,⟨Z521,(R u96 Z1585 96),Z2674,Z3868⟩,⟨Z883,(R u101 Z1889 101),Z2856,Z3968⟩,⟨(R u85 Z1073 85),(R u121 (R u106 Z2100 106) 121),Z3247,Z4064⟩⟩,⟨⟨(R Z294 u69 69),Z1429,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z555,(R u96 (R u94 Z1643 94) 96),Z2691,Z3908⟩,⟨(R Z932 u81 81),(R u101 Z1935 101),Z2902,Z3997⟩,⟨(R u85 Z1156 85),(R u108 (R u106 Z2250 106) 108),Z3304,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),(R u108 Z2257 108),(R u96 Z3310 96)⟩,⟨Z335,Z1434,(R Z2485 u80 80),Z3663⟩,⟨Z564,(R u37 (R u1 Z1666 1) 37),Z2699,Z3916⟩,⟨Z945,(R u101 Z1941 101),Z2910,Z4009⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2325,Z3408⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R Z2619 u59 59),Z3761⟩,⟨(R Z669 u69 69),Z1765,Z2791,Z3935⟩,⟨Z989,Z2011,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4032⟩⟩,⟨⟨⟨Z156,Z4150,Z156,Z156⟩,(R (R (R Z1309 u25 25) u28 28) u30 30),(R u106 Z2372 106),Z3508⟩,⟨Z499,(R u94 Z1551 94),Z2655,Z3831⟩,⟨(R u16 Z778 16),(R Z1842 u44 44),Z2838,Z3954⟩,⟨Z1038,Z2050,(R u94 Z3199 94),Z4051⟩⟩,⟨⟨⟨Z184,Z4167,Z184,Z184⟩,(R Z1391 u123 123),Z2417,Z3575⟩,⟨Z531,Z1592,Z2679,Z3881⟩,⟨Z906,(R u101 Z1895 101),(R Z2881 u64 64),Z3974⟩,⟨(R u85 Z1105 85),(R u108 (R u106 Z2156 106) 108),(R Z3263 u123 123),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1180,(R u108 (R u106 Z2263 106) 108),Z3319⟩,⟨Z346,(R u96 Z1438 96),Z2571,Z3670⟩,⟨(R u16 Z576 16),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101),Z3920⟩,⟨Z967,Z1983,(R u121 Z2941 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1224,Z2343,Z3432⟩,⟨Z460,(R u96 (R u94 Z1530 94) 96),(R Z2641 u123 123),Z3784⟩,⟨(R u16 Z684 16),Z1788,Z2797,Z3939⟩,⟨(R Z1013 u28 28),Z2023,(R (R Z3100 u122 122) u123 123),Z4037⟩⟩,⟨⟨⟨Z160,Z4155,Z160,Z160⟩,(R u94 Z1331 94),Z2382,Z3515⟩,⟨Z506,Z1571,Z2661,Z3859⟩,⟨(R u16 Z788 16),Z1848,Z2842,Z3958⟩,⟨(R u21 Z1044 21),Z2056,Z3231,Z4056⟩⟩,⟨⟨Z191,Z1422,Z2426,Z3591⟩,⟨Z541,Z1598,Z2683,Z3886⟩,⟨Z924,(R u101 (R Z1904 u69 69) 101),Z2887,Z3979⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u96 Z3294 96),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1201,(R u108 Z2268 108),Z3327⟩,⟨(R Z403 u80 80),Z1447,(R Z2589 u122 122),Z3719⟩,⟨(R Z612 u80 80),Z1750,Z2764,Z3926⟩,⟨Z971,(R u101 Z1988 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4022⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1265 121),(R u106 Z2356 106),Z3439⟩,⟨Z473,(R u96 (R u94 Z1538 94) 96),(R Z2646 u123 123),Z3816⟩,⟨Z724,Z1808,Z2804,Z3944⟩,⟨Z1018,Z2030,(R u121 Z3143 121),Z4042⟩⟩,⟨⟨⟨Z174,Z4159,Z174,Z174⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2390,Z3524⟩,⟨Z518,(R u96 Z1582 96),Z2665,Z3863⟩,⟨(R (R u16 Z798 16) u32 32),Z1867,Z2852,Z3963⟩,⟨(R u85 Z1064 85),Z2060,(R (R Z3236 u59 59) u64 64),Z4061⟩⟩,⟨⟨Z288,(R u96 Z1426 96),Z2430,Z3645⟩,⟨Z550,(R u96 (R u94 Z1636 94) 96),Z2687,Z3902⟩,⟨Z929,(R u37 Z1913 37),Z2896,Z3985⟩,⟨Z1129,(R u108 Z2201 108),(R u96 Z3300 96),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4127,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1216 96),(R (R Z2299 u41 41) u61 61),Z3337⟩,⟨(R (R Z429 u25 25) u41 41),(R u94 (R u85 Z1481 85) 94),Z2594,Z3737⟩,⟨Z647,(R u106 Z1756 106),Z2768,Z3931⟩,⟨Z982,(R u101 Z1998 101),(R u58 (R u57 Z2951 57) 58),Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1277 121),Z2365,Z3488⟩,⟨Z491,(R u96 (R u94 Z1542 94) 96),Z2651,Z3827⟩,⟨(R Z773 u80 80),Z1817,Z2815,Z3949⟩,⟨Z1030,Z2045,Z3158,Z4046⟩⟩,⟨⟨⟨Z179,Z4163,Z179,Z179⟩,Z1370,Z2401,Z3569⟩,⟨Z522,(R u96 Z1586 96),Z2675,Z3873⟩,⟨Z894,(R u101 Z1890 101),Z2858,Z3969⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u121 Z2102 121),(R Z3258 u123 123),Z4079⟩⟩,⟨⟨(R Z298 u69 69),Z1430,(R u108 Z2466 108),Z3656⟩,⟨Z556,(R u96 (R u94 Z1647 94) 96),Z2692,Z3909⟩,⟨(R Z934 u81 81),(R u101 Z1937 101),Z2906,Z3999⟩,⟨(R u85 Z1157 85),(R u108 (R u106 Z2251 106) 108),(R u96 Z3305 96),Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
