import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2740890 : Store4 := (node (node (node (node (node (lf 57349) (lf 1351717) (lf 7121298999747529801888) (lf 132507192058063)) (node (lf 92919001325701) (lf 163831125229612) (lf 100949364644900102929432590) (lf 1157564759124213952)) (node (lf 10268876947) (lf 106114751766673) (lf 68725987057741) (lf 3326257)) (node (lf 1269787) (lf 95509714830349899919622172) (lf 129757943210148) (lf 3539303))) (node (node (lf 9463472261) (lf 125905424130181) (lf 5839118407) (lf 13577312605488242360368)) (node (lf 918828891648401540) (lf 15906218149) (lf 7583965261) (lf 3547567)) (node (lf 30238247673875) (lf 101167217803412) (lf 69825498701855) (lf 3350935)) (node (lf 51129237020685) (lf 139100905906333) (lf 7047274597) (lf 3187075))) (node (node (lf 4764917767) (lf 100617059377319) (lf 1477237857751449668) (lf 1892567)) (node (lf 1187857) (lf 12819226791) (lf 1008921229322190992) (lf 3522841)) (node (lf 100615582834835) (lf 101717107875993) (lf 140202833862815) (lf 3539273)) (node (lf 10551960982613777367054) (lf 69823216672799) (lf 131957033582760) (lf 1245208))) (node (node (lf 1677795335) (lf 10920940892388331929636) (lf 7315497029) (lf 210015244632126)) (node (lf 10134659219) (lf 35737416572945) (lf 14967038151) (lf 3424553)) (node (lf 153933305790484) (lf 1548349) (lf 141302345490649) (lf 3277149)) (node (lf 106113677910169) (lf 9371810785588751483038) (lf 130307497500845) (lf 139650057355316)))) (node (node (node (lf 1204359) (lf 55528894308389) (lf 9445602264933327044768) (lf 132507191861423)) (node (lf 756688309476966532) (lf 12483674284) (lf 14027448463) (lf 3187075)) (node (lf 86321931657349) (lf 132504104607913) (lf 12839492374438441861196) (lf 3473717)) (node (lf 50029725442067) (lf 103916399665309) (lf 1892455) (lf 3244399))) (node (node (lf 13221601413) (lf 1026915284316102788) (lf 6912794631) (lf 9445818464107210014896)) (node (lf 25840603766799) (lf 8707709976289488437388) (lf 6510223377) (lf 3293455)) (node (lf 47830836387863) (lf 34638307581975) (lf 52232641437727) (lf 3473729)) (node (lf 10478164998020038606868) (lf 1564735) (lf 7047274537) (lf 3416479))) (node (node (lf 11208302727) (lf 127004935774343) (lf 1477237857751433224) (lf 8389369917)) (node (lf 10035389090457605750792) (lf 16040583343) (lf 1769668) (lf 3440925)) (node (lf 100615582834823) (lf 106115288604825) (lf 140202699514015) (lf 3260747)) (node (lf 122606218043535) (lf 106115691405471) (lf 62129722662957) (lf 100066161770526))) (node (node (lf 22541666164741) (lf 92919941079177) (lf 14027432077) (lf 141304359002353)) (node (lf 1220629) (lf 91880723694654925561987088) (lf 123709622509721) (lf 3162411)) (node (lf 88520954929289) (lf 33539064504349) (lf 1013431976446263456) (lf 3318163)) (node (lf 123708011454623) (lf 175926223028284) (lf 1957999) (lf 139650191573046)))) (node (node (node (lf 2483101701) (lf 10773348923201055662084) (lf 5167947781) (lf 1080995317645164718)) (node (lf 86321394720901) (lf 7315267629) (lf 14966972559) (lf 3260675)) (node (lf 10268876933) (lf 33538661720085) (lf 1826911) (lf 3424567)) (node (lf 120407194837147) (lf 106115557138589) (lf 1612349146718330950) (lf 3441009))) (node (node (lf 7231862348606289805445) (lf 56628003282983) (lf 118211393151111) (lf 9445818463007429755056)) (node (lf 87420906365063) (lf 7449485359) (lf 132506252353743) (lf 3178773)) (node (lf 47830836371475) (lf 1396149973036613654) (lf 123710025195735) (lf 3178821)) (node (lf 6936696433977169445004) (lf 35738356211759) (lf 7584161833) (lf 3441023))) (node (node (lf 11208417415) (lf 1035927981531660455) (lf 1794253) (lf 17181941996)) (node (lf 7674566190327676371080) (lf 35737416622121) (lf 14497120404) (lf 3522847)) (node (lf 100615985488007) (lf 864792845495894168) (lf 1843297) (lf 3178833)) (node (lf 8191210140627843104910) (lf 106115691307167) (lf 13429788191944442740780) (lf 139648580960286))) (node (node (lf 1677860873) (lf 128105521160329) (lf 1062963875027648652) (lf 141304358904001)) (node (lf 15944596496389) (lf 97318524493969) (lf 6376104027) (lf 3309867)) (node (lf 101715094446217) (lf 68723839311925) (lf 1153045214162190496) (lf 3473761)) (node (lf 106113677893777) (lf 106115691421881) (lf 69826572574799) (lf 139652339056726)))) (node (node (node (lf 2483200005) (lf 95119098552453) (lf 13758931077) (lf 62129856716849)) (node (lf 112710479126669) (lf 11879686285) (lf 6510223439) (lf 3391749)) (node (lf 12147925125) (lf 101716973625493) (lf 53332690001999) (lf 3391803)) (node (lf 837756402579759250) (lf 139101174472861) (lf 1612349146650951718) (lf 3539313))) (node (node (lf 2617319431) (lf 56628540203047) (lf 126457663250566) (lf 204517485084724)) (node (lf 96217938911367) (lf 7449600047) (lf 123709085556881) (lf 3408153)) (node (lf 47832446984199) (lf 101717107974313) (lf 140202833862871) (lf 3375433)) (node (lf 846764701413179532) (lf 69823350956063) (lf 132506789404841) (lf 85771570872336))) (node (node (lf 1122313) (lf 26940786663461) (lf 5436448837) (lf 140754468831420)) (node (lf 1204243) (lf 35737416605737) (lf 188022797295638) (lf 3211559)) (node (lf 1253401) (lf 12819341499) (lf 1585320401457348688) (lf 3490135)) (node (lf 88521357631633) (lf 140200551866527) (lf 139104396091597) (lf 100067638165556))) (node (node (lf 92918464454791) (lf 8560118005452542083208) (lf 6375989319) (lf 141304224555201)) (node (lf 10182728842672787832836) (lf 132503030849681) (lf 14899962010) (lf 3178801)) (node (lf 7969822190145161576596) (lf 33538661785629) (lf 130307766132901) (lf 3359079)) (node (lf 123705863905425) (lf 106115557105825) (lf 69826438094895) (lf 1884262))))) (node (node (node (node (lf 141838207991812) (lf 29140078370853) (lf 9445602264933595545776) (lf 132507192058031)) (node (lf 92919001391241) (lf 1433773) (lf 14027448519) (lf 1157564758318907584)) (node (lf 99516339626131) (lf 132504104607917) (lf 53332555702301) (lf 3375413)) (node (lf 17044376608787) (lf 106115557187765) (lf 127558718357668) (lf 3342697))) (node (node (lf 11074084997) (lf 125906229502117) (lf 6912860231) (lf 13577312604388730732592)) (node (lf 918828892453707908) (lf 12684992653) (lf 5436448785) (lf 3383707)) (node (lf 47830433718291) (lf 103366241058964) (lf 69825364451415) (lf 3375425)) (node (lf 51131384569877) (lf 7084401006900703232156) (lf 57731273498665) (lf 3219847))) (node (node (lf 79187223900077411688054791) (lf 96218610196615) (lf 1477224662940811272) (lf 1892535)) (node (lf 44533509398537) (lf 11745419407) (lf 1080978823360118928) (lf 3293467)) (node (lf 87421443301511) (lf 106115288703145) (lf 122610245099679) (lf 3162443)) (node (lf 87421577519247) (lf 69823216607263) (lf 131957033566376) (lf 86871887822876))) (node (node (lf 2751537159) (lf 10920940888539839889416) (lf 7315628109) (lf 210015244501054)) (node (lf 10403094675) (lf 62126769446953) (lf 999917878962077846) (lf 3457321)) (node (lf 1261021641035644936) (lf 35738222026805) (lf 141302345441489) (lf 3293533)) (node (lf 123705863954585) (lf 1581121) (lf 1080994217999302828) (lf 105565330604086)))) (node (node (node (lf 9798992004) (lf 55528088969221) (lf 9445602263833815416992) (lf 140203773452495)) (node (lf 1155085) (lf 1417261) (lf 14966972615) (lf 3195139)) (node (lf 99516339658901) (lf 132503030800529) (lf 12839492374438441861148) (lf 3506485)) (node (lf 10404369013426501148690) (lf 139100906021045) (lf 61029942616135) (lf 3285391))) (node (node (lf 11074183301) (lf 1026919682631049348) (lf 56630687948871) (lf 8892402629997261095088)) (node (lf 43432789811215) (lf 1433647) (lf 7583965201) (lf 3326223)) (node (lf 30238247673863) (lf 170428463505446) (lf 69825364418591) (lf 3506497)) (node (lf 10478164998020038557708) (lf 35738356244535) (lf 7584161893) (lf 3539325))) (node (node (lf 13355786375) (lf 100617059360903) (lf 745549) (lf 68726792364093)) (node (lf 10035389090457605734408) (lf 16040452239) (lf 1769620) (lf 3490077)) (node (lf 118207768879239) (lf 864792845495992488) (lf 9371954918371161194702) (lf 3293515)) (node (lf 7010483411371519295630) (lf 140200686117051) (lf 68727060930637) (lf 105563719991326))) (node (node (lf 1677795333) (lf 128104984289445) (lf 15906480325) (lf 141304359002337)) (node (lf 15944596496403) (lf 91882494582086001678942224) (lf 15101272217) (lf 3195179)) (node (lf 119307280507017) (lf 68723570860085) (lf 1153045214564909216) (lf 3375457)) (node (lf 88521223381137) (lf 1441187619047702576) (lf 69826572574823) (lf 1572928)))) (node (node (node (lf 4630585349) (lf 10773348927599102173188) (lf 6778560517) (lf 1144046262788145326)) (node (lf 95117487743109) (lf 7315365933) (lf 16040714383) (lf 3293443)) (node (lf 12147957909) (lf 1387141674136010772) (lf 53332690034775) (lf 3473719)) (node (lf 102815008776339) (lf 139101174472885) (lf 1612349146718330918) (lf 3457393))) (node (node (lf 1105927) (lf 30239321546759) (lf 127007486173319) (lf 1024101)) (node (lf 96216999387271) (lf 3154436111) (lf 123709085573265) (lf 3277077)) (node (lf 47832446984211) (lf 1396149973036613654) (lf 140202833862875) (lf 3227973)) (node (lf 720662262378037388) (lf 35738356211743) (lf 13282160193960349040680) (lf 3473791))) (node (node (lf 13355901063) (lf 1035923583082487942) (lf 1794255) (lf 140754468831420)) (node (lf 7674638256168252850316) (lf 62125695688745) (lf 1761367) (lf 3178789)) (node (lf 118208171532423) (lf 1531963) (lf 53332690051153) (lf 3359063)) (node (lf 8191210140627843072142) (lf 140200686117039) (lf 139104396091621) (lf 126455112319016))) (node (node (lf 2751602697) (lf 6789194545579406164104) (lf 1695823) (lf 141304358772929)) (node (lf 29139004497941) (lf 132503030849705) (lf 6241869851) (lf 3326251)) (node (lf 119309428007049) (lf 35738221912093) (lf 1876069) (lf 3490145)) (node (lf 123705863938193) (lf 106115691421857) (lf 69826572574767) (lf 1835104)))) (node (node (node (lf 4630683653) (lf 125905692598437) (lf 15369543813) (lf 13577312605488510992464)) (node (lf 112711552868493) (lf 15906250925) (lf 7583965263) (lf 3449251)) (node (lf 6641530511650192507012) (lf 103915996881045) (lf 69825498701911) (lf 3440955)) (node (lf 981886983818403986) (lf 103915996946589) (lf 1071984270166769830) (lf 3309941))) (node (node (lf 4764803079) (lf 56628540137479) (lf 126458200121478) (lf 2089191)) (node (lf 113810124955783) (lf 91277957943850287122137102) (lf 132505178579089) (lf 3424537)) (node (lf 84023517438318590189256710) (lf 101717107974297) (lf 123710025162911) (lf 3424585)) (node (lf 1302559) (lf 34638576148511) (lf 132506789388457) (lf 86871082516496))) (node (node (lf 13745036271623) (lf 26940786663433) (lf 6241787981) (lf 2089087)) (node (lf 1543675923) (lf 62125695672361) (lf 188022327394326) (lf 3309863)) (node (lf 13745439023113) (lf 12685107355) (lf 193520556818512) (lf 3539287)) (node (lf 106113677910173) (lf 105015642808479) (lf 139104396091565) (lf 105565196386356))) (node (node (lf 92919001325703) (lf 8560118009301034123400) (lf 7449731143) (lf 141303419248833)) (node (lf 10182836931262867980292) (lf 106114751766697) (lf 68725987057755) (lf 3211569)) (node (lf 7969822186296669536392) (lf 68723570810925) (lf 128108474179749) (lf 3424615)) (node (lf 123708011454617) (lf 141300197728417) (lf 13503521126143398363182) (lf 1966192))))) (node (node (node (node (lf 1106053) (lf 55528357437477) (lf 9445602264933595545760) (lf 140203907735759)) (node (lf 684626317392527492) (lf 1532077) (lf 14966989007) (lf 1157563658807279808)) (node (lf 10537312403) (lf 132503030833297) (lf 68725987057693) (lf 3391797)) (node (lf 32437673631771) (lf 106115557187741) (lf 129757741613220) (lf 3309933))) (node (node (lf 13221568645) (lf 125906229436549) (lf 6912925767) (lf 141303419314385)) (node (lf 1171471) (lf 15906349229) (lf 62128917192781) (lf 3490055)) (node (lf 17044108140551) (lf 846777897163456660) (lf 52232909938719) (lf 3408193)) (node (lf 10478020865789331144716) (lf 9298023808194401697964) (lf 7584161895) (lf 3375485))) (node (node (lf 9597689991) (lf 127005338443943) (lf 1477237857080344584) (lf 1761463)) (node (lf 10035389073414974177288) (lf 16040452263) (lf 1080987069898670224) (lf 3375389)) (node (lf 100615985504407) (lf 106115288703129) (lf 140202699612319) (lf 3195211)) (node (lf 105014032031895) (lf 96114251522628260181950494) (lf 1941613) (lf 1277980))) (node (node (lf 13745036271621) (lf 10920940892388331929608) (lf 14027432133) (lf 1720444884026638398)) (node (lf 10403111059) (lf 62125695639569) (lf 15101272279) (lf 3506473)) (node (lf 153933305790472) (lf 35738222026781) (lf 123709622460577) (lf 3342685)) (node (lf 106113677910161) (lf 1441187619047702576) (lf 1135039063399170220) (lf 117659958689846)))) (node (node (node (lf 1089541) (lf 29140078338053) (lf 1613893) (lf 131407143362735)) (node (lf 15944059559941) (lf 3288703013) (lf 13893165199) (lf 3227907)) (node (lf 10537345173) (lf 132504104607889) (lf 12839492372788972978204) (lf 3522869)) (node (lf 87421711769747) (lf 139100906021021) (lf 57731273252903) (lf 3342703))) (node (node (lf 13221666949) (lf 1368103) (lf 56630687883271) (lf 9445818464107209818288)) (node (lf 9961593105863934074886) (lf 3288719399) (lf 62128917192721) (lf 3457297)) (node (lf 47830433718279) (lf 170428463505430) (lf 105784551419033653416149022) (lf 3522881)) (node (lf 88521223397525) (lf 35738356244511) (lf 62129454227497) (lf 3359103))) (node (node (lf 10134610055) (lf 127005338427527) (lf 181425459019852) (lf 1711436585126035516)) (node (lf 97316511015053) (lf 8781505959783715618958) (lf 14497120404) (lf 3522845)) (node (lf 100615985488019) (lf 864792845495992472) (lf 8265145767599913156766) (lf 3342667)) (node (lf 8191075032088930599054) (lf 106115691372719) (lf 68727060930605) (lf 117658348077086))) (node (node (lf 2751537157) (lf 101716168319113) (lf 13758931085) (lf 141304359002305)) (node (lf 29138736029715) (lf 91882494649641645491191824) (lf 123159866687640) (lf 3244331)) (node (lf 88520954912905) (lf 35738221977645) (lf 1153045214564843680) (lf 3408225)) (node (lf 106113677893785) (lf 175926223028272) (lf 62129856897103) (lf 139650862661696)))) (node (node (node (lf 1409392645) (lf 10773348927599370608644) (lf 1459221259950268420) (lf 1144045712428351662)) (node (lf 112709673787525) (lf 90673421238059478307602444) (lf 8781650092566125265038) (lf 3326211)) (node (lf 10537312389) (lf 103916265447589) (lf 69825498701915) (lf 3506487)) (node (lf 120407194820755) (lf 106115557073053) (lf 1612345848116068390) (lf 3482023))) (node (node (lf 1006706695) (lf 56628540153895) (lf 126458200178887) (lf 1024053)) (node (lf 96217938927759) (lf 7449468967) (lf 132505178595473) (lf 3277079)) (node (lf 47830836371463) (lf 855785096552431766) (lf 123710025195679) (lf 3293509)) (node (lf 846764701413228692) (lf 69823350956087) (lf 132506789404901) (lf 3506559))) (node (node (lf 13356032135) (lf 1035927981531652230) (lf 14631420108) (lf 17181941948)) (node (lf 7674638256168252850312) (lf 35737416622097) (lf 52232641372183) (lf 3227941)) (node (lf 118209782210711) (lf 4228341787) (lf 1585320401457348688) (lf 3424599)) (node (lf 8191210140077751713934) (lf 140200686117023) (lf 132507057823949) (lf 131952670539816))) (node (node (lf 2751668233) (lf 8560118009301034123428) (lf 5436465223) (lf 141304224686305)) (node (lf 29138736029701) (lf 106114751783057) (lf 1558297154291458074) (lf 3391789)) (node (lf 6789122479188201341064) (lf 68723839311917) (lf 59930162274341) (lf 3514795)) (node (lf 123708011454621) (lf 141300197744825) (lf 69826438291535) (lf 1867876)))) (node (node (node (lf 4630814725) (lf 99517145063557) (lf 125358017388676) (lf 13577312605488510992432)) (node (lf 112711552966797) (lf 12684992677) (lf 62128917192783) (lf 3482023)) (node (lf 1237015) (lf 103366442524836) (lf 53332690001951) (lf 3277117)) (node (lf 981886983952621714) (lf 139100905971885) (lf 1908841) (lf 3252619))) (node (node (lf 4764852231) (lf 10846928735012546469894) (lf 5436399625) (lf 2089175)) (node (lf 113811198828687) (lf 12819243183) (lf 132506252353681) (lf 3473689)) (node (lf 84023517546408279781031942) (lf 106115288719529) (lf 140202833862863) (lf 3457353)) (node (lf 10551960965571011592206) (lf 69823216705591) (lf 131957033582820) (lf 1179664))) (node (node (lf 1140924423) (lf 57727649128457) (lf 7315529805) (lf 69826438225983)) (node (lf 1812111379) (lf 35737416605713) (lf 1540282755446259734) (lf 3326247)) (node (lf 1261021641035644936) (lf 12819325083) (lf 193520556802128) (lf 3359067)) (node (lf 123705863954589) (lf 140200551768223) (lf 139104127590605) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 8560118009301034107016) (lf 5302181903) (lf 1157564759124345056)) (node (lf 86321931657363) (lf 97318390276241) (lf 53332555816989) (lf 3244337)) (node (lf 7969822190145161576584) (lf 68723570810909) (lf 130307497435301) (lf 3457383)) (node (lf 123708011454609) (lf 141300197695665) (lf 13503584177088541343790) (lf 2064508))))) (node (node (node (node (lf 1204357) (lf 29139809902597) (lf 9445602264933595480224) (lf 140203907735727)) (node (lf 756683911430455428) (lf 1532079) (lf 16040730831) (lf 3162371)) (node (lf 12147925139) (lf 106114751733905) (lf 68725718491165) (lf 3424565)) (node (lf 50029859676187) (lf 139101174472891) (lf 1062977070777794724) (lf 3211631))) (node (node (lf 11074117765) (lf 810742502202318980) (lf 5839052807) (lf 141303419314353)) (node (lf 17043571204103) (lf 15906218125) (lf 7584096337) (lf 3211535)) (node (lf 30238650343447) (lf 1499191) (lf 69825364418639) (lf 3440961)) (node (lf 10478164980977407000588) (lf 9298023808194401632412) (lf 62129454243881) (lf 3391869))) (node (node (lf 10134560903) (lf 100616656707719) (lf 1477237857751449608) (lf 2072701)) (node (lf 10035389090457605750796) (lf 12819226767) (lf 1080987069898653840) (lf 3391773)) (node (lf 118208171548823) (lf 101716973658265) (lf 122609976598687) (lf 3244363)) (node (lf 105014032031887) (lf 106115691405495) (lf 62129722662989) (lf 98966650126366))) (node (node (lf 1140924421) (lf 10920940892388331913224) (lf 15906513101) (lf 1153061708313116862)) (node (lf 84672462880915) (lf 62126769446929) (lf 14564384921) (lf 3522857)) (node (lf 153933305774088) (lf 68723839311931) (lf 1153045214564909264) (lf 3211615)) (node (lf 123705863954577) (lf 1441187619047702576) (lf 1135037413527748780) (lf 1490998)))) (node (node (node (lf 1409359877) (lf 55528894275589) (lf 6778626117) (lf 140203773255855)) (node (lf 42333143965709) (lf 4094042157) (lf 16040845519) (lf 3252619)) (node (lf 99516071190661) (lf 1482805) (lf 12839492374438441746460) (lf 3359031)) (node (lf 102815008792731) (lf 106115557138605) (lf 61029808136231) (lf 3375473))) (node (node (lf 13221798021) (lf 30239724216359) (lf 12027736550504854511622) (lf 9445818464106941382832)) (node (lf 9961593105864873598982) (lf 4228259887) (lf 101553901350691461298487312) (lf 3522833)) (node (lf 47832447000599) (lf 170427993604118) (lf 105785658228184424664121374) (lf 3547567)) (node (lf 103914654638229) (lf 69823350956091) (lf 7047258153) (lf 3383707))) (node (node (lf 13355835527) (lf 819750800968704134) (lf 1695949) (lf 141304224653501)) (node (lf 6493974569610265067656) (lf 1450033) (lf 1605780) (lf 3490079)) (node (lf 118208171532435) (lf 833265998702641304) (lf 9371950412022486253726) (lf 3359055)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 13429734148748914294828) (lf 1294366))) (node (node (lf 22541666230281) (lf 128105521160357) (lf 15906480269) (lf 141304358904033)) (node (lf 29139004465171) (lf 106114751783081) (lf 1794139) (lf 3260715)) (node (lf 101715631349909) (lf 35738221977629) (lf 9445746397715736690848) (lf 3440993)) (node (lf 123705863938201) (lf 175926223011888) (lf 62129856897071) (lf 1753174)))) (node (node (node (lf 2483134469) (lf 99517413531813) (lf 15369609413) (lf 1974385)) (node (lf 95118293082253) (lf 12685025453) (lf 1712209) (lf 3350935)) (node (lf 12147990677) (lf 103916265447573) (lf 53332690034719) (lf 3522871)) (node (lf 120409073901723) (lf 139101174472877) (lf 13208364209916567142438) (lf 3506545))) (node (node (lf 1543577607) (lf 56627600613383) (lf 117661570228358) (lf 827445)) (node (lf 113810124972175) (lf 4228243471) (lf 132506252353741) (lf 3375385)) (node (lf 47832447049751) (lf 106115288719541) (lf 123710025162959) (lf 3227975)) (node (lf 846764701413228684) (lf 69823350956079) (lf 128108608659625) (lf 3539327))) (node (node (lf 7305658333200028598407) (lf 1384489) (lf 1679437) (lf 16980476092)) (node (lf 7674638256168252833928) (lf 62126769446959) (lf 188022797295686) (lf 3309861)) (node (lf 7895918115861830975622) (lf 1414164371881811994) (lf 193520556818524) (lf 3473751)) (node (lf 88521357631641) (lf 105015911309471) (lf 132507057823917) (lf 1376296))) (node (node (lf 84122371432583) (lf 8560081976655523119240) (lf 7449747535) (lf 141304224686273)) (node (lf 29139004465157) (lf 132504104607919) (lf 14967070875) (lf 3457327)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 130307766132933) (lf 3539297)) (node (lf 106113677861009) (lf 106115557171377) (lf 69826438291503) (lf 131956831289446)))) (node (node (node (lf 78582687194285503361908741) (lf 125906229469349) (lf 1630279) (lf 13577312605488510795824)) (node (lf 774704907479523460) (lf 11611185293) (lf 6510223437) (lf 3514795)) (node (lf 17044108140563) (lf 103366442524820) (lf 69825498701903) (lf 3277119)) (node (lf 1286173) (lf 139100905971869) (lf 62129454243941) (lf 3449251))) (node (node (lf 2617434119) (lf 10847144907794660253702) (lf 7047094281) (lf 2089143)) (node (lf 927837191354310790) (lf 16040468655) (lf 1080987069898670284) (lf 3490073)) (node (lf 87421443301523) (lf 106115288719513) (lf 123710025097375) (lf 3490121)) (node (lf 10551960982613777399830) (lf 69823216672815) (lf 128108541542568) (lf 125354526933016))) (node (node (lf 22541666164743) (lf 10920688686960707141640) (lf 6241755205) (lf 210015244632158)) (node (lf 1812127763) (lf 62126769446957) (lf 1540282755446259734) (lf 3375401)) (node (lf 1261021641035644936) (lf 104466222637210) (lf 123710025179345) (lf 3178845)) (node (lf 88521357598865) (lf 9371810785588751548590) (lf 139104127590573) (lf 1474612))) (node (node (lf 92918464454789) (lf 385069) (lf 7449862223) (lf 1157564759124345024)) (node (lf 99516071190675) (lf 132503030833321) (lf 68725718605853) (lf 3309873)) (node (lf 7969822190145161560200) (lf 68723570745373) (lf 129757943210180) (lf 3506535)) (node (lf 8265006124671624773784) (lf 141300197695649) (lf 13503584176538181550126) (lf 2080894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x135a400c3b307d1 0xd8432b4803884a 0x201e3cf876e900b 0x202e2ab88098d76) (w 0xa22406c3c10cc5 0x15c21e5c3cb07a6 0x1d4c26e480f8ce6 0x20460b286b70d46)) (q (w 0x11b405048138a3a 0x205e28e84dc902b 0x165240cc7af0ea5 0x1a763ab869d0efa) (w 0x10942d4823509ba 0x20763d7870e9037 0x2086196881f8d6e 0x1484406482382c2))) (q (q (w 0x1e9e3d487a6904b 0x209e02f80690005 0x20a61df822f0655 0x1b4c37682110502) (w 0x1a1c34686890d1e 0x17ac330482b8006 0x174c016841c905b 0x20be32884c90996)) (q (w 0x38e0d680e30331 0x13640ccc8190d6d 0x20ce03881651063 0x1d5434d87b10cc5) (w 0x1ef417087d68d37 0xcb241ac07700f6 0x1ebc3d64837826e 0x20ee34d84d89073)))) (q (q (q (w 0x5f240bc129102d 0xf44144483d83c6 0x7840be483f8792 0x1b1e3d486c69083) (w 0x132a421c66d0ca9 0x7a43f548458226 0x1c92423c7f30f9e 0x174c32848498f52)) (q (w 0x21363d187449097 0x1fac1a4c3490fad 0x21461c98842909f 0x1eb4429c7af0ed5) (w 0x1c1a42bc55b10ab 0x19b43f547078f3e 0x1d5a42cc7fd0ffe 0x1d4a42dc77d0f2a))) (q (q (w 0x217626b885390a6 0x1cac3b9c7750ee5 0xfac430c55b10bf 0x2126424870490c7) (w 0x1c8a432c3b50cc5 0x19ac32a48678f5e 0x21ae40e872290d3 0x72a436c3ed0656)) (q (w 0xbec144486f83ae 0xadc159832a90e3 0x21ce0eb81cc8567 0x1e3a43ac5c50cad) (w 0x21e63bc88778f5e 0x196243dc1130fbd 0x1a7c365487d8ba6 0x21fe3b5855a8d97))))) (q (q (q (q (w 0x113437887690e95 0x41c18f48818502 0x2216083800a9107 0x1952443c47d09ad) (w 0xf5420448898726 0x1a5c379488b83c2 0x91c19a46f38502 0x223e1cf8654911b)) (q (w 0x22462ac88551019 0x224e2ad885f07d9 0x1f9a44ac7a90e09 0xe7c18f48978682) (w 0x219c3d64899822e 0x226e42483ee90cf 0x1f6e3ee81fb0fb5 0x1de20bbc1ef02ed))) (q (q (w 0x1bc4140489d8f5e 0x1eb643b87ac8de3 0x136243bc8671059 0x1dac44fc6a30ea6) (w 0x146c451c55b1143 0x7b41cc840a914b 0x22a643583e8914f 0x22ae351870f065d)) (q (w 0xc4a442c1191109 0x226e10482e31136 0x21b23dfc6330f7d 0xed4195486d876a) (w 0x22be39183e8915b 0xed4458c8a90655 0x1b843cf87269167 0x22de27b854a916b)))) (q (q (q (w 0x122e0e981cb0916 0x1c5434f875909ad 0x1a7e1da851b0656 0x1ec43aac79f0ea9) (w 0xfb245dc4d71173 0x1d4c26b48bd8772 0x1e7c39d46a38d46 0x111c45fc76f0ea7)) (q (w 0x1c42461c55b1183 0x23163d887118f3e 0x1a32463c6630656 0x232600186ed0f3a) (w 0x15fc2c182a10bc9 0x23361ce82889197 0x1e44467c79f0dc1 0x23361c588cc91a3))) (q (q (w 0x234e22086a30e71 0x13e246ac51b09ad 0xed41f648d78322 0x236e2ee858091b3) (w 0xe361c683a10511 0x156c46ec8550cc5 0x23861dc88df8a42 0x74c0e6835d07bd)) (q (w 0x1a5634b869491c7 0x1c5434bc7750eb1 0x23961da88c68eb3 0x155c473c85f07d1) (w 0x217642e855691d3 0xcba475c4a70ab9 0x4a440948ed8eb2 0x23be3ba873e9027)))))) (q (q (q (q (q (w 0x99422388f18dca 0xb8c2d884a711e7 0x1b0635086c091eb 0x12b42ad48f782ce) (w 0x1a3c346800291f3 0x202e405816691f7 0x59247ec18f039d 0x1bcc3c648ff80de)) (q (w 0x1b8640386e09203 0x1c5a373c6a10dcd 0x91414447178d42 0x129c2d88446900f) (w 0x6da482c0751207 0x1a843864907831e 0x232646482808e1b 0xa02484c8bf0ab9))) (q (q (w 0x1d422246ed8dda 0x1d1e3a3844c9217 0xa22486c3830511 0x1e4a487c39b0712) (w 0x24463b887938f2a 0x235a489c55d0c46 0x1ea435c49158a8a 0x1a843cc47058e0a)) (q (w 0xc7a350c72d0c46 0x1e5439e4917853a 0x59c48cc6bd0e7b 0x247604881b89237) (w 0x240a48fc72707d9 0x1572490c0751236 0x24960b389239012 0xcc2493c5df0b01)))) (q (q (q (w 0x207c0b24929824e 0x1a243438002903f 0x1a261e089288d0f 0x1af4371c7950dc5) (w 0x24ae47684da9253 0xc496c12b02c9 0x1a36347868d104e 0x1c9c347c79f0d75)) (q (w 0x209e1f681610d77 0x1f22497c3b30661 0xebc48047c98252 0x197c33182b90bf6) (w 0x24c603581669203 0x155a499c0e90995 0x106c2c149358ed6 0x24e635d8164926f))) (q (q (w 0x1d40b2493b87de 0x24fe07a8166927b 0x250610485af04c5 0x34a4a1c18d0369) (w 0x214c2ad4945812e 0x24640b2494789ba 0x252e18280d29293 0x198a4a6c41b09a1)) (q (w 0x4740e9494f8a42 0x250603a894092a3 0x4144a9c18d01cd 0x23de47b877692ab) (w 0x12fa4abc07d01a1 0x256606a80cf08d2 0x1c3c4adc7af0dbd 0x25760c881b48e1f))))) (q (q (q (q (w 0x2136226884d0ecd 0x136a1d2c35b0749 0xb841f7495f823a 0x24361c7890c92c3) (w 0xb4c32f87ad0c39 0x234413249638be6 0x25962e2858091a3 0x198a4b3c37707dd)) (q (w 0x18a24b4c52b0772 0x59a4b5c62f08ce 0x16c4132896d9252 0x1d4132496f80ea) (w 0x24324b9c5b112e3 0x25d6204840505ea 0x111a4bbc29b0ca5 0x2d406a49798956))) (q (q (w 0x25f62f5865e92f7 0x61e0c281871101 0x1dec3cf87b10cbd 0x26063cf87b092ff) (w 0xf86141828507c1 0x1dfa4c1c0970371 0xe5414449858eea 0x261439f4385870a)) (q (w 0xa14114831c8e7f 0x111c48c815e930b 0x246614f81b882bf 0x261e2fa85f71101) (w 0x262630e88790b21 0x18823cfc79f0f21 0x8c190498b8f1e 0x20324c6c10f02fe)))) (q (q (q (w 0xbdc204480d8a56 0x26460898320931f 0x20fa3bdc9810ef5 0x2606202840b0606) (w 0x15ba3bec7950ef9 0x1de24c9c4b10a6e 0x2a40c3477992b6 0x29c05488c8830f)) (q (w 0x6fc0e081850306 0x60e01284cc8153 0x1cea464c113063d 0x1124311873b8f3e) (w 0xb323cfc0730956 0xc0c144495b816a 0x101420583c7079a 0x265e33c8654932b))) (q (q (w 0xd7a4ccc3c70511 0x63c0da499b831e 0x267e2338570933b 0x112234ac6950005) (w 0xbdc48649a180e6 0x10241e6890c9347 0x10942cb49a58816 0x26a605a81d2934f)) (q (w 0x19924d5c2250641 0x17ac1f5886790ce 0x188439d8446935b 0xc824d7c4ab0bd6) (w 0xee44d64917922e 0x17ac30e49ad8a56 0x1cb6397872c9363 0xfaa4d9c7b707d6))))))) (q (q (q (q (q (q (w 0xb0c0e949b58772 0x16524dbc3db066a 0x22e426c49b9884a 0x10224ddc52b12d2) (w 0xa224dec1e9107e 0x25a24dfc397070e 0x27061dc89b39366 0x2112368c72f0da1)) (q (w 0x268c4ca484589d6 0xc0c20549a5934a 0xe4c18f49c3871e 0x9c14f8228938b) (w 0x20560148814938f 0x24ba4dcc5a11371 0xe744bb492f826e 0x221e293888692ef))) (q (q (w 0x26ba3cfc2e50f3d 0x1a4c00149af8b4a 0x1a2e34580028d27 0x7a001c6910005) (w 0x1a94021401f8d32 0x1a4637482808087 0xa0234cc6eb0501 0x1bd414a42818dde)) (q (w 0xaee37b82ba852b 0xd5a352c71906ad 0x1d0c22643578e36 0x1bae3a2844c8dd3) (w 0x1132377c7490899 0x1d3422646f58e96 0x12063a78480889b 0x18e227ac75d09e9)))) (q (q (q (w 0x1ebc24046398f36 0x13d63d784f48903 0xa5200fc7a9003d 0x1ea435242958f52) (w 0x1ab63ca86ac8d4b 0x1afa15dc7950575 0x1dd436746bf8eea 0x10e3ba80428d9f)) (q (w 0x1aba366c72f0d99 0x1e8434846af8e5e 0x1ba63d086e88d23 0x1a62345c7a30d15) (w 0x1e8c37546998f46 0x1b563ce86d48dd7 0x1cda37bc79d0e65 0x1e2c00147198f3a))) (q (q (w 0xa063c582808007 0x1aa2377c78b0ddd 0x1da436146a98ed2 0x1c6e3b487348d87) (w 0x1a4a397c7690ec5 0x1da437a46938ed2 0x1aae39086aa8deb 0x1c0236ec7210db9)) (q (w 0x114441747018e42 0x1cce2d8879e8e43 0xecc41b886b07c9 0x245c01182288e6b) (w 0x50400547378642 0xecc41b47438292 0x1d2638b832c8e8b 0xf04406874b8f6e))))) (q (q (q (q (w 0x87c190474d826e 0x1d7615286548e9f 0x149437a47638bc6 0xecc3f445258a52) (w 0x1d8c32845298772 0x1da625885668ec7 0x11ac3b147758a7a 0x7023c5c6510992)) (q (w 0x70405581bf030e 0x61e1b787348157 0x1cd619681270f9d 0x101417a83011331) (w 0xf3420447958816 0x1e544df82f50f37 0x1e7e20684ce8f3b 0x33a3d0c36107dd))) (q (q (w 0xc723d1c2bd058e 0xa244c287a98056 0x102c2028977057a 0x129c22447af938a) (w 0x20be48484488fd3 0xa223d7c3930f5d 0x23ea41bc30105ea 0x8d42c949098242)) (q (w 0x145433149778bd6 0x1274252844c930b 0x6e44e383229393 0x272428a865e938f) (w 0x186433049cb8c32 0x273607881668c33 0x99228bc5170aad 0x156a4e7c1650652)))) (q (q (q (w 0xfba4e8c6210cba 0x150c46b49d385c6 0x6340a780e693ab 0x20dc3de49d78206) (w 0x1b9c36089ce93b3 0x1ad600186b4939f 0x1e142e8413d827a 0x4ac34a45d18dea)) (q (w 0x1a402f869493b7 0x277e42a855693bb 0x1a544f0c1210659 0x99c132820b0466) (w 0x1f9a4f1c9e113ba 0x16b43fa49e58c8a 0x279e28a85568b5b 0xc8a4f4c3370639))) (q (q (w 0x27b607489eb8402 0x99a4f7c0b103a5 0x271a4f6c16713da 0xc35949f1822e) (w 0x6407d812b0007 0x59c0b2826713c2 0x1b9c3608717139e 0x279e27e89e68d67)) (q (w 0x5824f9c46d0145 0x16524fac12101d6 0x148433249f7846a 0x278c22649f98782) (w 0x118c23f84f113f7 0x156c311862113a2 0x19043fc49d18aba 0x18744ffc5eb13fb)))))) (q (q (q (q (q (w 0xefc1de86f30b92 0x1c5c37389e29403 0x28164bb89fc9407 0x279c4e48a030f02) (w 0x28064f389c91402 0x1dac502c89d1409 0x273c4fa89dc940f 0x27243cc8a030d82)) (q (w 0x273e50389e71402 0x27762d689ff0c41 0x273c4ee8a050f1d 0x11224eec7f50b5a) (w 0x7c43a087bd095a 0x16b418780750d66 0x133c206825713e2 0x195434187c5022e))) (q (q (w 0x185c2a887ff13ba 0x277608b84ca8d67 0x1ace4f2863d0d65 0x28062a3854308a9) (w 0x1a4a359c6b30fdd 0x17ac2c84a0381d6 0x27944e789d0940b 0x1fd42d6863d0ffe)) (q (w 0x207446787930ee6 0x1c8c39387290e56 0x1fbc3f587c507de 0x1acc1b08393073e) (w 0x273e119832e8d67 0x24224e8c5c50c35 0x3a426749098256 0xef43794a09881a)))) (q (q (q (w 0x1eea30cc9cb0c32 0xcb24e5c1f103b6 0x3c44ed4a0b824e 0x276e0b389f502ca) (w 0x25dc4828233085d 0x207444e873d0656 0x1d44ed86b70d7a 0x113438c86f1077a)) (q (w 0x140c28f87470dea 0x25de4f3855d0ab6 0xef4195825b13b5 0x1edc37987170d82) (w 0xb6c16986191392 0xb6c16989e712ee 0xe4c0f889f084b7 0x1fbc503825a8c33))) (q (q (w 0x25de41c866284b7 0x19143f385ad04b5 0x1ef43f786190f8a 0x1acc17187eb05ca) (w 0x18f43ff425b84ae 0x96e3f7825b0c33 0x1072359c3a9080d 0x6e4267846d0052)) (q (w 0x18cc3fa446d822e 0x96c4fac7fd13e3 0x53c0a9800a84b7 0xabc1588660829f) (w 0x28360748166940f 0xc7a3a8c6e90ea1 0xf6c4ad4a0f866e 0x1c06380844c92b7))))) (q (q (q (q (w 0x284615782ad0661 0x1642001c00301f5 0x283a07dc47908fe 0x23ec37e447f8726) (w 0x284e24c87468dfb 0x285619b83930639 0x23ec3b080eb0a19 0x198a50bc7470dde)) (q (w 0x1d42234a19875e 0x156c23b865e9437 0xebc1f44a1d8a3e 0x36e06d8002943f) (w 0xfa2510c02f0015 0x11221d6c367075a 0x7642364a238952 0x19dc32a4a25873e))) (q (q (w 0x24b2514c393144f 0x64131492d80be 0x82c03482669457 0x59c4948266945b) (w 0x28c608b84ce945f 0x27b636086e713d9 0x28ce1ce85db0ca5 0x28d605b84b501a5)) (q (w 0x173a51bc6690ca9 0x17ea2e7c6f50f0a 0x20240b247858f1a 0x287e1b38a1e9473) (w 0x28ee16882d90de1 0x1122201c3cd0805 0x287a45fc55b117e 0x25dc3914a3d8e5a)))) (q (q (q (w 0xf1638f83c492ef 0x1c7e1f688b504c9 0x1f1251fc9df10c9 0x1cb41f44a4186ee) (w 0x1cb43d089ec9487 0x2306460855c8f43 0xedc4f6c3730de1 0x29161f683ef075e)) (q (w 0xfa2523c9e50fdd 0x14341b28a4992ee 0x1ba4440875f075e 0x293611682629497) (w 0x10343608a0d099d 0x156c45f8a0d8eee 0x99401f8a16949f 0x233c0b28167145a))) (q (q (w 0x143452287270d1e 0x16bc37486f50ebe 0x28644404a2d80ea 0x291632287ee9433) (w 0xd94347872707d1 0x113444089db93b6 0x28943e24a518a06 0xb643de8a5114a7)) (q (w 0x1d43f582e105a2 0x112422f8a2c94a3 0x154c52887a10e82 0x1d43fa85af0ffa) (w 0x145428f87eb076a 0x1a32516c5210f9e 0x1c5c360874713c2 0x20bc3bb8413081e)))))))) (q (q (q (q (q (q (q (w 0x1a3603a85af0aba 0x1ef444089db14a5 0x1d417082d105b2 0x233c4f149db889a) (w 0xfb43918727103a 0x1a3424f844d13b6 0x145429087cf145a 0x1fd42d787fd0a3e)) (q (w 0x292a346c7eb076a 0x1cd24edc2d905a2 0x1f143db8a250e2e 0x1ef44ed84fd130a) (w 0x1ffc1da87fd05c2 0x233c4fd47358c7a 0x1c8c3938985103a 0x1cd43d083ed0f6e))) (q (q (w 0x16bc527845b0932 0x1fac1da80750fea 0x1cd631e87ff0d1a 0x1dac3d0c83910c9) (w 0x1a3439a8a3e93b7 0x1fbc523863d0ffe 0x59a346c9f10fd6 0x20e433247358d76)) (q (w 0x219e43383ec93c7 0x27ee0a78a0109c5 0x1572512c81d0659 0x1de41324a2d8ee6) (w 0x1af439e84488ef3 0x292e30c87ee947f 0x283e1c88117141d 0x1a344f88a290ff9)))) (q (q (q (w 0x98a12dc25b0ff6 0x18cc3fe468d846a 0x207e40f833094a3 0x294e18681e5080d) (w 0x1aae0e086ab0159 0x1a24412c8c51049 0x295e08384ca94ab 0xfb24efc9df0cc5)) (q (w 0xed41964a598e6a 0x147c28a86f494b7 0x147c28a874694bb 0x298638b832a94bf) (w 0x19924f1c9e30ed5 0x217c2ab4a638f6e 0x8d43bc859494cb 0x1afc0ae47798b46))) (q (q (w 0x24a40b24a678e2a 0x29a618b86549253 0x155a535c483097d 0xbdc1444a6d8a0a) (w 0x20242ad4a6f8606 0x1c8a539c16714e3 0xed45124a75944a 0x247e347891e94ef)) (q (w 0xed453b872307d9 0x29ee4bb83ec94f3 0xc7a38fc2350e3d 0x21dc1f647a98f52) (w 0x29fe360878094fb 0x1942540c0990371 0x2d40694a838bb2 0x243c18f4a8585f2))))) (q (q (q (q (w 0x2c40674a87822e 0x2a2e09387cc9513 0x592511c0711445 0xecc1964a8d80c2) (w 0x11ac20e4a8f824e 0x2a4e20f84429523 0x70207dc0fb0ab5 0xcaa54ac1270766)) (q (w 0xcba54bc3b10472 0x1bb434989090476 0x11d42c84a998de2 0x3ee07d847588ee) (w 0x17f254dc41f0881 0x8406945fd8f0e 0x119422a4a9d81aa 0x2a8616e83ee953f))) (q (q (w 0x156a072c0e50339 0x84051419d8952 0xcd2010c0d301aa 0x4440bf4aa3823a) (w 0x124402680be954b 0x2a9e33a8650809b 0xe1c4df8a6f0f35 0x10944d74995932a)) (q (w 0x2aa64508556935f 0x5f24cac6771329 0x2aae03b81df0286 0x1572556c5eb0cc9) (w 0x1012557c6211222 0x5fa558c9c30796 0x8a2559c179008e 0x25c06b4ab5922e)))) (q (q (q (w 0x2ae62ef8656956f 0x160255dc8790b2d 0x156a55ec5d70446 0x1f40ba4abf8a3a) (w 0x1dec2c94ac18212 0x2b1621284dc9587 0x210a563c22d0669 0x4b434a48438732)) (q (w 0x113426c8ac98246 0x108444384809597 0x1642240c8190be2 0x186a443c4dd10b6) (w 0x2b364be87ad8f5a 0x132a567c071135d 0x206426d4ad189ca 0x2b5639c844695a7))) (q (q (w 0x1e7256bc77b0cc1 0x144c554479d83fa 0x4bc26d4ad989f6 0x132401684ca95b7) (w 0x2b760798160805b 0x2b7e28d83b50d35 0x199a3a4c7490eb5 0xb2c0e94ae18c0e)) (q (w 0x14745544ae38cce 0x12f42b64ae5826e 0x198a574c67515cf 0xbe40674aeb8f6a) (w 0x2bbe29e866695db 0xe6432a4af18c0a 0x2bd620d84ce95e7 0x199a57bc5410ccd)))))) (q (q (q (q (q (w 0x194a302c6050a92 0x2be62ef8653872e 0x15ba57dc5d30b01 0x6640b0456f8966) (w 0x2bf61d989de8333 0x18aa0ccc19909bd 0x29d41f444df8c06 0x2c0617083ec95ff)) (q (w 0x282a581c225126d 0x11ac2f14a0b8782 0x54c21884e2960b 0x2c1e36787148863) (w 0x49c54783b3037e 0x174c2ec841c951f 0x2c2e03881649613 0x74a586c51b10c9))) (q (q (w 0x2baa052c3a9014a 0x132a575c1bf0d9e 0x2c462738b0f821a 0x2bca589c4eb161d) (w 0x7ec2b54b158cf2 0xe440da4b178cf2 0x15042b64b1983ea 0x2c7633c88889637)) (q (w 0x179258fc6751095 0x14cc27c4b21854e 0x121424386669647 0x2c9e23284c8964b) (w 0x1792594c1e30a9d 0x1d4c3934b2b854a 0x2cbe1718620965b 0x298a598c7930c3d)))) (q (q (q (w 0xed43304a638e2e 0x2cd642b86649667 0x35a34fc2350d3d 0x16fa59bc4bb0132) (w 0x14742ab45bf84ae 0x44c27384ca9673 0x2cf6088817a9677 0x21f259fc4970ad9)) (q (w 0x19a43284b418cea 0x19ac3284b438ba6 0x257e40c895e968b 0x3fe10f80ff0641) (w 0x266a5a3c19306bd 0x2d26144890f07b2 0x184a5a5c30505f2 0xbbc4384b4d857e))) (q (q (w 0x180c179862890e3 0x11325a7c659071a 0x2202231c46309e2 0x89a5a8c3bd077e) (w 0x2d4e2bf829d005e 0x16442ca82b50479 0x2d561c68656847b 0xcb25abc35d0335)) (q (w 0x2d6e40e8b59825e 0xa945aec3590511 0x7325afc6550ca2 0x17842c241cd96ae) (w 0x4e44e7821096af 0x1bc437686930daa 0xb2c2498610939f 0x2d8628d84d88c23))))) (q (q (q (q (w 0x1c8c5b1c83912d1 0x26e442d84dc96cb 0x1094409485b884a 0x129c4604b6780ea) (w 0x1bc1708a5896d3 0x26ee09489ba94b3 0x197a5b5c51109b1 0x44c4e24b6d8a36)) (q (w 0x2dbe38788ac938b 0x2b0a5b8c223124d 0x1982561c82d0bd6 0x12a42ae4b73918a) (w 0x24341e5898e96eb 0x178a4c7cab11386 0x2d82558c46f054e 0x2de60978b7795be))) (q (q (w 0x132a5bdc2f112f5 0x12142b84b7d89d6 0x2e061dc83e896ff 0x98a5c1c45b0a19) (w 0x12dc3184b8580b2 0x1dec4be4b878bb2 0x1360e4804c8ef7 0x2be20e4c46f1641)) (q (w 0x19bc3ba4af98cda 0x3fe1a380fe8eeb 0x26922cfc59f1409 0x19ac3c549a5866e) (w 0x263e338898e8f17 0x12023cec6790f39 0x16e45a744818a4e 0x131c22784c4940b)))) (q (q (q (w 0x120624d8480898b 0x6e2263c0f11405 0x19bc5734a039562 0x109409184da9563) (w 0x2c8637e82ea95cf 0x16425a7c2b10b25 0x4bc0b14b89884a 0x2e3609184d89717)) (q (w 0x14be37587670a5d 0x1daa3b3c42509b5 0x4cc1974b8f95a6 0x2e4e15a85fe9723) (w 0x264210ac28d0429 0x5fa55ac113156a 0x27d25cac4eb03f6 0x14743f84b978726))) (q (q (w 0x146c3e847f18a42 0x2e5a3e6c7f10f9a 0x1f461a281130e9e 0xb2c304843500ad) (w 0x1fc642984dc886b 0xd1408987d1063d 0x4dc29584d88fa3 0x2dfe5bf856a90a7)) (q (w 0x13225cbc4b70ad9 0xa442e84b9989ca 0x25f25cdc61b0c42 0x29d41f3485790ae) (w 0xa8c5ae4a75876a 0x21cc0d981b5058e 0xfc09d4b5d839e 0x138a09dc32d0656))))))) (q (q (q (q (q (q (w 0x138a028c05100aa 0x197a02ac0470096 0x14a434d4b9d8a46 0x148c29388808a53) (w 0x12e42598454973f 0x1d8c2ef86509743 0x2e9609481649747 0x2e9e2ad845b0aad)) (q (w 0x1fba5d4c4991101 0x253a273c7c109ce 0x1b6c11f494f8772 0x1bbc3b04bab8d26) (w 0x1e223b0cb830ddf 0x11ec21385fb11f6 0x1eda23dc80311aa 0xee44a787899486))) (q (q (w 0x2e0e2538620929f 0xfa41f783ab1475 0x12642108440975b 0x9ec0118274975f) (w 0x7ec27485708047 0xa9c15281b89763 0x20dc04980ce854b 0xce418e42a780fa)) (q (w 0x146428987469767 0x43c19d89aa976b 0xcb44358800821f 0x464267486b8766) (w 0x2ee646787b0976f 0x2eee0be80e102fd 0x22025dec2350655 0x4445ca4bbf8b9a)))) (q (q (q (w 0x2f0e35f8adc9783 0x166a5e2c4250881 0x8042c04bc7883e 0x24420d80309793) (w 0x2f3620d85849797 0x238a5e7c13309b1 0x29e25e8c053009e 0x2b7c26e4a79825e)) (q (w 0xcec4c84bd38a36 0x2ad619d8ab497ab 0x1bca5ebc42515a5 0x200a5ecc36306da) (w 0x21241f34bdb9032 0xd9c1ba88809093 0x2f7e2fb86ec97bb 0x2a8a5f0c1291021))) (q (q (w 0x17bc4404aa38752 0x2f9618883ee97c7 0x215a454c8a916b1 0x19925f3c51b094e) (w 0x146c09783b50e96 0x8f434986da97d3 0x2f4c2c788c697d7 0x4bc1da8be90a36)) (q (w 0x21fe253887e97a7 0x2db43d887551005 0x146c2aa4bed8a36 0x2e225f8c4a717df) (w 0x29941f7487990f2 0x17242e3888094cb 0xfb435d8ba497e7 0x2fd639a83ee8d77))))) (q (q (q (q (w 0x2fde21288bb12f9 0x1c7a5fcc07702f9 0x23dc4754bfb876a 0x20b45dc897291ef) (w 0x2ee617183b5046a 0x1bb25fec04f0871 0xea44c24bff9212 0x147c2fa865e9803)) (q (w 0x109429184d69807 0x81416c826689af 0x12be3a884ae980b 0xfa23a8c14d12a9) (w 0x117c2ae4955900a 0x1bf2603c49f0892 0x1bf6175806b00c2 0xf9a604c0750891))) (q (q (w 0x17cc3764c0b85c6 0x4bc01c832e981b 0x8fc34c86d8981f 0xedc1d786f09823) (w 0x305608a894c9827 0x5d260bc0290371 0x20e44be47378e6e 0x306609c88fa92fb)) (q (w 0x3e634386b101f1 0x188a09dc6b50275 0x129c2aa46b18526 0x306e09c86948d6b) (w 0x99a4e3c39f138d 0xb643764c1d80de 0x98c10a8264983f 0x30860c781ca842b)))) (q (q (q (w 0x1c72611c2e70c45 0x28aa1c0c3810502 0x64133471d801e 0x80c4154019801e) (w 0x2c402b482b8412 0x28ae19f817880af 0x2c6a612c2b7015d 0xde41894b1b8ce6)) (q (w 0x16d42bf4c278406 0x30ae099832c9853 0x2692616c1a307d1 0x2b1c13149a58cf6) (w 0x30be0a88334958f 0x1bc2618c2e30c45 0xeec2974c338762 0x178a297cb511102))) (q (q (w 0x28dc32b846f054a 0x75c2f1c39f0372 0x4740bc410b8216 0x30de230861a986b) (w 0x102c20283c710e1 0x26fc438879a878f 0x2b821e3c3c7070e 0x30e6466879b87ba)) (q (w 0xf741444c3b863e 0x2ec0e681d2987b 0x24401841cd8286 0xd8c1b686f0987f) (w 0x30ee3348c3a9883 0xf64333861103a5 0x2b8a308c2890c76 0x18463088ae387ba)))))) (q (q (q (q (q (w 0x1ee60eb81df0f71 0x1ee43e181eb0f75 0x1eee041817e8f73 0x1f0e3348c39146d) (w 0x59261cc0b5019d 0x5244464c4380b6 0x31160c78288911b 0xe340dc81b5012e)) (q (w 0x2ece10f8bb2988f 0x31261ed83d70511 0xcaa5aec18d16b9 0x2e4e2ff8b930762) (w 0xa22625c5ef0c41 0x2d724cec38d133a 0xbec41f4b5d827e 0xe1c43889bc989b))) (q (q (w 0xf344cc4871872e 0x9ec2dd822a9333 0x14fc22a4c4f84e6 0x12c42b64c518a6a) (w 0xa2262ac67518a7 0x110247ecc4911fa 0x78c0bc4c5788b6 0x5340054c59828a)) (q (w 0x2444310414d82a2 0x244610d892682a3 0x316e09f81430015 0x2b6a62ec4b908a9) (w 0x4bc0b0469d8d3a 0x315629f8c5498bf 0x1d8c32884670ad9 0x2a630c66b0a82)))) (q (q (q (w 0x151422a4c6380f6 0x3196024800a8a8b 0x319e240842115a9 0x1002634c2bd03a5) (w 0x50c41e4c6b83e2 0x2ca42b34c6d80f6 0x113c22884670ae2 0x1e62594c7630ca2)) (q (w 0x10ac4a34c6f8e5a 0x2efa638c519093a 0x31bc1f64bbf8b96 0x31d62cd87f898e7) (w 0xb9c48fc91f02c9 0xb5c1f64c7780e2 0x28fe51f816498f3 0x1ada63dc73d088d))) (q (q (w 0x125c54d4bd797ae 0x14cc29e84549537 0x15162a4854498fb 0x58a3a4c7490ecd) (w 0x10942cf4c7f80c2 0x157442f83ee9903 0x164e56b85929907 0x2b520e2c1c50369)) (q (w 0x157256ac42515a6 0x12c422a4ad7895a 0x321e1638408990b 0xfa2644c4b70ae1) (w 0x6440d947358e6a 0x323617383ec9917 0xa22647c5dd08a9 0x3232648c2fd05e2))))) (q (q (q (q (w 0x1fca646c4ad10c2 0x1fac42c86790a36 0x190c3f34c938c8e 0x325e2438454992b) (w 0x1942619c3ab1865 0x441894c998bba 0x327631f87fe9937 0x14ac64e4c9f8a36)) (q (w 0x328e17389ae9943 0x1952652c12902c1 0x31342024ca7871a 0x21c60f488710816) (w 0x1362415c2071055 0x1b8413348ed91da 0x313602784368dc3 0x1834247849311c5))) (q (q (w 0x32ae25489a09953 0x2e0a481c0731205 0xe1c41b4cad8f26 0xf3c0f287950812) (w 0x32be05c82888f2b 0x1f3a658c5f31101 0x16ac3fd4cb3826e 0x26fc2034cb58fea)) (q (w 0x1c163828312996f 0x30f265cc2f912f5 0x109434f43d987b2 0x32ee62481d2987b) (w 0x1d8a65ec5b50b01 0x159a4cfc651133e 0x1bc5174cbf8a7e 0x8bc3498c409983)))) (q (q (q (w 0x331615588809987 0x23165de88c51559 0x29ca556c05f02c9 0x119c3b14bbd80ea) (w 0xe8e1ac83a28ec7 0x30c23b1c7630ca1 0x1d45fa4cc78b8a 0x12042f8898a97eb)) (q (w 0xb5c620498b8936 0x332e5ad86b69993 0x3c00c88f10fd1 0x23c62f68be28033) (w 0x24725f1c86107dd 0x212418941098212 0x247603b800a9093 0xb24f9c02913e5))) (q (q (w 0xd044464ccd89ca 0x2e1e33a8b86911b 0x23e21e3c33d078d 0x240e64ccf8a42) (w 0x182e3058ca8839b 0x2d3a21ac6030869 0x126c6334b4f8472 0x14a6193852898cf)) (q (w 0xa9a654c5a11711 0x114c0e642a783ee 0x2d7607e8b5c839b 0x10d2438c67910e1) (w 0x196c29442c5858a 0x14a603a8b8a886b 0x1fde2d885a90fed 0x11525c5c07102cd))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c6534cd18c1e 0x335660983ec99a7 0x23f662489a911f9 0xd7a4d4c5410f85) (w 0x169c1304cd7832e 0x336e45586b699b3 0x247a66ec33f1329 0x12cc2b64cdf80de)) (q (w 0x338e501865699c3 0x1cde19d81450e6d 0x15b2634cc6911c5 0x1c4a672c1dd18a2) (w 0x303c0b24ce78f26 0x1c8c393881d0d1e 0x17dc5318a96981f 0xb5c3794a63876a))) (q (q (w 0x233418f4a9785be 0x33ae29a856a99d3 0x28125a9cb531979 0x2eaa676c6750ba6) (w 0x233432a4cef856a 0x33ce31b87f499e3 0x4a44184cf58fbe 0x20e44804cf7994a)) (q (w 0x33e631b87de9203 0x48c418c83102c1 0x33f61b0865499f7 0x16d42e98b531681) (w 0x5460a8855a9683 0x5825a9c1050995 0x129c5394cff9012 0x2d046794d0180ea)))) (q (q (q (w 0x188c2e286509683 0x340e2d882e50956 0x26fa3aec75d0ca1 0xbdc2034d05816a) (w 0x34262ed86569a0f 0xfb2685c45f0829 0x304c664c3e91992 0x24408a81b89a1b)) (q (w 0x34465b585689a1f 0x14fc689c0b703a5 0x345e24280d49a2b 0x161268cc0b703a6) (w 0x8aa68dc5dd082e 0x8e13a80230542 0xf12115cb610ffd 0x146c55442818502))) (q (q (w 0xaf615e82888543 0x1ffa1e2cb810ffd 0x186a68ec86912d2 0x31ec35e4d1f8942) (w 0x2e2c03884ab18f7 0x348e16f8c129a43 0xfba4f6c36513d9 0x347a691c3e91a46)) (q (w 0x171e5ce844d0b8e 0x347e1b483790de1 0x1072692c81916c1 0x9fc6204d2788ca) (w 0x1a4c13fcd0d1a46 0x34a629a84f89a1b 0x250a695c9bf0ca9 0x317c64a4943820a))))) (q (q (q (q (w 0x207452d87ea9a5b 0x32540978d2d0d6e 0x34be097889e9a5b 0xfba698c63b0ffd) (w 0x34ce1b68313051a 0x34ba696cd2d1a61 0x16dc13b4d2f8a36 0x34d631b82010fea)) (q (w 0xe5c1c38313100e 0x6540e8480786c2 0x183428888db08aa 0xb3400584d90fea) (w 0x9b403c807f0c6e 0x26fc40380b504e2 0x19e443883070caa 0x166c24384c29a6f))) (q (q (w 0x107c58f88db0ada 0x20cc26d87f50a22 0x201c138826d0c6e 0x34dc3de865507ee) (w 0x8b43e7884710e2 0x2d6419788530752 0x1adc44a881d1032 0xf8c0978c5f0d72)) (q (w 0x1ada138c6790aa2 0x9c43f98c5f1a5e 0x9c664a8d2d1a62 0x1f7a403c3b31151) (w 0x1afc294427184e2 0x340a419c7d70e2a 0x1fec0b186bd0f26 0xe1c4ec8a6f00de)))) (q (q (q (w 0xf0442386550812 0x4bc4198b590752 0x19e42a887d707c6 0x34c2037c63b0ffe) (w 0x4bc35b881916c2 0xd3c03787f30a52 0x325413883270fae 0x349435b406f9a5a)) (q (w 0x1be03787c082c7 0x2ba2138c1e715d1 0x105c22a483383e6 0x22a627684ca90e3) (w 0x3b407a805f1a19 0x8e179802291b7 0x2042574c9690f9d 0x22a2681c061084e))) (q (q (w 0xedc23d48a98aa2 0x12645658b9d130a 0x1cc420a447b8a36 0x1f6632187d89597) (w 0x340a556c12d1559 0x2f1c56d4d03825a 0x34c04c84550c1a 0x24444ce82f1016a)) (q (w 0x2e840ee8cf30b6e 0x25a43e7851111ae 0x1c5c3db87150d2e 0x31dc3de87c514b6) (w 0x1fcc1da87fb025e 0x2b6e20f8ada9223 0x77462382451221 0x1fec63b87bd0fe6)))))) (q (q (q (q (q (w 0x1edc4b487cf076a 0x1f140978a5b0e2e 0x296c38a869709b2 0x1c5434b8b61025e) (w 0x244609787eb14b6 0x236c12f82331985 0x29d437187230622 0x296c1718713103a)) (q (w 0x24443f587fb0fae 0x3d4079812f01d2 0x914011425f81da 0x19d46768ca7140a) (w 0x4bc5b040238b72 0x236e6428ce48623 0xc443f980231681 0x1fac52d87150d2e))) (q (q (w 0x4bc079825f0f8a 0xc9c037834d0fbe 0x80c4e74023992a 0x1a6c11542098412) (w 0x8ae28d812f0cb6 0x23b45d5803902c9 0x34bc35b822b077e 0x2c543f9851b025e)) (q (w 0x311a12fc58904ae 0x76c3de840105ea 0xea41e087cf11fe 0x1fcc1cc812f0456) (w 0x146c44f86b7162a 0xd3c3eb8b150fe6 0xc9c07487c504be 0x3cc64a8023025e)))) (q (q (q (w 0x1f7c03780ed01ea 0x1be28d89348047 0x156a115cbe504cd 0x23bc3b98c0708f6) (w 0xf0441d425f8a36 0xd3656f84d88623 0x1daa23dc4a71145 0x1adc0b248a39a4a)) (q (w 0xfa41d78a3a91db 0x8c69848ff87de 0x1f2609787c88047 0x8ae39686e70455) (w 0x1532488ca7102c9 0x3422a6c44f08a2 0x1362012c029004a 0x4d426c49358a46))) (q (q (w 0x3c07c413591f6 0x273e0ec8c4681f3 0x2e9c2ad89e71425 0x284e01187c0940b) (w 0x18c26e803f11e9 0x6c00c4a71884e 0x140c44040198b62 0x129c1718be2962b)) (q (w 0x1fb429587ca9683 0x3423f6c511162e 0xb3c69a4b618162 0x1cb438683e70626) (w 0x130c1788bd09757 0x7342b4859b04ee 0x14442f485b71a36 0x18dc43286610fea))))) (q (q (q (q (w 0xf8c27583130402 0x1ffc1da8bab0f6e 0x34a25e3c7e70492 0x3541ab8ba10302) (w 0x1b643de86990162 0x8fc16782e705be 0x1c9445683e7055a 0x1c0c44a8707103a)) (q (w 0x1fec12b8589178e 0x1ffc3f383b50066 0x2eac3ad88530f9e 0x1f1412483b506de) (w 0x5bc3ff800b0fce 0x404088810d02e2 0xf8c1a58a1301d2 0x1b660408c6286af))) (q (q (w 0x13ac32183570995 0x1d6c42943579426 0x1ec41e8bab0f9e 0x15a241ec3b50492) (w 0x144468d81cd0986 0x2aac41c88650fea 0x1c8c31b820103c6 0x61c1f388490f9e)) (q (w 0xdbc41e87d705c6 0x1f9c00587c5076a 0x44408687ff0ff6 0x132c27580e90202) (w 0x284c275864306ae 0x20f605980ce86af 0x1f3c1e081371075 0x15c4593851118a2)))) (q (q (q (w 0x1f9c0fd8679162e 0x13ac32187ff0fd6 0x13621abc3571426 0x10d62958137086a) (w 0x21aa1abc3570fbd 0x1f9c3e287cf06de 0x444086800b0286 0x13ac265811d0202)) (q (w 0x20ee1ab86431426 0x1ffc3f383110f9d 0x44400581430fda 0x2df408e84eb0202) (w 0xd5c50986431076 0x1152188c7f30fbe 0x15c45bf8721096e 0xfa21abc67509d6))) (q (q (w 0x1f141dc836f16ca 0x7ec3ff87eb0f9e 0xc441ab81ef03c6 0x1bcc3c247ed9426) (w 0x1fb63f687f28f0b 0x78c3e384350fb1 0xd5c3ed8a1306ae 0xc443f687e10fba)) (q (w 0xb044df43119426 0x151221ac4090816 0x8d445547c79932 0x84600b82108fb3) (w 0x20c23edc0f319ed 0x1ce23eec12f01e6 0x2f6c3b547e197b6 0x20ee5ed86b68fdb))))))) (q (q (q (q (q (q (w 0x4dc3ec484982ce 0x2d645e187149157 0x18fc3f34aab826e 0x72c45b81d296cb) (w 0x2eae05a88b79a32 0xf405686a91475 0x70426e818508fa 0x1b3c34b82e1037e)) (q (w 0x24bc391871507ca 0xecc09b82351156 0x61640e8744807b 0xf40e0c63b0ff1) (w 0x14741b088cd0556 0x1fac3eb888f0f8a 0x19543e7863f0fce 0x1c43de403d8fbe))) (q (q (w 0x11f61a289c487cb 0x1b3e54185450f85 0x2a3a3e1c4251021 0x2d6c47640dd81ba) (w 0x23b61e08aaa9157 0x582455c0751155 0x31ec0b349c582c6 0x1c1638281669787)) (q (w 0x24aa4a4c949088d 0xcb2495c425046a 0x7ec1ab4bc78752 0x2f9603a8ba497a3) (w 0x8a2623c2351371 0xe4c50a83370f52 0x29a6534833498c7 0x22ae1da812f1155)))) (q (q (q (w 0x29a6624814d14d1 0x12521e9c3d315dd 0x7ec407443b8876 0x21c4264480f89d6) (w 0x13ac58b853315df 0x31ee11a869c962f 0x326611a84250d39 0x20f2594c4eb1651)) (q (w 0x2dfa41ec00b00ee 0xf4a661c4eb03f6 0x2c5c3b143d38c1e 0x38408d4763901e) (w 0x40417a883c81c3 0x132c01689bf13e6 0x132432a8ba315e6 0x330c2b88b270986))) (q (q (w 0x2e92407c4eb03f6 0x61a58bcb5b0d6e 0x12c465f418785c2 0xecc6658ca49747) (w 0x1f542d287d2974b 0x206456d47d38fee 0x59411686b70b36 0x2f823eac12f103e)) (q (w 0x16a464c47f78a56 0x329617b89be95b7 0x337265fc361146d 0x1bd451d4ccb83ee) (w 0xa0c17c802099bb 0x2eb415589ec99db 0x126427e86f519e2 0x33de2ad8557174e))))) (q (q (q (q (w 0x15725d6c9ed1759 0xfb2686c49f0a06 0x2eb41d88d2985a2 0x44c0ef8736975b) (w 0x34a61db8d288e6f 0x8606982a30041 0xa22696c1850ed5 0x44c2674d3585f2)) (q (w 0xfa416f8c328227 0x45c2f14d3787de 0x136409881348bc7 0x4d6377850c8263) (w 0x1fa2377c07702e9 0x306a69cc06d0826 0x1a44e64c1b979e 0x1a6034893e939b))) (q (q (w 0x33b249fc8391439 0xbe426f4a1d816a 0x271e08b89c689bf 0x33b61b982d907dd) (w 0x2f6a69dc0910839 0xae42fd4d3d8a36 0x8042c245fb8cbe 0x188c133840d0b8a)) (q (w 0x268617280731342 0x2eaa69fc6870e61 0x140c50b4d4185f2 0x155c27e89c89a87) (w 0xf0c33249c98ab6 0x27b41d88c788787 0x351637a8c799a6e 0x17f260cc1331831)))) (q (q (q (w 0x32a44dc86eb056a 0x351e4f68d368bfb 0x111c22080130829 0x4c37b8bb48027) (w 0x1bd46208d369a93 0x353609787669a97 0x1a5256ec12f15b9 0x334a6a7c0f501da)) (q (w 0x21c42bf4cd38cd2 0x242e212890a9aa3 0x271a6a9c5d30cad 0x22745c449c783b2) (w 0x2e262f58b889aab 0x2b4a6aac5eb1aa9 0x131c4f64d578252 0x330c3b18b289ab3))) (q (q (w 0x131c6a347638cf2 0x2b9c5f54b2982c2 0x20646a64beb884a 0x30761728c1c9a9b) (w 0x24c626389310d25 0x8945e64d5b8de2 0x357633b87ea979b 0x1fe43fd8c9317ed)) (q (w 0x324e6ae864710b2 0x1dac40c889d17d5 0x230c2ad806100d6 0x1a4437c4beb884a) (w 0x111237cc2eb0d23 0x10b44084d5f8e72 0x217202fc12d00be 0x3c4564844d09fa)))))) (q (q (q (q (q (w 0x1b3c01e48499092 0x28845db403d861e 0xcec00380051322 0x1a7c3f38007956a) (w 0x22243f5803d0ffe 0x1f5c21287f30f82 0x2124408499199ea 0x327c4618499093e)) (q (w 0x168c03a8c7b0fce 0x1fcc3fa87d70f8a 0x264467a888f084a 0x2eb45c886929323) (w 0x1b4031872d0e2e 0x8d462387790f02 0x2f9c3ff863f0fce 0x109423e87eb05c6))) (q (q (w 0x1f143fd87d70fea 0x327c3f34779911e 0x1f0403a8c7b1186 0x1f5c3fd84a70ef2) (w 0x26443e984250fe6 0xbc267477999ea 0x271c42487c49323 0x126424f84a90f7a)) (q (w 0x1d43e788111186 0x1f9c00387c116ce 0x1ffc2d1851b0d3e 0x19a43f987f50fae) (w 0x1de4649842519ea 0x11042ba8c30800f 0x1b9c477878f04c2 0x311c3c0877f113a)))) (q (q (q (w 0x1f9c1718425046a 0x1fec34184a70c7e 0xf8c3f987f50fae 0x1c3e987791926) (w 0x1a7e24c8a18800f 0x1fe23bcc72b1a89 0xebc4404007800e 0x1c8c35b8b289093)) (q (w 0x33d442287c0938f 0x92c0054a21800e 0x133c5db8a69020e 0x168c3f0890b081a) (w 0x1fdc3e78cf11466 0x109403a863f0ffe 0xfb432e8ca88fc3 0x1d0439c872d113a))) (q (q (w 0x27b4564893a94d3 0x103c20986f5089a 0x1ef41708a691216 0x1444293852304e2) (w 0x1fac3fb87cf0fc2 0x1f9c31f8c630ffe 0xaac51080751932 0x1f140038a3319e2)) (q (w 0x1fd42d18cf5111e 0x1f863fc84250fae 0x1ef450d81e7167d 0x2b3c2888a690f9e) (w 0x18fc3ff8bf70fee 0x1f9c58e87eb05c6 0x1fec3e080751932 0x168c21287e1108a))))) (q (q (q (q (w 0x1c3fa87d70ff2 0x304c33045a399ea 0x128424d85c90dea 0x1ecc597861d173a) (w 0x320444e877d0f1e 0x1fec3ff82e30bd6 0x1f5c3fc87eb0fa6 0x19e433a866b0fea)) (q (w 0x156a003c0070b46 0x30122d1c0730dc2 0x233c46a8a19087a 0x1c9c24c88191072) (w 0x279c2ad8ba70e46 0x33c415589db19ee 0x223c3e2851b0b5e 0x58e0b18164887b))) (q (q (w 0xf43ff843d1929 0x1f5c3fa88890fd6 0x13d201ec00719ea 0x23ec5f9818909fa) (w 0x1bb45388d391862 0xd9440c87530f26 0x1dbc3b885f306e6 0x156c0a88b410ed6)) (q (w 0xb8c4c5851b094e 0x223c67c41898b5e 0x1fec3fa81890f8a 0x1f9a0c4c63b0ffe) (w 0x3a43b5847f1a5e 0x1f0403a8a730ab6 0x1fac3fd84a708fa 0x33e428d87d70312)))) (q (q (q (w 0x1c01e8d310fea 0x4bc64a403d8fe6 0x156c3b58d250313 0x146c341847d0f82) (w 0x1fec2538d310cb6 0x34b455f443d8fe6 0x1c21e8cf488fb 0x12a42d1443d807a)) (q (w 0x4a40b144f585c2 0x7643e087cf00ea 0x27ac27a45a383d6 0xe7c23685a30f7a) (w 0x1f5c3fa85af022e 0x108448045a38a36 0x230c10286e18ed6 0x12a403984f50ab6))) (q (q (w 0x230a27ac51b0b5e 0x146c2d7855b0dc2 0x1f86480876a8dc3 0x34a4480c9ed07d1) (w 0x1f3c39b87e693d7 0x206444f81311836 0x113460989eb0e46 0x1f8450289e70dea)) (q (w 0x8143708499093e 0x13d43de851b0416 0x1a7a098c7f50fae 0x34342ad89e705a2) (w 0x233c3b98267180a 0x1c8c393872b1072 0x304c4f542058b5e 0x127c3f089e70dea)))))))) (q (q (q (q (q (q (q (w 0x33b428d86e10932 0x1fd4098820509eb 0x3252098c51b0fae 0x2f3a34fc7ff076a) (w 0x146c4f5869315be 0x1dcc60c8a048dc3 0x1b84391872b113e 0x18c34f86430fce)) (q (w 0x1f5c2c4813100da 0x97a031c7ff0a36 0x81440c88390416 0x146c2d787230e56) (w 0x58c09184f500ea 0x1f1403187c100ea 0x1fd400385890b46 0x33cc3ef87ff0fae))) (q (q (w 0x10f430b86691aba 0x99a01ec7f3007a 0xb8c3f48c310aea 0x1e4c39e86e3094e) (w 0x4c64ed855a80c7 0x58e1da812f123d 0x1c9c347818902c9 0x1fac1b082e307de)) (q (w 0x1f0403a8b1d0caa 0x1f5c01e80071426 0x33f444d42058ff6 0x132c3f587df01d2) (w 0x8142758763108a 0x1fd401e84d30ff6 0x211467a42058fae 0x10f664e87e684bf)))) (q (q (q (w 0x34741b088011702 0x1adc35f88390e56 0x22ac3f344f597ca 0x1f043f587d70c86) (w 0x97c50986cf0ffe 0x1f5c3f584f50f9e 0xf4003825f0f82 0x97c5098b1d040a)) (q (w 0x1f9a102c03d000e 0x190c3e087eb02c6 0x1fac17187c100ea 0x1ffc3eb86750ff6) (w 0xf410286790cd6 0xc4401e8845000e 0xf42a882050cd6 0x19c00f403d800e))) (q (q (w 0x83c20980f7011a 0x19e1de8662803f 0x26aa046c1f30ad9 0x341452941638232) (w 0x2622102c3cf03a6 0x2e0a107c2e30b4e 0xecc35d425f8b62 0x26044d189bc89eb)) (q (w 0x1c8426145759386 0x79c2b3845108a6 0xd6c07145a38ad6 0x15ac32a84cb09f2) (w 0xb241ef40e38b46 0xf7e2ed86528593 0x168e05a8837196d 0x19e429884e501c5))))) (q (q (q (q (w 0x1f6c3ef46538fde 0x1f143e7852b0f82 0x7ec0f486791112 0x1aee31f87ff0ca6) (w 0x1ef43fd82cf135d 0x26643ce89950812 0x19e43fc87ff00ea 0x1b864a88ad48d9f)) (q (w 0x1f3c24b84c30b46 0x2fdc2888ca10ada 0x212c03a85a90ff6 0xfc43fc87ff000e) (w 0x18fc22884530d9e 0x19541cb83870d76 0x19e444481591426 0x1f5a2d1c2570ca6))) (q (q (w 0x168c329c679078e 0x2f4440745a38d76 0x168c35dc6790f82 0x1eba2d1c67915e6) (w 0x1a367c3c7066e 0x19e41e386cf1426 0x88c4cc8404800f 0x1b3e50a83370726)) (q (w 0x1f3c24b84890dc1 0x1d42888ca10ada 0x1fe43fd87ff17ee 0x266431f86bb0fa6) (w 0x19543288397191e 0x1b3c50986531096 0x19e41e385a3000e 0x1fe403887c2800f)))) (q (q (q (w 0x32843e08b1d1426 0x15441f188470252 0x1c0fe87bd0f82 0x56435d4007948a) (w 0x2c9c2614007800e 0x2dfc2988c5d06ae 0x7ec33c8bb10ad6 0x14dc2b743c789d2)) (q (w 0x168e29880e28adf 0x582329c5a51789 0x1a72007c165001e 0x2bfa216c23b085a) (w 0x3c34a46bb876a 0x1c9c40e868f13c2 0x2c1c49746cf8e46 0xd601a8039152a))) (q (q (w 0x2d1a01cc397107d 0x45c5684397870e 0x15bc62e85708dc3 0x1cde25589a08adf) (w 0x5d23b1c36f129d 0x14144744087810e 0x12a4461479d8a3a 0x169c55d825e8f5f)) (q (w 0x4745eb81648f87 0x1f865eb81608fa7 0x129c4a3480f81e6 0x174c65e489b884a) (w 0x247e22f8c569157 0x21f2296c84d0a59 0x1774501484d8cd2 0x2b4a497ca370cae)))))) (q (q (q (q (q (w 0x254641c882d1546 0x304a4c4cc731705 0x1a44174499594ba 0x1a461de866085d3) (w 0x15aa462c3c11189 0xb9c1f749a38a62 0x26be0aa88fc9357 0x198a388c7110659)) (q (w 0x25c0d8474b8e96 0x161414e89189387 0x13ac268429d854a 0x276e2d887fa9233) (w 0x1332071c66b01c5 0x3b434549eb8222 0x4844988d468d17 0x24a649482669407))) (q (q (w 0x285624f85010ab9 0x33a488c0751221 0x3362510c0d70912 0x147444d4a3385c6) (w 0x1f8609787e0948b 0x29a628c8499128d 0x18411d8cdb02c9 0x1a3603a868c94e3)) (q (w 0x2a56030803f02c9 0xdfe1bf85cd0c99 0x1bec0968c4305d5 0xabc37886990d26) (w 0x2d7237dc3ef07d2 0xe940dc4aa383ae 0x116420a43a58366 0x150e2a18870956b)))) (q (q (q (w 0x161a48cc10d1231 0x2aee05189f308de 0x2ce256fc41709a1 0x1872583cb5b0ed6) (w 0x1e843914b1d98de 0x2cfe51a86148f43 0x248e25489231715 0x22ca08dc0050235)) (q (w 0xb9c5674b47846a 0x241439f8596959f 0xca4331473f8b52 0x26fc43e426384c6) (w 0x63c0d84b5b85ee 0x21c42ea8c288363 0x2d9e67f855c96bb 0x2e0e035806111f5))) (q (q (w 0x59a4f5c41b13d5 0x5603280c5002a 0x20b2032c6f70025 0x12b42ac40c59072) (w 0x2d6e33b8b5a8ab3 0xbd40f280b50041 0x2e76290855a9723 0x2d822fdc5fb0cc5)) (q (w 0x19a45414bb180ee 0x112401d842e978b 0x7644d7403b8882 0x147c24c8554885f) (w 0x26be15180a28aab 0x34aa5e8c3c11669 0x4440c14bd78cee 0x2f965488aa68307))))) (q (q (q (q (w 0x155a0bbc10d02ed 0x19ec6444bf38a42 0x26004811a9837 0x241a08dca5f1409) (w 0x241e17a8837070a 0x15a2621c0711291 0xed45804c5783e6 0x318e27384ca98bb)) (q (w 0x2102345c0f50d15 0xa5c15e4841828e 0xf24610429786b2 0x11c215ec1d9106e) (w 0x23ea04ac419012a 0x142a1acc11f024a 0xc8a225c50f0896 0x24dc005450b820e))) (q (q (w 0x143c112800a8a1f 0x24e649c89d28a1f 0x27a25abc22316ad 0x30864cc890d0446) (w 0x1f5a639c6350ff9 0xb844b349db93b6 0x404088800a98f7 0x326607981669927)) (q (w 0x327e22784510a95 0x32864e68aad11f5 0x2320a1c1430ddd 0x7cc558408d897a) (w 0x156c27d8ba88ddf 0x1102558cba70aae 0x19cc1e94ba98826 0x38e29980e287a7)))) (q (q (q (w 0x422142c285054d 0x79c68a410983d6 0xe5e1e48396854f 0x30820bbc4eb02ed) (w 0x19dc57943c9879a 0x14ce08a8bca879b 0x2e22485c5a91215 0x76447e4b898b4a)) (q (w 0x2f2e2d28d5491fb 0x29a22bac67b0ae9 0x16a43464a698842 0x241e0f889068d1b) (w 0x330256ac5a515a9 0xb8466f4c2185c2 0x116e22d8760996f 0x29c23b0c3770f39))) (q (q (w 0x16bc031479d8256 0x171e2d585c680c7 0x2a824d0c5b11341 0x14845e84a7186ea) (w 0xe1404b81b69543 0x19621c2c3d1107e 0x1e2459946598cea 0x14ec2b54bd1876a)) (q (w 0x33665c186ec9983 0x25de1dc89771701 0x11162238ab50889 0x1eea3a4c3b50e91) (w 0xb9c46c47bb83f2 0x25cc3878330956b 0x25ce69f84448e1f 0x24fa4d8c5a71361))))))) (q (q (q (q (q (q (w 0x2e0635b86c10eee 0x9342cd804f0599 0x1cb4580404f8b6a 0x33d60ef814299bf) (w 0x202a67bc7cd0aad 0x8d42c9480b80ea 0xd9e1b38afe99f3 0x1342607c12f181d)) (q (w 0x10344854cfd8832 0x34161828d3499ff 0x317268ac1dd0ae1 0x1dda62ec7b70e5a) (w 0x1dcc49f4cdf99be 0x320a49fc7230e56 0x2c32641c3770a0a 0x1fc459c4c5d98ba))) (q (q (w 0xed41f447f18a3a 0x126421088c29673 0x34ae289885c9a3b 0x252a696c01901b5) (w 0x14142ae494b812e 0x34e624c855a9a6b 0x95269fc12909b9 0x4ac63f42558092)) (q (w 0x188414882e898ff 0x12345fe42e98c36 0x12fc24281cc97fb 0x1dc06a80cf08d2) (w 0x11a405141cd8162 0xa0c17a87a301aa 0x1e8e1a2898e85eb 0xf4e1e989bf10d1)))) (q (q (q (w 0x314a3d1c7a30fbd 0x24343ef4c538a7a 0xe4e1c987de9a8f 0xc926aac5eb02a1) (w 0xf4441f890d0446 0x35862da8abc921b 0x33824d1c4e51345 0xef43524ce18a7e)) (q (w 0x358e33a85668d4b 0x1d026b2c8e711d5 0x5a44c64d678d5e 0x414005416982d6) (w 0x242452f416b822a 0x20964128a0a931b 0x17dc11c8b4f0575 0x72a159c3bf0566))) (q (q (w 0x1f7a15dc1cf0922 0x11c19a4337866e 0x283c3ef4d698092 0x92c05982cc941f) (w 0x14e02981d28497 0x23fe6948c4111fd 0x2a2d5c5ab16d1 0x2202687cd0f1286)) (q (w 0x2e34650496392c6 0x32ac1158740971b 0x1eb45b6422b80e6 0x148443088bc96db) (w 0x96e12d87de9ad7 0x24e2617c3cf185d 0xfba49cc37700ea 0x1e9c395864d0522))))) (q (q (q (q (w 0x35b61ba86b90d7e 0x2f8a1b3c3ab06cd 0x109c26e4be385ce 0x4dc43544278272) (w 0x21ae41c8b3289bb 0x1f7a6b7c1e503a5 0xf044ef431f863e 0x77c5d849df8a42)) (q (w 0x11f6253847c9763 0x35c605a83dd03a1 0x35c45a4890f1385 0x2a2a081c103031a) (w 0x34bc03749c3825e 0x2a2e171896680df 0x28a53ac2e314e9 0x34606a80d10532))) (q (q (w 0x2ba14ccb1d11b1 0x17c459a40af8d4e 0x35ce52f8747163b 0x2ca26bac12702c9) (w 0x2a3639286b9151a 0x1f7a6bbc12b047d 0x13f45544117822e 0x30b40b04d798a26)) (q (w 0x278e4f185569af7 0x14841e088dd1739 0x15be0fe856e973b 0x35f63db87171415) (w 0x26d2565c6e91595 0x172c5a849b585ce 0x28ce11a8a329aff 0x1f7a6c0cd051539)))) (q (q (q (w 0x23243ef43918722 0x27e66be89f89193 0x133a550c5eb1541 0x1ea43ef4d7d8832) (w 0x15262a48d128f53 0x32962048ca50809 0x360e37587870bf5 0x133c20c8c8b08a9)) (q (w 0x1f7a6c2c1d90122 0x12dc6b146e18dc2 0x361e27d8d2a9ac7 0x74a6c4c5191a71) (w 0x22ba0d6c1d5035a 0xa5c06741d597b6 0x176432c41d183a2 0x13ac0888cfc915f))) (q (q (w 0xf7e33b83de99fb 0x34ca1a2c3450fbd 0x71c1c24d8b81e6 0x71e41f8301128a) (w 0x1f7a1c2c39b0fbd 0xc743ef4217842e 0xc8619087de863b 0x1f7a1c1c3830fbd)) (q (w 0xc8c3ef438f871e 0xc9619287de8647 0x1f7a083c1070fbd 0x4643ef4317862e) (w 0xc6618c87de8233 0x1f7a1a1c3430fbd 0x8743ef4347868e 0xce619c87de843b)))))) (q (q (q (q (q (w 0x1f7a19dc33b0fbd 0xe2c3ef43898712 0x87e10f87de8717 0x1f7a111c2230fbd) (w 0xc3c1a74225844a 0xd2e187834a869f 0x1f7a113c30f044d 0xc6c3ef4315862a)) (q (w 0xe6e1cf87de8637 0x1f7a1cec39d0fbd 0x245c3ef439f921e 0x233646687de921f) (w 0x1f7a48bc9750fbd 0x275c3ef494593ba 0x1d3e3a787de92eb 0x1f7a23fc47f0fbd))) (q (q (w 0x27a43ef49d79462 0x11b623687de93bb 0x1f7a4f4ca570fbd 0x2a1c3ef485190a2) (w 0x223e44787de9463 0x1f7a4c7c98f0fbd 0x22243ef4a579632 0x211642287de9113)) (q (w 0x1f7a543cb3b0fbd 0x2d2c3ef40ff81fe 0x1f463e887de9633 0x1f7a442c8850fbd) (w 0x43c3ef4b3b976e 0x2d2e61d87de821f 0x1f7a5dbc30f189d 0x2ecc3ef4b499692)))) (q (q (q (w 0x26964d287de9767 0x1f7a085c10b0fbd 0x26a43ef48999132 0x2dc65b887de9353) (w 0x1f7a011c30f0045 0xc3c1d14c3b99e2 0x313e67487de8747 0x1f7a188c30f0621)) (q (w 0x2f343ef45e38bc6 0x2c0e58187de979b 0x284a2bac5750fbd 0xc3c0704a13861e) (w 0xe9618783a481c3 0x1f7a089c1130fbd 0xf243ef48839106 0x143e28787de8793))) (q (q (w 0x1f7a5abcb570fbd 0xc3c0044abd957a 0x58e0b187de8013 0x1f7a187cbd50fbd) (w 0x142c3ef490d921a 0x5a60b487de8a17 0x1f7a514ca290fbd 0x40c3ef4bd59ac2)) (q (w 0x1f7e25d80d68207 0x23da64cc0711931 0x246c3f44ce980ea 0xcbc4148bfe9237) (w 0x81c101832b077a 0x8e416b886c97ff 0x1ac208891a90db 0x1a4454c888101ea))))) (q (q (q (q (w 0x169440e883913c2 0x129c59a85150a3e 0x2f64231491b8bd6 0x1e3c1f488eb0c36) (w 0x147c48d87230ed6 0x21b44c48b3505be 0x129c1da85eb0b4a 0x21b64e987d688c7)) (q (w 0x246e1cf89831691 0x2bba1c4c3890645 0x2e446a3498989ca 0x33c644e89f69723) (w 0x4740ba81df0f9d 0x1d9c02c87bd0a3a 0x1a5c22389031006 0x129c4fb877f11de))) (q (q (w 0x2f9c21e84250b4a 0x28d404347678382 0xe9c22a82f703c2 0x6340ca82890146) (w 0x2c62d80e706b6 0x13c1128417010f 0x1fe42f48cbd1852 0x1934401865f0b8a)) (q (w 0x1dac3d388191072 0x1ffc28d8bef0eda 0xe3c6a3898f05ee 0xd143e8890d03c2) (w 0x139c31987f50c8e 0xd843e0863510f6 0x18ec58687fe8147 0x10f2073c6430fce)))) (q (q (q (w 0x10942d488d513ee 0x39e3eb80e70ff2 0x20e407383470e9d 0x15743b58819113a) (w 0x1f1428280a30fd6 0x21ec27386330fea 0x1f9a051c6350f82 0x313c17987cf12b6)) (q (w 0x8b42f4896910ca 0x26e465485fd007a 0x18e43fd87bd0ae6 0x13f437a84a70952) (w 0x21746c4855b1a1a 0x1df42128a6d0ffa 0x1ed440c876b0eae 0x43c3a140e78d2e))) (q (q (w 0x266431983350fea 0x8b423f890f0ffa 0x16a44fb85950fce 0x39c3f587d10fae) (w 0x1d5c3be84250fe6 0x32405283ec81cf 0x3265338a0a814b 0x177422a83a31649)) (q (w 0x2d1407185670eba 0x2e3217bc66b10d2 0x1c8c39388190d1e 0xfa46768c128c73) (w 0x146c37a87470c72 0x33ea34bc50309fa 0x1bb455688fb098e 0x34a44e683af1826)))))))))) (q (q (q (q (q (q (w 0x24fc5c083e919da 0x286234bc51b0d2e 0x20e43bb89e7174e 0x33b435b86c11702) (w 0x3ac67d474f9a52 0x1fec5a1803c9207 0x190c3fc490d84ae 0xae430e85a7127f)) (q (w 0x1f9c32b86f30b8a 0x35141f6836106ca 0xb8c4e989c9093a 0x156c5d384fd121a) (w 0x29b43fe8ced0aae 0x1d3c3c987770ffe 0x18e465086bd0d82 0x53457442b99206))) (q (q (w 0x13c4296449d9072 0x7745cb44f18a0e 0x18e60fb87a28a5b 0x1d3e09b851d10b5) (w 0x19646668b091731 0x1e8e33b8ca48cb3 0x216e1cd811719c5 0x2602486c36f15fd)) (q (w 0xe633b8ca50072 0x21224adc2010639 0x21261f48d2919da 0x15d24c0c41b1675) (w 0xb4c625457583d2 0x26e627e8b14931f 0x1f263e489c30fc9 0x1f3a3f2c51b14e5)))) (q (q (q (w 0x8d463a49c39376 0x1d343e749c9845a 0x5841168cda93ef 0x299e1698d1e9433) (w 0x2ab61e483370669 0x31ca574cd310ff1 0x5c1894b098bba 0x2c563638895034a)) (q (w 0x5823ecc7d90d6d 0x19bc57849339266 0x2e06111832295e3 0x28d254cca991821) (w 0x2cd25c6cb190122 0x1e244164b97894e 0xecc09b890c9853 0x25a41dc8788921b))) (q (q (w 0x312e24d861a8f13 0x1fba627c6791111 0x7a419387c91062 0x19e45bf85110a6e) (w 0x26fc50c82cc98eb 0x1f244cb83f307f2 0x138a1f9c1e9064e 0x120c1f98ccd01c2)) (q (w 0x31d42b38489090e 0x19e45bf81f51986 0x3cc3e240e181d2 0x38607084ca87e7) (w 0x211c1e083d30ffd 0x7a43e483f31046 0xc9c1f1855103ea 0x15b21e9c0e109ca))))) (q (q (q (q (w 0x1ffc1d4853d164a 0x57a1fcc8ed1556 0x125c5d085a507ca 0x314462a856d0ff6) (w 0x1fe421283f90f9e 0x1fbc3e2812f0046 0x19e46618453089e 0x57e1e980e109ca)) (q (w 0x125c5d083e515a9 0x1f3c1e68ce50ff6 0x4bc011874d0ff2 0x57c42187ef0ffe) (w 0x19e46618453089e 0x1fba070c0e109ca 0x2bcc1f9415f958a 0x330c3e0867901c2))) (q (q (w 0x2c7c01e40e18cf2 0x19e44258cf287a7 0xfe6298845487e7 0x1f143fc812f101d) (w 0x2bcc3f78a130f82 0x49c06444878cf2 0x1ffc3e787c107ca 0x132c3c581e901d2)) (q (w 0x168c577856f133e 0x38433c848709ca 0x40441e40c987e6 0x130c4d788370996) (w 0x267c2b889eb164e 0xe1c1cc89bf09d6 0xfcc06481fb132e 0x326627867901c2)))) (q (q (q (w 0x236450380611ab1 0x1edc62f816507d2 0x207438b86bf0e46 0xcb41da812f0e2a) (w 0xe1e1a388c881c3 0x30ac2e3800f19dd 0x2f2c34787930662 0x1b3c40e88390902)) (q (w 0x1c8c3938729181e 0x1f12198c3b5025e 0x1ef40f3885b01c2 0xed43a68c770f9e) (w 0x1fac3ff87fb025e 0x19ac1c387ef0f82 0x38606486550cea 0x1fec1da833107d1))) (q (q (w 0x1f043f587f50ffe 0x1f3c4d487fe8663 0xe1e1f48801076a 0x20744d487450f9d) (w 0xfcc53b87fe87e7 0xe1c39187fb025e 0x7021c3c7fb06c2 0x31821f9c7231a9a)) (q (w 0x26ac3e787bd03ce 0x32419883f31002 0x1f041c3861704ae 0x3243f580e106c2) (w 0x1152070c8450fde 0xd5a198cbc50eea 0x203c3e2438783c6 0x1f0425b8d15025e)))))) (q (q (q (q (q (w 0x1f3c5d1838708aa 0x1ffc188874d0ff2 0x154433a87210662 0x38667980e08663) (w 0x386070803d0fdd 0x323a1f9c5d90c59 0x19ac5a280e316fe 0x121e097874881c7)) (q (w 0x7bc63e82f71089 0x38e5a280e30bba 0x1eea17bcbcb0ff1 0xb9c3eb87bd112e) (w 0x2f2c3fd453d85c6 0xc4427583310ff2 0x20e4432851b0fe6 0x1ffc1da83e90e46))) (q (q (w 0x21ec08687c506de 0x13ac07180e08663 0x6ac2a9844281c7 0x306400e80170022) (w 0x200c1898d0d176a 0x1b1c44a87530ee6 0x1c94393872b1032 0xdbc57f83e90e46)) (q (w 0x83460c4011884a 0x200c2898bb51102 0xc4c6868d8909b6 0x1cac40c88950ee6) (w 0x10941b787230e4a 0x5e00883ab0762 0x17a43fd86690ccd 0xca42ca85990b4a)))) (q (q (q (w 0x20641d4842509b6 0x200c0088511113a 0x13f4695420d9032 0x34cc6868d891102) (w 0x5c10687030ed6 0x109400883b10756 0x5e0ef81cc8023 0x21ec07480110381)) (q (w 0x38c3f9810d0f8a 0x4626983e30662 0x1f3c0ef80b1116d 0x1ef431f87ff129e) (w 0x20d444687d712c2 0xfa41f783a9059e 0x32ea071c7f309a6 0x2ec4068809b193e))) (q (q (w 0x125c03b81df0162 0x1f3c0ce855b0f7a 0x134c3ff894f0a36 0x1fcc3a187c506de) (w 0x21ec39587730c7e 0x1f9c080800b021a 0x2c07181110022 0x4343e2836f0202)) (q (w 0x443f3874310f6 0xf845db40e38222 0xfac4468247059e 0xee45b1872307a6) (w 0xd5c3e7816f02da 0x40400583e3070e 0x1f9c08687c506de 0x38c3ff81110022))))) (q (q (q (q (w 0x225c636416d90f6 0x21b46378b2e82df 0x15a424b816f0fae 0x144429587cf03c6) (w 0x1fec5fb85eb0b4a 0x1ffc18887f902da 0xdbc08881010016 0x4443d810d0f8a)) (q (w 0x18fc07184eb0aa2 0x2df4008c0110fce 0x24469384ce81c7 0x20c1788b7b019e) (w 0x2bd44e780b5007a 0x4460ef8c5b0022 0x27cc0128aed097d 0x66c267845308a2))) (q (q (w 0x1ffa012c2870506 0x1f9c08e8d7116ee 0x15120b6c1df028a 0x14441a687ff1afa) (w 0x474008802502da 0x1f40a287e7027e 0x77c07187f318b6 0x133a012c0b50222)) (q (w 0x15fa09fc09313e6 0x212c20d85d30c4e 0x11520b6c30b007a 0x70c02684bb09f2) (w 0x4fc06780d7146a 0x4fc62d416d82da 0x195c1ad81d0827f 0xf464882fd160a)))) (q (w 0x33c24284cf0836 0x1f40ef80b712ae 0x70c02684f882df 0x106422a84bf12ae) (w 0x4fc0b781df099e 0x38c088802502da 0x316c00881df00fa 0x23))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1918587496001439842308),(3,139103321989303),(4,702645114753835061),(7,153933305790469),(8,76470424844374500784660545),(9,99143871166988698312605766),(10,84634842762101855451463685),(11,594278925196851023244053061767),(12,4169401036213244305413),(15,15385039450175134900229),(16,515044718533180521813973803150),(17,9335092916379678318617),(22,1769605),(26,232759023920552554471440326663),(28,9335137974922450829471),(29,812187197062890234389511913540),(30,139103523110999),(33,129659876868988179732037639),(39,596759038545247553771170816135),(40,999917878961823879),(41,67102725648525156399825031),(42,999917878961578119),(43,59847953106111429574983815),(47,3800452665380647936007),(49,128452537753131901211975688),(50,119997989129293641252700230),(51,1720444882952609847),(52,1261037035473543173),(55,4685909894469454848025),(67,2810221961115718024056648586317999289075286148),(70,9445818456959444295825),(74,1062963875027230853),(81,4888598037584714171247529778872344),(82,435606627913749041256376095984300446588936),(84,5801001898111737049873366395265028),(85,5801001902343641559859117187842065),(87,14462598659850004193286),(98,1860056472676524094),(100,139103321989175),(104,515044717463179285298995593348),(109,1918587497101152796676),(110,28412155085388391460806675),(112,1139536065151549495),(114,981886983952621719),(115,56995194034637667355246060885149909021),(124,1033125766064871907334),(125,13209454081026391023695),(127,1031417233669251124),(129,631416521322206814367086944308),(131,10000425012),(132,846763051877277829),(133,77078356079842043672862772),(135,1031424930250530868),(137,13154590772),(139,10537312308),(140,10000310324),(141,14611406643272297840669),(152,4685909895568496795703),(154,4575211414528572620828),(157,6287759921559154397826974975311876),(158,25993897505195122300600324),(161,55616491376532992417734791),(166,100615985488004),(167,118208171532420),(168,34156213156237184156172336),(175,1540348727217864726),(177,125906430500916),(180,6789090952890425581620),(181,10537312390),(187,1013396238090027144),(193,118757524578437),(194,1860034479222349855),(195,215421213909605466986906886161),(196,126999431684119),(204,3468379737509561810964),(206,193520556818449),(214,67102393467518591308046478),(216,56826413324834500674486412),(224,2089062),(226,57733144583033619974643860),(227,62871263923448669401227409),(228,138554573168781),(234,3800452665382258851900),(258,42540427911501233245348448159417942161),(260,51509349549918677013035279974718914564),(263,34156213174254879589802025),(264,10773348923201055662093),(266,6004316231099598000573751083728900),(267,95119098552372),(270,92919806599220),(271,125905424130100),(273,125905692565556),(274,125905155432500),(275,774711505958502453),(277,2109610779701532336759294056898577),(286,886453928013460628651850924038),(293,71938096854073946101915783),(298,1035927981531652233),(301,8412152194057900466201),(303,13577312605487772336169),(305,63476640706440619343634452076992585736),(312,9335137992517187002513),(319,14906410433264648462389),(320,38083487868852574695555102),(322,7121222419309793493125),(330,126034501461787381667758092),(331,12819341489),(332,314470926191660845253387542576),(334,8449491586404433764500),(336,572010485164728342),(338,1067448230181314708),(339,8301967182756440096913),(345,1052357243690982083009507156015),(348,982953711112097327789247799321),(349,7637807818416556556438),(350,58337201659966613343051918),(354,72846599139315178533879943),(356,9372022455321329352886),(372,61146779990769586458193985707245371408),(378,3914977999496187675971710406951044),(379,1860113098464960599),(391,100616321048628),(392,9372085527150213128245),(394,103916265316404),(395,103916265185332),(396,101715899752500),(397,103914923008052),(398,103366442385460),(399,103366442254388),(400,101166076821556),(401,103365100077108),(402,846777896022474804),(411,106115288719412),(412,101717107875892),(413,101717107744820),(417,106115288604724),(418,106115288473652),(419,101716168220724),(420,106115288473640),(421,864792845495894069),(423,833265997897203765),(427,1139543211976687769),(428,1787946096174227460),(435,562985691509088278),(447,14020088508101261893661),(448,37479061866046405432672284),(449,106115557187636),(450,103915459944500),(451,1139543211976679577),(452,842263300809064500),(453,139100906020916),(454,139100905914525),(455,106115557072948),(456,106115556941876),(457,139101174472756),(459,1139516821147476115),(461,139100905775156),(462,139100905906228),(463,103915527053364),(465,7084410015748688412725),(466,623979814585573784367605579829),(470,1441220604597854239),(481,14093884489946221633567),(482,1441291523097853983),(483,1139534415212847257),(484,1031430430359216180),(485,140200686117036),(486,139104395731101),(492,140200551743647),(495,139104395731117),(496,1144019871287582878),(498,9663881225),(505,77380587593335930254631088),(508,1013432526134952140),(513,77378373745326616365891759),(531,1540282755446136839),(534,3837386685925652897799),(535,67103315912816914783772817),(536,8191327264457945768071),(538,77380587377133459179102368),(541,589328980125787105439928926342),(542,1032246),(546,99143871166988697640960004),(549,1567320846489067548),(550,224306412503116),(557,4575211414528773963804),(561,314470925933356867184404897817),(566,1026924079872188468),(570,1612345848116158543),(573,508960090515759126),(574,4169401057655331938335),(575,1139516820878950452),(576,1860056472676393039),(579,4685936913316963606553),(581,5152286701149998147341654684778638),(590,124828343063657560008220737),(599,33853465129440271045066768),(610,131956429430928),(611,1823973793681547270),(619,1540300898462031959),(622,391848905736118303),(623,72846488539946319787450513),(627,14563328024),(632,309514027546316075879368998941),(634,26296534901072136656592904),(645,103365100068916),(647,1044961017430327348),(651,1585320401323122719),(658,1824010081726464031),(660,10330568524684251570196),(662,77380144799411770892738717),(663,1947346557761733558664032065798188),(665,8449347462419258081413),(670,557138305318050595106783150129),(673,8449613206687204286623),(674,140202699489439),(676,77076658808251026444042385),(678,1008928926440464542),(682,1585336894333091919),(684,12987016787982040137745),(698,8892344059559383654452),(713,4685968447862754230310),(719,13208440776058035019846),(721,9445872500154771898583),(725,4169419077553211621384),(726,125351909728297),(735,128108541542441),(743,33853944789827131569438764),(744,37480722248671019093557292),(753,9408979013652660330548),(765,115465919361877773749305422),(766,7261414632850921361004237825884236),(770,9445881516149314142367),(773,591805161882311353947127013526),(776,633902377990552182424838856854),(780,1761406),(796,9408924951215208538164),(809,12101573075742046683204),(812,1139543211977138364),(835,213856219611140),(836,11437553313091718209561),(837,1769943792292634630),(838,10920936392636995239961),(839,3449113),(840,1720444884026351671),(841,222652312633348),(842,224851335888900),(843,2576106208142118839890548996939801),(844,216057927548972),(845,188574767759422),(846,31435871731111196889497625),(847,139653479407679),(848,11843318661460032880688),(849,227055460081734),(850,15385156547615750807578),(852,3318031),(853,67962582286406772106685809587392741382),(854,3481873),(855,3547409),(856,111225344837124888237309997),(857,9445602263833278414911),(858,1585329197751713884),(861,571992890830938134),(863,3514649),(864,3547417),(865,3318043),(867,3416349),(869,3514653),(870,3547421),(872,3547423),(874,3252517),(876,92919001399433),(878,3350823),(880,123709487816756),(881,3481897),(883,3547433),(884,213861052039244),(885,216060075294796),(886,217707194990636),(887,9408924968812025192593),(888,222105241501740),(889,224854020571180),(890,222657145061452),(891,3252549),(892,33852062992223840661471248),(893,3568500366626807825299474953578391776469860356),(894,2271751207637107473953484406128649),(896,167681563672652),(898,2213847999418284015624),(899,3449141),(902,3547445),(903,279793189258058012312113192982),(904,231451358846998),(907,3547447),(908,3252551),(909,3318085),(910,10920940888539839766533),(911,257522660409570156879196528648),(912,1153060609002791128),(918,3547457),(919,3318109),(921,508966136084504593),(922,2398355985746165399560),(923,911223011752752159998190362641),(925,3023177),(926,3481929),(927,279807698139001511263187812377),(929,100615582834820),(930,1396163717603188767),(931,217709342736460),(933,572008833883758614),(934,69824827285535),(935,31133566534276586880155679),(936,100615985537171),(937,3449161),(938,3449175),(940,2810167),(942,17181941933),(944,37782510923156367232720925),(945,4685909879623765975069),(947,631405036268616494569480708137),(948,9445818456959444779215),(953,3514721),(956,1059710829103454884412294357021),(957,1616862092798517342),(958,3481959),(962,33854018585804027250196524),(964,572004985794428959),(969,3481969),(970,77380587377133459648798865),(973,9445881516150320652447),(974,56628540022791),(975,1212485),(976,1445725305683058743),(977,9335137974922853679264),(979,3416445),(980,103366442131508),(982,14130714927699797540944),(983,3837359668177185939464),(988,725163654659670032),(991,125354527137816),(993,279807698139001511263657599014),(995,9445881522747860574367),(998,1144031963700273247),(1000,106114214731828),(1001,680100174420451336),(1002,589329584920166268654061821960),(1004,1265568123831263254),(1005,3468379728164115685401),(1006,3468379729265103708185),(1007,72845344589573133771571336),(1008,463918594066161684),(1010,38386973832971925674164232),(1012,12101573076292473487368),(1014,194070715285591),(1016,3579082729298824781846),(1019,4685864846374794895368),(1024,1441187618913443871),(1026,16980475965),(1027,3210026235790281138201),(1028,2892057),(1029,3579091739244912386068),(1030,1720444882482815007),(1031,3800421121490753363990),(1032,3468379737509561810952),(1033,3579060201952221798408),(1034,108313439240333),(1035,12618009843414641926169),(1036,3383639),(1037,3800452665381587591190),(1038,3383607),(1039,2287643984011888607240),(1040,154485544902678),(1041,279253415144636436),(1042,572010482681241625),(1043,2398355979149095649300),(1044,1396185707164590121),(1045,6287861431433450082987026082316294),(1046,1720444884228038718),(1047,3837359667078345818120),(1048,423386195406536724),(1049,9335137992517186986129),(1051,106115355779217),(1052,3383679),(1053,154488296685655),(1055,106115691282591),(1056,65289927228437564365152392),(1057,140204712665245),(1058,15100747828),(1059,88517129011230),(1060,6490685537142221997966909744947229),(1061,140754468872421),(1062,1148557009375502524),(1063,101715093749800),(1064,140204712665140),(1065,1540300897387995167),(1066,3137889),(1067,4685981958111478136912),(1068,141295700901952),(1070,436900847076171846),(1071,2892097),(1072,176478126587984),(1073,29319919473864323361112112),(1074,1720444882952658999),(1075,4685968442362645954608),(1076,140204712927420),(1077,1860056472474886199),(1079,57429843203460139597349006),(1080,125908712800453),(1081,67101249760377172994998414),(1082,16980082797),(1083,1445725306958438462),(1084,1661888742619406423),(1085,10268876852),(1086,1153060609002873020),(1087,226506979418206),(1088,3320765255823988736044),(1089,103366442246196),(1090,10000318516),(1091,33249297426092078395867158),(1092,140754468479028),(1093,77380661164109754017243289),(1095,140754468184116),(1096,38386973864503723826798623),(1097,3579091732649453535280),(1098,3416373),(1100,139100570230836),(1101,4169428084752600719382),(1102,3383655),(1103,227055460081686),(1104,194070111248406),(1105,1589840493960421398),(1106,572010484829126678),(1107,77380587377133459179020441),(1108,117657945931873),(1109,1139543212379906212),(1110,1396185707835744294),(1111,1139543211977056444),(1112,292768064666525734),(1113,571992890830938150),(1114,2629929),(1116,3137879),(1117,210562785665094),(1118,1441221704109391903),(1119,3837359668177857445896),(1120,3837359667078345834504),(1121,3837359668177857462280),(1122,38387564200847577012576287),(1123,572008833883758630),(1124,103366442295348),(1125,9298240004618901356740),(1126,139100905914420),(1127,3449129),(1128,13614165527149926465544),(1129,3837346153530684653636),(1130,1540300898059345990),(1131,122060488827037),(1132,1441221704109449264),(1133,77380144799409571802374301),(1134,194072325898302),(1135,572010484359217183),(1136,572010484359241759),(1137,5152281742740121736583994464714894),(1138,572008834085085222),(1139,194068164886588),(1140,3579091739246523301948),(1141,193521630584924),(1143,3514697),(1144,34156250045217882449068076),(1145,31435023104310517017395208),(1146,34155733387751284634075144),(1147,4169401060401426366472),(1148,1585329197751713809),(1149,218254266122244),(1150,67102135271649454511538321),(1151,14906410433261427138601),(1152,14906410399176365293597),(1153,423386195674996755),(1154,12101573072442370629657),(1155,7121240437007643189388),(1156,1787959290313760772),(1157,12101528030948404568089),(1158,3210026233041367851037),(1159,101166680801332),(1160,3579091732647842619414),(1161,34156139369260889183748144),(1162,140202430685341),(1163,77378373754333814076874804),(1164,123708212748441),(1165,631402014212371438817057579060),(1166,689131017068421252),(1167,1477237858623922246),(1168,4169401048307872243732),(1169,436899743067701265),(1170,3579082725447514095624),(1171,1139538264442904740),(1172,31433842382078812268707848),(1173,463918594066292758),(1174,1261038134985170951),(1175,77078355976275195363303572),(1176,14943123723544997019654),(1177,153946123608086),(1178,1540300897656692758),(1179,127558718095493),(1180,37783101119874337782046742),(1181,2398346971949840908296),(1182,153934379556886),(1183,1499238),(1184,10920927384338228887577),(1185,846764701547470995),(1186,14496800820),(1187,3579091736498750930966),(1188,3837283093786361249800),(1189,72845455256526777952116878),(1190,125908578107525),(1191,572010483352567839),(1192,8377090783557078043452415968731206),(1193,716158662482231443),(1194,1441290984817696830),(1196,594278926303732231058777817224),(1197,103366441467941),(1198,8080520668986331078804),(1199,227059285286982),(1200,1441187618913329169),(1201,172882219932034958511728357933156462329897),(1202,127558718095469),(1203,1441220604597764125),(1204,1720444882482896927),(1205,9445818464106941358256),(1206,163279154610184),(1207,4169180355983011160084),(1208,10920940892388331929625),(1209,812120101532183517304335679492),(1210,968361341596360756),(1211,572008834085126175),(1212,12101573076290661130248),(1213,62870636662092569238446216),(1214,1860056472676524126),(1215,197370860912734),(1216,15369019444),(1217,6936754982421794029713),(1218,1720444883154198590),(1219,38387490413869084560539692),(1220,1031448024357462222),(1221,4685981958660562739248),(1222,314466089934835922396606816260),(1223,111225344837137533896089641),(1224,11074175109),(1225,77380144799408473029337248),(1226,38386973868998526354579500),(1228,106115691372716),(1229,855787295844065437),(1230,76470978332270053733671060),(1232,911223011752752159996579749905),(1233,1153045214363574432),(1234,8892344059559316553780),(1235,13208364209916567281702),(1237,1441214007528095761),(1238,314470925933311831188466696223),(1240,111225861386506744732450857),(1241,38386604799001366425370655),(1242,96718751551107552250159121),(1243,67102172214685994126139542),(1244,29319882571365127322697757),(1245,572004985794191385),(1246,77379554359465331444252831),(1247,139101174472878),(1248,4685864843627962171423),(1249,711638565951905817),(1250,4685909891716514758676),(1251,8356632550800440628375754327113734),(1252,8781695123054638997543),(1253,869283249304879120),(1254,1261030437598470149),(1255,9334836215053907296401),(1256,13577871053491706593360),(1257,1441214007528095785),(1258,120410952949917),(1259,13154623540),(1260,106115355779088),(1261,16107503721),(1262,869298094457782324),(1263,572010485164466207),(1264,1396149973036507155),(1265,4685968444013859799102),(1266,1761334),(1267,1585336894333083677),(1268,14496718900),(1270,1819489987679600669),(1271,67102393472023290447011975),(1272,1867901),(1273,108313439338637),(1274,2064612),(1275,86869942132791),(1276,4685968444011242053657),(1277,7969961825925885845636),(1278,1761382),(1279,118206023737455),(1280,122609976574111),(1281,53174799185879753336284697128371150854),(1282,14611406643272297988125),(1283,210015244132399),(1284,565269),(1285,1396185707164459033),(1286,194068433018888),(1287,106115154288692),(1288,1396146124343336982),(1289,1139537709519003701),(1290,193522435891277),(1291,2515249074903823188992562502352900),(1293,12101532530699875459097),(1294,596749970605233053198351302801),(1295,1441221708136063035),(1296,7637744768020833730696),(1297,12101532540045589946385),(1298,227053312335894),(1299,139104395731132),(1300,139104395730996),(1301,65289115526649130328965268),(1302,235851754471504),(1303,31433842382078812268691464),(1304,101166747983924),(1305,89464680079549716725309476),(1306,72845418376549429549342860),(1307,140204713058492),(1308,194065480204296),(1309,1819489987478298665),(1310,1950128466028929083),(1311,3837283092686849622024),(1312,85770296107069),(1313,238048629997628),(1314,4169428084752130498582),(1315,704566),(1316,572008834085142588),(1317,1032278),(1318,10921224649951181832200),(1319,3837359668177857093640),(1320,2064485),(1321,77380144655278989489987729),(1322,4685909874125201203225),(1323,8301904114219379490868),(1324,2398355975300804935697),(1325,1396185707835744278),(1326,1824027674583752780),(1327,1783495277937418316),(1328,238048428613670),(1329,4685936917165254303791),(1330,3579091739246523285552),(1331,122105677019986922620395549),(1332,53332153065494),(1333,1080987069898653895),(1334,1585335794821480477),(1335,132504104681649),(1336,1441220604597739537),(1337,3579091732646768836616),(1338,38387564029692099474825238),(1339,1860056469454905366),(1340,4685864843627626627097),(1341,572008834085142576),(1342,4685981958109330391088),(1343,2941209),(1344,7564011834922329342097),(1345,140754468872397),(1346,72845455265533977341075596),(1347,14429659188),(1348,53198639737299335484866695),(1349,11806479219254303727645),(1350,1030000267238164954842717691926),(1351,3468280650071825137689),(1352,130307430326404),(1353,1477290084553752584),(1354,153934245339143),(1355,1842034374364053553),(1356,421959773000579567318779125059917411565572),(1357,1477295590098141252),(1358,7674638256168252850309),(1359,119860794867909),(1360,38387564200849227957854239),(1361,999886538988003475),(1362,7969822190145161461893),(1363,139104396083425),(1364,436900847076171798),(1366,8449478081103512387636),(1367,34156213156237184021954608),(1368,106390084249006639556182060),(1369,7969822190145161560199),(1370,11806488226453558583313),(1371,62870636653085369849487496),(1372,139103590383789),(1373,70126146921143557438939268),(1374,1085495068914458676),(1375,1585320400987488287),(1376,55616491367525793297211525),(1377,4685981958661636341798),(1379,6004063715513162776193889242218504),(1380,1842020078028251140),(1381,3689754181594427990020),(1382,314470926191660845255937998928),(1383,38387564200843729392836625),(1384,15101255828),(1385,227054990180374),(1386,4169428079254102523912),(1387,1585329197751697425),(1388,563003285842878486),(1389,463918594066292761),(1390,10330568524685056909337),(1391,125908578574484),(1392,9445881516150320775343),(1393,77380661294709194334920854),(1394,436899747228737567),(1395,1540287703248216083),(1396,1032294),(1397,4685896367174139985942),(1400,1148550411231813822),(1401,140754468479133),(1402,15369142405),(1403,9445881514501254660255),(1404,1148557008569901229),(1405,1139543212447015076),(1406,38386973864503722820165663),(1407,292768064666525718),(1408,1441187619047546897),(1409,127558717841460),(1411,29319845718411576177057817),(1412,130307497500725),(1413,153933305790481),(1414,14093884482798926438455),(1415,14496800921),(1416,14429692057),(1417,15100780697),(1418,126032730542820661523546117),(1419,3210012722241009295368),(1420,77077913128300693647663156),(1421,9408852901870192296095),(1422,38387564173825980926386238),(1423,139104396026081),(1424,2271751207637107473949635981131780),(1425,140202833830042),(1426,1153061706366836926),(1427,14497226957),(1428,53174799185879753336284697128371142662),(1429,1135039063399170237),(1430,2695489),(1431,111225344864159681416273961),(1432,15680241429891399680048),(1433,1720444884026400823),(1434,4685968444013859700798),(1435,72845344589573134576918664),(1436,1441221704109490231),(1437,13154426932),(1438,7969822186296669438085),(1439,42207877518690417524345286283314208908),(1440,4169401061503622676521),(1441,140204713058533),(1442,140204713017569),(1443,4685936901222000156713),(1444,9408623198495705374772),(1445,631425893485965109304874926132),(1446,1144046262788145329),(1447,13208337187765825708079),(1448,38386715538020300621275180),(1449,14496800915),(1450,139104060031133),(1451,1031437027764445236),(1452,1396163717401862169),(1453,1139543212245393585),(1454,8892371100950639263949),(1455,140754468462766),(1456,62870046294216368882516103),(1457,1860056470931382303),(1458,2089014),(1459,3579082725447514112020),(1460,4169432588352093732872),(1461,188031454339094),(1462,314470926191660845255535288400),(1463,1337638912679927846),(1464,1139538264442904628),(1465,170982581846078),(1466,193520556802065),(1467,4685909891719199383574),(1468,4685909891719199383577),(1470,15100747924),(1471,1153045214162182304),(1472,1031427680371900468),(1473,218254735982601),(1474,10921089541962360733732),(1475,9335137996365679403184),(1476,1612358493171146839),(1477,153933305774097),(1478,5172611198597926350718359449935924),(1479,194069641347094),(1480,515044718680813020649050218548),(1481,906265805156997957200971833399),(1482,8301904129062719357064),(1483,4685981961959768834110),(1484,15101255876),(1485,61147003104704681136616215439278194764),(1486,572010484359159839),(1487,38386900045993434027507756),(1488,123709689569425),(1490,3210026233039891406868),(1491,193520556818509),(1492,12101532542245418876933),(1493,345764107516461582118808967110381446242440),(1494,14906410399175895490589),(1495,12101532540046865457220),(1497,1031427681043161140),(1498,1783478785128718412),(1500,38387564200831634093973529),(1501,7969822190145161552008),(1502,3579091732647842619412),(1503,37783101318059662709833774),(1504,8301904129062719258757),(1505,3837283093786361233416),(1506,140204713058509),(1507,170437120548886),(1508,129757943210021),(1509,1860056472676524119),(1510,129757741097012),(1511,1540282755446136851),(1512,572017630178148407),(1513,38387195238940657437827097),(1514,1085494519158644788),(1515,139104395731118),(1516,1842007985816510510),(1517,227056064118871),(1518,37782252628212986168188974),(1519,14610393324560448962604),(1520,3468379737509964488712),(1521,34155733495845923638968337),(1522,9335137994166656082052),(1523,572019281996030039),(1524,38387453493357689371549721),(1525,2109625643747786017824909906214937),(1526,572017632728588375),(1527,12987079838376689066064),(1528,12987079847173117673559),(1529,1585336894333091871),(1530,2398346971950914674708),(1531,572019281996005463),(1532,65288783381669163635449991),(1533,314468205850118613582657953800),(1534,15436669071),(1535,767561209781089096344594063385),(1536,1720480069539602523),(1537,1720444883556900943),(1538,89464348029149190027550728),(1539,12987985065750416695304),(1540,12101532530699741241369),(1541,11806425149670295044137),(1542,14610393325660497461292),(1544,30829748429675369062522886),(1545,1819524072808636460),(1546,125908578181253),(1547,7268863929742976516229),(1548,1787976884513071108),(1549,8892344072205176938656),(1550,89464680084040120937947153),(1551,14610114072242869878825),(1552,31434469571377318393446417),(1553,111225344855152482161532945),(1554,9961593115210722435078),(1555,11363433064927097757716),(1556,4685981958109330391100),(1558,11806335077677747380245),(1559,7121271975399778410631),(1560,111225344855152482161532969),(1561,1819489987813892140),(1562,7969822190145161560087),(1563,111225344864159681416372293),(1564,53199193144132843315757192),(1565,140754468323380),(1566,38387195238940657437827113),(1567,59243416400319521383055493),(1568,1819489987679658030),(1569,3837283093786361249809),(1570,783720903834050715),(1571,13208332683068834242601),(1572,105015642783903),(1573,13577312605488510992463),(1574,117661570228367),(1576,123710025072799),(1577,9445881516150522241184),(1579,8302034751047790207121),(1580,68010047175525681025196180),(1581,87421443301508),(1582,38386973832963681350393873),(1583,1261055728110739476),(1585,9932816408),(1586,91819019935876),(1587,4685981958660562739208),(1588,5152281742740121750094793346826382),(1589,58337681405931764137042065),(1592,4169428084752130891798),(1593,2064437),(1595,4169256928720676110353),(1596,14906410425564845760541),(1597,11806479192864413949969),(1598,140202833862860),(1599,1261038133911388167),(1600,13208440776058035019863),(1601,4612122911576070422557),(1602,1085491219885859020),(1603,77378373727307819272896655),(1604,9445818456959042035872),(1605,8080394567646874599564),(1606,4169401061503622692881),(1609,10268876934),(1610,1892406),(1611,131406270963916),(1612,1261037034668236817),(1613,11363464594521126412293),(1614,1499262),(1615,1144037465621446861),(1617,38387564200843729392771080),(1619,140754468323485),(1620,1612349146651205719),(1621,12101532540045590077457),(1622,15680241429891131383856),(1623,837764099362381959),(1624,314470926228473254314601037868),(1625,86867257516055),(1626,16107995241),(1627,2398355975300804952081),(1628,72845455265533977341075592),(1629,67102135271650004401569934),(1631,140204713058365),(1632,9445746394417134305439),(1634,6456765792650860642348),(1635,111229919670200760267186217),(1636,14906410425564845817909),(1637,9335137974922383663249),(1638,15101255813),(1639,12987079847173117173777),(1640,1148549311250399407),(1641,9408979020803646677149),(1642,14906410433261427097644),(1643,986392784616775839),(1644,2140029502324100710409),(1646,27203708975713964821717033),(1647,1589806406750773265),(1648,9445746389465640984721),(1649,76473413554704755757129876),(1650,9445746390018349588637),(1651,3023159),(1652,4169401060402500149268),(1653,9445746396066468855967),(1654,1441187617906696221),(1656,15237479035874883067945),(1657,1867829),(1658,6789117975588439728263),(1659,12987651859855224610908),(1660,38387453524891682654838825),(1662,123708816695429),(1663,12101951378110745485337),(1664,4169401061502011777044),(1665,51682885181447),(1666,132503634845841),(1667,77380144655278989490118816),(1668,139104395690157),(1669,1459221261091119108),(1670,193520556679197),(1671,6936696435076882374790),(1672,103371459584775843195052054),(1673,67103020796430335752716433),(1675,67405252188283597323616392),(1676,512564606734553706001419346056),(1677,139103590523044),(1678,3837359668178327298056),(1679,1819487788119474205),(1680,4169432573504190054417),(1681,14906410433264648462396),(1682,1860056471602651158),(1683,125358352932996),(1684,1441221704109383721),(1686,2292152461298066848763604642209798),(1687,15237582615368918556697),(1688,1892478),(1689,11807303351597028188180),(1690,1585335794821365789),(1691,14906410425564845801527),(1692,193520556818511),(1693,8412634140247971733645),(1694,1860056472005386327),(1695,12617996332615759814681),(1696,345766932328836146454681658844254324269192),(1697,20605001558681801257884886238576558084),(1698,792315780617812745034083524637),(1699,106115557081140),(1700,6652887871752643844757705185656902),(1701,6490650874821122007319212234022958),(1702,1860043276791767065),(1703,1842001386330562566),(1704,1062977070777974990),(1705,139104396026044),(1706,314470925970277394524391735344),(1707,1860034479557697561),(1708,19647295278696244109811718),(1709,693263953121495995176022327302),(1710,141304224686144),(1711,1855540225779466248),(1713,9335137992517187469517),(1714,4169401060404111065148),(1715,2695441),(1716,855785096552194183),(1717,4685909887870908629023),(1718,1265580220942393389),(1719,67102504287595721525436558),(1721,980486898678195001502009491518),(1722,1261038134314082312),(1723,727939572737552810368399777815),(1724,436899197472710678),(1725,792366253381403565750231441430),(1727,2576175538829759688598220207218732),(1728,72845455315073572302602373),(1729,945824577541333385855246123084),(1730,7600774717030683254917),(1731,563003285842878534),(1732,193520556761167),(1733,96725429056282854917644313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740890,get4 s2740890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2012c77b0b3d 0xf04411403d8106 0x1a4c47f404d824e 0x1e400540e380d2) (w 0x33c088c7d700fe 0x3612067c2cf05c6 0x443f7413f822a 0x12bc0324011828e)) (q (w 0x2ecc3eb40658e8e 0x1a1a0b7c36102db 0x1fe20cdc1210256 0x70e3f787ff17ee) (w 0x4f20e6c4191675 0x25b434641d18082 0x242408d420d80ea 0x59c0b08d0d00d6))) (q (q (w 0x1af2198c6bf0ee6 0x25bc0b3858f195a 0xb8c2d380751242 0xf4e3d68660869b) (w 0x136e2f58b730659 0x344a2b3c4ab1845 0x2a1c3f7456f83be 0x165613e87d68b1f)) (q (w 0x1f5a2ccc3910649 0x1b6413e459f843e 0x3fe07f821f0b76 0x115210fc1f717f1) (w 0x2adc5a4427d896a 0x27ba2e3ccb91632 0x74a313c00b18b6 0x2e446c08c9f18b6)))) (q (q (q (w 0xe0c1c8858f09a6 0x245c33e8d47016a 0x1b3e1c981e1068a 0x12ec3128b03010d) (w 0x3fc43d81430d9e 0x1ef44ec89170cfa 0x20fc1a281e10aa2 0x2aa2043c3930706)) (q (w 0x56425480a3186a 0x21ec3e285050a36 0xe441a2858f03c2 0x1fd2051c3930ffa) (w 0x1d4c3c986331342 0x1ddc3b787710dce 0x1fec3eb8559095a 0x163c28d80a30fa2))) (q (q (w 0xe443e285050ffe 0x27c2051c3930ffa 0xe3c3fe80a3010e 0xd1418f40878726) (w 0x2a636880a88147 0x1f3c3e2850513bd 0x2c9426040ff8fce 0x181c4b5862f0287)) (q (w 0xe3c6a383cb0c72 0xe0c5378b7d0146 0x15340a1431f8146 0x179c2bc83208287) (w 0x2b842a681430c5a 0x351c1e586390c0e 0xe4c1c7858f09a6 0x222c18f8b7d0146))))) (q (q (q (q (w 0x28c1c18a6f068a 0x57c53485fe8287 0x1bcc4ed878d155e 0xdfc2e580ab0776) (w 0x1b443d388190c9a 0x15643bb876d0ed6 0x147409b84ad05ca 0x1f3c3de87fb0a0a)) (q (w 0x1f5c3f987e70f8a 0x222c20481f70fa2 0xd842c784d3068a 0x2df41c987fd0722) (w 0x50c1c783cb0cb6 0x2ae0518d470556 0x1f143e7850515c9 0x2f6c0e0431f8fce))) (q (q (w 0x1fec28285590ed6 0x163c3f987c50f7a 0x2df41c987fd0722 0x14441c188370286) (w 0x351c05582bf0cce 0x2ae051838f0796 0x28c043c0870fe5 0x1ffa0a1c0ab16fa)) (q (w 0x1ff41c887f301fe 0x2ac5be80a30726 0x2df43f940ab8286 0xe4418f858e8287) (w 0x50c05183930ffa 0x163c3b387d6857f 0x19c43fd87d1068a 0x28c5be82bf010e)))) (q (q (q (w 0x2ae5be87f30156 0x21c3e680e711a9 0x1f14269863f0ffe 0x190c3fc84250722) (w 0x163c05583450146 0x5a45ca40878fe6 0x5040a4800b068a 0x13ac0bc80870156)) (q (w 0x21e04381fb068a 0x21a03dc07b0fad 0x8d4479408790f6 0x35c24480be8147) (w 0x7dc1418301050a 0xfec32b40ab80fa 0x169456640bf8ca2 0x17142e987fb0bd6))) (q (q (w 0x1ffc264841d017e 0x5a613c87d681cf 0x132405f846b01cd 0x1ffc29086350ffa) (w 0x1ef43f984a90c7a 0x210404387f90f9e 0x5f40fd821f0c82 0xb6437940bf8296)) (q (w 0x2f641f483ef075e 0x2e5c3fd40e79a52 0x16943fc414b8ffe 0x8046248ac6843f) (w 0x316213cc321121e 0x2c40e5428589d6 0xc061cd8656857f 0x8a18fc1e91635)))))) (q (q (q (q (q (w 0x151c218402382b2 0xe3e0f58ac0868b 0x2d721ddc66f18a5 0x79c67043fb889e) (w 0x13e301804e8863 0x2aa244c5a7131d 0x76468740ab800a 0x153628c8d1c8983)) (q (w 0x2c5217ac2c705e9 0xe445c8455981ee 0x12b62568be28af3 0x8222c7c1d91235) (w 0xb841154209840e 0xbee17d87d68457 0x1f5a17ec2fd0fad 0x8643eb42ff85fe))) (q (q (w 0x85e10b87d68433 0x1f5a177c2ef0fad 0xc243eb4307860e 0x169e2dd87d68613) (w 0x1f5a2dbc5b70fad 0xcf43eb45b98b72 0xd0e1a187d6867b 0x1f5a185c30b0fad)) (q (w 0xbc43eb42f385e6 0x9ae13587d685e3 0x1f5a041c0830fad 0x1fc3eb40818102) (w 0x1e603c87d680ff 0x1f5a10ec21d0fad 0xce43eb43418682 0x9be13787d68673)))) (q (q (q (w 0x1f5a120c2410fad 0x9143eb42438486 0x92612487d6848b 0x1f5a10dc21b0fad) (w 0x9a43eb42218442 0x9b613687d684d3 0x1f5a123c2470fad 0x9d43eb4347868e)) (q (w 0x9ce13987d684eb 0x1f5a13dc27b0fad 0x95c128427784ee 0x93e12b824e84a3) (w 0x8a2129c25704a5 0x95c113422984ae 0xd4612b8350844f 0x17022ddc2570b85))) (q (q (w 0x95c04445c184ae 0xd3e12b834e8113 0x145a12bc2570695 0x167c2c1434b89f6) (w 0x170e19d88c88a2f 0x1be22f3c33d0669 0x1fc06b45ff940e 0x1f7a303c09305fa)) (q (w 0x169c31546258616 0x199e2908afc8c73 0xbfe17f82f30511 0x1fec32b84a7198d) (w 0x357443e46718fe6 0x1fbc2128d3e8d9f 0xfe629b83f88db3 0x1bce2ea84170b0d))))) (q (q (q (q (w 0x16c42ee8c730b3d 0xfec3fd857f0b06 0x15fe20b859d08a2 0x87c3fd85d51aa1) (w 0x1144227859d0afe 0x19ec2d386308aff 0x19e463946f98612 0x1ef41f289788cf3)) (q (w 0x11442278d508e93 0x12ac4a4476788de 0x153a3bac7bd07ca 0x7f42b684090796) (w 0x26f43e781290eea 0x1614137826b0436 0x1f042bf8451089e 0x1fbc3fc842509d6))) (q (q (w 0x1be43fd84171732 0x19e43b3846f08d2 0x12e4584847084d7 0x10946ab426f882e) (w 0x8b42f387e68797 0x2b542cb811d025e 0x11be3fc84250bd6 0x11bc3ff895f0c21)) (q (w 0x2c2423885630abe 0xf2c42387cf107e 0xf8c3fc84250aa2 0x153e44e84ab0c2e) (w 0x153c2f0821b0b09 0x1fe421287490e72 0x1be22a7c3e50f7a 0x16122b1c4b70baa)))) (q (q (q (w 0x11c413585978b3e 0x153c2cb426b882e 0x11441358ba108d2 0x1fbc27587c10afe) (w 0x158c3fd84171732 0xc7c23787fe84d7 0x22741e587cf107e 0xf943a484ab0e72)) (q (w 0xc7e3fc84250f7a 0x1e40058107099d 0xc1c13780d700fe 0x7242f0831f03fa) (w 0x1fec13584670bba 0x2e643f7857f0ac6 0x9ae27587c1082e 0x74c55680b104a5))) (q (q (w 0x14ac3e7814d136e 0x58c2b087ff17ee 0x1f9c19b89170c7e 0x1fe427587c115b6) (w 0x1ff431a825383fa 0x2b6c3f38999000e 0x1fbc3fc84eb0f82 0x8042c1426f9732)) (q (w 0x1d243a086e7183a 0x1fec2e0826f0f7a 0x10942bf85d50bc2 0x1fe427587c104d6) (w 0x9be20b8b990fde 0x161c37382011839 0x185c3a485c10e82 0x283c04f431f8f7a))))))) (q (q (q (q (q (q (w 0x27e2c28027044e 0x17a464c8a7f0b21 0xa8c31687c513ba 0x27c181809d053e) (w 0x1fec25b867b08e2 0x10942bf87bd063e 0x1f041358adb0fce 0x2e643f787f909d6)) (q (w 0x1fea04ec26f082e 0x161411389a504a6 0x254238809b1332 0x9bc04e81fd0972) (w 0x1fbc1358adb0fce 0x13ac3e084171732 0x17046a8409d8ff2 0x19204fc451089e))) (q (q (w 0x6ac22384ff08ea 0x1b1c44e873d06ee 0x1ae435b86bd0ffa 0x3a418d8167115e) (w 0x1d4212855108ae 0x89c04f84cf0c2e 0x2743f5857f0ae6 0x1fbc3fc84eb0f82)) (q (w 0x1f142c284171732 0x11c404580990136 0x12e40608417012a 0x8dc00e8972812b) (w 0x233c573897104ce 0x242c03a84250eaa 0x1fe44d88c9c813f 0x1d4c04f40c18ff6)))) (q (q (q (w 0x8de29286f0813f 0xb8c04f87910181 0x2542e285d50ff6 0x2743f5857f0ae6) (w 0x13ac3e08adb0fce 0x105c5cc87ef0ff2 0x3062e28566812b 0x1fbc3fc8425063e)) (q (w 0x1f12129c7bd0fd6 0x1ff463d837113ae 0x1fec4b08361115e 0x27c393879104a6) (w 0x15cc04a87bd05c2 0x1fe427587c10afe 0x1fac20b8b990fde 0x169c6a84095813a))) (q (q (w 0x254228844f0baa 0xb5c1aa8d5a84a7 0xfbc1f4812d05be 0x1f145738161034a) (w 0x206435f86cb0e4a 0x1c0c38588950132 0x1f0469083130f7a 0x26aa0d2c08b084a)) (q (w 0x9ae3de8749165a 0x69407987c50132 0x1f04100859f06e2 0x13ac2bf8585084a) (w 0x2543f587ef0ff2 0x105c5cc82530ff6 0x1f3a0d2c7fd013a 0x4a439686af014a))))) (q (q (q (q (w 0xb9c4a48741023a 0x2e843de83e50e92 0x29624b85650abe 0x59c35c86c7034d) (w 0x312407881cf0302 0x26404d81e70f8a 0x2b245c18ca30f7a 0x1444045811d0246)) (q (w 0x149c291844d0e8e 0x2fdc29587cf08ae 0x9fc0b7408b8f82 0x22c56987231a46) (w 0x1bd4374875f0a12 0x2fdc29385230fce 0x191c5a287ff090e 0x154422b8471034a))) (q (q (w 0x94c3fd80a5012a 0x1fe4212809d0fd6 0x2e643f784eb0f82 0x22e228857f082e) (w 0x2965fb8a1f173d 0x5b20b7c2370501 0x6961a983a70c6a 0x694140816f1a7d)) (q (w 0xb5c0528d4d0fce 0x20644b383e905be 0x10943d587a50e5a 0x1ff43f587c506ee) (w 0xe9c0b687e6814b 0x1fac1a983ab0c6a 0x1cec009416f8ffa 0x23c424d871b0c36)))) (q (q (q (w 0xb5c0b788810de2 0x15cc4b383e905be 0x1ff43f587c506ee 0x5be2f68c4a8027) (w 0x2e0c0b380f10889 0x2b9c0b787470dee 0x20643a9868f0f26 0x4c39187270e52)) (q (w 0x13fc3e284250ae6 0x1f141bb80a50c9a 0x275a009c7fd0fd6 0x13ac3e080130c6a) (w 0x17843fe8b990fde 0x115c04585c50bba 0x1fec04a87f90afe 0x4e04e841704a6))) (q (q (w 0xb3c3ff89ad0f9d 0xcd4139863f029a 0x145a045c2471ad2 0x2562db8d511612) (w 0x105c0098451089e 0x1f040118c72813b 0x45c49c87c48047 0xd8468d83250ffa)) (q (w 0x4bc494893b0402 0x8c32187e706a2 0xf8c04e807505c6 0x105c5cc87ef0afe) (w 0xfec3fd84eb0f82 0x1f3a04ec4510026 0x19cc41f87ff101a 0x24a4167840b0802)))))) (q (q (q (q (q (w 0x1adc41c831d0402 0x2960fe812f02ca 0x2220b7c31b099d 0x35c06980b3039a) (w 0x20dc0b785850392 0x2d5c05283831a8e 0x2743f581fd0192 0x1e4c39b87bd0972)) (q (w 0x1b8c22883fb0ff6 0x59435e873d0afe 0x4c32187e7025e 0x1d420b8b990fde) (w 0x133a052c4eb0f82 0x11406940b3862e 0x2dac2b6404581ae 0x464005804507fa))) (q (q (w 0x59435b88190646 0x2cc28581fd025e 0x1fac06485850392 0x1cdc3de84b9013a) (w 0x11441fd87fb0f26 0x1af439e857f0dc6 0x190c3f3812f02ca 0x105c5cc87ef0026)) (q (w 0x29427587c100ea 0x27418c84ce813b 0x8a04ec417014a 0x105c5cc87ef09d6) (w 0x113c04a809d0026 0x4e0098451082e 0x28aa04ac1170b31 0x2045e0409d8202)))) (q (q (q (w 0x5f40a4800a814b 0x50404e40b39776 0x2cc03d800a813b 0x5260408b3c81a7) (w 0x2a05fc07b017d 0xb8c38f416f8202 0xc3a0d2c5a500ea 0x88449b41a7843a)) (q (w 0x2ff40e941cd8b6e 0x2fa11bc4e30443 0x2ca05fc0050692 0x167c19040b3954a) (w 0x63c657800a84a7 0x9be0e781d3031a 0x26c431084a10ba1 0x9ea140c5eb0b52))) (q (q (w 0x24c055429f8b72 0xc0e03c8a888157 0xc5e1db85f70cc1 0x229a18ccae71705) (w 0x165218dc3090692 0x90c0248289042e 0xe4c1a1831c8093 0xe0e29b8768863f)) (q (w 0x9d21d3c2430109 0x322422a43cb8092 0x13940f48cc0888b 0xcfc05280d283d3) (w 0x29627581fb013a 0x13944c989a30889 0x177c10d858081a7 0x1ec040800a8437))))) (q (q (q (q (w 0x85e10b831c888b 0x111e123807904e5 0x85a228c6931991 0x113210bc339073a) (w 0x2f642264469952e 0x11c614786b088df 0x1152228c9e108a1 0x8b44d3449b966e)) (q (w 0x142605b845489ff 0x14963a385cb0c99 0x12fa2a7c30718d5 0x35c51082a908ce) (w 0x91413d42a9812e 0x2caa233c5b905e6 0x7ac540455f88d6 0x158e2ee8b448ac3))) (q (q (w 0xa2413082010711 0x2e02130c22d0582 0x19ac4474385870a 0x56c36982148acb) (w 0x126a0adc71d0336 0x1bf20cdcb8d00fa 0x6b4004449b80e2 0x2c04c83028013)) (q (w 0x9da09fc13f08aa 0x4fa0d6c59f0b4e 0x7c44ac456783b2 0x2ff4029843883e3) (w 0x10e65018b2880a7 0x15822b6c0990c49 0x21c42674561821a 0x16160f58b368aff)))) (q (q (q (w 0x35218dc6770635 0x14260ec8b370a12 0xe22c3c0830616 0x14222cbc34903c2) (w 0x16661858b3704fa 0xd260f683490801 0x2dc4a585471975 0x16960ec8155096a)) (q (w 0x145424f80e70899 0x261c1e188808bab 0x17860c782ba8787 0x179e2f982d304bd) (w 0x32c42fbc51f1639 0xf641374621966a 0x34ca312c091012e 0x1662330c72d0e1a))) (q (q (w 0x19ce02c859983b2 0x219c3db82ad14c1 0xed428f85f90cca 0x59c33987bc8bf3) (w 0x17d459a46739716 0x3ea33bc51f0932 0x1ef207dc7770f02 0x161e24b84a90b0e)) (q (w 0x19e61c68d530fe9 0xdb4358c0f51641 0xfa41f6819d0ce6 0x1cb436087730f9e) (w 0x1edc3da8a8f0242 0x26142798a630e96 0xed430b84ef0a2a 0x37424d46cb8f3a)))))))) (q (q (q (q (q (q (q (w 0x1346b588bf06da 0x2552026c521129e 0x1ef451187410e5a 0x11543048639096a) (w 0xbcc02687cf13aa 0x1fd42e986790556 0x116c22b845f0c6e 0x1fe433b86cb026a)) (q (w 0x1f0430b819f0c8e 0x18f43ff83b51622 0x156c5ec88e6809b 0x147c24c85f90eca) (w 0x17e61da81350a1a 0x6741b682ad0d61 0x1f3c1f483ed0ce6 0x4ac39686c10ee6))) (q (q (w 0x1edc3da8a8f0242 0x2614279874b118e 0xed430b84ef0a2a 0x136320804c89df) (w 0x1d4418585a50acd 0xf942548a4e8acf 0x1344f245a58f7a 0x1dac41c8c02809b)) (q (w 0x18e624c851f0ab6 0x17e409a87e7127e 0x1c9c3a984428d63 0xed445983e90b1a) (w 0x18ac25a83e5100a 0x19e42e982f30c12 0x1f043fc85a10fea 0x167431e87ff1622)))) (q (q (q (w 0x1f3c32089d508aa 0x18f43ff83b511be 0x115c22f849f13ca 0x13bc4f2404d809a) (w 0x18f43ff804d0d62 0x2c443e0819f0c8e 0x13be31d821e809b 0x1cbc2c6c72d04fd)) (q (w 0x18ae09a850d01f6 0x118e3fc846313c9 0x1fec58887c10c82 0x215a026c619009a) (w 0x18ae253862b0a2a 0x1ac659c83310e55 0x1ffc1b780f313ca 0x134c27387c50c7a))) (q (q (w 0x1ba61008afa8d97 0x22543fa83130b4e 0x1f9c59c87250c6e 0x132c074836f0c8a) (w 0x1f1431e87ff0d96 0x2ce41da88768d97 0x1fe41b786450fce 0x186437ec6410df3)) (q (w 0x1b2e3e286cb0ff6 0x1b2a385c641043d 0x1e8459c404d809a 0x139c58746cb86de) (w 0x1c762db85808e37 0x1fd2026c04d18e5 0x2a54005894115ea 0x3a4076813d0066))))) (q (q (q (q (w 0x1a3c034893d02ce 0x1a603a84d3119e 0x35aa2a1c5470a85 0x143424c872f1476) (w 0x1a43b7450d826a 0x1f9c24c87510ab6 0x1ffc3e285f9026a 0x1f3c02686350c7a)) (q (w 0x116c22f88be8bf3 0x1b04071450d8a1a 0x49408f871f8e5a 0x13cc4c28aeb0f6e) (w 0xee41b186770a1a 0x14362d48075129e 0x176425d8a8516a9 0x115c04c862b0ff6))) (q (q (w 0x14343e78a0103b2 0x144431e87ff0b4a 0x16a43e286350ffa 0x143225dc9fd009a) (w 0x129c6aa450d8a42 0x222315c5a905c6 0x182428484950096 0x2bd417c80bd096a)) (q (w 0x14264ea89cf0afe 0x2c400488391801 0x59c0a7800b0d6e 0x5640748115020a) (w 0x4162848cf28013 0x245de849f0bf1 0x18ac3fd810501d2 0x1f143fe81590b4a)))) (q (q (q (w 0x14343e785a900ea 0x27f425d863d0ffe 0x1ef2004c04d0c6a 0x59c074822b020a) (w 0x117c60487410d82 0x147c23181350ff6 0x1f3c00485150aa6 0x12ec31e87ff0a1a)) (q (w 0x1ff402680750b52 0x16243e281590c6a 0x3ec424400993fa 0x1b0431e872b0ffe) (w 0x1d42d481670d7e 0xdbc07986410ff2 0x134004850309fa 0x19145a387e68013))) (q (q (w 0x1f141b7863d0ffe 0x13432087f91622 0x19c2004c0090f82 0x156c1b087710f26) (w 0x129c2d885511682 0xed4062404d8ff6 0x2c01582a8818b 0x6dc181818d0222)) (q (w 0xe8414181d9139e 0x2a9a07dc09705fa 0x6bc06941058bb2 0x45656886590cea) (w 0x3141da87231991 0x19043fc86450fce 0x112c3ff87fb0e5e 0x67c323863d022a)))))) (q (q (q (q (q (w 0x45663980090fe6 0xeec337852d08a9 0x20c2b641af83ba 0x8ae1f083a2836f) (w 0x14ec3ff89770f9d 0x1f141b785110a72 0x2427287f28607 0x168c1c184548743)) (q (w 0x31cc1c1c6751ac6 0x1fcc08a83030742 0x1bf43e240098012 0x243fd81150607) (w 0x4141fc40098c32 0x1fea082c4e90706 0x4163e281050dfa 0x33e208ac2f11871))) (q (q (w 0xf4a1d0c5eb0752 0x96438243a38bd6 0x2d4468f86230656 0x340423c8a5d0ba2) (w 0x1fec2d884a7120a 0x1e4c61388291096 0x1af444a881d0e7a 0x1d40b386b90d6e)) (q (w 0x33cc07986470ae6 0x2bcc3e2850309fa 0x1fac3f986450fce 0x301a12cc7c10012) (w 0x1b0409a873d0eee 0x59c28a851f0d7a 0xeee2d880751a02 0xeea1e9cab9107d)))) (q (q (q (w 0xeee0cf87fb0c8e 0x2c05d83d303a5 0x250c2a1814f0afe 0x282c3e781db13aa) (w 0x10343f487410e2e 0xeec07484cf15ea 0xe643fd80750b62 0x19143f380090fd6)) (q (w 0x35743e087f319e6 0x299a05dc00904b2 0x3404517870514ba 0xea1ddc0f300ea) (w 0x1c6411a873d082a 0x81c5ff86bd0dee 0x59c38a851f14be 0x129c1988d010776))) (q (q (w 0x3cc2b980750b62 0x140c32287e719e6 0x35743fd80bb0f8a 0x1fcc00484d304b2) (w 0xcf4201403b8f82 0xf4420340bb85de 0x2e743e7425983b6 0x2ec3f382590777)) (q (w 0x1b3c17787fb094e 0x33cc3f58399194e 0x2bd400542598012 0x346409f43d382d6) (w 0x280413743e1907e 0x195c55c85dd107e 0x250c1e9800502a6 0x1f9c1dd839903b6))))) (q (q (q (q (w 0x1fec25387eb0c8a 0x1fcc00482591aba 0x44407d83e084b3 0xe644a189d5060e) (w 0x305c26743d383b6 0x33ca0b5c16b0016 0x3574425425984b2 0xfe600e841487c3)) (q (w 0x19741958d770659 0x29745cd86db0bd6 0x17cc5cd44038a3e 0xba2201c51f0806) (w 0x35cc3a383bf0be2 0x1c436081611212 0x29cc033877700d6 0x1c2c25384030ab6))) (q (q (w 0xcc438a87970f6a 0x1fec2b980f30c8e 0x140c32287e70fe6 0x1fcc12c87c509fa) (w 0xec679800907c2 0xee63986190f82 0x9665c1890902c9 0x100e3de83e50f5d)) (q (w 0x1f9a203c4911a2d 0x2622003c0c9000e 0x31ca20ac5310a6e 0x118e3f5844b800e) (w 0xee01d84798012 0x318c01680bf02dd 0x2fe0ac84d309ce 0x5be00487eb0076)))) (q (q (q (w 0x27ec3ff83a100a5 0x18f40f083450a86 0x1f9c3fd821f0ff2 0x134c0ac84e70c8a) (w 0x14844624053882e 0x1fd402987cf0c32 0x1fe432287e70c6e 0x132408086410016)) (q (w 0x134c2738c63005a 0x243f5803b02b2 0x14e3f9816f0ff6 0x14c0b7c3e119e5) (w 0x1f12004c0090ffa 0x1fcc00485050e36 0x2601d815909a6 0x2201dc3c718e5))) (q (q (w 0x3264174400988f2 0x1dfc5a786c10d22 0x2abc3bb87970f6a 0x3cc2f588eb0662) (w 0x2431e87ff094e 0x1fec10f87f907c6 0x1fcc3e087c513ca 0x283441740538c82)) (q (w 0xf4c3de83e515ae 0x129c4a1816b02a6 0x17ac4fc87cf03b6 0x1fec00487f9043e) (w 0x1fcc42187ff0732 0x14c3e089e50c82 0xf8c0b7405398e6 0x5ae1f183e082a7))))))) (q (q (q (q (q (q (w 0x14e029815318e5 0x24920a9cd5d15e5 0xba63de83e50952 0x33221a2ca3508a9) (w 0x48403586931866 0x2d9c330816718fe 0x1ddc360872d094e 0x4ac228412191d6)) (q (w 0x3d430c83b514b6 0x23ac3bb872d0e2e 0x1fcc3f587fb0242 0x48602987c10012) (w 0xabc1aa80df19b1 0x6a41f78b6702ce 0xdbc07983e91b16 0x4fc1788ca6855f))) (q (q (w 0x275407d842f0a8e 0x47c3e78c7303b2 0x9fc341869301b2 0x23ac3bb872d0cb6) (w 0x243f587f30ff6 0x59c01b806b193a 0xabc3e282e916ce 0x1cb4360870d0d9a)) (q (w 0x1fec25388eb0eee 0x4fe00487f30fd6 0x1fd410f81cd0015 0x1f3c2d58b690ea2) (w 0x1840b281250082 0x9fc21e40418066 0x3d407680410d26 0xabc3e287e7027e)))) (q (q (q (w 0x1cb4360870d0d9a 0x1fec25388eb0eee 0x48400487f30fd6 0x1862020c7c100a6) (w 0x3cc3f5836f0d62 0x2652090c7c10f8a 0x362c1f485571a1a 0x1b0444a872b0eee)) (q (w 0x4fe1b786b90d7e 0xfa41f783af0bfd 0x20e438387251b16 0x6a436286c90d8e) (w 0xdc035813d01be 0x1d8c09f816102ce 0x1864079892306de 0x1fac30b800909a6))) (q (q (w 0x1f0402987c50242 0x11ba01bc0410fe6 0x15742aa82ad093e 0x22b44c283e911b2) (w 0x207441c872b0eee 0xed435b86bf0d82 0x1dcc24f855c81bf 0x23a4484872b14be)) (q (w 0x4861da8aff07d2 0x145424f8cc5139d 0x155c2ae85550f7a 0x4ac54c413d96ea) (w 0x236452d88ad140e 0x1dac39687171072 0xdb41b1813d0eee 0x3a407a80ed0242))))) (q (q (q (q (w 0x18d43fe89d50ce6 0x2433387cf01be 0x6a63f987eb0c32 0x126a13fc9d50acd) (w 0x5840b382b1023e 0x1ddc39686c107da 0x14845f9836d13c6 0x1f3a08fc94f0772)) (q (w 0x24174811f04fe 0x744221411f8c2e 0x1dbc36087531616 0xf945ba84a90eee) (w 0x134c0dd827f0f7a 0xd640b241d18fce 0x22f4158849b0dda 0x278c3bb872d0d82))) (q (q (w 0x14845f9836d06c6 0x74213fc94f0772 0x3b413f87cf0f3e 0x2408f80e901ea) (w 0x1f9c30b87f30fd6 0x6a43f38c9d0352 0x1f040298041006e 0x33a4504882e806f)) (q (w 0x242d884a700ea 0x10601b87f30f82 0x14e15e80cd120d 0x812020c0410ff5) (w 0x79401c834f02aa 0x4fc6ae87cf0fd6 0x1ddc3ff87fd17e6 0x1444360863d0c6a)))) (q (q (q (w 0xba403a880b02ce 0x1fcc02080370012 0x3363e287c101e6 0x10406683cd18e5) (w 0x17543ff411f8fd6 0x1ddc2ae863d0932 0x59c35f86c10e56 0x47c00480751016)) (q (w 0x47e01b87f30f82 0x4fe3f5815318e5 0x4f20a9ca3917e5 0xdb41b1872b0ee6) (w 0x37c090892d01c6 0x15742aa85d481bf 0x1a4393876f0aae 0x1ffc06f87e70ea2))) (q (q (w 0x31cc0dd80090c7a 0x1ddc092871e80d3 0x1f3c30c8bf302a6 0x4fc004807500d2) (w 0x47c07480f501da 0xdc3f987c1019a 0x10622580378082 0x13944d18ba10ae1)) (q (w 0x1043f5406983fa 0x1fec30c83030083 0x125c4e88804819b 0x2ad43de8c5707d2) (w 0x17ac06287230f1e 0x19041da87f9043e 0x10543ff86450fce 0x1fec02084e50c7a)))))) (q (q (q (q (q (w 0x31cc67980cd006e 0x139420a83828083 0x31cc0208037018b 0x33345f28b98819b) (w 0x1040668c73006e 0xdc05f87ea806f 0x8d4468825e8083 0x132205fc5b10bd6)) (q (w 0x3360a384e30a86 0xea406684e10441 0x19043fc85eb19f2 0x1fec2d8814703c2) (w 0x134c01b815909ce 0x1f3c2908890819b 0x1fcc2538009019a 0x2667989e50ff6))) (q (q (w 0x3364148ce70bcd 0x1fac02080090c31 0x10608084448013 0x1f143fd86f90c31) (w 0x9ca004c6410012 0xec3f540df860e 0x4143fe403b806e 0x186401b80090c6a)) (q (w 0x5bc004c0090076 0xac17a403b98e6 0x102c0ba8273137e 0x7dc04184350f46) (w 0x1ba4189402b8612 0xdbc59c8725112a 0x3bc07b813a81c7 0x1fd42d380e281eb)))) (q (q (q (w 0x8ec40e80f50c6e 0xed459c88b30e46 0x134c31e87ff0ec6 0xdbc004803702b2) (w 0x2d1c3ff40098f8a 0x18d43fe863d0012 0x2601d87c506de 0xdc31e81050ffd)) (q (w 0x243f9803b18e6 0x2632089e50ff2 0xee03982e5017d 0x2601b8b110011) (w 0x5f40bc80fd0889 0x33d41c7800a806f 0xe340d8828881c7 0x86415440f5822a))) (q (q (w 0x45407a838d05fa 0x1e4c39b40fd8122 0x1bc2082c6e70ea6 0x8c4468411f8d22) (w 0x992092c48905a6 0x2ce209dc231140e 0x20943e5413d86de 0x9d412a8594827f)) (q (w 0x54e0038a50828f 0x25420aac44b0fe5 0x10942f5889d09fe 0x1fe45f387f282fb) (w 0x243f78a13000e 0x13ec28089628353 0x10ac01241b18a36 0x6a43f540258a36))))) (q (q (q (q (w 0x6a63ff87fb0ffa 0x1fbc5c4858d0f01 0x149c37a81a90012 0x284c3fc87fb17ee) (w 0x1ffc00487ef0ffa 0x1e3c61b86528353 0x12843bf889d11de 0x17ac0d4859103a3)) (q (w 0x284c3fc821f084a 0x1fbc3fd87ff0ffa 0x148c5fb41a98012 0x1ff450987f90352) (w 0x243f787ff0ff6 0xefc117870e8353 0x6a20f2c2d3025e 0x206418c41a98c6a))) (q (q (w 0x317c4a48bb50d6e 0x3cc212812f0fba 0x1f143f7850316ca 0x1fcc25380091086) (w 0xcf43ca4205800e 0x2b7440b87e70f9e 0xf9403a86c11032 0x23ac46087770ed6)) (q (w 0x1fcc21284a7040a 0x1c3fc821f0f8a 0x1ff442c8a131086 0x6a432d87fb0fde) (w 0x18d43e080090fd6 0x8860098ade840b 0x8be00480230fdd 0x1b0449942318ff2)))) (q (q (q (w 0x4bc09a891f0e82 0x9545c788ea84ab 0x226c212880f0a26 0x1fe4638855109da) (w 0x1fbc3e087e7025e 0x8bc3fd8009043e 0x353c418422f8c6a 0x9566818a69089a)) (q (w 0x8ba13fc7ed0ab5 0x3342117c1a90c7e 0x1f146538563122a 0x1fbc097880f01c2) (w 0x1d741ec8af70012 0xd8440387cf0cd6 0x31cc00487ef10d2 0x8143f387c10462))) (q (q (w 0x18fc11787f30352 0x1a841f741a98352 0xaec1258c44840b 0x252c54e814d0016) (w 0x3392117c4b5016e 0x6a2118c44f0962 0x1fca0b7cc7302de 0x2c9c64b424b88c6)) (q (w 0xaa639086290c62 0x59c5c187ed1409 0x48c079851b1076 0x4bc3f38c9d101e) (w 0x243f787c1101e 0xb141368afa855b 0x90405c82cd066a 0x19e40a6800b07b6))))))))) (q (q (q (q (q (q (q (q (w 0x2d4c2b985a7182a 0x2cdc69d84c88173 0x76424b811101ae 0x1fd42d0840317d6) (w 0x2d4c3f784250172 0xf5c4cd40b98fce 0x2e417982ff071a 0x1fbc5e9851b0fce)) (q (w 0x9b62a28cd28173 0x1ff405c87ff178a 0x1642cc83e48173 0x13b431a80b8855f) (w 0xab43e2816f0012 0x1fe43e081a90fe6 0x6fc15b80ac8173 0x2e9c09a84f3037a))) (q (q (w 0x2b628e8a690fe2 0x2b456c8ba704a9 0x1a2c368876b0d4e 0x6643ad881900e2) (w 0x1f6c40b88131a06 0x2e43e781290a3a 0x243f787f9084a 0x1fbc01187c10fe6)) (q (w 0x353c40540238012 0x1c624f845b089a 0x1c426b871f0eb5 0x340c40888c30246) (w 0x16a42a684250a36 0x1f9c1568c9d00ea 0x1ff450987f915b6 0x1f04004816f0fde)))) (q (q (q (w 0x8e31a80230fe6 0x1b0c349818b0ab1 0x1ffc6098523075e 0x2254395863f1b16) (w 0x48c35c86bf0fce 0x326439a812f025a 0x1fe41b780f3101e 0xf940dd87ef1426)) (q (w 0x2428882710f7a 0x5bc3e081a90046 0x235c29688da80e3 0x8c33a80710f8a) (w 0x1f9a038c5110352 0x2d0c31f80ad81c2 0x1c43e7852b0ffe 0x1fbc3fe80230352))) (q (q (w 0x1a8c35b40718012 0x18541f98c508173 0x10c418582711972 0x1ef402c81e7097a) (w 0x18fc05c8c9902ce 0x3cc407812f0fce 0x8c33a87c10f8a 0x284c3fc84250352)) (q (w 0x1c400487ef0ffa 0x314446b8454837b 0x32a44bf87fe837f 0x169c2f487f5178a) (w 0x17645c384b70c5a 0x329c11882f3037e 0x6a40118675037a 0x1fbc3fe8a130ff2))))) (q (q (q (q (w 0xf120dec0710012 0x1a4c1558c7d1882 0x20cc0f9830b166e 0x1ac0768ca70e5a) (w 0x1f143ad805907ca 0x1b6468188110332 0x6f43e781290fb6 0x8c33a87c102de)) (q (w 0x284c3fc84250352 0x1c400487ef0ffa 0x3cc05c816680d7 0x1f0400487ef0f8a) (w 0x8c454181be8173 0x2f843e740ed8cea 0x1ac03a80b901da 0x284c3fc842500e2))) (q (q (w 0x240d487ef0ffa 0x8e31a80230f82 0x1ffa035c915035d 0x129c00487ef114a) (w 0xbbc4df840480e3 0x19b444581e107aa 0x1f3c52281c08173 0x8c42780710172)) (q (w 0x243f787fd0fd6 0x1f9c49581c081db 0x3ce00487ef0c7e 0x2a038c0ed00e2) (w 0x9141248289072e 0x16dc0e6859b124e 0x316c134817481db 0x16dc0e680ed0b36)))) (q (q (q (w 0x1c43fd40ed83c2 0x1ffc05c87ce80e3 0x5d20b7c51b0a3a 0x20c08481998e86) (w 0x404124800a8353 0x7342db80ed0b36 0x122c2468c4c81db 0x6f65f3893e835f)) (q (w 0x321c06a41bf8ffe 0x1ef424b808303ee 0x1dac0ce855b17ae 0x35740b78309113e) (w 0x8c3f787eb109e 0x127c2fe41f38012 0x35e43ab89470efa 0x1fbc0af8a69084a))) (q (q (w 0x18a43018bd683ef 0x8c65ad85d30b6a 0x206c12ac7f919e6 0x672134c0090fde) (w 0x1f9c66587bd1142 0x1fbc28d802304d2 0x3cc3ff42698012 0x1c46ae81f304d2)) (q (w 0x3fa038c7eb0ffa 0x1c2079c1e103da 0xe5440a40718c6a 0x6344a184cf0366) (w 0x6ce1f88982831b 0x2e43e7813716c9 0xbbc4df40b98ffa 0x3542134c4050812)))))) (q (q (q (q (q (w 0x18340e981cb09ee 0x72e4df864f0596 0x2d34249848f03a5 0x3b413481cb0802) (w 0x16dc10d883f035e 0x172437840ed83c2 0x1e4c2f986930c46 0x1db43b88151003e)) (q (w 0x1ef414488f906a6 0xb3c18382ef05f6 0x324c0ba4151894e 0x86e04180170397) (w 0x4dc3e780ed19e5 0x1fec3ff8be70ff2 0x4743fe87ef0172 0x9a600480230aa2))) (q (q (w 0x3252138c44502e9 0x1fec5f387f904d2 0x1fbc01180b90ffe 0x2f6c3fc40b98012) (w 0x1f9c0ce876b0c86 0x1f3c01581370f7a 0x2e46ae85970636 0x4743f587fd02de)) (q (w 0x1fbc011884f00e2 0x20c0c6402b8012 0x1f140868175088a 0x2e601181e10a0a) (w 0x1fd2015c6350055 0x1ddc3b78771020a 0x146c2d888f90c6e 0x1152082c0090fde)))) (q (q (q (w 0x2ae42ee828919ae 0x184c2cd85bb0cae 0x2eac68c824f137e 0x7840d787fd002e) (w 0xfdc1fe865482df 0x1ff419f855102de 0x1fbc3ff8be70ff2 0xfd45af416f8ff6)) (q (w 0x4143de816f07a2 0x4dc3e7802b023a 0x1fac038833f0fce 0x1fbc3ff87fd0046) (w 0x1cca082c7fb0012 0x195c39885c51a16 0x2820b7c00d0d0e 0x195c0c6c5dd0bbe))) (q (q (w 0x18dc3fa816f035f 0xac09c81330f7a 0x1f3c0f0810d0372 0x8c3f78071026e) (w 0x1ff400487eb0732 0x9a65d589ce849f 0x1b9c352882b04cd 0x2fc43bb876d0e2e)) (q (w 0x1ef4127807305ca 0xac2d881390266 0x78408681b50302 0xcfc3f381370f9e) (w 0xe6401187ef00e2 0x6063fe80090fd6 0x14c4e783d11755 0x1544082810d0302))))) (q (q (q (q (w 0x4dc3e781e1023a 0x1fbc038833f0fce 0x243fe80230fd6 0x132a082c7ff0ff6) (w 0x8c082817302e2 0x2be43e38610820b 0x4140c0ccf30cda 0x4dc3e781e1023a)) (q (w 0x1fac038833f0fce 0x243f787fd0046 0x1dac5ed8254820b 0x95600487ef0ffa) (w 0xc345298bab137d 0x99c1ef883e84cf 0x2f6c2068d5e84cf 0x1fe4266859d084a))) (q (q (w 0xf42e982310552 0x99c02c817302e2 0x9540ce87bd061a 0x8c0f087ff0a36) (w 0x243fe85510fde 0x15143cd8bd682e3 0x4146ae8171178a 0x1f9c09b87cf023a)) (q (w 0x1c401187eb067e 0x18d400487ef0ffa 0x5c60d9883e820b 0x1c2441c86e304c5) (w 0x81c07b83130e06 0x13f43a38c1900da 0x197a0b9c51b0a06 0x6ce2f884211176)))) (q (q (q (w 0x434127894301c5 0x1ff4082811d0732 0x1c409b87cf03c2 0x8c3f580090fde) (w 0x16c40d98172840f 0x1c410387c50a36 0x5ce01580090fde 0x198c0ba83291709)) (q (w 0x19c104831301d2 0x1c5c373870d1072 0x5cc35a87770ed6 0x41408e851b019a) (w 0x784099802b0b62 0x1fbc03881370f9e 0x5ce01187eb0012 0x7840b981810ffd))) (q (q (w 0x8c3f781370f9e 0x1fec038811d0fd6 0x1fba0b9c0090ffa 0x240c0c7fb037e) (w 0x5cc3f3863f0367 0xe463941738c6a 0x1f3c01181e10073 0x6fe00487ef026e)) (q (w 0x81e21285a91185 0x1ef403984a9127e 0x146c3f587fd1996 0x8c118c6350ffe) (w 0x6fc3f380090fde 0x1c4015810502e6 0x6fc3f3863f0fd6 0x41403887eb02e6))))))) (q (q (q (q (q (q (w 0x13f453486f48057 0xe02038cd1f0a06 0x1a6c3c983bd08e2 0x1c4082c4d90eae) (w 0x16c4253851b0056 0x1f9c3fd884f019a 0x1fbc01187eb067e 0x228c5f887ff0012)) (q (w 0x1ffc3fd80090fde 0x5ce32581b080e3 0x1daa038c63500e1 0x13f42ad86f50902) (w 0x129c28d8d1f0a06 0x4240b787bc8363 0xac1b080230c6e 0x18dc0d787f482df))) (q (q (w 0x5bc08681b9035f 0x1c409981390ffa 0x1fec06681b10f8a 0x213c3a687cf03c2) (w 0xcfc3f3802b06c2 0x243f780230fd6 0x1dc13441bf8ffe 0x2c0df805302e2)) (q (w 0x1f14086894302de 0x78401583610362 0x3342a8874d0f9e 0x47442787ff0ff6) (w 0x1f9c03881390266 0x1fbc01187eb067e 0x98a029c7fd0012 0x1bc4104869300da)))) (q (q (q (w 0x20e43c9806708e2 0x1dac3b887170dce 0x129c28d8bf10eee 0x4e409980cd0b62) (w 0x5cc2f88b6c80db 0x14c1b5837b0c96 0x129c2d8807100da 0x1fbc3ff802b0ff6)) (q (w 0xcfc3f3884f0012 0x341a029c0230fd6 0x35741ef8bd7107e 0x1f3c0f0802b06c2) (w 0x1ffc19f87e70e9a 0x8c3f580090fde 0x20fc137405380a6 0x14e0298c7280e3))) (q (q (w 0x140c27e83bf0c41 0x146c1b483790362 0x7346714171894e 0x250c62d827082e7) (w 0x7c20d8c023021a 0xa2407282c708a6 0x153c04b817506ba 0x3960f68083060e)) (q (w 0x227c3de876b199d 0x6c43e780e5026e 0x4340dc81b502e6 0x8c0b887c503da) (w 0x154401583610fd6 0x2f9c3fc80530a36 0x1ffc00487ef0ff6 0x2469287ee81cb))))) (q (q (q (q (w 0x199460c8c0c837f 0x10043de83a9003e 0xd843e281510436 0x146c0338427179e) (w 0x32d423887f503c2 0x1db40df811d01da 0x206441c88530f9e 0x2f9c3fc80530ed6)) (q (w 0x129c01185510fd6 0x2fc43b887930056 0x1fbc3ff87fb01ca 0x5cc0d8401f8012) (w 0x1f3c0f0801f021a 0x2fc43b5881910a6 0xd843f5802301ca 0x2f9c3fc80530056))) (q (q (w 0x1ffc00487ef0ff6 0x32cc0f9401f98e6 0x8c00487ef0b2e 0x71405c40e58fd6) (w 0x4344ae858717de 0x1ed43b9837d0f8a 0x3cc20083a90cc6 0x1fac1848023064e)) (q (w 0x146c029802b06c2 0x1ffc00f80e50ffa 0xa7a05cc0090fde 0x1ef411687f90106) (w 0x4dc0ce833302be 0x1d543b980b90f9e 0x1edc3d887b50e2e 0x3cc20083a90cc6)))) (q (q (q (w 0x7c18480e50ffa 0xd843f58023064e 0x1fbc3ff851b0056 0x2f5a00fc0530012) (w 0x1fac3fe8d5d0176 0x20c05581988173 0x1dcc0ce810d0f7a 0xf3c4cc86630f6a)) (q (w 0x1f140f683490752 0x60418480b906fa 0x1fac011801f0fce 0x1ffc28d802b06c2) (w 0x7e02980090fde 0x16c4253851b0209 0xac00f8171019a 0x2ae3ff80090fde))) (q (q (w 0x4e4071816f035d 0x6e4055811d0266 0x5c43e2810d1286 0x784029802b06c2) (w 0x8c3f5874d0f9e 0x1ffc00487ef003e 0x1b445140ab8ffa 0x1fbc01580ab17e2)) (q (w 0x18d400f87ff0012 0x1f3c0f080390ff6 0x1ffc3f580230e9a 0xe602980090fde) (w 0x8c401c81b30fcd 0x8c00f80390fce 0x195200fc0090fde 0xac1b0865b10b2)))))) (q (q (q (q (q (w 0x189a00fc01f0ffa 0x7a015caa30212 0x218409e401f8c6a 0x15c551800a8073) (w 0x3544ac8483090a 0x20c07e82f1048a 0x14e4e780b503be 0x14c12b895301c5)) (q (w 0x1ef401c87c5021a 0x32343fc87cf023a 0x2f9c253847d16ee 0xed4193851b0046) (w 0x243f787fd0ffe 0x154400f83e30ff6 0x14e28d86ca8073 0x110a036c8e70339))) (q (q (w 0x1c0c39c831301f2 0x234a055c42517b6 0x8fc36e87830b66 0x1fe42cd841f11ca) (w 0x169c13b82010156 0x133c206841d0ae6 0xb241608091092e 0xa1c15581151972)) (q (w 0x273c0db808304d2 0x56403687bd0616 0x185c1da83270a36 0x4e4099811d0072) (w 0x75c3fe810d16ee 0x1d343e780530f8a 0xf8c00487ef0aa2 0x1b601187ff003e)))) (q (q (q (w 0xfb445682d51821 0x1dac396871717b6 0x16643de819d0eee 0xd8c4a1895d088a) (w 0x146c036836106da 0x2ddc09c8039076a 0x14c3e281d7021a 0x243f7874d0f9e)) (q (w 0x1b601187ff003e 0xf414182271155 0x4340ba89cf071e 0x337c0ce40ab83ae) (w 0x95c3fc80ab0f7a 0x14c3e2806d187a 0x2ddc3a6811d0f9e 0x1fbc28d83e30046))) (q (q (w 0x1ffc00f83b5064e 0x18d401c80090ffa 0x14e1718a7a8073 0x2401c81810fcd) (w 0x2ae28d81d480db 0x3540ba80b11925 0x1ef424b81df0106 0xfac0ce855b059e)) (q (w 0x146c5ed87230ed6 0x20c0e540b98ffe 0x1dac0ce87bd03be 0xea419a824717b6) (w 0x51432187f90172 0x7c1b787630f9e 0x243f787ff0a36 0x8c01c87e70682))))) (q (q (q (q (w 0x75c3a882708173 0x2ee0868341028a 0x6743de81eb0351 0x253c5b183610ed6) (w 0x7c08680bb0f9e 0x243f787ff0a36 0x8c01c87e70682 0x81a05cc0b90f8a)) (q (w 0x1fba05dc0730952 0x3363ff80091a7a 0x34344f38d890899 0x356391876b01ce) (w 0x3960ce885f12c1 0x34344f38d891b05 0x3b606a88390a36 0x146c2fd842111a9))) (q (q (w 0x206441c80e70f1a 0x33407687770e5a 0x2e4036861701aa 0x243f787ff003e) (w 0x1f603e891c819b 0xe941828b370689 0x356011810d1916 0x352073c3db1a81)) (q (w 0x21ba06ac01f07c6 0x312414480b1031e 0x35404880970016 0x1d4403e80e7139e) (w 0x1ef43dc8145021a 0x8c4a780e50f9e 0xe43f387ff0a36 0x1b42a880090fde)))) (q (q (q (w 0x3343e2801f0172 0x39601c8c9481ab 0x1f468283db1755 0x250c0da818f139e) (w 0x39e086814503ae 0x116c26b88b91309 0x19dc3b58cf7157e 0x39c3e783b916c6)) (q (w 0x3943fc80bb0f7a 0x3541b083710ffa 0x1b405c80cd0f8a 0x146c00f85510046) (w 0x1f9c00487ef0ffe 0x259430f40398072 0x194c3fc8b930b6e 0x1fd437b878707f2))) (q (q (w 0x18dc1008bb50dd6 0x1e4c3b983131a1a 0x1cac40e88950ea6 0x1c8c39287270e52) (w 0xe432d82e707de 0x144c00f87e706de 0x12a400487ef0a32 0x11541ad84f880db)) (q (w 0x2d7c3ae86050512 0x19a43cd8bc5146e 0x32c02e88fa8173 0x2b5c68681a1176a) (w 0x1ca439586ad0ee6 0x1b41f780ef01ee 0xe405c87fb05ce 0x7c1b780090fde)))))))) (q (q (q (q (q (w 0x17663984a90a22 0x5c0e982fd07b1 0xa2200bc1df0162 0x115425f81970c0e) (w 0x73c05a84cf0832 0x1b60ef856f03a6 0x28840188419097d 0xbf430380930432)) (q (w 0xc41ec806c8063 0x5c649808303be 0x144402e87bd0022 0x7c2a88039033e) (w 0x26c06b40318046 0x11544388d2705fa 0x64c0ca84cf0512 0x15bc0e981cf016a))) (q (q (w 0x110a036c08303be 0x23ec20680f71936 0x1dcc6868bb5099e 0x1c9c39588950ea6) (w 0xfa409c84d50e4a 0x36403683a915fe 0x5c64980310016 0x154401c87fb094e)) (q (w 0x44288836f033e 0x1f9c02e87bd0046 0x2e400487ef003e 0x5e63985110072) (w 0x8440c584fd0355 0x18dc2ac86d50626 0xb7c34986ed01ee 0x109c36183b10756)))) (q (q (q (w 0x34dc1f483ef179e 0x1cb438686cd1032 0x156c3bb876d0ed6 0x2e2018c36f094e) (w 0x31cc02ecbc50a8a 0x5c018806d8ff6 0x7c3f381bb0072 0x2e4a00bc0090fde)) (q (w 0x17443c382031466 0x1dcc12f8d0d0dd6 0x81440e88cf0f26 0x1c9c394872b1906) (w 0x18dc17185b10e46 0xc61b784a713a6 0xc43fd80b918e5 0x196c28885130a32))) (q (q (w 0x243f787e70072 0x1b2018c01f002e 0xe400b80311682 0xe431f801f06de) (w 0xc627787fa802f 0x2d92036c50510b9 0xe400b87cf121a 0x5e00487ef003e)) (q (w 0x1ef422a80110a91 0xfbc37a82e708ae 0x702049c1d71a6e 0x157409a845f0ca6) (w 0x1c9c39587530ee6 0x146428987fb094e 0x2f4307843a8137 0x13144ce8005039a))))) (q (q (q (w 0xac152818d08aa 0x20140dc8ce3125e 0x154404d809306c2 0x191c28c851303ae) (w 0x11f43e7851111ae 0xe43f787fb003e 0x5c3e28009021a 0xa945aa40058046)) (q (w 0x43400283d907ba 0x11f43e781d70072 0x243f787fb003e 0x31cc01180170f8a) (w 0x189407a40058fce 0x75c00880fb021a 0x340c6402b8106 0x30cc0dc8ce30d26))) (q (w 0x32341b0836d100a 0x1f3c0eb87bd095a 0x2f3c3fd801f08fa 0x2408687ef084e) (w 0x24e01180170f8a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1918587496001439842308),(2,8855256863845455929384),(3,16980385985),(4,1761333),(7,153933305790469),(8,9334768657760559177793),(9,125909182652621),(10,84634842762101855451463685),(11,6509994013),(12,4169401036213244305413),(15,6510084149),(16,515044718533180521813973803150),(17,1245237),(18,38387564200851428122222671),(21,347130055963056899812373194965802759495720),(22,1769605),(24,17114726505),(26,232759023920552554471440326663),(27,65288783381671362860073000),(28,17046446133),(29,38387564200849226280017937),(30,9335079406134445023319),(32,84122639867944),(33,129659876868988179732037639),(34,7674638256168252833927),(36,574460400068223072287630721064),(38,9335133418540224749609),(39,72846304058972241673969799),(40,999917878961823879),(41,4685981953161528066089),(42,999917878961578119),(43,59847953106111429574983815),(46,140204713058463),(47,3800452665380647936007),(49,128452537753131901211975688),(50,54500619714578914635173263476775239696),(51,1720444882952609847),(52,1153045214094958737),(53,9408924968812025208989),(54,4612122919274128392221),(55,4685909894469454848025),(56,549703714459905872631067492484),(60,79723788034088),(61,84121834545192),(62,84122438606985),(63,79723788017704),(64,84121834528808),(65,84122371432488),(67,12953264180),(68,684622468900487209),(69,2118821272091880062193661074764814216220606504),(70,9445818456959444295825),(73,846827460284376460385849892917),(74,869295894159401012),(78,7969862735186661417107),(79,1042376948950079858802487009305),(81,257522660963008507887502041096),(82,1013416031312617512),(84,8782516109848532602193612334309380),(85,38387195238940657437884476),(86,1139536065151549622),(87,14462598659850004193286),(89,7969822202790015082632),(93,3800466180030907883537),(95,314470925933356861686376898568),(96,13577871053491303620625),(98,1139543212245655767),(100,139103321989175),(103,396184943713932991428850884657),(104,515044717463179285298995593348),(105,1153054010859249824),(109,1918587497101152796676),(110,28412155085388391460806675),(111,58337459945912690623447080),(112,1139536065151549495),(113,455609995051316395033664569489),(122,42040324337338665733491438299640823848),(125,626470203692499852028565135400),(127,6715326497341832142945),(129,631416521322206814367086944308),(131,10000425012),(133,77078356079842043672862772),(135,1031424930250530868),(136,80274080735272),(137,13154590772),(138,52896408282395678191190056),(139,10537312308),(140,10000310324),(141,14611406643272297840669),(143,122115601665567490249703468),(144,314466089824105921109240782852),(146,34155991790795351010910216),(152,4685909895568496795703),(154,4575211414528572620828),(157,945875655210623438293335089160),(159,58034269084639975889625113),(161,10268868704),(163,574473698252265859756737200168),(164,7969822186296669413416),(165,9372026913834670997566),(166,100615985488004),(167,118208171532420),(169,15101075557),(170,12952797237),(173,49183545462245299576906760018397945877),(175,1540348727217864726),(177,125906430500916),(180,8560118003803140194344),(181,139104396026049),(182,1031427681042202664),(187,1013396238090027144),(190,1022594089789506730268472172631),(193,118757524578437),(194,1860034479222349855),(195,215421213909605466986906886161),(196,126999431684119),(205,347128061674731350176105489395230287372340),(206,193520556818449),(210,34155954726160522683949081),(211,824242853374230568),(214,72846230033291969760231464),(222,824228558381260887),(224,2089062),(225,1144040763551522910),(227,62871263923448669401227409),(228,138554573168781),(230,127008962027560),(232,108505261770026767316869197),(234,3800452665382258851900),(242,38387564128768541961035801),(244,1153045214094958751),(251,4340747649925080819959682400755734),(258,34156139369251541522808880),(259,31133418946813199999377416),(262,3800276999706077503508),(263,34156213174254879589802025),(266,6004316231099598000573751083728900),(267,1139511322648936488),(269,326708294360382072897916293441515263500328),(270,90718635196456),(271,15435964521),(272,125909182554260),(273,125905692565556),(274,125905155432500),(276,1026915284114505769),(277,76773873955544700342730805),(279,328071750443588540511586454032403175456913),(283,569519521424225356599547650198),(286,886453928013460628651850924038),(288,100617059360808),(289,96218475716648),(290,127005338427432),(291,100616522227752),(292,127004801294376),(293,6442975285),(296,1035927981531652137),(297,1031425479670136872),(299,864792845494951977),(300,14647975832659295354884),(301,8412152194057900466201),(304,49185310210178036726575789556455833641),(309,43525498938700157164159001),(310,9408979020802438717597),(311,549702807765541161659186462852),(313,6789194543930004275240),(314,8560118009300832780328),(315,8560081975006121230376),(316,49185168260543073919267541683194372104),(317,8560118009300832550952),(318,1085487370991141009),(319,463924094242054224),(320,500916748117353100192785007846524916695081),(322,8301863596116719902868),(330,126034501461787381667758092),(331,12819341489),(332,314470926191660845253387542576),(334,8449491586404433764500),(336,572010485164728342),(339,8301967182756440096913),(340,77380587593334832353706160),(343,72845824128356200239800329),(345,1052357243690982083009507156015),(348,982953711112097327789247799321),(351,57429880105955486069825671),(375,106114751782952),(376,97318524297256),(377,132503030849576),(379,1860113098464960599),(383,132503634845736),(384,139104059891764),(388,132504104607784),(389,132503030603816),(391,100616321048628),(392,9372085527150213128245),(394,103916265316404),(395,1720444883556638767),(396,14648255082228632199177),(398,103366442385460),(399,1139516819603095592),(400,101166076821556),(401,103365100077108),(402,846777896022474804),(408,129661980063543103584411668),(411,106115288719412),(412,101717106917416),(413,101717107744820),(416,101717107744808),(417,106115287646248),(419,101715093651496),(421,1585335794821455903),(422,34155954870277359087591444),(424,864792845495762985),(427,1139543211976687769),(435,562985691509088278),(447,14020088508101261893661),(450,1031419432960950324),(451,1139543211976679577),(452,842263300809064500),(453,139100906020916),(456,106115556941876),(457,139101174472756),(461,139100905775156),(462,139100905906228),(463,103915527053364),(465,38387564223371075929112638),(467,52896666505286962776145960),(470,1441220604597854239),(477,711638566623117367),(481,63473212919793457863615164668113682463),(484,1031430430359216180),(485,574460400068223070638363279400),(492,140200551743647),(498,9663881225),(509,1085494519159013581),(513,5313130720922220150809),(515,8228180198765087563912),(522,125909182701783),(534,3837386685925652897799),(540,6491064353745087077183190567428102),(546,84122438541352),(547,55617340003327623834951720),(550,224306412503116),(563,8892371076208741384232),(564,34155475169369098644045873),(566,1026924079872188468),(570,1612345848116158543),(573,508960090515759126),(574,4169401057655331938335),(575,1139516820878950452),(579,4685936913316963606553),(589,277313379838514095941587451913),(590,124828343063657560008220737),(599,33853465129440271045066768),(608,846764151657341062),(611,1823973793681547270),(619,1540300898462031959),(621,4685981958109129007126),(622,391848905736118303),(623,72846488539946319787450513),(632,309514027546316075879368998941),(634,26296534901072136656592904),(645,103365100068916),(647,1044961017430327348),(651,1044961020785098792),(658,980563363679079543260559556668),(660,10330568524684251570196),(663,1947346557761733558664032065798188),(665,8449347462419258081413),(670,557138305318050595106783150129),(674,140202699489439),(678,468427693399597064),(687,1135039063399112893),(688,923341288241307793),(690,1148557008301170740),(698,8892344059559383654452),(700,62871669760841433184608308),(706,72845344589571485041041544),(711,77075441183528923159470132),(713,4685968447862754230310),(714,8560118009300698333224),(719,125905154768936),(722,648575527456325657),(723,132506789388328),(726,125351909728297),(731,128108608659496),(732,132506789404712),(735,128108541542441),(736,131957033582633),(737,103366375186484),(739,5172611198900157805622016743637044),(743,33853944789827131569438764),(752,62568921770066171340759190),(753,9408979013652660330548),(763,4685981954811802279998),(773,591805161882311353947127013526),(780,1761406),(786,631416521322206814367288270989),(796,69825901371471),(809,12101573075742046683204),(819,4685909894467978453023),(827,572013784035090494),(835,213856219611140),(836,11437553313091718209561),(838,10920936392636995239961),(839,3449113),(841,222652312633348),(842,224851335888900),(843,2576106208142118839890548996939801),(844,216057927548972),(845,188574767759422),(846,31435871731111196889497625),(847,139653479407679),(852,3318031),(853,67962582286406772106685809587392741382),(855,3547409),(856,314466088827959220380264243220),(857,9445602263833278414911),(861,571992890830938134),(863,3514649),(864,3547417),(872,3547423),(880,123709487816756),(881,3481897),(883,3547433),(886,217707194990636),(887,9408924968812025192593),(888,222105241501740),(889,1085495068914720932),(890,222657145061452),(893,3568500366626807825299474953578391776469860356),(896,167681563672652),(903,279793189258058012312113192982),(904,231451358846998),(907,3547447),(910,1062976521021718568),(918,3547457),(921,508966136084504593),(922,2398355985746165399560),(923,911223011752752159998190362641),(926,3481929),(927,279807698139001511263187812377),(929,100615582834820),(930,1396163717603188767),(932,12101712692829194076185),(933,572008833883758614),(934,69824827285535),(935,31133566534276586880155679),(936,100615985537171),(937,3449161),(940,2810167),(944,37782510923156367232720925),(953,3514721),(956,1059710829103454884412294357021),(958,3481959),(962,33854018585804027250196524),(964,572004985794428959),(969,3481969),(973,9445881516150320652447),(974,56628540022791),(975,1212485),(979,3416445),(980,103366442131508),(991,125354527137816),(993,279807698139001511263657599014),(1001,680100174420451336),(1002,589329584920166268654061821960),(1004,1265568123831263254),(1008,463918594066161684),(1010,38386973832971925674164232),(1019,4685864846374794895368),(1024,1441187618913443871),(1026,16980475965),(1028,2892057),(1029,3579091739244912386068),(1032,3468379737509561810952),(1033,3579060201952221798408),(1036,3383639),(1038,3383607),(1039,2287643984011888607240),(1040,154485544902678),(1043,2398355979149095649300),(1046,1720444884228038718),(1047,3837359667078345818120),(1052,3383679),(1055,106115691282591),(1058,15100747828),(1059,88517129011230),(1062,1148557009375502524),(1064,140204712665140),(1066,3137889),(1067,4685981958111478136912),(1068,141295700901952),(1073,29319919473864323361112112),(1074,1720444882952658999),(1075,4685968442362645954608),(1076,140204712927420),(1077,1860056472474886199),(1080,125908712800453),(1081,67101249760377172994998414),(1082,16980082797),(1083,1445725306958438462),(1084,1661888742619406423),(1085,10268876852),(1087,226506979418206),(1088,3320765255823988736044),(1089,103366442246196),(1090,10000318516),(1091,33249297426092078395867158),(1092,140754468479028),(1095,140754468184116),(1097,3579091732649453535280),(1100,139100570230836),(1101,4169428084752600719382),(1102,3383655),(1103,227055460081686),(1108,117657945931873),(1109,1139543212379906212),(1110,1396185707835744294),(1111,1139543211977056444),(1112,292768064666525734),(1113,571992890830938150),(1114,2629929),(1120,3837359667078345834504),(1124,103366442295348),(1125,9298240004618901356740),(1126,139100905914420),(1127,3449129),(1132,1441221704109449264),(1134,194072325898302),(1136,572010484359241759),(1137,5152281742740121736583994464714894),(1140,3579091739246523301948),(1141,193521630584924),(1143,3514697),(1146,34155733387751284634075144),(1147,4169401060401426366472),(1149,218254266122244),(1150,67102135271649454511538321),(1152,14906410399176365293597),(1153,423386195674996755),(1156,1787959290313760772),(1157,12101528030948404568089),(1158,3210026233041367851037),(1159,101166680801332),(1160,3579091732647842619414),(1161,34156139369260889183748144),(1162,140202430685341),(1164,123708212748441),(1170,3579082725447514095624),(1172,31433842382078812268707848),(1173,463918594066292758),(1176,14943123723544997019654),(1178,1540300897656692758),(1180,37783101119874337782046742),(1181,2398346971949840908296),(1183,1499238),(1186,14496800820),(1188,3837283093786361249800),(1189,72845455256526777952116878),(1190,125908578107525),(1193,716158662482231443),(1197,103366441467941),(1198,8080520668986331078804),(1200,1441187618913329169),(1204,1720444882482896927),(1210,968361341596360756),(1213,62870636662092569238446216),(1214,1860056472676524126),(1216,15369019444),(1218,1720444883154198590),(1219,38387490413869084560539692),(1221,4685981958660562739248),(1222,314466089934835922396606816260),(1224,11074175109),(1229,855787295844065437),(1241,38386604799001366425370655),(1242,96718751551107552250159121),(1243,67102172214685994126139542),(1244,29319882571365127322697757),(1245,572004985794191385),(1248,4685864843627962171423),(1249,711638565951905817),(1250,4685909891716514758676),(1251,8356632550800440628375754327113734),(1252,8781695123054638997543),(1253,869283249304879120),(1254,1261030437598470149),(1257,1441214007528095785),(1258,120410952949917),(1259,13154623540),(1264,1396149973036507155),(1265,4685968444013859799102),(1266,1761334),(1267,1585336894333083677),(1268,14496718900),(1270,1819489987679600669),(1272,1867901),(1273,108313439338637),(1274,2064612),(1275,86869942132791),(1278,1761382),(1279,118206023737455),(1280,122609976574111),(1282,14611406643272297988125),(1283,210015244132399),(1287,106115154288692),(1288,1396146124343336982),(1290,193522435891277),(1291,2515249074903823188992562502352900),(1293,12101532530699875459097),(1294,596749970605233053198351302801),(1295,1441221708136063035),(1297,12101532540045589946385),(1298,227053312335894),(1299,139104395731132),(1300,139104395730996),(1302,235851754471504),(1304,101166747983924),(1307,140204713058492),(1309,1819489987478298665),(1310,1950128466028929083),(1311,3837283092686849622024),(1312,85770296107069),(1313,238048629997628),(1314,4169428084752130498582),(1315,704566),(1316,572008834085142588),(1317,1032278),(1318,10921224649951181832200),(1320,2064485),(1321,77380144655278989489987729),(1322,4685909874125201203225),(1323,8301904114219379490868),(1324,2398355975300804935697),(1325,1396185707835744278),(1326,1824027674583752780),(1327,1783495277937418316),(1330,3579091739246523285552),(1332,53332153065494),(1333,1080987069898653895),(1334,1585335794821480477),(1335,132504104681649),(1336,1441220604597739537),(1338,38387564029692099474825238),(1339,1860056469454905366),(1340,4685864843627626627097),(1342,4685981958109330391088),(1344,7564011834922329342097),(1347,14429659188),(1349,11806479219254303727645),(1350,1030000267238164954842717691926),(1352,130307430326404),(1353,1477290084553752584),(1357,1477295590098141252),(1358,7674638256168252850309),(1359,119860794867909),(1360,38387564200849227957854239),(1361,999886538988003475),(1366,8449478081103512387636),(1368,106390084249006639556182060),(1369,7969822190145161560199),(1373,70126146921143557438939268),(1374,1085495068914458676),(1377,4685981958661636341798),(1380,1842020078028251140),(1381,3689754181594427990020),(1383,38387564200843729392836625),(1384,15101255828),(1385,227054990180374),(1388,563003285842878486),(1389,463918594066292761),(1393,77380661294709194334920854),(1396,1032294),(1400,1148550411231813822),(1402,15369142405),(1405,1139543212447015076),(1407,292768064666525718),(1408,1441187619047546897),(1409,127558717841460),(1411,29319845718411576177057817),(1413,153933305790481),(1414,14093884482798926438455),(1417,15100780697),(1419,3210012722241009295368),(1420,77077913128300693647663156),(1423,139104396026081),(1425,140202833830042),(1427,14497226957),(1431,111225344864159681416273961),(1432,15680241429891399680048),(1433,1720444884026400823),(1434,4685968444013859700798),(1436,1441221704109490231),(1439,42207877518690417524345286283314208908),(1441,140204713058533),(1442,140204713017569),(1443,4685936901222000156713),(1445,631425893485965109304874926132),(1448,38386715538020300621275180),(1449,14496800915),(1452,1396163717401862169),(1456,62870046294216368882516103),(1458,2089014),(1459,3579082725447514112020),(1460,4169432588352093732872),(1463,1337638912679927846),(1464,1139538264442904628),(1468,4685909891719199383577),(1470,15100747924),(1471,1153045214162182304),(1473,218254735982601),(1475,9335137996365679403184),(1477,153933305774097),(1482,8301904129062719357064),(1484,15101255876),(1485,61147003104704681136616215439278194764),(1486,572010484359159839),(1487,38386900045993434027507756),(1488,123709689569425),(1490,3210026233039891406868),(1491,193520556818509),(1492,12101532542245418876933),(1494,14906410399175895490589),(1495,12101532540046865457220),(1500,38387564200831634093973529),(1503,37783101318059662709833774),(1505,3837283093786361233416),(1506,140204713058509),(1507,170437120548886),(1508,129757943210021),(1509,1860056472676524119),(1510,129757741097012),(1512,572017630178148407),(1513,38387195238940657437827097),(1514,1085494519158644788),(1517,227056064118871),(1518,37782252628212986168188974),(1519,14610393324560448962604),(1522,9335137994166656082052),(1523,572019281996030039),(1524,38387453493357689371549721),(1526,572017632728588375),(1528,12987079847173117673559),(1530,2398346971950914674708),(1531,572019281996005463),(1533,314468205850118613582657953800),(1537,1720444883556900943),(1538,89464348029149190027550728),(1540,12101532530699741241369),(1541,11806425149670295044137),(1545,1819524072808636460),(1546,125908578181253),(1549,8892344072205176938656),(1551,14610114072242869878825),(1552,31434469571377318393446417),(1554,9961593115210722435078),(1556,4685981958109330391100),(1558,11806335077677747380245),(1559,7121271975399778410631),(1560,111225344855152482161532969),(1565,140754468323380),(1566,38387195238940657437827113),(1567,59243416400319521383055493),(1569,3837283093786361249809),(1571,13208332683068834242601),(1572,105015642783903),(1576,123710025072799),(1580,68010047175525681025196180),(1581,87421443301508),(1582,38386973832963681350393873),(1583,1261055728110739476),(1586,91819019935876),(1587,4685981958660562739208),(1588,5152281742740121750094793346826382),(1593,2064437),(1595,4169256928720676110353),(1596,14906410425564845760541),(1597,11806479192864413949969),(1598,140202833862860),(1600,13208440776058035019863),(1601,4612122911576070422557),(1602,1085491219885859020),(1605,8080394567646874599564),(1609,10268876934),(1614,1499262),(1617,38387564200843729392771080),(1621,12101532540045590077457),(1626,16107995241),(1627,2398355975300804952081),(1628,72845455265533977341075592),(1631,140204713058365),(1638,15101255813),(1642,14906410433261427097644),(1646,27203708975713964821717033),(1650,9445746390018349588637),(1653,9445746396066468855967),(1654,1441187617906696221),(1656,15237479035874883067945),(1658,6789117975588439728263),(1662,123708816695429),(1663,12101951378110745485337),(1664,4169401061502011777044),(1665,51682885181447),(1666,132503634845841),(1668,139104395690157),(1670,193520556679197),(1672,103371459584775843195052054),(1673,67103020796430335752716433),(1681,14906410433264648462396),(1684,1441221704109383721),(1686,2292152461298066848763604642209798),(1687,15237582615368918556697),(1688,1892478),(1690,1585335794821365789),(1692,193520556818511),(1697,20605001558681801257884886238576558084),(1698,792315780617812745034083524637),(1699,106115557081140),(1700,6652887871752643844757705185656902),(1701,6490650874821122007319212234022958),(1708,19647295278696244109811718),(1714,4169401060404111065148),(1715,2695441),(1716,855785096552194183),(1718,1265580220942393389),(1719,67102504287595721525436558),(1722,1261038134314082312),(1725,792366253381403565750231441430),(1727,2576175538829759688598220207218732),(1731,563003285842878534),(1732,193520556761167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec2a2809901e9 0x43404980830056 0x1f3c0eb80390aa2 0x1fec00f87e708fa) (w 0x5c3e280090fde 0x206463980050046 0x1fec253855b0ed6 0x1601c863f000a)) (q (w 0x352c489845f0e65 0x2c0440283b10b8a 0x16c417184a712c2 0x13428c85130ff6) (w 0x243f7801f000a 0x18c39b87f48057 0x1ca43a988cf0f26 0x7c039802b0e4e))) (q (q (w 0xae3fd80050b62 0xac3de801101c5 0x43402685111546 0x95c01180170f8a) (w 0x1f9c23e87cf07c6 0x1fbc3fd801f000a 0x31cc01c863f0012 0x9b426e87ce800b)) (q (w 0x1fbc5e28a3706c2 0x5c3e2800518e6 0x7c3f380090072 0x1431f8038800b) (w 0x130a00bc24b000b 0x15c45bf8b271742 0x24343e781e319d6 0x243f787c5003f)))) (q (q (q (w 0x8c00287f309d6 0x186c2308b9a8057 0x1e3c2b484970ca6 0x144429185270e72) (w 0x70c10f85eb1796 0x38418885730ff2 0x13ac015867f0c8e 0x24343e781e30ff6)) (q (w 0x241f187ef0f8a 0x1ffc00287f30046 0xe63f380170057 0x243f784eb003d) (w 0x7e01180050fe6 0x7c031c66b18e5 0x1f9c00b87c5003f 0xe600287f30072))) (q (q (w 0x33ac2b88b7f153d 0x111462d81768107 0x19fc0708b53182a 0xf8c3f380090106) (w 0x246427581ef002e 0x8c00287f30072 0x1f9c3f787ff13ee 0x119463e40938012)) (q (w 0x18c04cc56b0ae2 0x7bc27589190126 0x8c00287f30072 0xe41c38c728073) (w 0x18e01180050fe6 0x1fbc031890d0f9d 0x18e3f380170012 0x31446458c850ad1))))) (q (q (q (q (w 0x7bc2758cfd0052 0x1112014c10d1232 0xa462d817716a6 0x8c00287f309d6) (w 0x1ffc33780988053 0x1d1438b87b712d2 0x7bc48c80290f9e 0x1fbc27580630f8a)) (q (w 0x143f980230012 0x5e01c80170fce 0x78c62c80410165 0xbda014c4eb0682) (w 0x1fbc00287ff0622 0x3045a240398012 0x1ca43c980390062 0x2943f587fb0e46))) (q (q (w 0x8c00287f3002e 0xc44da8c9c8063 0x1f3c3e2836f0ff6 0x8c05287eb0052) (w 0x31cc00287f3002e 0xd0405981f90f7a 0x1fcc00b802309d6 0x270464e4031800a)) (q (w 0xc422281010a7a 0x243f787c506de 0x1fac27587fb064e 0x5c01487cf014a) (w 0xc601180050fe6 0xdc05981410889 0x1fcc275803103de 0x8c00b8341000a)))) (q (q (q (w 0x1fcc05280228063 0x107201bc017000a 0x132411585a7115e 0x324c123833504f6) (w 0x7bc014814902f6 0xe627583410166 0x57c00680a90eb5 0xb7401c811d0e86)) (q (w 0x2f6c39183eb059e 0xc441dc852b0ff2 0x243f7863f0ffe 0x1ef401487cf0062) (w 0x7bc3e2836f03f2 0x5c27583410166 0x1fac01180050fe6 0x132a00bcc73006e))) (q (q (w 0x13ac00b84450202 0x5e01180050fe6 0x28a014c00502a9 0x2c4c0154031884a) (w 0x1f9c00287f30046 0x1f9a015c0290fd6 0xac01487eb003e 0x1f1200fc0050fe6)) (q (w 0x1fcc011801f1626 0x61c3de401f800a 0x1fbc0f181f90f9e 0x143f980230012) (w 0xd5c639402b802e 0xa43f5802b006f 0x143f980230f8a 0x1fcc00f87e71626)))))) (q (q (q (q (q (w 0xc200fc023000a 0x1e243e7402b8b52 0x8c00487ef03c6 0xc63ff80050fe6) (w 0x15a424b8879165d 0x1fe40e185eb0a22 0x5c2d887ef0622 0x8c00287f309d6)) (q (w 0x1fac004836f0062 0xe63fd87ff0052 0xe433f80830991 0x8c00287f309d6) (w 0xa43f5836f0062 0xee429580528063 0x243f787ff002e 0xe401887ce8073))) (q (q (w 0xa63fd80290fd6 0x2e5455981830015 0x7bc275833f013a 0xc443fc4031821a) (w 0x1f433f87bd1946 0x1fec3f787510106 0x24640f787ff09d6 0x1fcc00f80310fd6)) (q (w 0x1640048023000a 0xe43e7814502ee 0xa43e280310fd6 0x7c00287f30046) (w 0xa600f863f0ff6 0xdbc1dc82e11365 0x7e43f587cf0f7a 0x243f781fb03c6)))) (q (q (q (w 0x143f980170046 0x1fcc01b80228013 0x1ffc0048029000a 0x18fc00f40098f8a) (w 0x7bc01b40098012 0x143f980290012 0x1c3f540058046 0x129c13f40098ffa)) (q (w 0x140424f88c0802f 0x8e04f8726803f 0x175c04b8b3f0c51 0x1152014c283060a) (w 0x3145f2403187f6 0xf0a01bcb99199a 0x300c290834b142a 0x297469c86f48073))) (q (q (w 0x1932020cd0d13ce 0x127c280844108c2 0x18e2a38d1280a7 0x1aa041c2f112f5) (w 0x1784144406b8a82 0x2dc25a894b1892 0x257454084548127 0x312415f800a8133)) (q (w 0x64464580970122 0xa7447e40918ea2 0x246048854b10e2 0x2a1a04dc5a715f5) (w 0xd1c190409d800a 0x28e002887b0b3e 0x2922052c0050601 0x195c1da851b06c2))))) (q (q (q (q (w 0x16413c40a98ba6 0x77c5ed81750dbe 0xcec05583b90f9e 0x1ef42d4810f0e86) (w 0x146c32187f90176 0x170c1b080ab800a 0x28c43d80a90fce 0x1a7c44940a9800a)) (q (w 0xb8c2538be70ff2 0x146c32d80a30ff6 0x2d0c3ff40a98152 0x151431240b38152) (w 0xe6c54081b90022 0x4600281df10f6 0x244c1b983651371 0x2f3462d40b9840a))) (q (q (w 0x23341ec80b503a6 0x1342888657073a 0x2e42e2800503be 0x17bc3de80110f8a) (w 0xac3e180730bda 0xb8c2d88425046a 0x28c23e87cf094e 0x18fc3f380b30ff6)) (q (w 0x1ffc0e080a90ffe 0x21ec0a187ef0152 0x1ff404e87eb000a 0xc8a008c005010e) (w 0x1e40d6404d822e 0x1e600282f30486 0x2512054c9ed1a45 0x1402640b3800a)))) (q (q (q (w 0x2d60028322809b 0x1fea05cc0110f81 0x26e002859f0136 0x3c4281812b142d) (w 0xd843588d650d76 0x17ac0a585150caa 0x196c30b86410ff2 0x1f1425383b50bee)) (q (w 0x253205dc005111e 0x1a0c05d40bd8232 0x154432287e70cb6 0x2e404d87eb0c2e) (w 0x1ff418f86190ffa 0xa6204dc0050b3e 0x17142bb8277059e 0x30a205dc0050b3e))) (q (q (w 0x17ac05d865706c2 0xed432087f9043e 0x1443fd87eb0ffe 0x41c005841500aa) (w 0x2e6406280c90c7a 0x1fcc5688ccd09ca 0x1ff432287e70136 0x3564459409b800a)) (q (w 0xb441928201041a 0x207c09585a917f6 0x1403a83b5046a 0x3a44ad820c8177) (w 0x56a05dc0050176 0xd843588b39116a 0x207c44c87c50176 0xc9c11a83b506a2))))))) (q (q (q (q (q (q (w 0x1fac03a80110ae6 0x16a431e87ff0172 0x26c3fe86410ff2 0x1fe205dc9e5000a) (w 0x1ffc1da8641034a 0x31431e87e70ff6 0x1fac05d87f30c8a 0x2e605c809b0ffa)) (q (w 0x1f3c08e80630131 0xec5508a3f0f7a 0x1f9c1ff83f5081a 0x226408b888f13ae) (w 0x16c403a8393141e 0x1400387f3094e 0x131c41c811e8177 0x306346820d0dbe))) (q (q (w 0x145428187971735 0x3a468088f70662 0x10a406082010646 0x8d416d873f0846) (w 0x17ac1c98573017e 0x1d42d884a7024a 0x1fec3fc80bb0f8a 0x1f0400387f302d6)) (q (w 0x1ff404d80b90022 0x190432287e7000a 0xf2c005409b8c32 0x23341c5810705e6) (w 0x5b412985a702c6 0x2f9c3f387fb0672 0x2e6002859f17a6 0x1f9c3fd8d2f10fd)))) (q (q (q (w 0x2e43fc86431156 0x2e6002859f0a36 0x58c466814d136d 0x1f3c19c816d03ce) (w 0x1ef4288852b0fce 0x1fe45678bf7090e 0x2ee0028b1f0ff6 0x306002859f0645)) (q (w 0x1f9c06083610d75 0x2c406740c18c86 0x41c4138abb0016 0x167c06080e9022e) (w 0x79c2db8b71039a 0x1f9c1da8c770f7a 0x1458f87fb0c86 0x1f9c097874d0f9e))) (q (q (w 0x2e43f980bb0c86 0x26c3f780110f82 0xe2c17f40b98ffa 0x169c334884d0552) (w 0x1de205dc0050ba6 0x317c5b386bf0a06 0x3a45b280c1825e 0x5c28c85130996)) (q (w 0x1fec25380b30f8a 0x154427681c10176 0x26c3f780110f82 0x1fac05c87ff0ffa) (w 0x10b456989c6802f 0x4bc3fc821f084a 0x1fec15587e70c76 0x2d0c466863f0f8a))))) (q (q (q (q (w 0x5c3f988690aca 0x443e080b90ffe 0x1fac3fe809b0fde 0x304c5244017800a) (w 0x34a40b389311ab2 0x1ddc39686c119da 0x340c15c8903140a 0x70205cc0750a36)) (q (w 0x3163f380bb95b6 0x2e4064c7ff0c7e 0x3362e980a50f8a 0x1f946818d2d1221) (w 0xb8c03a851b0172 0x350a067c005094e 0x252428980f1007e 0x81c1a688f516d2))) (q (q (w 0x16c42a684a7084a 0x2cc3e281c100ea 0x3343fd80cf0ffe 0x443e0855109da) (w 0x1fac3fe809b0fde 0x2c7c3f9403f802e 0x274a059c7fd007e 0x1e4430e82810526)) (q (w 0x27c2f585230e4e 0x15cc32187f917ee 0x16c403a8c6705c6 0x209c6ac893a819b) (w 0x226438787c50466 0xd4409783b503ca 0x26c3f780cd0fce 0x443e080750ffa)))) (q (q (q (w 0x5c05987fb05c6 0x1fe2066c0050fd6 0x274c31d8727013e 0x3343ff886906c2) (w 0x2cc3fd82e30b62 0x1fac00b803f0fe6 0x1fbc00887c10ae6 0x1ffa00bc7fd0136)) (q (w 0x1ddc428855b0a36 0x3a42538c5f0d82 0x5b419287fb0fce 0xe4c2cf834302d6) (w 0xfe00280070fe6 0x2f9c48881890ff1 0x324059c4a70a36 0x1fcc01f816b0ff6))) (q (q (w 0x1ff43f78017000e 0x4604d80110f82 0x51c2ca81fd074d 0x19ec0698b0304ea) (w 0x167c32085a70612 0x5e00283430146 0x1f0201fc0a30f81 0xddc5a3409b810e)) (q (w 0x33604e87ee8193 0x32e4067c58504f9 0x21cc4718c690322 0x9844cd40d383be) (w 0x10cc1678d050b36 0x2f5404c860b080e 0x166a06ac0050b6a 0x93465c840d1536)))))) (q (q (q (q (q (w 0xc541cf85830c06 0x77c05880d301aa 0x21ec4a9807d01c6 0x14ca069c0050b6a) (w 0x22b206ac005044a 0x26430584331392 0x125c54940d9864e 0x32e412e840d0b36)) (q (w 0xf9c2c18603049a 0x3641b08315073e 0x196c19385b501a6 0x2c07181df076a) (w 0x21ec4a9807d01aa 0x192c618407d800a 0x16c42538bf11816 0x1fe43e2807d0ff6))) (q (q (w 0x1e4c3b98c3d14da 0x1cb438b86e70ea6 0x1ed43e787bd023a 0x1d2c3db87b10f66) (w 0x146c1da8b0d18ba 0x1f63f580110e9a 0x1fcc069c0051089 0x1f0401f80cd00fa)) (q (w 0x14fc29a8030807f 0x141c880988063 0x1404d803e80fb 0x1c742af8582807f) (w 0x167c00886470b6e 0xbbc6a34099800a 0x154028831d04e6 0x33c2e34051800a)))) (q (q (q (w 0x316c4a9800b00ee 0x75c43d8b190336 0x1fba02ac005122a 0x33741f640778c7a) (w 0x1dac5d383ad1b12 0x61428e8ad90e46 0x34c1d981370fe6 0x1400880870fd6)) (q (w 0x1cc170802a8137 0x8d445840738952 0x10942d48cf0819b 0x33b40298880819f) (w 0x33c39187a50e72 0x146406683b10756 0x1f141bb806d1b0e 0x109403987bd00aa))) (q (q (w 0x21c3f587ff0b52 0x145814053800a 0x14e02981c080ab 0x26c3e787ff0022) (w 0x29ac02b406d8fe6 0xe7c1288b611502 0x15e0028ae30c4a 0x158420b83150b05)) (q (w 0x5d400580570a8a 0x16406a8c5b12a6 0x1cc01585c10f7a 0x1a1443d83270b12) (w 0x320c3e281d70c8e 0xb8c00887f3094e 0x1404387eb0ff6 0x1f3c3ff806d0382))))) (q (q (q (q (w 0x1ffc03b80d30136 0x20a015c03f0146 0x45c081858f0222 0xfe00281e70a82) (w 0x2912015c02b0f81 0x1fc61f4057826e 0xa2403c800b0836 0x25d41c481d90052)) (q (w 0x142d3859f022e 0x113407886948053 0x1ce083832080db 0x1e600283430129) (w 0x1fe00288850641 0x290a041c0050179 0x288c41787410c92 0x12a45c580db0036))) (q (q (w 0x1f3c01487bd07ca 0xed4008865b024e 0x19043fc879d0f8a 0x1f3a04ac0050056) (w 0xa43b987b70072 0xf9438a871706ea 0x5941b38a5b15fe 0x196c32087f9012a)) (q (w 0x1f141da802b0022 0xfa450a8bdc8073 0x1ddc1598095930a 0x207444e88390e56) (w 0x1adc35e86bf0d82 0x1fe431c83b50072 0x2ba01cc0110c82 0x29c400a82d50d32)))) (q (q (q (w 0x1cb435788d9143e 0x110c2c58b32802b 0x6c00a87410f6e 0xf942548b8b01b6) (w 0x4ac3e780290f7a 0x1fe431c865b024e 0x1f1401580110c82 0xeea00ac0050072)) (q (w 0xac1f2843f0052 0x592014c65b0c82 0xe4014802b002a 0xc5c04a40158f8a) (w 0x1b0441c872b0eee 0xa631c86b70d7e 0xddc35880f10241 0x1a0401480150a0a))) (q (q (w 0xac32383e3076a 0x4432d86410ff2 0x35bc04240158fe6 0x124161814f1402) (w 0x165407f828707a2 0xc240a382751606 0x543f5834300f2 0x1fcc0ac83270022)) (q (w 0x167c2d386f30056 0x6b200ac0050c82 0x1402c83e50616 0x1fec00a86188073) (w 0x1edc51e8468802b 0x215c41685cb0a2a 0x87c3fc83a314fa 0xed432084a70bee)))))))) (q (q (q (q (q (q (q (w 0x18643f980150022 0x186c28a8d7e8093 0x17ac42b8c03105a 0x20e43c9837f0c32) (w 0x1db43b587710f4e 0x87c3fc85051a6a 0x1fac03c86410f8a 0x1fcc00a84a70092)) (q (w 0x56002859f0022 0x16042e284f10c99 0x1aec2a88011024e 0x29242fa87250f4e) (w 0x169c1da8bd107d2 0x1fac1bb802b0b3e 0x1f140088327002e 0x19043fc80150dc2))) (q (q (w 0x186400287ef0ff6 0x27fc5e840178fde 0x1b843e2801106ee 0x1fbc00a8619000a) (w 0x14403f4049802e 0x139409387cf0a76 0x8da028c0050686 0x1f3c423853b029e)) (q (w 0x1fe2a883a90782 0x18f43ff805109b6 0x1243f586410ff2 0x542728083002e) (w 0x142cf802b0fde 0x13b44a287c4802b 0x5e002815909a6 0x59400f8d6d1101)))) (q (q (q (w 0x1a7411682390072 0x4bc5348ad906ce 0xa443264039884a 0x1db439687a70df6) (w 0x3ac69a8c830eee 0x5940078161087e 0xddc282812f06ce 0x193450a85ce8093)) (q (w 0x1b046b687a70eee 0xddc01c80490d72 0x18ec3fc80170a0a 0x2de43ff85730ff6) (w 0x4bc0088a6915b2 0x5e3f9802b002a 0x1ce43b58a151a91 0x1fe4212889b15a6))) (q (q (w 0x5c31d84a7043e 0x442b98b790ffe 0x1fcc0158015025e 0xe60028072802f) (w 0x2c0c2ca8c6504e9 0xd0c01c85a70612 0x1492024c0050b3e 0xc940b283611706)) (q (w 0x3a407586c10f4e 0x29a45b387770eda 0x1fec25388eb15b2 0x1e43e285050092) (w 0x1fcc00b87eb0686 0x54097859f0022 0xaba00bc0050056 0xfa40b2836112ba))))) (q (q (q (q (w 0x28940ee87230d6e 0x4bc3a683b50f9e 0x2c2a028c005022e 0x1f3c3de83b31042) (w 0x1ffc63e806b0dde 0xa22028c12f00a2 0x11545918197157a 0x19bc63e8af10f36)) (q (w 0xed41d987ff0f9e 0x2bfa035c0050752 0x4409780511482 0x1bcc035802b002a) (w 0x1400b85a70b3e 0x2d643ac831880a3 0x1adc1ba81650dda 0x4bc1b38a2515fe))) (q (q (w 0x9ac5d0803e80d7 0x1f3c48a804d06c2 0x443e2806b0766 0x121c3ff80170b3e) (w 0xac212869d0472 0x1443fd821f002a 0xa5200bc0050ff2 0xb7c1bf85cd0342)) (q (w 0x131c36b86f10426 0x2a343d387e101e2 0x1a7411c801706ee 0x87c3fc842d084a) (w 0x1441b387fb0ae6 0xac00a812f0022 0x17a45984017800a 0x166c35e84ab05ce)))) (q (q (q (w 0x44402581650f7a 0x143c124827700b2 0x11ac2f2850b0536 0x1c7404c85170b8a) (w 0x4432380170b6e 0x54015812f0b3e 0x5e00280510ff6 0x5943a4805901bd)) (q (w 0x141a186b70e72 0x109434e822d15a6 0xfe097821f0ff2 0x167c1a180990639) (w 0x1243fd803f000a 0x167c00a80170fd6 0xa2200ac0050056 0x10cc04b84950c1a))) (q (q (w 0x14fc25980b7031e 0x1f452b84c10372 0x140fe81170722 0x59c5b7815a802f) (w 0x8d42d48029103e 0x27f400283b500ea 0x1b843f980110ae6 0x1864002802b002a)) (q (w 0x1f40e380628053 0x32ac22487bd092e 0x36c372801b11de 0x1b843f9807502b6) (w 0x76c08b85a9046a 0x14095811d0f8a 0x2d4428a8ab0807f 0x2854195828d077a)))))) (q (q (q (q (q (w 0x1b8c3bb813b04ca 0x1af4360881d1072 0x18e410681670d6e 0xfc2d4823500ea) (w 0x1fcc11a8a550f9e 0xfe00287c50dc2 0x252c54e814f00e1 0x1f450080b7096a)) (q (w 0x2c2c3de830d1502 0x1f3c0ed803f0fb2 0x1b843f9811714aa 0x1411a87c50722) (w 0xa43f589fd0c32 0x1f1400a80110ae6 0x2ee430c40298056 0x1fec00a802b13fa))) (q (q (w 0x1acc2c9403f8052 0x17ac33e82cf1396 0x196c05f8b9d0076 0x129c2d880750c8e) (w 0x186400282350722 0x1b843f980150022 0x1fac01487fb0056 0x27f400287c5007e)) (q (w 0xee06486188053 0x1dcc50a8a5f14d9 0x27340ad89090dca 0x16a411a807502ce) (w 0x1bfc176403f800a 0x1574020828d0952 0x1ddc09d868d04ca 0x1af436088390dc6)))) (q (q (q (w 0x16a411a80750d6e 0x12401f81648093 0xec30c850500ea 0xac01480110ae6) (w 0x1b5c10a403b802a 0x10a400d84c70dce 0x2da4492882f0eee 0x16a401d84a711d6)) (q (w 0x5403a8573046a 0xa400885050056 0x6e3f789fd000a 0x1a1c05384290085) (w 0x3ac07882150da6 0x1c5437186bf02ba 0x1ef409386890e26 0x19ec0f480690f9e))) (q (q (w 0x142d4823500ea 0xec56187fa8077 0x139406487eb00fe 0x18642d482350b12) (w 0x5401580110ae6 0x1fcc27280830052 0x1fbc4fe87ef0036 0x6c26988a88037)) (q (w 0x1408b802b02b2 0x1adc2f4886a8053 0xed409781650faa 0x28c42be84de8077) (w 0x16d408b8321099e 0x32dc3de84bd000a 0xc9c1f183b506a2 0x18ec3ff812f02b2))))) (q (q (q (q (w 0x2b6c3fc80290fe6 0xfe00a802b0036 0x18bc27b860108a9 0x28418684bd011a) (w 0xe440fa8a570372 0x15401f87eb0cf6 0x2b6c3fc8bd50b6a 0x88400a802b0036)) (q (w 0x1408b80290fe6 0x2e841b0895c807f 0x32dc67287bd14ea 0x191c32d83b50cfe) (w 0x7741f18117025e 0x1d417184f50f9e 0x1fe469880050ff6 0x24d45a8404395b6))) (q (q (w 0x172c38b8819065a 0x302439987410e72 0x12ac145829d081a 0x1f3c00b87bd0142) (w 0x4bc03a874d18ce 0x7245e687fb0b62 0x1fac0fa83910372 0x1fcc08b82210086)) (q (w 0x44323803f0052 0xac00d8adb0ff2 0x1fe46988005002a 0x54015801b15b6) (w 0xa6282806e802f 0x2c1448a6f009d 0x115427c8195032e 0x20fc01885b500aa)))) (q (q (q (w 0x2722018c00517aa 0x64c197800b0866 0x18bc1fb8a6f06be 0x4bc01884b10c02) (w 0x1fcc2ba867b00aa 0x1d343e7883f0052 0x16d401d87eb17aa 0x2b6c3fc80170f8a)) (q (w 0xac00a80750036 0x1435b881d0022 0x12f42bc8a528063 0x4bc0188b0b0f7a) (w 0x20fc01487f30cf6 0x1fac5ea874d0f9e 0x5c3e285b50076 0x1d400d8adb0ff2))) (q (q (w 0x14008802b002a 0xc40098c1a8063 0xec3f5874d108e 0x16d401487f300ea) (w 0x2b6c3fc80170f8a 0x44015801b002a 0xc61e08b168053 0x2b6c3fc80291a61)) (q (w 0xa600a802b0036 0x24a201dc52f0659 0xa2c16d85e51792 0x206444f89350076) (w 0x28fc35b84a1103a 0x319c0f2812f02ca 0x232c20685b100ea 0x2cc3f982210c8e))))))) (q (q (q (q (q (q (w 0x6c01487fb0022 0xc8a01dc02b002a 0x125c2bc803b0af6 0x1fac03a80310f9e) (w 0x1cdc3de812f1272 0x1b8c39e85b10f26 0x2cc3f982210d7a 0x1f1401487fb0022)) (q (w 0xac00a801b002e 0x16c451f84cf000a 0x1d40b280290ff6 0xac00d812f002a) (w 0x12e4688403b8f3e 0x197426c40138026 0xcb41de8bbf0c36 0x16c403a8c6703ca))) (q (q (w 0x74a01fc12f126a 0x125c0688047178e 0x2c40098c51007e 0x1cf43c987370f7a) (w 0x1af440e88190dc6 0x464294800b0d6e 0x211c01d80e9020e 0xc43e780b30fe6)) (q (w 0x1fec49c85b100ea 0x1f1400a80110052 0xac00d812f002e 0x2ec00a4013800a) (w 0x4c3ff802b0036 0x5a414b8d688027 0x14123833904ea 0x35a41778272802b)))) (q (q (q (w 0x5b42cf83c91a8e 0x94a00bc005048e 0xd843ff833b0156 0x18fc32287ef0b86) (w 0x1f9c04387eb10f6 0x1fca00dc0050026 0x1e243e7801b050a 0x1ffc2e183610676)) (q (w 0x19143f780870fd6 0x4c3f3887b0c7e 0x111a00dc0050f82 0x1fec135808b052e) (w 0x5c2ce85a70fd6 0xd840058425002a 0x5b401c81630fde 0x1fe42cf83390c8a))) (q (q (w 0x6c00987e70c86 0x4c5234015800a 0x24c17c822e802f 0xe144a980911892) (w 0x1f1408e81d9022e 0x2e440884030bd2 0x16a432d851b17da 0x204c3e7855109a6)) (q (w 0x1f9c32187f9084a 0x5403a80170026 0x2d92014c0050036 0xa601487ff0026) (w 0x129c00c8ac91291 0xa43fd82e3069a 0x361c2a6801f089a 0x542d480750022))))) (q (q (q (q (w 0x1fe400b84250036 0x6600987e70c86 0x140ee898104dd 0x8846248c510fa6) (w 0x190c3fc8117070a 0x6c00b801500ea 0x643f980130fce 0x65c22a4029800a)) (q (w 0xb840118c7a8057 0xa9c01540238b52 0xae62881e7039e 0x1e9c283845d0c99) (w 0x1ae42938523095e 0xc60b288111292 0xae624802b0511 0x2c406b8af50111))) (q (q (w 0xc1419180210546 0x88450e802b0446 0x6c0ac80130fce 0x8600281e7097a) (w 0x11d403284111215 0x227439e869309ae 0x1af41d78a3b1032 0x1cd45fa8bc30d6e)) (q (w 0x4b401080e902ce 0x1ef4018811d0246 0xa43e283770046 0x442b987f70f9e) (w 0x6c00a85a900ea 0x190c3fc8017084a 0x643f980130fce 0x4c3f38c9d0c2e)))) (q (q (q (w 0x80409489288033 0x45c01483230f9e 0x274c54583610f8a 0x1fec171809f0e4e) (w 0x1d400885730032 0x190c3fc80150b52 0x6c00b80130fce 0x1b44054019800a)) (q (w 0x361c00f805f1206 0x1d4282851b0c72 0x1f3a00fc4250b52 0x1419b85750fee) (w 0x745268aac8043 0x286c0a684591596 0x1b7c39c87cf1216 0x319c0be85230a56))) (q (q (w 0x1fcc01087fb17ee 0x1d40088573003e 0x109400d80150b52 0x1f1432187f9002e) (w 0x1fac19b8163141e 0x1400987e70032 0x4600987e7193a 0x1cb43b980411759)) (q (w 0x5600283208027 0xc9200bc005066d 0x1408b4019800a 0x7600281188037) (w 0xe6a00fc0050725 0x1443d4021800a 0xa6002890e8047 0x11fa015c0051199)))))) (q (q (q (q (q (w 0x142364031800a 0xee00289e88073 0x36a001c0050005 0x1412d403f800a) (w 0x11e00287a88087 0x223a024c0051111 0x145a5404b800a 0x13e002810a809b)) (q (w 0x178a028c0051875 0x144644055800a 0x17e002811280b3 0x2212031c0051105) (w 0x144eb4065800a 0x1ae002830e80d3 0x2262036c0051451 0x1419d4071800a))) (q (q (w 0x1e6002839080e7 0x21a03ec0050ae9 0x141a3407f800a 0x21600283428107) (w 0xce2043c0050439 0x142e14089800a 0x23600282168117 0x1fba002c005034d)) (q (w 0x2743e0409195b6 0x27c204ac7ef0127 0x18400140978022 0x3c0b081a301ba) (w 0x1adc40086671aea 0x49c2908a770e46 0x1f8a030c7e70f9e 0x1fcc04a8061027e)))) (q (q (q (w 0x1074006803e80c3 0x4ac360845702ce 0x20bc51f8741026a 0x12a451185150a3e) (w 0x10340ec87bd0b4a 0x27540348039055e 0x2422006c011033e 0x1bb449881650002)) (q (w 0x278450389ed0936 0x236414787170d82 0x61da83e906ca 0x1ddc0208a0713d9) (w 0xed41f488d90002 0x155c4c68a108003 0x34340788c2d13da 0x1c5c3b983310082))) (q (q (w 0x1f1400087b70f6a 0x236404b87fb001a 0x61da83e906c2 0x1fd401fc5a113f9) (w 0x32000c0010022 0x46a006c7fd0042 0xcc468680f104b2 0xfc00640698ee6)) (q (w 0x1a3c4f080690f8a 0x1c8c393872b103a 0x1fec1da80970002 0x25402187e70fea) (w 0x63f7801100c2 0x3619880eb00d1 0xe2000c0010fd5 0x1fca01fc0110042))))) (q (q (q (q (w 0x11c00540018002 0x21c00a404780c6 0x19140004015803a 0x91c01580468003) (w 0x312419a801d8482 0x1fba023c089011a 0x202402040018002 0x1a2030cc790872)) (q (w 0x1cac40e868f13c2 0x1c42034c7230e4e 0x104030876f0256 0x1a446c8c7905ae) (w 0x12c5284061876a 0x1fd404980610f8a 0x196c30b86830fce 0x1fcc3f780110002))) (q (q (w 0x63f786450fd6 0x32c063805b1849 0xfb4061816480b7 0x237439186b70ab6) (w 0x19a030c3b514ee 0x62033c55b10aa 0x18c032800b010e 0x36360800c8033)) (q (w 0x1c402583ff0071 0x27d201cc01100f2 0x401c80638022 0x19600f88748073) (w 0x186c3cc800d0f2d 0x19043fc85eb00ca 0x1fc3e08cb5094e 0x1b400889e50ff6)))) (q (q (q (w 0x403187ef0fe6 0x1fd2000c0390f8a 0x20c3e0400d8022 0x113436886aa8073) (w 0x1d6c44382b50476 0x16843a786770952 0x140c470815f084a 0x1f1428d84d309fa)) (q (w 0x1f3c09b87eb076a 0x1f3c09b82a10002 0x401c8071001a 0x32e4015801880cb) (w 0x1ef401e81df19ea 0x1dac2ad819d092e 0x146c011806517b6 0x1f0400880010072))) (q (q (w 0x1fec00686330ffa 0x1945e987ea80cb 0xac02c40658002 0x11cc21b406988ce) (w 0x180c16e859b0f0a 0x2cd443182ab048a 0x12a41b0802b00ce 0xf403d87bd0032)) (q (w 0x1fe41da85b900d2 0x19428d84d30fd6 0x1f0400880010072 0x3431987fb0ffa) (w 0x24d423b87008073 0x1a6c2ad82eb174e 0x18414782b111ba 0x29e45f483b50d76))))))))) (q (q (q (q (q (q (w 0xe4097851b0fd6 0xee40ea40398002 0x11c32187cf0ff2 0x14045874306c2) (w 0x1ff43f587c10fce 0x25c01c80010a36 0x100c1858044800b 0x10942d0800b13e6)) (q (w 0x564276803b0992 0x134c00a80710fea 0x2e0088089011a 0x2a00ec0890039) (w 0x1f3c0ff88e1092e 0x1fac0ac851b008e 0x2e000808900e2 0x1b6c3be80330479))) (q (q (w 0x1684020875702ae 0x13b40af803b084a 0x47424e814d0ed6 0x1fd40ac851b0016) (w 0x1c43e280150fd6 0x1f9c00084d30112 0x1ff43f3893f0022 0x27c400280390ff6)) (q (w 0x75c01f40058022 0x1edc00987b48017 0x1f3c00587c510ca 0x2e000851b0e9a) (w 0xa4114802f00bd 0x2c3f3807300d6 0x1ff43f587c10046 0x1f12005c011000a)))) (q (q (q (w 0xed439186b71af6 0x1ff453b807100de 0xc9c09783510fd6 0x176c052401382b2) (w 0xbe4c882288053 0x8405a80110052 0x29941d78c1e8043 0xac34b82ab11d2)) (q (w 0x3424014c51b06c2 0x44017851b0572 0xdcc34b8a64805f 0x2f7a019c51b05b2) (w 0xe647489e306ca 0xee1db83af0dd9 0xae4014802f0169 0x8628d80210f8a))) (q (q (w 0x261c37682d110cd 0x140c34b84fd06ca 0xcc28d80390a36 0x1f1415c80330076) (w 0x24fc28d80210036 0x1fec3fe87e70002 0x400580130fd6 0x1fea002c097000a)) (q (w 0x143fe801f144e 0x4c2002c01113e2 0x1fac002851b094e 0xaac054400b8002) (w 0x1dac4f386f500a2 0x25f401284a50e46 0x1f1449f851b10ae 0x185c34187fd0096))))) (q (q (q (q (w 0x1fac006865b000a 0x25c000800b0fce 0x146c097847a8017 0x1f3c09489c48027) (w 0x740188c2f01d2 0x7c00c80130fce 0x1400087c10ffa 0x4e005808500fe)) (q (w 0x146c09784a71221 0x1fc3e08013000a 0x1f9a005c0010016 0x14000800b037a) (w 0x63f9801113e2 0x5e40bf808118b5 0x2e33a804a800b 0x1fbc00080370ff9))) (q (q (w 0x4e3fd800d0c66 0x78c27580230009 0x661bb8788800b 0x1344328802d1521) (w 0x4401184eb0cea 0x6c00c87fc8037 0x2c4c00287c50f9e 0x1fc3f580830002)) (q (w 0x2b2002c0130f82 0x134c03180110112 0x11a00cc0010026 0x24c4480401d829a) (w 0x240c68187230d6e 0x14ac09483b9113e 0x1f9c00a801d0f9e 0x12c15587c501c2)))) (q (q (q (w 0x19d400387eb00a2 0x4426980010ffa 0x4c0028019012e 0x1e00b807c800b) (w 0x1f0400bc0d30001 0x18c00880e08033 0x4c3f384d30002 0x54c4e187ea803f)) (q (w 0x64009800d0002 0x1fe467f84ce8043 0x1c9c07487530c86 0x16fa012cb0114b2) (w 0xbe450e8b870c86 0x4400584bd03ce 0x131c1058c208053 0xebc3768c1311f6))) (q (q (w 0x301445a8cec805b 0x240c681802c805f 0xb600685af0026 0x23c6048d6700b5) (w 0x149c5cf84a3081e 0xbc60986a9005a 0x1ef41708025075e 0x2c15587c50052)) (q (w 0x6ec009867500a2 0x401080070fd6 0x1d400685af003e 0x3452880050032) (w 0x1fac03f87c0800b 0x1600287fa800f 0x33345cc8a910cad 0x1ff41f483610022)))))) (q (q (q (q (q (w 0x21dc3f383b50002 0x27f43f383b5000a 0x2e3f78645012e 0x25c00580090001) (w 0x4e06987c08017 0x400584d30159 0x2a00cc0630022 0x5400e87cf1376)) (q (w 0x1f0400480190112 0x5600087fd002e 0x1bd439685c919a9 0x148c3c081d1041e) (w 0x17ac5fb8c81084a 0xb8c2d6898b0fea 0x40028009002a 0x62000c0110016))) (q (q (w 0x27c400087f90c86 0x1652580018022 0x1fcc3e2851d03ed 0x1f3c00d813700e2) (w 0x1f043fd87e70106 0x1ff4006800509a6 0x20c02c40098002 0x1f3c02b87f28017)) (q (w 0x1f9c0118b7d000a 0x1512004c0090f82 0x43ff804d178a 0x16540138c5a802b) (w 0x77c01e821b022a 0x34c16782e70f7a 0x20c011801500e2 0x1e7c32940178022)))) (q (q (q (w 0x6625387270ea6 0xd84015801707de 0x543fd85bd0016 0x20c01180d30fe6) (w 0x162400480950f82 0x30b2004c0110ffa 0x2c1c0c28ba50e46 0x3c001400b8766)) (q (w 0x6145d286b701ba 0xe097851d0016 0x351426384a50181 0x76402a400b98f2) (w 0x3a400c400f8022 0x3c3e2800b0182 0x129c2898c430f7a 0x1f3c02e87fb1136))) (q (q (w 0x10b43f9800314d2 0x4bc07085a1084a 0x1f9c3fe800509a6 0x4400680090ffe) (w 0x327400686330002 0x260008ae90002 0x1c8c3fe8cbf1001 0x1ffc1d981850ec2)) (q (w 0x1d4c5d7400b8002 0x1a4c6c484130ede 0x4cc09c8c791a8a 0x1a52007c4fd0a06) (w 0x156c22684d51752 0x1cac3a987731b12 0x140c27e800f0e4e 0x3e0998139094e))))) (q (q (q (q (w 0x61435b80351ae9 0x1ffa001c51d0006 0x1243fe40158002 0x2400bc7eb10b2) (w 0x443fa86330002 0x2400880428013 0x2944334804a8033 0x1200dc0110fea)) (q (w 0x1f9c3e787c50016 0x1fba002c01b0fe6 0x18f43f987e700a6 0x4004805d0ffa) (w 0x1402e87fd0f7e 0x5431f8011002a 0x1f9c00187ce800b 0x1fcc00880090086))) (q (q (w 0x1740314003800a 0x5431f80150006 0x3140044003800e 0x5400187f30032) (w 0x4c3fd80150c7e 0x1631f80148007 0x243f380910ff1 0xc00a863d0c76)) (q (w 0x16b40044003800a 0x4402740078022 0x1dfc0078a2c8017 0x129c0038c471256) (w 0x1e3e281c10012 0x3423e87cf0016 0x5403b87c10fce 0x2e3fe80030fe6)))) (q (q (w 0x1f9c0218071000d 0x543f987f50ffa 0x240ac83e306a2 0x14001800b0022) (w 0x2b2001c01113e2 0x18f400a40078022 0xc04b87fd000e 0x27c40008017000a)) (w 0x22 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h36 h44 h58 h59 h60 h64 h106 h110 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2740890 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z883,Z1653,Z2838⟩,⟨Z181,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1983,(R Z3313 u124 124)⟩,⟨(R u106 Z489 106),Z1222,Z2343,Z3551⟩,⟨Z618,Z1524,(R (R Z2589 u113 113) u122 122),Z3792⟩⟩,⟨⟨(R u65 Z62 65),Z925,(R u36 Z1770 36),(R Z2884 u64 64)⟩,⟨(R Z296 u69 69),(R u85 Z1109 85),(R u36 Z2023 36),Z3339⟩,⟨Z515,(R (R Z1338 u89 89) u122 122),Z2392,Z3613⟩,⟨Z689,Z1546,(R u36 Z2650 36),Z3866⟩⟩,⟨⟨(R u1 Z103 1),Z967,(R (R u36 Z1839 36) u44 44),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z353,(R u85 Z1166 85),(R Z2059 u100 100),Z3439⟩,⟨Z541,Z1428,Z2418,Z3660⟩,⟨(R Z749 u16 16),Z1572,(R (R Z2698 u100 100) u124 124),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1011 u28 28),(R u37 Z1911 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z434 65),Z1199,(R u123 Z2213 123),Z3510⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1500,Z2467,Z3746⟩,⟨Z809,Z1603,Z2798,Z4049⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z898,Z1657,Z2842⟩,⟨(R Z191 u100 100),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1988 101),Z3318⟩,⟨Z496,Z1226,(R Z2350 u42 42),Z3568⟩,⟨Z625,Z1532,Z2594,Z3821⟩⟩,⟨⟨(R u65 Z68 65),(R Z932 u81 81),(R u36 Z1775 36),Z2907⟩,⟨Z308,Z1128,(R u36 Z2029 36),Z3388⟩,⟨Z519,Z1358,Z2400,Z3617⟩,⟨(R Z694 u16 16),Z1553,(R u36 Z2657 36),Z3875⟩⟩,⟨⟨(R u65 Z117 65),Z972,(R (R u36 Z1844 36) u44 44),(R u58 Z3177 58)⟩,⟨(R Z378 u16 16),(R u85 Z1170 85),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3454⟩,⟨Z546,Z1437,Z2428,Z3666⟩,⟨Z768,Z1582,Z2766,Z3965⟩⟩,⟨⟨Z155,Z1018,(R u101 Z1935 101),Z3292⟩,⟨Z459,Z1203,Z2256,Z3517⟩,⟨Z596,Z1506,(R Z2483 u110 110),Z3756⟩,⟨Z813,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2806,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z906 u17 17),(R u36 Z1725 36),(R Z2855 u117 117)⟩,⟨Z284,(R u21 Z1080 21),(R u101 Z1999 101),Z3323⟩,⟨(R u106 Z500 106),Z1305,Z2382,Z3575⟩,⟨Z648,Z1538,(R (R Z2615 u49 49) u59 59),Z3828⟩⟩,⟨⟨Z87,Z943,Z1809,Z2911⟩,⟨Z331,(R u21 Z1133 21),Z2045,Z3412⟩,⟨Z525,(R (R Z1366 u28 28) u59 59),Z2409,Z3632⟩,⟨Z718,Z1558,(R u36 Z2666 36),Z3883⟩⟩,⟨⟨(R u65 Z128 65),(R Z984 u81 81),(R u101 Z1891 101),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨Z401,Z1187,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3467⟩,⟨Z555,(R Z1445 u124 124),Z2435,Z3689⟩,⟨Z774,Z1587,(R Z2778 u53 53),Z3980⟩⟩,⟨⟨(R u36 Z159 36),Z1035,(R Z1957 u110 110),Z3299⟩,⟨Z470,Z1214,(R u37 Z2278 37),Z3524⟩,⟨Z605,Z1513,(R Z2487 u110 110),Z3761⟩,⟨Z817,Z1633,Z2814,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z921,(R u106 Z1756 106),Z2869⟩,⟨Z288,(R u85 Z1105 85),(R u36 Z2016 36),Z3330⟩,⟨(R u106 Z505 106),Z1328,Z2387,Z3591⟩,⟨(R Z665 u69 69),Z1542,(R (R Z2620 u49 49) u59 59),Z3832⟩⟩,⟨⟨(R u1 Z91 1),Z954,(R (R Z1814 u97 97) u100 100),(R (R u58 (R Z2972 u42 42) 58) u60 60)⟩,⟨Z343,(R u21 Z1144 21),Z2052,Z3433⟩,⟨Z532,Z1422,Z2414,Z3652⟩,⟨(R Z723 u110 110),Z1563,Z2680,Z3896⟩⟩,⟨⟨Z141,Z990,(R u37 Z1906 37),(R (R Z3210 u110 110) u122 122)⟩,⟨Z406,Z1193,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3500⟩,⟨Z565,(R u85 Z1475 85),(R (R Z2459 u16 16) u64 64),Z3722⟩,⟨Z805,Z1595,Z2793,Z4034⟩⟩,⟨⟨Z173,Z1039,(R u37 Z1969 37),Z3306⟩,⟨(R Z481 u42 42),Z1218,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3545⟩,⟨Z614,Z1517,Z2580,Z3784⟩,⟨Z821,Z1646,Z2826,(R (R Z4151 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z894,Z1654,Z2839⟩,⟨Z184,(R u85 Z1060 85),(R u101 Z1985 101),(R Z3315 u124 124)⟩,⟨Z491,Z1223,Z2344,Z3563⟩,⟨Z619,Z1527,(R (R Z2591 u113 113) u122 122),Z3800⟩⟩,⟨⟨(R u65 Z64 65),Z927,(R u36 Z1771 36),(R Z2885 u64 64)⟩,⟨(R Z298 u69 69),(R u85 Z1110 85),(R u36 Z2024 36),Z3341⟩,⟨Z516,(R (R Z1339 u89 89) u122 122),Z2394,Z3614⟩,⟨Z690,Z1547,Z2651,Z3868⟩⟩,⟨⟨Z113,Z968,(R (R u36 Z1840 36) u44 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z372,(R u85 Z1167 85),(R Z2060 u100 100),Z3447⟩,⟨Z543,Z1431,Z2421,Z3661⟩,⟨Z761,Z1573,(R (R Z2699 u100 100) u124 124),Z3940⟩⟩,⟨⟨(R u36 Z151 36),(R Z1013 u28 28),(R u37 Z1913 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z437 65),Z1200,(R Z2218 u105 105),Z3512⟩,⟨(R (R Z589 u28 28) u44 44),Z1501,Z2478,Z3747⟩,⟨Z810,Z1606,(R Z2802 u117 117),Z4050⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z899,Z1658,Z2849⟩,⟨Z247,Z1076,(R u101 Z1995 101),Z3319⟩,⟨Z497,Z1227,(R Z2352 u42 42),Z3569⟩,⟨(R Z644 u5 5),Z1533,Z2600,Z3823⟩⟩,⟨⟨(R u65 Z69 65),(R Z934 u81 81),Z1782,Z2908⟩,⟨Z309,Z1129,(R u36 Z2030 36),Z3390⟩,⟨Z520,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2401,Z3618⟩,⟨(R Z697 u16 16),Z1554,(R u36 Z2659 36),Z3879⟩⟩,⟨⟨(R u65 Z118 65),Z979,(R u37 Z1875 37),Z3178⟩,⟨(R Z379 u16 16),(R u85 Z1171 85),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3456⟩,⟨Z547,(R Z1442 u124 124),Z2429,Z3668⟩,⟨Z771,Z1583,Z2767,Z3966⟩⟩,⟨⟨(R u36 Z156 36),Z1028,(R u101 Z1937 101),Z3293⟩,⟨Z460,Z1205,(R u106 Z2262 106),Z3519⟩,⟨Z600,Z1507,(R Z2484 u110 110),Z3758⟩,⟨Z814,(R (R Z1630 u16 16) u64 64),Z2811,(R (R Z4076 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z907 u17 17),(R u36 Z1728 36),(R Z2856 u117 117)⟩,⟨Z285,(R u21 Z1085 21),(R u101 Z2000 101),Z3325⟩,⟨(R u106 Z501 106),(R (R Z1309 u25 25) u28 28),Z2383,Z3577⟩,⟨Z656,Z1539,(R (R Z2616 u49 49) u59 59),Z3829⟩⟩,⟨⟨Z88,Z944,Z1810,(R u58 (R u57 Z2951 57) 58)⟩,⟨Z332,(R u21 Z1141 21),Z2046,Z3417⟩,⟨Z528,(R (R Z1367 u25 25) u59 59),Z2411,Z3635⟩,⟨(R Z719 u110 110),Z1559,(R Z2669 u60 60),Z3884⟩⟩,⟨⟨(R u65 Z129 65),(R Z985 u81 81),(R u101 Z1895 101),(R (R Z3206 u122 122) u125 125)⟩,⟨Z403,Z1189,Z2170,Z3488⟩,⟨Z556,Z1447,Z2437,Z3716⟩,⟨Z775,Z1588,Z2790,Z4027⟩⟩,⟨⟨(R u36 Z160 36),Z1036,Z1958,Z3300⟩,⟨Z471,Z1215,(R u37 Z2285 37),Z3525⟩,⟨Z611,Z1514,Z2541,Z3762⟩,⟨Z818,Z1635,Z2815,(R (R Z4138 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z922,(R u106 Z1758 106),(R Z2880 u64 64)⟩,⟨Z289,(R u85 Z1106 85),(R u36 Z2017 36),Z3333⟩,⟨Z506,Z1331,Z2388,Z3593⟩,⟨(R Z669 u69 69),Z1543,(R Z2643 u113 113),Z3848⟩⟩,⟨⟨(R u1 Z92 1),Z956,(R (R Z1815 u97 97) u100 100),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z344,Z1154,Z2053,Z3434⟩,⟨Z534,Z1423,Z2415,Z3654⟩,⟨Z724,Z1565,Z2686,Z3897⟩⟩,⟨⟨Z146,Z995,(R u37 Z1907 37),Z3211⟩,⟨(R u1 Z408 1),Z1195,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3505⟩,⟨Z567,(R u85 Z1481 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3724⟩,⟨Z806,Z1596,Z2794,Z4035⟩⟩,⟨⟨Z175,Z1040,(R u37 Z1970 37),Z3310⟩,⟨(R Z484 u42 42),Z1219,Z2332,Z3546⟩,⟨Z615,Z1518,Z2583,Z3787⟩,⟨Z822,Z1648,(R Z2829 u53 53),(R (R Z4162 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z896,Z1655,Z2840⟩,⟨(R Z189 u100 100),(R u85 Z1062 85),(R u101 Z1986 101),(R Z3316 u124 124)⟩,⟨(R u106 Z492 106),Z1224,Z2345,Z3564⟩,⟨Z621,Z1529,(R (R Z2592 u113 113) u122 122),Z3816⟩⟩,⟨⟨(R u65 Z65 65),Z929,(R u36 Z1773 36),Z2902⟩,⟨Z300,(R u85 Z1111 85),Z2025,Z3347⟩,⟨Z517,(R Z1340 u122 122),Z2395,Z3615⟩,⟨(R Z692 u16 16),Z1548,(R u36 Z2653 36),Z3873⟩⟩,⟨⟨(R u65 Z115 65),Z969,(R (R u36 Z1842 36) u44 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨(R Z375 u16 16),(R u85 Z1168 85),(R Z2062 u100 100),Z3451⟩,⟨Z544,Z1432,Z2424,Z3663⟩,⟨Z762,Z1579,Z2753,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z152,(R Z1014 u28 28),(R u101 Z1932 101),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z443 65),Z1201,(R u106 Z2250 106),Z3514⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1503,Z2479,Z3749⟩,⟨Z811,(R (R Z1627 u16 16) u28 28),(R Z2803 u117 117),Z4055⟩⟩⟩,⟨⟨⟨Z35,Z900,Z1712,Z2851⟩,⟨Z258,(R u21 Z1077 21),(R u101 Z1997 101),Z3321⟩,⟨(R u106 Z498 106),Z1228,(R Z2354 u42 42),Z3570⟩,⟨Z645,Z1536,Z2604,Z3825⟩⟩,⟨⟨(R u65 Z70 65),Z936,Z1785,Z2909⟩,⟨(R Z323 u5 5),(R u21 Z1130 21),Z2031,Z3395⟩,⟨Z521,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2404,Z3619⟩,⟨Z698,Z1556,Z2660,Z3880⟩⟩,⟨⟨(R u65 Z125 65),Z981,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3182 u61 61) u64 64)⟩,⟨Z382,Z1180,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3458⟩,⟨Z550,(R Z1443 u124 124),Z2430,Z3670⟩,⟨Z772,Z1584,Z2768,Z3971⟩⟩,⟨⟨(R u36 Z157 36),Z1029,(R u101 Z1938 101),Z3294⟩,⟨Z462,Z1206,(R (R Z2274 u100 100) u124 124),Z3521⟩,⟨Z602,Z1511,(R Z2485 u110 110),Z3759⟩,⟨Z815,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2812,Z4078⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z908 u17 17),(R (R Z1737 u33 33) u42 42),(R Z2858 u117 117)⟩,⟨Z286,Z1102,Z2009,Z3327⟩,⟨(R u106 Z503 106),Z1325,Z2385,Z3578⟩,⟨Z657,Z1540,(R (R Z2618 u49 49) u59 59),Z3830⟩⟩,⟨⟨(R u1 Z89 1),Z945,(R (R Z1812 u97 97) u100 100),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z334,(R u21 Z1142 21),Z2047,Z3427⟩,⟨Z530,(R Z1388 u89 89),Z2412,Z3639⟩,⟨(R Z720 u110 110),Z1560,Z2674,Z3885⟩⟩,⟨⟨(R u65 Z130 65),(R Z988 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z404,Z1190,Z2188,Z3491⟩,⟨Z557,(R u21 Z1461 21),(R (R Z2456 u44 44) u64 64),Z3719⟩,⟨Z776,Z1589,Z2791,Z4030⟩⟩,⟨⟨(R u36 Z161 36),Z1037,(R u37 Z1959 37),Z3304⟩,⟨Z473,Z1216,(R (R Z2299 u41 41) u61 61),Z3528⟩,⟨Z612,Z1515,Z2560,Z3763⟩,⟨Z819,Z1639,Z2823,(R (R Z4145 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z923,(R (R Z1761 u97 97) u100 100),(R Z2881 u64 64)⟩,⟨Z293,(R u85 Z1107 85),Z2019,Z3335⟩,⟨Z512,(R (R Z1336 u89 89) u122 122),Z2389,Z3602⟩,⟨(R Z670 u69 69),Z1544,Z2647,Z3854⟩⟩,⟨⟨(R u1 Z101 1),(R Z957 u17 17),(R u36 Z1825 36),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z346,(R u85 Z1157 85),Z2057,Z3436⟩,⟨Z538,Z1425,Z2416,Z3656⟩,⟨(R Z746 u16 16),Z1566,(R (R Z2694 u100 100) u124 124),(R (R Z3915 u60 60) u124 124)⟩⟩,⟨⟨(R u36 Z148 36),Z1008,(R u37 Z1908 37),Z3231⟩,⟨(R u1 Z411 1),Z1196,(R (R Z2195 u44 44) u59 59),Z3506⟩,⟨(R (R Z586 u16 16) u28 28),(R u85 Z1487 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3733⟩,⟨Z807,Z1599,Z2796,Z4041⟩⟩,⟨⟨Z178,Z1041,(R u37 Z1971 37),(R Z3311 u124 124)⟩,⟨Z486,Z1220,Z2333,Z3547⟩,⟨Z616,Z1519,Z2586,Z3789⟩,⟨Z823,Z1650,(R Z2830 u53 53),(R (R Z4165 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z897,Z1656,Z2841⟩,⟨(R Z190 u100 100),(R u85 Z1066 85),(R u101 Z1987 101),Z3317⟩,⟨(R u106 Z495 106),Z1225,Z2349,Z3566⟩,⟨Z622,Z1530,(R Z2593 u122 122),Z3820⟩⟩,⟨⟨(R u65 Z67 65),(R Z930 u81 81),(R u36 Z1774 36),Z2903⟩,⟨Z305,(R u85 Z1112 85),(R u36 Z2028 36),Z3384⟩,⟨Z518,Z1341,Z2399,Z3616⟩,⟨(R Z693 u16 16),Z1550,Z2654,Z3874⟩⟩,⟨⟨(R u65 Z116 65),Z970,(R (R u36 Z1843 36) u44 44),Z3158⟩,⟨(R Z377 u16 16),(R u85 Z1169 85),(R Z2063 u100 100),Z3452⟩,⟨Z545,Z1434,Z2426,Z3665⟩,⟨Z764,Z1580,Z2765,Z3964⟩⟩,⟨⟨(R u36 Z154 36),(R Z1015 u28 28),(R u101 Z1934 101),(R Z3261 u125 125)⟩,⟨(R (R Z455 u89 89) u105 105),Z1202,(R u106 Z2253 106),Z3515⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1504,(R Z2482 u110 110),Z3752⟩,⟨Z812,(R (R Z1628 u28 28) u64 64),(R Z2804 u117 117),(R (R Z4062 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z903,(R u36 Z1724 36),Z2852⟩,⟨Z262,(R u21 Z1078 21),(R u101 Z1998 101),Z3322⟩,⟨Z499,Z1288,(R Z2355 u42 42),Z3572⟩,⟨Z647,Z1537,Z2613,Z3826⟩⟩,⟨⟨(R u65 Z71 65),Z941,(R Z1791 u33 33),Z2910⟩,⟨(R Z326 u5 5),(R u21 Z1131 21),Z2035,Z3399⟩,⟨Z522,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2406,Z3620⟩,⟨Z709,Z1557,(R u36 Z2663 36),Z3881⟩⟩,⟨⟨(R u65 Z127 65),(R Z983 u81 81),(R u101 Z1889 101),Z3199⟩,⟨Z400,Z1182,(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3465⟩,⟨Z551,(R Z1444 u124 124),Z2434,Z3680⟩,⟨Z773,Z1585,(R Z2776 u53 53),(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨Z158,Z1030,(R u101 Z1941 101),Z3298⟩,⟨Z465,Z1213,Z2276,Z3522⟩,⟨Z603,Z1512,Z2486,Z3760⟩,⟨Z816,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2813,(R (R Z4130 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z920,(R u106 Z1755 106),Z2859⟩,⟨Z287,(R u85 Z1104 85),Z2011,Z3328⟩,⟨(R u106 Z504 106),Z1326,Z2386,Z3579⟩,⟨Z660,Z1541,(R Z2619 u59 59),Z3831⟩⟩,⟨⟨(R u1 Z90 1),Z946,(R (R Z1813 u97 97) u100 100),(R u58 (R u57 Z2955 57) 58)⟩,⟨Z335,(R u21 Z1143 21),Z2051,Z3432⟩,⟨Z531,Z1421,Z2413,Z3645⟩,⟨(R Z721 u110 110),Z1562,Z2677,Z3886⟩⟩,⟨⟨Z139,Z989,Z1905,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨Z405,Z1191,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3495⟩,⟨Z560,(R (R Z1470 u25 25) u61 61),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3721⟩,⟨Z804,Z1591,Z2792,(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z172,Z1038,(R u37 Z1961 37),Z3305⟩,⟨Z476,Z1217,(R u101 Z2317 101),Z3540⟩,⟨Z613,Z1516,Z2579,Z3764⟩,⟨Z820,Z1643,Z2824,Z4150⟩⟩⟩,⟨⟨⟨Z61,Z924,Z1765,(R Z2883 u64 64)⟩,⟨(R Z294 u69 69),(R u85 Z1108 85),(R u36 Z2022 36),Z3337⟩,⟨Z513,(R (R Z1337 u89 89) u122 122),Z2390,Z3610⟩,⟨Z671,Z1545,Z2648,Z3861⟩⟩,⟨⟨(R u1 Z102 1),(R Z959 u17 17),(R u36 Z1837 36),(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z352 u69 69),(R u85 Z1159 85),(R Z2058 u100 100),Z3437⟩,⟨Z539,Z1426,Z2417,Z3658⟩,⟨(R Z747 u16 16),Z1571,(R (R Z2697 u100 100) u124 124),Z3932⟩⟩,⟨⟨Z149,(R Z1010 u28 28),(R u37 Z1910 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z417 1),Z1197,(R (R Z2196 u41 41) u59 59),Z3508⟩,⟨(R (R Z587 u16 16) u44 44),(R (R Z1496 u89 89) u125 125),Z2466,Z3742⟩,⟨Z808,Z1601,Z2797,(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨Z179,(R u21 Z1044 21),(R u37 Z1972 37),(R Z3312 u124 124)⟩,⟨Z488,Z1221,Z2339,Z3550⟩,⟨Z617,Z1520,(R (R Z2588 u113 113) u122 122),Z3791⟩,⟨Z826,Z1651,(R Z2832 u53 53),(R (R Z4166 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
