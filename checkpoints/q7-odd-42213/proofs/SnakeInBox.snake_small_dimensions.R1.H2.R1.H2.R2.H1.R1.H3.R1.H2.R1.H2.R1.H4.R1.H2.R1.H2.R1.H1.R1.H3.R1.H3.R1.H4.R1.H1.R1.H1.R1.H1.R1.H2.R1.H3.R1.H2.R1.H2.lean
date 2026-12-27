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
private def s2696278 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913186902) (lf 57349) (lf 57349)) (lf 10920940892388331913224) (lf 5302181903) (lf 3457321)) (node (lf 9887797121270329483268) (lf 91882494582086001678942224) (lf 69825498701911) (lf 3441009)) (node (lf 84023517546408279781031942) (lf 106115557138605) (lf 132506789404901) (lf 123155772080156)) (node (lf 8191210140627843072142) (lf 581699) (lf 1761463) (lf 11275165736))) (node (node (node (lf 2483200005) (lf 15772467302) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 6510223437) (lf 3326271)) (node (lf 1187857) (lf 132503030800529) (lf 123710025097375) (lf 3473791)) (node (lf 1253401) (lf 35738356211743) (lf 139104396091597) (lf 117658348077086)) (node (lf 123708011454621) (lf 118211393151111) (lf 141304359002353) (lf 2064564))) (node (node (lf 2617434119) (lf 12684992653) (lf 14564237461) (lf 3162443)) (node (lf 1220629) (lf 170427993604118) (lf 1013431976446263456) (lf 131951059927056)) (node (lf 7969822190145161576584) (lf 106115691307167) (lf 132507192058031) (lf 12886237248)) (node (lf 125906229469349) (lf 876621) (lf 3252619) (lf 117660629778496))) (node (node (lf 13745036271621) (lf 16040583343) (lf 999917878962077846) (lf 3375457)) (node (lf 12147990677) (lf 1531963) (lf 1612349146718330950) (lf 126454038577176)) (node (lf 88521223397525) (lf 106115691421857) (lf 13577312604388730732592) (lf 1925283)) (node (lf 88859811120685952352403462) (lf 6241755205) (lf 3293463) (lf 15436636262)))) (node (node (node (node (lf 1335429) (lf 15033262176) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 14966989007) (lf 3244331)) (node (lf 918828891648401540) (lf 132503030849705) (lf 69825364451415) (lf 3252619)) (node (lf 87421443301511) (lf 139101174472877) (lf 131957033582820) (lf 15771861020)) (node (lf 106113677910173) (lf 1459208065340948484) (lf 17181941996) (lf 139649252048936))) (node (node (node (lf 10000343173) (lf 16107044971) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 6510223377) (lf 3506497)) (node (lf 6493974569610265067656) (lf 8855301943827497320592) (lf 122609976598687) (lf 85771570872336)) (node (lf 153933305790472) (lf 69823216705591) (lf 8855504637150434525356) (lf 10604077086)) (node (lf 123708011454609) (lf 1035945575395639430) (lf 141304358772929) (lf 13087719478))) (node (node (lf 10134560903) (lf 3288719399) (lf 1605780) (lf 3293515)) (node (lf 86321931657363) (lf 106115288719541) (lf 1153045214162190496) (lf 86871619387416)) (node (lf 120407194837147) (lf 140200551866527) (lf 140203773452463) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1794253) (lf 3326211) (lf 12885778496))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 123159866687640) (lf 3359079)) (node (lf 17044108140563) (lf 12685107355) (lf 1071984270166769830) (lf 16912678936)) (node (lf 846764701413228692) (lf 141300197728433) (lf 132507057660081) (lf 2064547)) (node (lf 100616656707719) (lf 15906513101) (lf 3522841) (lf 16107044931)))) (node (node (node (node (lf 1597575) (lf 139653010145376) (lf 1597575) (lf 1597575)) (lf 385069) (lf 13893165199) (lf 3178801)) (node (lf 87420906365063) (lf 106114751766697) (lf 105784551419033653416149022) (lf 3473785)) (node (lf 118207768879239) (lf 139100905971869) (lf 893035) (lf 10603487262)) (node (lf 123705863954585) (lf 1630279) (lf 140754468831420) (lf 1597620))) (node (node (node (lf 11074183301) (lf 17046683755) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 123709085573265) (lf 3227973)) (node (lf 7674638256168252850312) (lf 103366442524820) (lf 1843297) (lf 12080775184)) (node (lf 119307817394327) (lf 69823216607263) (lf 62129856897103) (lf 139648580960286)) (node (lf 319523) (lf 7047094281) (lf 141303419248833) (lf 126456051843126))) (node (node (lf 13355835527) (lf 7449468967) (lf 188022797295686) (lf 3424599)) (node (lf 10537312403) (lf 106115288719513) (lf 129757943210180) (lf 12080840728)) (node (lf 981886983952629915) (lf 7084410014100092207262) (lf 9372022478413690945710) (lf 15033720928)) (node (lf 30239724216359) (lf 1925327) (lf 3514795) (lf 139650862661696))) (node (node (lf 84122371432583) (lf 62125695672361) (lf 14899962010) (lf 3539303)) (node (lf 30238650343447) (lf 35738221912093) (lf 62129454243881) (lf 10940022812)) (node (lf 88521357615255) (lf 7121298999747529801888) (lf 8892402629997261095088) (lf 100066832859176)) (node (lf 127005875298439) (lf 15906480269) (lf 3178789) (lf 17046683715)))) (node (node (node (node (lf 872488965) (lf 16107995248) (lf 872488965) (lf 872488965)) (lf 1925293) (lf 1712209) (lf 3473719)) (node (lf 113810124972175) (lf 132504104607917) (lf 123710025195679) (lf 3219847)) (node (lf 118208171532423) (lf 1564735) (lf 1941613) (lf 100066161770526)) (node (lf 88521223381137) (lf 5839052807) (lf 210015244632126) (lf 15436513382))) (node (node (node (lf 1105927) (lf 17047715966) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 132506252353681) (lf 3375433)) (node (lf 1812127763) (lf 1499191) (lf 193520556818512) (lf 117657408552976)) (node (lf 119309428007049) (lf 140200686117051) (lf 69826438291503) (lf 1474723)) (node (lf 1315075282931302404) (lf 1477237857751449608) (lf 3162371) (lf 16912924726))) (node (node (lf 1122313) (lf 16040468655) (lf 122610110881943) (lf 3277149)) (node (lf 99516071190661) (lf 101716973658265) (lf 1062977070777794724) (lf 13087473688)) (node (lf 51131384569869) (lf 175926223028284) (lf 62129722499121) (lf 15436374118)) (node (lf 56628540203047) (lf 1679437) (lf 3522833) (lf 15033983072))) (node (node (lf 92918464454789) (lf 62126769446953) (lf 1826911) (lf 3244399)) (node (lf 47832447000599) (lf 139101174472891) (lf 925801) (lf 105563585773596)) (node (lf 122608365592731) (lf 9445602264933327044768) (lf 2089175) (lf 117659019165736)) (node (lf 26940786663433) (lf 6376005711) (lf 3309863) (lf 126458199326806))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 7449862223) (lf 3522857)) (node (lf 86321394720901) (lf 91882494649641645491191824) (lf 53332690001951) (lf 3457393)) (node (lf 87421443301523) (lf 106115557138589) (lf 128108608659625) (lf 15302098972)) (node (lf 8191210140077751713934) (lf 1614019) (lf 139653413519542) (lf 15771959336))) (node (node (node (lf 4630683653) (lf 131956831289446) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 7583965261) (lf 3350935)) (node (lf 10035389090457605750792) (lf 132504104607889) (lf 140202833862815) (lf 3506559)) (node (lf 13745439023113) (lf 69823350956087) (lf 139104396091565) (lf 123155906297886)) (node (lf 106113677861009) (lf 1035945575865442498) (lf 141304359002337) (lf 17047126142))) (node (node (lf 4764917767) (lf 15906349229) (lf 1769668) (lf 3195211)) (node (lf 15944596496403) (lf 1396149973036613654) (lf 1153045214564909216) (lf 16912613392)) (node (lf 10404369013426501148690) (lf 140200686117039) (lf 140203907735759) (lf 548899)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 3260675) (lf 123158187999296))) (node (node (lf 22541666164741) (lf 16040452239) (lf 15101272279) (lf 3440993)) (node (lf 12147925125) (lf 4228358203) (lf 1612349146718330918) (lf 10201423896)) (node (lf 103914386186381) (lf 141300197744825) (lf 132507192107217) (lf 16107044899)) (node (lf 100617059377319) (lf 7315497029) (lf 3375385) (lf 1925187)))) (node (node (node (node (lf 1597573) (lf 15772418144) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 16040730831) (lf 3260715)) (node (lf 918828892453732493) (lf 106114751783057) (lf 52232909938719) (lf 3375481)) (node (lf 100615985504407) (lf 139101174472861) (lf 128108541542568) (lf 131951865233436)) (node (lf 123705863954589) (lf 15369609413) (lf 140754468831420) (lf 12215287862))) (node (node (node (lf 11074084997) (lf 16108052592) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 7583965201) (lf 3522881)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 140202699579551) (lf 9663963152)) (node (lf 153933305774088) (lf 69823216705567) (lf 9298240007368015970476) (lf 15771877406)) (node (lf 7084274890716363292816) (lf 7047094343) (lf 141304224686305) (lf 117659958689846))) (node (node (lf 11208302727) (lf 4228259887) (lf 14497120404) (lf 3342667)) (node (lf 99516071190675) (lf 101717107974313) (lf 130307766132933) (lf 10200834072)) (node (lf 102814874558611) (lf 105015642808479) (lf 131407143362735) (lf 14362001443)) (node (lf 8412490009117514285188) (lf 1925325) (lf 3350935) (lf 15772155968))) (node (node (lf 1677860873) (lf 62125695688745) (lf 1794139) (lf 3424615)) (node (lf 30238247673875) (lf 12819325083) (lf 1908841) (lf 139648178307096)) (node (lf 846764701413179532) (lf 141300197728417) (lf 141303419314353) (lf 17046683683)) (node (lf 127004935774343) (lf 14027432077) (lf 3293467) (lf 16107724912)))) (node (node (node (node (lf 1335443) (lf 15436906598) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 16040845519) (lf 3211569)) (node (lf 96216999387271) (lf 97318390276241) (lf 105785658223678075989245982) (lf 3506553)) (node (lf 100615985488019) (lf 139100905906333) (lf 909419) (lf 10940039198)) (node (lf 106113677910161) (lf 5839118407) (lf 2089087) (lf 14362771542))) (node (node (node (lf 13221666949) (lf 17047576702) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 132505178595473) (lf 3293509)) (node (lf 1204243) (lf 101167217803412) (lf 53332690051153) (lf 105562780467216)) (node (lf 119309428007063) (lf 96114251522628260181950494) (lf 62129856897071) (lf 11274616867)) (node (lf 1351843) (lf 1477237857751449668) (lf 1157564759124345056) (lf 12214689846))) (node (node (lf 11208417415) (lf 7449600047) (lf 188022797295638) (lf 3473751)) (node (lf 12147925139) (lf 101717107875993) (lf 129757943210148) (lf 100065759117336)) (node (lf 981886983818403986) (lf 9371810785588751548590) (lf 1974385) (lf 1867811)) (node (lf 56628003282983) (lf 1794243) (lf 3547567) (lf 14362001475))) (node (node (lf 92918464454791) (lf 35737416605713) (lf 53332555816989) (lf 3309933)) (node (lf 47830836387863) (lf 1423171021246398492) (lf 860263) (lf 92369446043676)) (node (lf 105014166282383) (lf 9445602264933595545776) (lf 9445818464106941382832) (lf 105564391079976)) (node (lf 6715398561535624495238) (lf 1062963875027648652) (lf 3309861) (lf 17047249022)))) (node (node (node (node (lf 1409359877) (lf 2064612) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 6510223439) (lf 3506487)) (node (lf 96217938911367) (lf 132503030833297) (lf 123710025162959) (lf 3359103)) (node (lf 118209782210711) (lf 35738356244535) (lf 1639370194860736556) (lf 105563719991326)) (node (lf 106113677893785) (lf 6912794631) (lf 210015244501054) (lf 1474667))) (node (node (lf 1543577607) (lf 12684992677) (lf 1080987069898670284) (lf 3424585)) (node (lf 10134659219) (lf 34638307581975) (lf 193520556802128) (lf 123154966773776)) (node (lf 6789122479188201341064) (lf 106115691372719) (lf 110620845065368920025317422) (lf 12214255651)) (node (lf 99517413531813) (lf 1477237857751433224) (lf 3187075) (lf 139650191573046))) (node (node (lf 22541666164743) (lf 11745419407) (lf 14564384967) (lf 3211615)) (node (lf 10268876933) (lf 106115288604825) (lf 1892455) (lf 117657945423896)) (node (lf 10478020865789331144716) (lf 175926223028272) (lf 13577312605488510992464) (lf 876579)) (node (lf 56628540137479) (lf 5436448837) (lf 3227925) (lf 1867843))) (node (node (lf 92919001325701) (lf 62125695639569) (lf 53332690034775) (lf 3285391)) (node (lf 47832446984211) (lf 103916399665309) (lf 7584161833) (lf 10469531676)) (node (lf 7010483411371519295630) (lf 9445602263833815416992) (lf 2089143) (lf 123156577386536)) (node (lf 10920940892388331929636) (lf 7449747535) (lf 3326247) (lf 14362173526))))) (node (node (node (node (node (lf 1106053) (lf 15302656096) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 100949364644900102929432590) (lf 3162411)) (node (lf 95118293082253) (lf 106114751783081) (lf 69825498701903) (lf 3482023)) (node (lf 100615582834835) (lf 139101174472885) (lf 132506789404841) (lf 126454307012636)) (node (lf 88521357631641) (lf 1630403) (lf 3080296) (lf 131952670539816))) (node (node (node (lf 4630814725) (lf 16913317990) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 62128917192781) (lf 3375425)) (node (lf 10035389090457605734408) (lf 7084346957107568115856) (lf 122610245099679) (lf 3539327)) (node (lf 153933305790484) (lf 69823350956079) (lf 139104127590605) (lf 15302115358)) (node (lf 123705863905425) (lf 963883583311200390) (lf 141304359002305) (lf 105565330604086))) (node (node (lf 4765048839) (lf 15906218125) (lf 1769620) (lf 3244363)) (node (lf 15944596496389) (lf 12282290327) (lf 1153045214564843680) (lf 139647641436176)) (node (lf 87421711769747) (lf 140200686117023) (lf 140203907735727) (lf 1597475)) (node (lf 125906229502117) (lf 1695949) (lf 3293443) (lf 15302393920))) (node (node (lf 1677795333) (lf 8781505959783715618958) (lf 14564384921) (lf 3490145)) (node (lf 6641530511650192507012) (lf 4228341787) (lf 1612345848116068390) (lf 15771828248)) (node (lf 6936696433977169445004) (lf 141300197744817) (lf 141303419347177) (lf 16107462768)) (node (lf 96218610196615) (lf 7315628109) (lf 3424537) (lf 1597547)))) (node (node (node (node (lf 1204359) (lf 131956428636256) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 14966972615) (lf 3309867)) (node (lf 918828892453707908) (lf 132504104607919) (lf 69825364418639) (lf 3424633)) (node (lf 118208171548823) (lf 103915996946589) (lf 131957033582760) (lf 16912711708)) (node (lf 88521357598865) (lf 15369543813) (lf 17181941948) (lf 12886376512))) (node (node (node (lf 11074117765) (lf 2064491) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 62128917192721) (lf 3547567)) (node (lf 7674638247921714299016) (lf 103916265447573) (lf 140202699514015) (lf 10939924496)) (node (lf 84122774184073) (lf 69823216672815) (lf 1957999) (lf 131951999451166)) (node (lf 1335331) (lf 5436399625) (lf 141304224686273) (lf 123157516910646))) (node (node (lf 13355786375) (lf 7449485359) (lf 1761367) (lf 3359055)) (node (lf 10268876947) (lf 101717107974297) (lf 128108474179749) (lf 10939990040)) (node (lf 120407194820755) (lf 140200551833759) (lf 140203773255855) (lf 14362632278)) (node (lf 8412526040113556504708) (lf 1695939) (lf 3449251) (lf 131954281152576))) (node (node (lf 2751602697) (lf 62126769446959) (lf 6376104027) (lf 3457383)) (node (lf 47830433718291) (lf 1548349) (lf 7584161895) (lf 86871887822876)) (node (lf 10551960965571011592206) (lf 141300197695665) (lf 9445818464107210014928) (lf 17046986878)) (node (lf 100617059360903) (lf 15906480325) (lf 3522845) (lf 2064451)))) (node (node (node (node (lf 1597587) (lf 1867883) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 16040714383) (lf 3359031)) (node (lf 113809185431687) (lf 132503030833321) (lf 123710025195735) (lf 3539321)) (node (lf 118208171532435) (lf 7084401006900703232156) (lf 1941739) (lf 92369580261406)) (node (lf 123705863954577) (lf 6912860231) (lf 69826438225983) (lf 15033860192))) (node (node (node (lf 13221798021) (lf 16913399920) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 132506252353741) (lf 3342661)) (node (lf 1543675923) (lf 103366241058964) (lf 1585320401457348688) (lf 9664225296)) (node (lf 119307817394313) (lf 106115691405495) (lf 69826572574799) (lf 11275624488)) (node (lf 1368227) (lf 1477224662940811272) (lf 1157564758318907584) (lf 15772074038))) (node (node (lf 13355901063) (lf 11879702695) (lf 188022327394326) (lf 3490135)) (node (lf 99516339658901) (lf 106115288703145) (lf 127558718357668) (lf 105563317338136)) (node (lf 1286173) (lf 1581121) (lf 62129856913489) (lf 1867939)) (node (lf 56628540153895) (lf 1925339) (lf 3383707) (lf 14362894422))) (node (node (lf 92919001325703) (lf 62126769446957) (lf 53332555702301) (lf 3342701)) (node (lf 30238247673863) (lf 106115557187765) (lf 7047274537) (lf 12080873500)) (node (lf 105014032031887) (lf 9445602264933595545760) (lf 9445818463007429755056) (lf 11274838056)) (node (lf 8486285992611741450374) (lf 1695823) (lf 3211559) (lf 123159664394326)))) (node (node (node (node (lf 2483101701) (lf 17047519358) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 7583965263) (lf 3522871)) (node (lf 113810124955783) (lf 106114751733905) (lf 123710025162911) (lf 3383707)) (node (lf 6715326495144419672198) (lf 69823350956091) (lf 139104396091621) (lf 10603749406)) (node (lf 123705863938201) (lf 56630687883271) (lf 1720444884026638398) (lf 1925300))) (node (node (lf 2617319431) (lf 11611185293) (lf 1008921229322190992) (lf 3457353)) (node (lf 10403094675) (lf 170428463505446) (lf 141302345441489) (lf 15302000656)) (node (lf 7969822190145161576596) (lf 106115691372703) (lf 110621361578709332567638062) (lf 12215148598)) (node (lf 125905692598437) (lf 647245) (lf 3195139) (lf 12885450816))) (node (node (lf 1677795335) (lf 16040452263) (lf 119311441649815) (lf 3293535)) (node (lf 12147957909) (lf 864792845495992488) (lf 61029942616103) (lf 123155503644696)) (node (lf 10478164998020038606868) (lf 175926223011888) (lf 13577312605488510992432) (lf 1925155)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 3277077) (lf 1867971))) (node (node (lf 92919001391241) (lf 62126769446929) (lf 69825498701915) (lf 3309935)) (node (lf 47832447049751) (lf 139100906021045) (lf 7584161833) (lf 13087506460)) (node (lf 8191075032088930599054) (lf 1597507) (lf 1892567) (lf 15302197288)) (node (lf 10920940888539839889416) (lf 6375989319) (lf 3375401) (lf 15772336214))))) (node (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 14027448519) (lf 3195179)) (node (lf 112710479126669) (lf 97318524493969) (lf 69825498701855) (lf 3539313)) (node (lf 118207768879251) (lf 106115557073053) (lf 132506789388457) (lf 10469859356)) (node (lf 88521357631633) (lf 1613893) (lf 141304224653501) (lf 16912810024))) (node (node (node (lf 9463472261) (lf 139653412798566) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 7584096337) (lf 3440961)) (node (lf 114910844559501) (lf 8855301943827497320616) (lf 140202699612319) (lf 83572547584016)) (node (lf 1261021641035644936) (lf 69823350956063) (lf 139104127590573) (lf 126454441230366)) (node (lf 123708011454617) (lf 1035941177349128326) (lf 141304358904001) (lf 12214362166))) (node (node (lf 9597689991) (lf 1433647) (lf 14497120404) (lf 3260747)) (node (lf 1243008891726479364) (lf 855785096552431766) (lf 9445746397715736690848) (lf 85772107743256)) (node (lf 102815008792731) (lf 105015911309471) (lf 132507191861423) (lf 1335363)) (node (lf 125906229436549) (lf 1679555) (lf 3318163) (lf 126456722931776))) (node (node (lf 2751537157) (lf 1450033) (lf 15101272217) (lf 3514795)) (node (lf 1237015) (lf 12819341499) (lf 13208364209916567142438) (lf 131951596797976)) (node (lf 720662262378037388) (lf 106115557105825) (lf 141303419347121) (lf 2064419)) (node (lf 127005338443943) (lf 14027432133) (lf 3490073) (lf 1925315)))) (node (node (node (node (lf 1335431) (lf 16913268832) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 16040714439) (lf 3326251)) (node (lf 1171471) (lf 132503030849681) (lf 69825364418591) (lf 3449251)) (node (lf 100615582834823) (lf 139100905971885) (lf 1925227) (lf 139648446742556)) (node (lf 106113677910169) (lf 1026932878448541828) (lf 16980476092) (lf 1474627))) (node (node (node (lf 13221601413) (lf 2064619) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 132506252353743) (lf 3178821)) (node (lf 7674638256168252850316) (lf 103366442524836) (lf 9371954918371161194702) (lf 92368640737296)) (node (lf 101715094462613) (lf 69823216672799) (lf 69826572574823) (lf 16912728094)) (node (lf 303139) (lf 7047012361) (lf 141304224555201) (lf 15302311990))) (node (node (lf 11208351879) (lf 4228243495) (lf 52232641372183) (lf 3359063)) (node (lf 99516339626131) (lf 106115288719529) (lf 130307497435301) (lf 92369177608216)) (node (lf 837756402579759250) (lf 140200551768223) (lf 8855513644349823500462) (lf 15033172003)) (node (lf 1368103) (lf 1794255) (lf 3482023) (lf 16913006656))) (node (node (lf 2751668233) (lf 35737416605737) (lf 14967070875) (lf 3506535)) (node (lf 17044108140551) (lf 35738222026781) (lf 7584161895) (lf 10469269532)) (node (lf 10551960982613777399830) (lf 141300197695649) (lf 9445818464107210014896) (lf 12080971816)) (node (lf 127005338427527) (lf 13758931085) (lf 3522847) (lf 2064579)))) (node (node (node (node (lf 873787397950718084) (lf 1925348) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 8781650092566125265038) (lf 3424567)) (node (lf 96217938927759) (lf 106114751766673) (lf 140202833862875) (lf 3187075)) (node (lf 100615985488007) (lf 9298023808194401632412) (lf 1958123) (lf 12080889886)) (node (lf 123708011454623) (lf 6912925767) (lf 210015244632158) (lf 1867956))) (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 132505178579089) (lf 3342663)) (node (lf 1812111379) (lf 846777897163456660) (lf 193520556818524) (lf 13087408144)) (node (lf 119309428072601) (lf 106115691405471) (lf 69826572574767) (lf 1474595)) (node (lf 1351717) (lf 1477237857080344584) (lf 1157563658807279808) (lf 131953610063926))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 1540282755446259734) (lf 3539287)) (node (lf 10537345173) (lf 106115288703129) (lf 129757741613220) (lf 10201096216)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 62129856716849) (lf 15435874339)) (node (lf 56627600613383) (lf 1053962173398220994) (lf 3178765) (lf 15033172035))) (node (node (lf 84122371432581) (lf 35737416572945) (lf 1567303803656044572) (lf 3211631)) (node (lf 47830433718279) (lf 106115557187741) (lf 7047274537) (lf 100066027552796)) (node (lf 122606218076303) (lf 9445602264933595480224) (lf 2089191) (lf 13087604776)) (node (lf 1384489) (lf 5436465223) (lf 3227943) (lf 15302574166)))) (node (node (node (node (lf 4630585349) (lf 15435915366) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 62128917192783) (lf 3277117)) (node (lf 927837190414786694) (lf 132504104607913) (lf 140202833862863) (lf 3441023)) (node (lf 7896026205551422750854) (lf 35738356211759) (lf 132507057823917) (lf 13087522846)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 1153061708313116862) (lf 16107602032))) (node (node (lf 4764803079) (lf 15906218149) (lf 1080978823360118928) (lf 3490121)) (node (lf 84672462880915) (lf 170428463505430) (lf 1153045214564909264) (lf 15771762704)) (node (lf 7969822186296669536392) (lf 140200686117047) (lf 110621361574202983892762670) (lf 12885426211)) (node (lf 99517145063557) (lf 630851) (lf 3227907) (lf 13087801408))) (node (node (lf 2751537159) (lf 12819226767) (lf 14564384919) (lf 3318163)) (node (lf 10537312389) (lf 864792845495894168) (lf 61029808136231) (lf 15302066200)) (node (lf 10478164998020038606860) (lf 106115691421873) (lf 13577312605488242360368) (lf 1335403)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 3277079) (lf 15435874371))) (node (node (lf 756683911430455428) (lf 91880723694654925561987088) (lf 53332690001999) (lf 3342703)) (node (lf 47832446984199) (lf 139100906021021) (lf 860201) (lf 117658213859356)) (node (lf 8191210140627843104918) (lf 565315) (lf 1892535) (lf 126455112319016)) (node (lf 10920940892388331929608) (lf 7449731143) (lf 3424553) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114241dc32106b1 0xbb42c7483d872e 0x2106197859a907f 0xce619c83430449) (w 0x115a421c5a90991 0xb5c15848458906 0x1a7432748478606 0x1392425c6391093)) (q (w 0x173e32985cf0cda 0xe5c27b81d508ae 0x213e34e8614909b 0x494428c2bf0bc6) (w 0x2156243884090a7 0x2b242bc52f0b31 0x2561eb808d012a 0x2b62cf857b06a1))) (q (q (w 0x111428e8033071d 0x53a1a8c5890886 0x178a0b0c161017a 0x4a442cc4531092) (w 0x173434f859a90b7 0x3f415f45cd8ca2 0x217e34e869a90bb 0x21860818109002d)) (q (w 0x2112431c5cd08a5 0x14743cb484581e6 0x219e3cf88658f42 0x203c3e781970e5d) (w 0x21ae0c8814090d3 0x21b616c82d70ee5 0xcde19b83410449 0x1112437c5a50b19)))) (q (q (q (w 0x14742c4487181ba 0x1f3c3e687c510e7 0x21de34c864290eb 0x1bac43cc30510dd) (w 0x1a74330487b8dd2 0x161234dc4b90d36 0x1e8a26ec59909ba 0x13b42af487d8af2)) (q (w 0x1dcc16987a490ff 0xb4416d87709103 0x199c33248819102 0x220e2bd87a48ccb) (w 0x174435148858fa2 0x1b3c16a86d48d47 0x205c112488790da 0x22260d981bb0382))) (q (q (w 0x1632445c3230b35 0x213c312488d8b46 0x22460c2817a911f 0x892449c0dd0de9) (w 0x6140be48958522 0x226628c858e912f 0x164244dc0dd0f15 0x171c2f0489d8a3a)) (q (w 0x1e3416d876e8b8f 0x3743d145e190da 0x227e06e879e90db 0xf0c306865f0c91) (w 0x34c15848a18426 0x100620084509147 0x1632452c1bb056d 0xd141bc48a7860a))))) (q (q (q (q (w 0x172c30748a9831e 0x7a4163460f8426 0x1632456c33d1157 0x35c44948af8622) (w 0x1dbc169878a9127 0xb6416687709163 0x8d411248b19162 0x22d60a280169167)) (q (w 0x38445bc3110561 0x22ee0f182c69173 0x1e3245ec1c10569 0x82a45fc795034e) (w 0x1a32460c1b3036a 0x230e313868d8d1e 0x15b2462c69d0cd1 0x183410948c78a3a))) (q (q (w 0x175432784528c1b 0x5a465c6611193 0x44408387130e3e 0x2184390410d821a) (w 0x436086874d0faa 0xb0238fc88f06b1 0xaf230ac5d50c2a 0x18941ac48618646)) (q (w 0xc8c38f82bc911f 0x233623784ae8e3f 0x10360c0817b081a 0x186c2e8865508a1) (w 0x17461918481057a 0x1a7c328c68f0ca1 0xd6a468c451119f 0x193c22848d3864e)))) (q (q (q (w 0x18ea46ac5d50c9f 0xee4331863b8d1e 0x1a3c30b48d78972 0x166c15e86178d3e) (w 0x182434485be91b3 0x120432748db8006 0x237618782248c9f 0x23722ffc68f0bfd)) (q (w 0x120422848dd85fa 0x23860a4847091bf 0x892471c32306b5 0xd4a17fc2ff0626) (w 0xc4e0c0817d05d6 0x13422e4c5cb0b91 0x199c32a45cb870e 0x239e06782b091cb))) (q (q (w 0x23a6243832f11b1 0x1bea475c4270975 0x18fa476c6b5030e 0x174c2f4463f8cce) (w 0xde418383368bd3 0x12e2477c18906f6 0x16fc00148f1885a 0x51c0bf45bf8b82)) (q (w 0x23ce03481288b83 0x180a47ac60f0cfd 0x174c30e46038ba6 0x18760f382248ba7) (w 0x23de21384fd0771 0x236c10948f980de 0x23ee21383b291b7 0xeda304c6090425)))))) (q (q (q (q (q (w 0x19141e148fd80de 0x23fe17a82248c8b 0xbee18682fb0449 0xac2186c6850d05) (w 0x1a1431e46838476 0x1bc03586ae8c7b 0x240e29384d29203 0xa482c0f10585)) (q (w 0x24122dcc5bb0b72 0x1a1430045bb865e 0x195435185968c03 0x1a8e07a81288cab) (w 0x1792482c19306e1 0x3e43db45e58d1e 0x24260798718920f 0x94c29d831d11e9))) (q (q (w 0x4aa47ac5970b36 0x304222490b80ca 0x19842ea864e921b 0xe3426a45d58972) (w 0x243e03781288c9f 0x5a2488c0f10c29 0x20c45a4913828a 0x22d6220816b02d2)) (q (w 0x1e2248ac38d0895 0x2fa48bc7790902 0x1c2a48cc0d1028a 0x1dc055491b84f2) (w 0x247e34e85fc923b 0x196a490c07d0161 0x124c32dc3c310ee 0x2476041891c90ef)))) (q (q (q (w 0xd7212dc25b013d 0xc0447f492384ee 0x2486150892091ff 0x1302492c3870895) (w 0x14642ae4927880e 0x123c193859a9253 0x24b603781fe9257 0x123c22b492f89fa)) (q (w 0x8e42c54931872e 0x24ce04b80b08473 0x1a7a49ac52f0b2d 0x118c223468f8d1e) (w 0xc1441788fe926f 0xbdc18382249273 0x85c0e582ae85ef 0xc1e42583b6842f))) (q (q (w 0xde2425c48f1081 0x14b4273493b851a 0x24fe06e82b2927b 0x19b2335c68f0cd5) (w 0x1274263466d8d0a 0x19a648f8668898f 0x1a2a342c0dd0561 0x247e229868f9092)) (q (w 0x25060d384670279 0x111a459c2571165 0xe1c1dd444781ba 0x251621583ba9287) (w 0xeea2e4c5c90005 0x13ec40c494780da 0x20dc13d86c49293 0x253604b81809297))))) (q (q (q (q (w 0xaca18bc21d062d 0x1a0c159494f838e 0x1c002811e8d07 0x2546297855c823f) (w 0x254e13c82770d81 0x1392315c62d0c55 0x233c2294955872e 0x20d24abc48f1256)) (q (w 0xde24acc6c304f6 0x1a9a4adc197066e 0xbe4112495d8856 0x123c38b495f8612) (w 0x258e19e82c692c3 0x16222f7c62d0bdd 0x230c1ad44cb8996 0x259e233887092cb))) (q (q (w 0x1ee24b4c5150b11 0xdea4b5c72f01fa 0xac24b6c3010532 0x8f40e5496f860a) (w 0x13c12d4971805a 0x25c60d9897084b7 0x153a2a8c5170aa1 0xe141d1454f8a2e)) (q (w 0xe9e1c283a68747 0xe3a1d2c3850749 0x6d40f9438f8706 0x7d60da81f483e7) (w 0x14a21d4c3850751 0x145429545298a2a 0x72e0d981ca8a57 0x7320e4c1b30391)))) (q (q (q (w 0x119422341cd8366 0x22ce0d988b2888f 0x146a423c0d5108d 0x6c40ee451b8a22) (w 0x7860d881e083bb 0xe220efc1b103bd 0xe041cf438986fe 0x14f6289853c873f)) (q (w 0x14ea29fc5130a7d 0x6bc0dc453b8a26 0x22b608b88ac8373 0x24c20ccc1991239) (w 0xc3c11c491d81e6 0x85e11082168473 0x10021a8c3d306a1 0xe0c45a4401891a))) (q (q (w 0x2560088094916b 0xa2e2c5c50005 0x170c00145bd8b7a 0x170e30282128007) (w 0x84a302c6070425 0x19041e142138c16 0x182e32183c28c0f 0xf0a320c6470785)) (q (w 0x192c1e146438c92 0x1a7432684048787 0x179e33385e6880b 0x17622f6c62d0bd9) (w 0x1a5c2e145d98c5a 0x181e34b86068b87 0x18122dec6990b79 0x1a6430546058d32))))))) (q (q (q (q (q (q (w 0x176e34485da8c17 0x18c22fbc6890bed 0x19ec001462d8d12 0x84e33d82128007) (w 0x17aa318c67b0c81 0x197c31945eb8cbe 0x190632f865c8c67 0x190a2e2c65f0b89)) (q (w 0x188c31046438cbe 0x17ee31185fa8c43 0x5a311c7e7002d 0xe0c00b43cd879a) (w 0x191e3a280168707 0x5a324c7e5002d 0xe1400b437d86fa 0xf1e1e38016870b))) (q (q (w 0x5a1e9c3d3002d 0x1f7400b464b8eee 0x19763df80168c9b 0x5a32fc7ef002d) (w 0x1fac00b46678fe6 0x1a263ea80168cf7 0x5a34bc7a9002d 0x1b6400b46998fc2)) (q (w 0x1b663ec80168d3b 0x5a3a2c791002d 0x1bf400b46b78d6e 0x5600a83d6802f) (w 0xf5a37ec74907ad 0x441eb400b8016 0xf5e3b086fc8023 0x191a311c7610c45)))) (q (q (q (w 0x1d7c3244647835a 0xdf63a3837c8c93 0x192a37ec2cf1159 0x1d54326464b8e6a) (w 0x19763a0865c8c9b 0x199a32fc7690cbd 0x1d9433d46678eda 0x1a263a686888cf7)) (q (w 0x1a6234bc73d0d2d 0x1b3434e46998eb2 0x1b663a886d88d3b 0x1ada3a2c7390e89) (w 0x1bc400b46ad8d5a 0xd461e48350802f 0x25235bc1871169 0xac0e54095800a))) (q (q (w 0x2172015c2b30d06 0x174c15f47498642 0xcbc42586a50ec3 0x704159477781fa) (w 0x125c24f80108f23 0x1efe121858c8f53 0x230c1ac47d58a52 0x1f761cb87988fb3)) (q (w 0x1f863cf852f0f31 0x1f9619383210f75 0x16223f3c1bf0565 0x10bc25f47d58faa) (w 0x1fbe1c384488fd7 0x2a23f9c2ed06b9 0xaba425c25704be 0x85e10b80318062))))) (q (q (q (q (w 0xdd411c8257044a 0xeea11cc96f06f6 0x75c46d48ad884e 0xc1411c41d383a6) (w 0x85e10b82b08473 0x22d614b828b0449 0x138a46dc0eb0b7d 0x166a498c52f03aa)) (q (w 0x10941e1497388fa 0x25c415a4975883e 0x314095497182d6 0x226644c856092ef) (w 0x15724bcc27906b9 0x7ea4bdc5110a26 0x1af24bec1b1035e 0x177a4bfc7250326))) (q (q (w 0x146a2efc1010006 0xafa339c6430ce6 0x1804348498181d6 0x261623e84b69307) (w 0x261e3dd83450e31 0x261c19e833f0e61 0x261e16482ae867f 0x187a4c4c1b70569)) (q (w 0x602109c2f30426 0xc2ee42f38122 0x177623989848007 0x1be230fc3ef0119) (w 0x16043d24985830e 0x26362c087ba9317 0x138a4c2c9850d65 0x160437b498f8a5e)))) (q (q (q (w 0x264e01a838e9323 0x264a4cac5b50b19 0x754272499387da 0x26660708444932f) (w 0x13824cdc0c30b89 0x5432e499d8a5e 0x199a4cfc00b0022 0x2686419800b0022)) (q (w 0xbca4d1c2c906e1 0x21405442f38232 0x16043d749a58122 0x268e19e89a2934f) (w 0x156a195c32b0b35 0x236a4d4c5110a26 0x30422448db81ea 0xeec09583871357))) (q (q (w 0x1a542f4806f084e 0x13ec2c286930c7e 0x26be07882be935b 0x4a24d8c57d0f8d) (w 0x217c2cd49b383f2 0xfbc017838e936b 0xfbe070816b0892 0x26de125824d0b31)) (q (w 0x26e6125824d0b39 0xa0e14185c30c21 0xac24ddc3290579 0x7e416049bd8592) (w 0x26fe2f485d30252 0x31a4e0c31b0c19 0x100c27040038006 0xc0c38649c387fa)))))) (q (q (q (q (q (w 0xc144de49c5860a 0x27262f48694938f 0x12ae41c84ab0e5d 0x19124e5c06f03f9) (w 0xc142c549cd8836 0xb2418282ae939f 0x1e942d687b693a3 0x30c23b49d38f72)) (q (w 0x191431885bf0cb2 0x1fa42d687bc93ab 0x144c2cb49d78fda 0x276e18e859a93b3) (w 0x27762d085a50f99 0x27743e885ad106d 0x1f3c2d3883893bf 0x16124efc9df106a))) (q (q (w 0x278609489c99392 0x180630086910b09 0x1bc1dc49e383fa 0x12e41fd859693cb) (w 0x2d400149e7890a 0x27ae01a838293d3 0x19324f6c4290775 0x61c1f749ef81a6)) (q (w 0x27041ac49f18622 0x4ac06281570b8a 0x1c944f8870300de 0x243c07880eb01ea) (w 0x1af434a862b0bd2 0x9dc134826f0b0a 0x55e3ed8753102a 0xc144e0c5ad0b19)))) (q (q (q (w 0x55e4d381570f8a 0x206a02dc05b0d45 0x55e4d6881902ae 0x754351c02103f9) (w 0x15f403188130256 0x27ce2be881293e3 0x1f6c3a989f10b91 0xf0a4f8c0eb00b6)) (q (w 0x15e440e847d0842 0xfe43ed881513e2 0x199425b84bb137e 0x1a5434985e90c06) (w 0x19324dfc9a70b0a 0x27c600580150022 0x197a0abc157137d 0x272409249bf81c6))) (q (q (w 0x27de31f869293eb 0x27e618287691271 0x27aa4fdc0e10891 0x230c2c249eb8366) (w 0x16124fec35d1187 0x1f2c4cf49ff8d2a 0x2806242859a933f 0xc3c501c5230b15)) (q (w 0x26421980ae940b 0x28262d0858c940f 0x15e440e8323134d 0x161434a862b06b6) (w 0x14ea0abc1570f8a 0x270440c4a0b8cfe 0x26b40ab881b060a 0x55c27a89f282af))))) (q (q (q (q (w 0x9a4137860c82af 0x38418882b4935b 0x2c00886889383 0x1fda4f9c7fd002a) (w 0x26d4312415782ae 0x283e4ed88a0941b 0x17962f2862706b1 0xafa508c85f1115)) (q (w 0x3844de4a13909e 0x19a40fe4a158606 0x285e0ea81fc8cd3 0xdda334c66909c9) (w 0x24442f14a198326 0x215630b88549223 0x20e250dc0d30889 0x280a50ec72f090e))) (q (q (w 0xeda501c22511ba 0xc443844a1f870e 0x288e19182be9443 0x190a338c5d30ce1) (w 0x1912512c48508fa 0xaf2513c48508fa 0x544d04a298ba6 0xa3411249a19066)) (q (w 0x6cc15742998532 0x28b614c83729457 0x28be37883031455 0xd6a509c3231425) (w 0x28c61918a130c4a 0xac2506ca0d06b5 0x14842c440318062 0xa3c04b80ae9467)))) (q (q (q (w 0x28b610b8a2c946b 0x12e24f6c06b13d9 0x1eba51bc3b307fa 0x28da51cc77d0596) (w 0x1740944a378836 0x28f62fb81de9477 0x28fe0788321057d 0x12e2520c3ed071d)) (q (w 0x16410449c39386 0xfec1fb84e09487 0xdfc1d943fb9386 0x9c05749c38702) (w 0x19943494a458162 0x292621484b8948f 0x232525c0ff03bd 0x9e05780b1004e))) (q (q (w 0x1622526c0e7058d 0x11e42284a4f8b56 0x294e28c84d894a3 0x1dfa46bc39711ad) (w 0x291c25c4a558afe 0x2966216856094af 0x1c40c681090281 0x25b419c837494b7)) (q (w 0x297e279877e94bb 0x298601a84cd0395 0xacc531c6830395 0x299e293858e94cb) (w 0x147e28f81c509a5 0x21ba534c4f90f09 0x3dc2e44a6b8616 0x29b61e1845301da)))))))) (q (q (q (q (q (q (q (w 0x14d41c984010809 0x22d41b844019092 0x118c22244058326 0x2516035894494df) (w 0x1662538c84908a9 0x6c415e4a738cd6 0x29de07c845494eb 0xed453cc06b0d69)) (q (w 0xdfc1c084190872 0x29e653c8128876b 0x111253dc3230fe1 0x1ef253ec4430066) (w 0xc8c2e64a7f94f6 0x6442614a818902 0x29dc3b086569507 0x15142cf476181f2))) (q (q (w 0x167c1318180950b 0xe0427c88fa950f 0x23ee349863f06fe 0x23ec544c4f90b09) (w 0x168453d835891f7 0x29ee2c7858905da 0x1f7a545c51d0fb5 0xaf43e984dd0afa)) (q (w 0x217c346832311be 0x189c3f8884f1092 0x162453d85a10c4a 0x23ec3f48a8b0702) (w 0x1a3e347858489bb 0x2a2e27c8a7b94ee 0x2a362d584390989 0xada547c8fb0fd1)))) (q (q (q (w 0x1e42548c2d90382 0x12042e64a9385b2 0x249a54ac38111be 0x27dc1db49278936) (w 0x2a66438878e952f 0x127c2cf4a9b88ce 0xe0427f83b6953b 0xc2c2c64a9f86fe)) (q (w 0x70416a82b69543 0x2a7c4fb85849547 0x167a54fc06f09fe 0x29da552c543095a) (w 0x162a553c68b1092 0x2a2a554c5270612 0x29cc2704a8b8702 0x15f43ef84ed0a5e))) (q (q (w 0x29ce1c08a8b0fa6 0x4ea545c51d09a5 0x15c2555c18d00fa 0x9dc1ad4aad8a82) (w 0x26be19789ae955f 0x29da558c32310ad 0xd6a337c66f11ca 0x11e425f4ab38642)) (q (w 0x1ac0944ab58832 0x29e60ca8a78956f 0x222a55cc3231529 0xb6c1064abb8902) (w 0x23ec4eb4abd80ea 0x2afe06b844491f7 0x2afa54cc4651531 0xcdc1b84ac188ca))))) (q (q (q (q (w 0x2b1616b896e9587 0x1d82563c68b0b09 0x16bc2d18a7f0702 0x16bc0d384c28ec3) (w 0x270c27c87e894ff 0x13124e1c419076a 0x1d8453c87f10946 0xafc3f6871d0646)) (q (w 0x17a42e980f9147e 0x270c1c08a770cae 0x1f4c53b86530c7a 0x195e3d3838108c6) (w 0x229a3b0c29f0ae9 0x1fb43c789c38b5e 0x1b5a32bc6570f7a 0x1e4232bc65708ce))) (q (q (w 0x2b2616c8a7981ba 0x1fb4565c5ab10e5 0x9142954acd8fb6 0x195e32b84448a57) (w 0x15e43f8832314e5 0x6a414e837a94e7 0x1ef418285af05aa 0x1f4c03586b514e6)) (q (w 0x212431f8a77076e 0x16143ba868b0d26 0x37436b87ed153e 0x195c27c837f0702) (w 0x6a63d38acd0fd2 0x11c21bfc32306ad 0x102c2cf4657892e 0x6a43c74a738812)))) (q (q (q (w 0x2b361f384428353 0x157a567c0f91445 0x23142724ad184f2 0x2b56191859895a7) (w 0x20f256bc0e7057d 0x2a7c3ba4ad98902 0x13ac2c24adb8a0e 0x1dd40e084d295bb)) (q (w 0x1f6c28e8adb153e 0x1f5c547878f0fda 0x120c25b4a8f8352 0x66c06a816895bf) (w 0x1f5c26e87a68337 0x1fb443c87bd0352 0x23ec1ba44dd8f1e 0xb5c182871d031e))) (q (q (w 0x2a543de8319065e 0x1e3c26e87f11572 0x1fb454786d70f4e 0x11120d4c1a90fae) (w 0x1b5a26ec0dd08ca 0x6a43e98a8f1532 0x1fc23d3c5810353 0x1ef60d484810af6)) (q (w 0x227247dc57f0fbd 0x16842c44a8f8b56 0x114254cc51d152b 0x1a3e1c0868f0f7a) (w 0x23ea3dec5a30b11 0x1f4a55cc1a909e6 0x15ec3f888df0b02 0x1a2c4248a9b0fae)))))) (q (q (q (q (q (w 0x2a6e0d483810b0a 0x2a6a570c0dd138d 0x32c1594a9b9572 0xe044ce4ab98382) (w 0x7862fb81e0933b 0xed42d58adb118d 0x12044ce87d70fd2 0x1384296857b0fe2)) (q (w 0x2124462863f08a2 0x13cc2c2868b0d26 0x1b5c1c087ed0fb6 0xed60d487d31536) (w 0x23ea463c2cb0561 0xed63d381a9076a 0x1b5a3d3c2cb0f21 0xaba4ceca9b153e))) (q (q (w 0xa1444a4a9f8382 0x79c144820c850b 0x13a42be83a4912b 0xf9423683c295b7) (w 0x2b9601a81c895c7 0x1be2573c4d10476 0xbfc2c74ae98622 0x4400a869c95d7)) (q (w 0x892576c6e50016 0xd2c1a388dd14ce 0xbae175815294cf 0x2bbe27984f91045) (w 0x2bc642780f9057d 0x90c579c2e70449 0x5f257ac58d0b12 0x10542a742eb85d6)))) (q (q (q (w 0x1204229441584c6 0x1aac03e87328a9f 0x24aa57bc27d04f2 0x17940924af990be) (w 0x25560d889548bcb 0x1d8c4c7c98f0ead 0x6bc0d889ca95f7 0x140c2838afa9397)) (q (w 0x13ac0d889cb0e66 0x1a2c46286950c06 0x2bee07187e69397 0x274457ec1c10ea5) (w 0x141c3a94aff8ece 0x81403986aa9603 0x27f40f2826704fa 0x34c17688dd0c8e))) (q (q (w 0x1d4c0e087a7055e 0x13ac3ae81ad15f6 0x2bfc39f82cb0ece 0x112257fcb010ec6) (w 0x37449f868314c2 0x2bfe36582cd15fe 0x1dac2c289cb0ea5 0x272e2758aff0af6)) (q (w 0x1d4a57fc27b12f9 0x3643234b018f4e 0xa41054b038196 0x2bf41054029837e) (w 0xb1401486470092 0xa616589cb0176 0x1d740d688dd0ecd 0x81a0dfc2cb055e))))) (q (q (q (q (w 0x6fc0f182c704ae 0xa601482cb1396 0xa20dfc0f312ad 0x2bea014cb0115fa) (w 0x23144aa42c58596 0xe4402b46478d16 0x272e27f873292af 0x25543ab40298052)) (q (w 0x23142c0857f0e96 0xa601485850d16 0x25ba57dc4e30ead 0x9e44be4afd81ba) (w 0x15f43ab4b0189f6 0x2a2a582c73309ea 0x2c1e27587530382 0x2184584c5790ed5))) (q (q (w 0x19b42714b0b8362 0x2c1c3b146198c32 0x213c5634b0d89f2 0x6c4588c861161f) (w 0x1d8c39f876b09f2 0x1cec2d585af0b46 0x3e43a54b138052 0x2c2e0d88b0b0582)) (q (w 0x16144e5cb0d1395 0x2c56427868b161b 0x259c3658b0b9616 0x229a58bc0290e76) (w 0x2c4e58b873f1626 0xb0258bc31914e9 0x7144814b1981f2 0x2c760c783749637)))) (q (q (q (w 0x1a41338a190d55 0x1a5430181fd12fa 0x2c140d781b10b0a 0x1cfc18282d50e66) (w 0xa439d83190646 0x29d20d7c74b0d96 0xa439d81af162a 0x6bc4748710835f)) (q (w 0x1d3c014873b0362 0x6be3a58b091626 0x6bc07c8b150581 0x6c4014873b0d96) (w 0x23a627a8954835f 0x1a2c46285770eae 0x1dac2bc874b161a 0x1ccc39f8b1510c2))) (q (q (w 0x6c40d782d905ae 0x23a20d7c0290e76 0x191a474c68b118a 0x1d2c4748733160e) (w 0x28b2323c76b0af2 0xc141b9889d053e 0x23a60d7875d035a 0x1d5a323c6471619)) (q (w 0x191e3b586470aee 0x23a24aac1b110c1 0x174c4aa873f162e 0xa439d8b0d0d2a) (w 0xc141b946478c8e 0x25f458082670e7e 0x180c3238763035e 0x1a542e98a750632))))))) (q (q (q (q (q (q (w 0x272c014873b161a 0x7945818aaa91d3 0x2bdc13e82050d56 0xbb446e89fd04ce) (w 0x1d8c0d7875d035a 0x6c416080e70c8e 0x1ccc3a981c11396 0x29d4190871111d2)) (q (w 0x1cec58686950ba6 0x37454849558052 0x1d4c474873312aa 0x1cfc1828a9e92ab) (w 0x23a4399875312aa 0x6bc54f48e9835e 0xdca4aac753060a 0x29d44be831904ce))) (q (q (w 0x13ec34a85d30c06 0xc144aa8733161a 0x1d8c0d780290e76 0x15e43a541af8c8e) (w 0x2c2c39f464781f2 0x1cec47486cb035e 0x146441f41af8052 0x9f4216856113fa)) (q (w 0x1aac133890491d3 0x1cca482caff12fa 0x1c444828955953e 0x180c53a8319065e) (w 0x1d4c2c286950ba6 0x1cec18285a50ed6 0x2552482c1af0052 0x1d4c34a86031602)))) (q (q (q (w 0x1d4e482873f0b0a 0x6c4296854915f5 0x11b423a887692ab 0x155c25c84bb089e) (w 0x1d5c27184e507f6 0x25c4aa826503ce 0xd6416087110632 0x199439986ab1076)) (q (w 0x9f431585d3118a 0x1a2c349826704f2 0x164c2c289fd0d2a 0xfee3ad87430362) (w 0x1bbc1fd871f0ed5 0x1d4c17688dd0622 0x6b40d889050e7e 0x1d3c014873b0eba))) (q (q (w 0x15f44c741ad9626 0x16143a5868b118a 0x1cfc16b86cb01f2 0xa439d81b10646) (w 0xb6432386ca87f7 0x1a543018b010e66 0x1dac2d2873f0b0a 0x2c3c53a82c107f6)) (q (w 0xa439d81b1035a 0x2c443b541ad835e 0x1d8c2d685a10e7e 0xa439d81b1035a) (w 0x2c5443041ad835e 0x1dac014873b0362 0x6c627c87628053 0x6c21fdc1af0b5a))))) (q (q (q (q (w 0xfec39f80290b42 0x1662014c1af035a 0x6be19181ad8c2e 0x2b0a0d8c2d91555) (w 0xbd454f43fb831e 0xce449d42f585aa 0x185e52e896d11fe 0x14a2014c0290ecd)) (q (w 0x153a323c3f1048a 0x2c72355c0f91502 0xa1c49946cb85b6 0x1c4620484c88ddf) (w 0x11da399c32706b1 0x1641dd473b87ba 0xa601487368e7f 0x14aa36bca9b0dad))) (q (q (w 0x1694554452b87e2 0x1d0e16587e68e6f 0x66a3a5c5051129 0x1444571419b8606) (w 0x1d4e16c8ab88e9f 0x21d23abc4f11261 0x1444339475b93be 0x169e2d386168ce7)) (q (w 0x100620e848d0801 0x266a30bc4f51025 0x297a3aec029018a 0x191c0b5476389fe) (w 0xfb61f685908c8f 0x16461cb80ed08a9 0x138a3b3c2e30579 0xe5c270476b849a)))) (q (q (q (w 0x21de46a868a8fcf 0x27c244ac0f9024d 0x15ec41c48d5902e 0xe5c22a48ff8f72) (w 0x19c633882c0920b 0x6040c1818502a5 0x255607d82c09277 0x6e24b6c2510a7d)) (q (w 0x298c49f41b98452 0xc1440d497d81ba 0xe3e1c78448931f 0x266e24384831005) (w 0x266c39084810e61 0x272e27c88189337 0xb5c06e8791131d 0x151c1d18056931f))) (q (q (w 0x263c158426384c6 0x114a1d1c2d701ba 0x27c607e898f891e 0x1ab250cc2d70d09) (w 0x1afc008800b002a 0x1c4638884c2945b 0x19ca52ec4630885 0x297e2ad855f045a)) (q (w 0x2bca34dc69b1269 0x59c0b4825f0482 0x1182531c17f112e 0x165a53ac049009a) (w 0x3cc4c74a818912 0x3cc2458452931f 0x1f963f285cc8917 0xa4244848d1141)))))) (q (q (q (q (q (w 0x1f5429385889523 0x12e41ee84b69537 0x23d601488f49553 0x16e20e9c02903a5) (w 0xa42de45b98052 0x172601485c88b7b 0x17122dfc0290b7d 0xa430645c58052)) (q (w 0x183e014860e8c1b 0x170a304c0290c11 0xa430245c38052 0x177e01485de8c0b) (w 0x2282507c029141d 0xa44d648a18052 0xa0e0148282935b 0x2752109c0290425))) (q (q (w 0xa400149d58052 0x27a601489e88007 0x29b246dc02911b5 0x17e40ef40298052) (w 0x18c432c4a6d8b8a 0x5ba32cc73b0c63 0x19e20b7c0b5016e 0xffc1cc853b0b7e)) (q (w 0x228239dc83d11be 0x10a4361427384e6 0x8fc11a85709557 0x2ae6213855e847f) (w 0x5400580110db1 0xc6c4d64ac39016 0x1612571c35906ba 0x138a579c6810d1a)))) (q (q (q (w 0x16140ea868b118a 0x25764ae86e689c7 0x90e122824302d5 0x13a430ec1b50c39) (w 0x15f41d3846095ef 0x12341c9845095f7 0x123616582ae8727 0x2bfe23f847b0c89)) (q (w 0x22a580c24d0a75 0x38c224408b848a 0x20ac14f8782848b 0x2c1628a858a9607) (w 0x2c1e27f84f91605 0x20ba584c04d0749 0xd941af8b0b960a 0x414087862286bf))) (q (q (w 0x2c360ea82bc86cb 0x2c0e27684f51605 0x145441789cf0f39 0x2c3e2d6882e939f) (w 0x136c2864b11939e 0x7ec589c1b709a6 0x1e0c41584f10a2a 0xd940378aec962b)) (q (w 0xf2c28684d3006a 0x136c28a83d507a2 0x1e0c0ea87b5058e 0x21244c74b17839e) (w 0x1ff439585850d16 0x188c2c08833022e 0x26f457680bb0af6 0xf2c10c81c906ca))))) (q (q (q (q (w 0xb1c27883d507a2 0x73c3c181d50f6a 0x7240e3879c8393 0x20ac28a8b1709ae) (w 0x72458982008393 0xd7c28a8267162a 0x205c588882b09e2 0x18041b683690f06)) (q (w 0x1e0c588882b09e2 0x7540ff41c9939e 0xd962c087b486bf 0x87c41789f91609) (w 0x27e42d28b049623 0x273a589c21f105e 0x21fa58ac82f0b4a 0x16bc561842d15e6))) (q (q (w 0x28b41338b03139e 0xf2c1ea83d1053a 0x20ac58a88330a5e 0x72641781c9053e) (w 0x1e0c035829d0d7d 0x21fe58389e50772 0x1e72579c57f1041 0x1bc10081b7055e)) (q (w 0xda41338b038f06 0x161434a860306da 0xf5457684eb139e 0x235258ac3cb07a2) (w 0xf441ea8b150a06 0x2c560e488210796 0x15f43da8b190ff9 0xe44274857f039e)))) (q (q (q (w 0x28b4415842b10fe 0x2c5428b829d053e 0x1a4c31f86950ba6 0x7244108b070b0a) (w 0xf2c1e883d515da 0x161434a86031606 0xdb41b48267160e 0xf441ea8aed139e)) (q (w 0x2b9426841c98796 0xe3426b436989a6 0x21fe07d845286db 0x188e06580d90c45) (w 0x34029804f1275 0x35406581529277 0x3744fc82b0945b 0x72410f879d05ae))) (q (q (w 0x15402883128393 0x15b42d5882e95cb 0x145428b856d8872 0x87c10c82a5054e) (w 0x3f45184b038392 0x60c0c381529463 0x28c4395818102a7 0x12bc0068053009e)) (q (w 0x1ed41a981f30ffa 0x15dc2bf857d1066 0xf44111851709d2 0xa94581826707aa) (w 0x7243e5821f0432 0x1440a98ae480a7 0xd4c1ea800d00aa 0xe1202ac21f0446))))))))) (q (q (q (q (q (q (q (q (w 0x2b6a019c033017a 0x12bc0e7872b00aa 0x145c22685d11462 0x202c13383d507a2) (w 0x1f2c10c82a51606 0x1ed441980530722 0x1ff2029c1c9043e 0x15dc2bf80530afa)) (q (w 0xd741768b0a80a7 0x1560e487cb04ce 0x205a0a9c2cd12f9 0xa9c02981838a02) (w 0x14e0e4821f0432 0x7ce0298503102d 0x87c40b888909a5 0x1a521c2c5150446))) (q (q (w 0xe143ce45d19452 0x14e0f980531113 0x1afc15088571055 0x25f642b882083e7) (w 0x7243e5826711c5 0x2082514c6950c56 0x7ce42f805303e6 0x2084518c39714e1)) (q (w 0xc7c4504ae580a6 0xc8c2bc88329607 0x2c2e424883c960f 0x218258ac5bf144d) (w 0x1a542e98b1783aa 0x145c2b6880a9633 0x86415382a50a2a 0xa960e48889043e)))) (q (q (q (w 0x174c2c08b170f69 0x1e0c27a85850d2a 0x1f2c44480531042 0x2b643fe456d8392) (w 0x161434588490ada 0x14c41084f5054a 0xd6a152c8890f06 0x7243e582670632)) (q (w 0x2c5e2bd88328adb 0x134c40b42a5854a 0x180c0fd81b70a2a 0x16143da869503aa) (w 0x1e0c27a8267054a 0xa9644480531042 0xe761ce80ff08a9 0x15b258ec83d0ff9))) (q (q (w 0x15b62c286950c56 0x167c2bc84791639 0x1a2c424856d0a2e 0x13ac02988210b0a) (w 0x20fc4fe456d854a 0x1f2c13385150b6e 0x15b42b584b109d6 0x20ba2b6c1c9054a)) (q (w 0x15b62b6880b0b46 0x15b62b68969105d 0x128c3da83210e55 0x145c18c859f0af6) (w 0x15b45148832963b 0x28a615284eb0b0a 0xd9258fc06f0401 0x6dc58f4a299452))))) (q (q (q (q (w 0xc644b285849643 0xa942758267058e 0x1a2a591c1c90f96 0xa94275858515ca) (w 0x2c8c0738a290ffa 0x2c8e04180aa95cb 0x161434a862b00a9 0xa9c2b582a509d6)) (q (w 0xa9410f81c90432 0x1561528ae50406 0x1a2a101c3191499 0x284153858503e6) (w 0x13ac10c821f0552 0x15b441981c9054a 0x20cc02a87b50646 0x7ce0e487cb0ada))) (q (q (w 0x7cc1528507102d 0x86658c858483e7 0x1543da81f30f06 0x14c41082a509d6) (w 0x15b441981c90f96 0x1614569868a80ab 0xe5c2798055039e 0x1ff2029c0531042)) (q (w 0x19fa029c0531452 0x14cc45040558c1e 0x7ce213869a8393 0xa961cb88d11269) (w 0x1f2a153c051074d 0x19446d42a9939e 0xe161c287828a67 0xaa44158b0f0f95)))) (q (q (q (w 0x15ae01189e88553 0x15b62e486350711 0x1a6e24e84630981 0x145418e883f06b1) (w 0xeec1f084ba91a3 0x171c08049cf8842 0xedc4d683230736 0xe1c399835d06b2)) (q (w 0x23442c7844905da 0x20cc28a850f15b2 0x1a2c424862b0b42 0x4a409580b50182) (w 0x1a4c31f86950bd2 0x1e0c03784ff0b0a 0x16ac40586e50552 0x2082080c82b105e))) (q (q (w 0x40641581010306 0x12e402180231629 0x15c420c89e50776 0x4ac05a89cf0202) (w 0x17a431f86650252 0x13fc2c286950d26 0x16ac419880b00de 0x145428785170b42)) (q (w 0x1b9441580530fc6 0x20ba029c783105e 0x14e28a80530b12 0x1c24080c3110b1d) (w 0x205c28388888307 0x1662029c0531056 0xfdc22842a9863a 0x40628a81008a2f)))))) (q (q (q (q (q (w 0xd7417685150b1d 0x13ec2c286950c56 0x20bc029878304f2 0x14542d785888b8f) (w 0x234603783ba902f 0x171c3e58817105d 0x27e43ce45c79016 0x87c4b4858f0b6a)) (q (w 0x12c42c985530a2a 0x171e2e3882f00a6 0x1ef2514c27906ad 0x2b664198a4d8a2a) (w 0xb040ea85771041 0x15e43fe87b501f2 0x174c2e388330af6 0x13ec37285850d2a))) (q (q (w 0x17222e3c0530f06 0x2bca572c0ed01ee 0x2c3e42f8053126a 0xc8c3da85850d16) (w 0x2c542768af2962b 0x2c5602983230f6a 0x2c5441985a31639 0x205e40b87ca962b)) (q (w 0x1ed2444cadd1111 0x22243458af1161e 0x2c5456c86e50b8e 0xd9256cc82f102e) (w 0x26d43454365960e 0xd942e3888915bb 0x1ff440b85791066 0xd96417880b15b2)))) (q (q (q (w 0x205e2af822d0ab5 0x14a444c91f0b09 0x109c25c491f89f2 0x161456cc6930cca) (w 0xd961b28053123e 0xde248fcadd0b09 0xf942ad4add859e 0xd7413a8a9107ba)) (q (w 0x143c2ca8325063a 0x1a5431580530fc6 0xd942c28691061a 0x161434a862b06b2) (w 0x163c176857b1066 0x25a42d787cb0a2a 0xe3a1eec80b105e 0x50a548c2c50f4e))) (q (q (w 0x3040ae81250172 0x1e7408087091522 0xd7413a860d0bd6 0x143c1e58325063a) (w 0x17a431585c700a6 0x1b942c286950bda 0x15ec419848f0912 0x14542c782ed06ca)) (q (w 0xd644b485af0f96 0x16bc17687cb07ba 0x20bc28a89690b1e 0x161434a862b1016) (w 0x20cc56787ca8173 0x1ed44b485a30b5e 0x161434a85d30172 0x2e6405882f0dca))))) (q (q (q (q (w 0x2082080c26d0c19 0x189442f857d1562 0x16043da832306b2 0x163c2d782ed0f96) (w 0x1ff42bc883312d2 0x20bc02985150172 0x120458b40b99016 0x3e401e82c08287)) (q (w 0x143c4ea88ea807b 0x11fc02986e50fc6 0x57600d836508f6 0x109425d84750305) (w 0xf40ae41838a2a 0x1ed407c81250252 0x17a42e983650286 0x1a4c33281830d2a))) (q (q (w 0x20bc05c86e50b0a 0x15e42da414380a6 0x2c1c1ac82ed160a 0x14c258855306aa) (w 0x1f2c4fc858e82bb 0x1ff42c087b502ba 0x18ac28a821f0286 0x2e441785850d2a)) (q (w 0x14e02984f90f3a 0xeca05cc6050be9 0x77a0a1c3f907fa 0xc7430640b98172) (w 0xcf456e415d864a 0xf2e4628ac686cb 0x20aa1eec52f09ce 0x1ff41cb83dd149e)))) (q (q (q (w 0x15fc2c081cf1042 0xc9c395810b058e 0x14c16685150632 0x217c2bf897c87bb) (w 0x12261ee85850d16 0x16ac58282ed06b1 0x1a5431584891056 0xf763e583dd0b0a)) (q (w 0x122641785af1621 0x171e28a883f06ad 0x1f416c846710d5 0x1e0c35f8ad700a6) (w 0x174c2e3827904fa 0x12243e5882f0c56 0x171c42e872a8b8f 0x1ed419189ff0ba6))) (q (q (w 0x12243e5882f07ba 0x20ac2d5896887bb 0x1ff21eec82f07ba 0xf7602983dd09ba) (w 0x96c31181b103e9 0xb1c0c0857f1276 0xf541e88223043e 0x7d6029810b059a)) (q (w 0x7fc07f801d0b7d 0x944161895503f6 0x182c33b853b1602 0x174c3f1850f0c8a) (w 0x1d404f401d8c06 0xf4410f81b10276 0x5fc516805305b2 0xd4c02983d50626))))))) (q (q (q (q (q (q (w 0x245204fc21f0446 0xf743ce41b181be 0x2934417421f9016 0x87e10f88331016) (w 0x88e27584ff0709 0x1a2a10fc79d043e 0x6340fa425b9422 0x23c450686bf0632)) (q (w 0x96c3da821f00a6 0x18ac13c88d30e56 0x161434986650d2a 0xc142c741f59066) (w 0x14540fa87cb105e 0xf541e884b1095e 0x87c4198481089a 0x96e015813a83eb))) (q (q (w 0x20cc240883d15e5 0x16143458849043e 0xffc554801c870b 0xc8c2ce897311be) (w 0x12041c287b51632 0x1a2c42f88490d2a 0x20cc2c286930cca 0x763c181f5043e)) (q (w 0x1f2c41785ad1621 0x1e0c0fa882b003a 0x7d642f8934803b 0x2c2c34543dd8d16) (w 0x9cc35f44898b0a 0x6341ff8aa9141a 0x25cc04f825111be 0x39c39585d10b3a)))) (q (q (q (w 0x1ed450989f10646 0x143c1aa89db070a 0x12c425780530fc6 0x120422683d507a2) (w 0x1994345885f1092 0x87c41985850d26 0xe8c3e5409f803a 0x1e74029801d013e)) (q (w 0x288204fc57b003b 0x107c450858f08e6 0x145428784b9096e 0x9ce10f81830fc6) (w 0x9cc23f847b1141 0xd6412582750636 0x18ac3f1850f13fa 0x1a4c33281830d2a))) (q (q (w 0x87c04f87b50b0a 0x20bc3ce8515107e 0x2a5204fc7cb1056 0x7404f882f0a2a) (w 0x763ce801d1626 0x14a04fc7d90b09 0x1e7400e87fd09ba 0x74111879c803b)) (q (w 0x100c1fc855e803b 0x1c14457882480a7 0x1ebc2bd881c8307 0x11441ff8596843f) (w 0x9ce23689d48447 0x2ba21c2c31112e1 0x1a410043d1860a 0x1cbc164896280d3))))) (q (q (q (q (w 0x156c41443d58f72 0xffe188888c87f3 0x6e60fe81b903fd 0x143e3d789c71035) (w 0xb0a28ac22f0401 0x209a161c59909be 0x1e8a2cbc57f0af6 0x22da2e3c78b0af6)) (q (w 0x1eb22f5c0d5059a 0x9e44bd46238af6 0x7860f086088d7f 0x1b42372c57b0f6d) (w 0x15ec3dc470990f6 0x1a8e00d86a28e57 0x1e0e00d80210401 0x1e7637482cd0f71))) (q (q (w 0xffe3d683ff0ded 0xd623dac09100ad 0x2a643cf47cb85de 0x1b923ecc7970f42) (w 0x16b43e147e390e6 0x16bc40847fd8b56 0x16942d187c29017 0x208440587d09043)) (q (w 0x20ae2d288829017 0xe661cc805f076d 0x1e52417c1d509cd 0x203c3d687c313a2) (w 0x20fe087865e9067 0x1f1a07dc0fb057d 0x15dc3cc485d8aee 0x1f4243dc7a310d7)))) (q (q (q (w 0x234e3d186eb158a 0x89219cc01d0671 0x7404a4225803a 0xcde00e8336812b) (w 0xbfa477c01d11dd 0x7417d42ff803a 0xbde00e82f685f7 0x256a459c01d1165)) (q (w 0x744af4915803a 0x237600e88dc9277 0x8e2005c01d0015 0x7445a4239803a) (w 0x4600e8010916b 0x1ea200ac01d0029 0x7450147a9803a 0xa6600e829892b7))) (q (q (w 0x10122d3c01d0b4d 0x745334405803a 0x258e00e8af492bf 0x2baa142c01d0509) (w 0x745314969803a 0xfee00e83fa92e3 0x18724bdc01d15ed 0x9ac2b0401d803a)) (q (w 0x197a30ec55b0a7e 0x22d41fd497d8206 0x51c016823d0112 0x28bc0cd816b056e) (w 0x2042044c2d7138a 0x2c3a2419b8c46 0x188e08b82c687f7 0x27fe37b857b0e1d)))))) (q (q (q (q (q (w 0x280e3d682cd0561 0x1832508c2790ac1 0x90c2944a21863e 0x5ac504858f07e2) (w 0x14a600a865e8487 0x1a62121c3110485 0x28b600580150022 0x26140c981890d51)) (q (w 0x5400883fa930b 0xdec148833887f7 0xa141b84a2f86ea 0xbe41424a4d866e) (w 0x63c4548a2f14c7 0xb6c2d287390e2e 0x2c00a864a9153 0x299e1428378945f))) (q (q (w 0xdec1ba83350509 0x2a161a78a849523 0xd3c1124a9591ba 0x2741758180958b) (w 0x140c26a409d8212 0x2c008852885d7 0x14a6089864c89ab 0x1366283851d09b1)) (q (w 0xd242cf84150301 0x2a1a567c2250aee 0x2822543cacf069e 0xbaa54ac5a1152a) (w 0x43c45542eb8382 0xa2414a8224821f 0x22ae0a38224852b 0xbfc0b58169010a)))) (q (q (q (w 0x2b5e2bd8770959f 0x89256ec1c10919 0x209a1a3c34b068e 0x298c1b24ae98afe) (w 0x298e1a588dc86cb 0x1dba575c7090da9 0x2bce3b886f30bd6 0x15e0f2809b00ad)) (q (w 0x2c00a8011002d 0x28cc54a84a7095a 0x25c20f2c6f10b42 0x10641dd46f1828a) (w 0x1af43a986ac95eb 0x1ab603a807d00f6 0x28ba41fc83f0f71 0xcd41124a2f8022))) (q (q (w 0x5a40a38a4c866b 0x1eb44e3880e949b 0x45c089865c95ef 0x23740f1834b058e) (w 0x2c163a08743118e 0x5fa311c1e90c45 0x188c32e80bb017a 0x123401881bb068e)) (q (w 0xd9454840bb8e82 0x2a4602c820486cb 0xd962d7819706c9 0x43a378c1030de1) (w 0x19743a080bb14c6 0xcda05dc0cb01b2 0x32e365837b0522 0xc2417c82851229))))) (q (q (q (q (w 0xcd206cc5af0196 0x141c0e6410f8676 0x15ba19ac205041a 0x1e7c3cb88670a0e) (w 0x44c08b86d886f7 0x22ec089869c8d97 0x1a0c46e83470c46 0x1b343748743118e)) (q (w 0x14dc2cc47438d92 0x1bc600986f0922b 0x298e24681bb068d 0x298a583c34b1175) (w 0x22ec46e4a6391ba 0x126425083fa961f 0x2c4e2b184e89623 0x220644080d90f49))) (q (q (w 0x131206cc19101b1 0x89258ac5ab085e 0x1f3a2e0c3470b82 0x220258bc5b10b56) (w 0x1572440c1910e7a 0xc1c2284b1d8a6e 0xa641bb4307872e 0x2c9e0c8813c964b)) (q (w 0x6f44814b298216 0xc0c4528a4c837b 0x173e2e78a76914b 0x2692481c0f90249) (w 0x141c26949a580e6 0x237454f4a4d8a3a 0x82e105820f04aa 0x2a7e03d80750cbd)))) (q (q (q (w 0x82e0e088c10415 0x1bda460c2931349 0x732067c697019e 0xc2c3c641cd800a) (w 0x9b41ad49a58dea 0x2cb60e08a4c9657 0x2c72597c0750cf5 0x1740934b1d84da)) (q (w 0x25f6084897c9663 0x294a599c52d09d1 0xc6c5814a53870e 0x44c08b865e9607) (w 0x2cde084867a966b 0x81a59cc42d0975 0x2cca59dc1b3036a 0x9f41ad4b338722))) (q (q (w 0xa4c1438224967b 0x2cfe20c83b28527 0x299a510c31b1441 0x32c18482f9066e) (w 0xbb40b540cb831e 0x2d06292858894cf 0x16325a1c0f30249 0x29343b242ff85fe)) (q (w 0x1cdc19c4b458366 0x2d1e20f89d48e6f 0x162c1b98523066d 0x6cc54587548a47) (w 0x25243be458b89d6 0x1e7c27d876e9293 0x1b3416d8b3a9693 0xa1400e82069697)))))))) (q (q (q (q (q (q (q (w 0x2d3617a81c1037a 0x101c36f8abd0749 0x15cc2b7897b0a3a 0xa7c5a5893b0a82) (w 0x2af617c8309003a 0x2d2e3bf84fb1045 0xd9230cc6190581 0x162c3b24365859e)) (q (w 0x15fc3b8458b89f6 0x2d4644e881c969f 0x2d4e40c84ed1025 0x134a499c28f1265) (w 0x2cca11ac369046a 0xd245624b55839e 0x2d5e28084d2958b 0x1f52516c4a71459))) (q (q (w 0xb9c18a43e987d2 0xfa61f4858896b3 0x7225adc5950abd 0x17c0ff41c98a62) (w 0xbe017861e80bf 0x29f2045c3f10115 0x13ec35f41ff88c6 0x14c60c5869a87e3)) (q (w 0x254230fc2d512dd 0x13d41af46bf89da 0x32e16d80ca86bf 0x2c12440c8810ee1) (w 0x3404e496f938e 0x1d0e1658742813b 0x2d32452c2d51149 0x144c0e44b058a06)))) (q (q (q (w 0x25c60c289708393 0x1daa131c54104c5 0xae43f241d983b2 0x1f964ec88f48ed7) (w 0x25ba044c1850111 0x61c46040bb8176 0x23d6165896e9183 0x36204ec3cf0139)) (q (w 0x32437840d985b6 0x1bc60c488a48193 0x98a452c2d51609 0x164c3b5426384ba) (w 0x22606a80888ed7 0x225205dc2d30175 0x129c57642d380de 0xd261a4895a92df))) (q (q (w 0x256e3aa8725069e 0x4aa582c1b511b9 0xc645864b4d80d6 0x2d76119855c961b) (w 0x17061a3894d0b81 0x85a4a6c4a31529 0x10c4262421785fa 0x258c12b85728863)) (q (w 0x191e323858e96bf 0x96e166810b04b5 0xac25b0c03d0251 0x185c3be4b6391ba) (w 0x1dec27a88068c2f 0x13b427a878496cb 0x1dec27d880c89eb 0x2da627f877c96cf))))) (q (q (q (q (w 0x1cd2534c4ff14d1 0x2d542ce458b8b16 0x212424088df0ba2 0xc8c5aac68b10be) (w 0x2b9e5738b5696d7 0x199a536c25114d9 0x23742c64117822e 0x2dbe279881296db)) (q (w 0x25ea5b8c5770ed9 0x8742a0874b1612 0x1e7c27687988e97 0x2d0c079885892f7) (w 0xebc1d885d49687 0x216409245d58902 0xd74176858c90b3 0x14745738a8e96e7))) (q (q (w 0x3442224b758a02 0x21ee240887a96ef 0x16225bcc5410ae5 0x15ec41b4b7b8a32) (w 0x2dfe4e4812a96fb 0x1e2a5c0c06f09fe 0x1efc2c44b838afe 0x2e162bb87a28f7f)) (q (w 0x237a5a1c4831685 0xa341bb4b87875a 0x16125c4c30b05fe 0xe0446f4b8b89fe) (w 0x16ac2d08810971b 0x2e465c5876e971f 0x2e4e04180df02d5 0x2640c084090161)))) (q (q (q (w 0x95e12b8224972b 0xd7409582671485 0x2e5e13a815c9487 0xd6a0e1c1c30c9d) (w 0x40617782f10202 0x193e17782f10c19 0x2e5e1ac8b9706b9 0x1ed25ccc5770f75)) (q (w 0x15fc3694b9b80e6 0x2bc42f18124973b 0x17a40924b9f8646 0x2e8e07c8ba18d2a) (w 0x15045d2c93b0b19 0x16b414f837b174f 0xdee39c8a890f3e 0x244a5d4c0d10e89))) (q (q (w 0x3e446440d181a2 0x1e225d5c4811227 0x2aec3754bad8aee 0x16d42828b6a9577) (w 0x11422b4b6b8b26 0x2182160c0ff0582 0x13a2525ca231496 0x15a42b182091612)) (q (w 0x158e28284c5162a 0x2c542b181cd0749 0x73628284c51626 0x2a321d2c4f90ab5) (w 0x9dc1004563832a 0x4400a83828ad3 0xe341c58a8d87ae 0x2ebe23484449627)))))) (q (q (q (q (q (w 0x11425d8c57f0f59 0x12c45d74bb38702 0x25cc192873a976b 0x120420d80291502) (w 0x2ede31783888e77 0x2a225dccacb0f2d 0x2a8437a4ad995b2 0x153e07c854e9777)) (q (w 0x2a245deca130d15 0x1e525dfc79f01f2 0x186c472854f1596 0xc8c07c8797057e) (w 0x2efe5c1878d177e 0xe925e0caf10d15 0x1654262841916f6 0x244c0cb8bc108f2))) (q (q (w 0x212418689f10e2e 0x16bc544868b0d22 0x2eac3454bc38f3e 0x1e7c5e187951512) (w 0x293c56581cc9787 0x163418482f9003a 0x27c423c8717032e 0x16b422688491226)) (q (w 0xdec3458bab0f2a 0x243c3b741cd9786 0x7345c886950bd2 0x7365c180f9177e) (w 0x27a17cc31d1359 0x15dc387430985da 0x2efe3f783b686f7 0x992494c2531251)))) (q (q (q (w 0x79c1438097069e 0x15260c38acf0a92 0x2d1a484c0f91211 0x4a425c8aa9007e) (w 0x120c422848b15be 0x291c475448b81e6 0x7345c248459512 0xc561748314839b)) (q (w 0x292a56fc2310ce5 0x2b3a525c6090bee 0x17744e64acf830e 0x1b424e6caa90972) (w 0x2ccc46f4b47839a 0x217c430859d039e 0xc8c240884f1092 0x9e413e86ae90c3))) (q (q (w 0x42c49587229667 0x1f44247871a970b 0x2e6a5e1c47914fe 0xf9c1d9843f0722) (w 0xe1c04e84c10832 0x2f1604880aa813b 0x218e19780fd10c5 0x2944233809d0885)) (q (w 0x1ac204ecb9b0722 0x212431f809d167a 0x1a5434586930c56 0x7ac3cf8a8909f2) (w 0x3f43b58452813b 0x27416e476b891e 0x33406d874501ae 0x1dac38b832306aa))))) (q (q (q (q (w 0x2e4204ec7a30f16 0x296c03a8b3312ca 0x1e7c233809d0282 0x2d1c06680db0e8a) (w 0x1e2c3b587170646 0x1dac38b81910f46 0x2763c587a3168e 0x24c0f7807112ad)) (q (w 0x24ec21f85cd08ae 0x1c5c2c6832f01fa 0x1c4456684791622 0x22fc2d78a7f0992) (w 0x36c3a2809d0f1a 0x1ce45a38467019a 0x11142bf878b0f46 0x1e5a04ecb4708ce))) (q (q (w 0x36c066c44b071a 0x1c5c08181090e8a 0xde207ec4670ed6 0x4bc21f884b0516) (w 0x2afc49d808d025a 0x47c2c68a9b088a 0x13243888acd1622 0x1e3445f85af14fe)) (q (w 0x1ce43d1878b01fa 0x2d1c2268467013a 0x110a04ec7950afe 0x2c00a83d70706) (w 0x1c441a884350022 0x3f62d584670992 0x2e0a08fc60f1415 0x3f40c887170ed6)))) (q (q (q (w 0x1e5407e88bf168e 0x2765a3809d0f46 0x2e540bd88cd0301 0x2a643cb412d812e) (w 0x506437812f860a 0x1eba097c12f0b19 0xc145a844c98af6 0xb5429145cd8f46)) (q (w 0x8e2291c305053e 0x1d2211cc18f05ae 0xb5c57e4749909e 0x2560268094917f) (w 0x1122466ca410891 0x2c4c00a800b01ca 0xd3c4b149578a4a 0x3f60d380fc92c7))) (q (q (w 0x15dc2cf850b16bd 0x142e217849f0a86 0x274416480310395 0x12b454241cb860a) (w 0x2166247885892cb 0x53c00380d31199 0x25342858aed0cae 0x1b3410b8a330f7a)) (q (w 0x22bc4b382df0dd6 0xd449f48cd8572 0x282e2bd86d2806b 0x112a528c9670dd6) (w 0x119c1668153006a 0x264c159403581ba 0x23520a9c7bd0892 0x2534285814f0cae))))))) (q (q (q (q (q (q (w 0x34c3aa8a33115e 0x48416f821702a6 0x54a10bc2b9103a 0x85c10f415385be) (w 0xd0e1a18a9c843f 0x6cc18282d5055d 0x1c069838e8a17 0x253446a8657029e)) (q (w 0x2db410e88af1466 0x188c32e4007903a 0x19e21c7c347029f 0x2541d445f78bee) (w 0x2c540d5825f082e 0xf1424f894d0b3e 0x2db42a3842f079e 0x15cc282881d140a))) (q (q (w 0x11345b682890a8e 0xea420b4095885e 0x15dc0568b1502e6 0x1db42a1849f0b3e) (w 0x254007821b0442 0x11343cb88af12ce 0x69c4214095885e 0x21e43cb40ad88ce)) (q (w 0x6ae589844282e7 0xea62338a7f092e 0x1e643ee81d50b9d 0x2bac3b785c70aee) (w 0xea453483550b26 0x2afc18a454390f2 0x119c446865712ce 0x7541cb85ce862b)))) (q (q (q (w 0x19e64e1879e8caf 0x24ea1a1c54d0685 0x223443c83430e72 0x29cc4b38b588687) (w 0x119c38884bf033a 0xc143d1419d893e 0x2b41d483e8893f 0xea62c98708815b)) (q (w 0x167c296866f09c1 0x15dc19c87990fba 0x171c43c87bf0e72 0x2bba1f4c8790b26) (w 0xea41f4866f8aee 0x2b40b98957092e 0x2b63de8a6b10f2 0x1f120b9c4f70cad))) (q (q (w 0x15dc39343a9825e 0x2a542568a2c87d3 0x125e51987590f32 0x1c2646a84a71529) (w 0x1d24392895b154a 0x1e5c5b485850d16 0xea42648a330eaa 0x210e07c81288753)) (q (w 0x94451e494d80de 0x16742e889cd107a 0x1bcc509832301fe 0x11343c08789122e) (w 0x1994345885f1092 0x193c57149578d26 0x264e23a84ba92b7 0x9a41ad4a2d8842))))) (q (q (q (q (w 0x256e4ad831f147b 0x96e06e818d04b5 0x1aec0db806d0ad1 0x1dec166825b127e) (w 0x15a618e87ca84b7 0x1c9411c894d0dbd 0x1a2c2f4884913e2 0x1df43aa85850d2a)) (q (w 0x2e0436f423996d2 0x1ebc2878ae10182 0x8e63cb877d0472 0x26b4123864f13f9) (w 0x177420d864316da 0x19944ed8aa90972 0x1614345869310be 0x120438182390f8a))) (q (q (w 0x1e5c40e8b69115e 0x20543aa87db0efa 0x21d211cc3a9100a 0xd221d4c55310f2) (w 0x1c241a4caa512ca 0xc9451e450f8eaa 0x1f2e182876e8e13 0x9e0578241004d)) (q (w 0x2c211cc8730471 0x3144ea424184ce 0x253607c805b024a 0x120c2cf834f0e35) (w 0xc143e2496588f2 0x27c43964a3d8f2e 0x23c43534a5b8f6e 0x28f42c64a738dce)))) (q (q (q (w 0x190c5108ad6947b 0x1bcc13a841f08e6 0x1dd43c087850f12 0x9e440c4a9b915e) (w 0x12e45548a9b153b 0xd643498665096e 0x161434a862b06ba 0x28f417687971292)) (q (w 0xf645814a9b8472 0x9d42bd87d50ee2 0x1dd43c087850f12 0x2a6c23f847b153a) (w 0x1a54315835d06b2 0x8e44a48a3d0b0a 0xc6c3b847d585da 0x9d4212857b1142))) (q (q (w 0x1dd43c087850f12 0x2a04321424b8496 0x20641ae8b970aae 0x18ac25c8aa913ce) (w 0x2e3434986650d2a 0x217c24089d91092 0x1f544a485850d16 0x155e11c8a3d05da)) (q (w 0x2284129c2530ab9 0x155c2c647d58ce6 0x1f2e3e587728aaf 0x8e43e683050f3d) (w 0x127e24f87d0947b 0x2a6e417844f0c31 0x1cdc0ea859f0a5a 0x1e3439c887b0b8e)))))) (q (q (q (q (q (w 0x13ec2c2868b118a 0x75454d473788f2 0x15dc4b287c70a5a 0xbf43a08883044a) (w 0x23143df8737060a 0x127c27d85850d16 0x1cde2bb8704893f 0x2b621e8c3d11349)) (q (w 0x155c3e58a3d093e 0x10ee21d8026893f 0x1b1224fc49f0b19 0x1f2e41b894b14b2) (w 0x9a43dc4271285 0x220e04b81931682 0xde60d182d106f1 0xcec1bc898f0da1))) (q (q (w 0xde614588630f16 0xa2c1bc88830e2d 0x12e447884190d62 0x1a2c34988490cca) (w 0x1ce45a4893b0b0a 0xc1418584810f3e 0xde611c8557093e 0x122e5a180c50915)) (q (w 0xde43e6848115b1 0x1e121bcc49f0472 0x4a224fc48115b2 0x3042f489c7120e) (w 0x16140378b810d2a 0x15fc3db488394d2 0xde61bc858c920f 0x1ce24a1c8bf0f3d)))) (q (q (q (w 0x2b8c372494b9456 0x2aa4239841b0c86 0x18ac33284b70972 0x29a42c286950d26) (w 0xde43cf88af0e16 0x1e1441487e905da 0x63454349658472 0x27f430c895301ce)) (q (w 0x14b441184f503aa 0x1efc4b1859f0aee 0x1cb43db87850eca 0x259423c848316fa) (w 0x8e441b82ed06f2 0x18544d9835c8c33 0x1a54345862b0bd2 0x15dc5a5495381f2))) (q (q (w 0x16144c7c4f512cb 0x1b9c3c286e512a6 0xde417688370c32 0x13fc04f46198472) (w 0x279c32149538646 0x217c3328aa90bba 0x9bc0ae868b0d26 0x12044fe809f0b0a)) (q (w 0x13d42bf8b4a934b 0x1e7c457870b134a 0x1fa417689530f6e 0x8e430c87851052) (w 0x149421d461986f2 0x27f45998589031a 0x13d420a82590a9a 0x15dc1a7877f0b3e))))) (q (q (q (q (w 0x2b6423c84830e2a 0x8e43b788af11ba 0x186417683790aae 0x1d7212cc7890e6a) (w 0x18544818457008a 0x1a5434585e91092 0x27c2c282751442 0x263c56b80f913fa)) (q (w 0xbb43b788af0de6 0x11636787810eea 0x1a4c45086651325 0x161413a824b0636) (w 0x91c4c789fd013e 0x1dbc45788dd0de6 0x11fc23d857b0ee2 0x1e043c48259008a))) (q (q (w 0xde411c87750e6a 0x27f2022c61905da 0x112125c27909f6 0xde411c824b093e) (w 0x1162c6861905da 0x9663308861169d 0x1afa1bcc0dd0891 0xc143ca441596f6)) (q (w 0x2d9c4fe443b808a 0x10ec3e1827905da 0x1143bd8239101a 0x37450140458b1a) (w 0x72c14b89a28877 0x3841b78646852f 0x9d4510449f9172 0x22622a6c35d06b2)))) (q (q (q (w 0x1534176864f04da 0x11fc23d85578c86 0x1dd42138ad9145a 0x25dc01446158f02) (w 0x12e44f38619970e 0x245c4a9c5dd1552 0x1dd422685a10f12 0x212434a85e90f02)) (q (w 0x1a4c332868b10be 0x193c494858e931f 0x24a64fe835b05da 0x314095801902b5) (w 0x226200cc5ed0bd2 0x24a41768643084a 0x64040415b93fa 0x264a040c2e502be))) (q (q (w 0x18c423b415f884a 0x18c6240895288ef 0x12c402285ad0f89 0x264e5c1879892a7) (w 0x1e5a4d1c57f1025 0x4ea4d9c7c5117e 0x169440e4a0380e2 0x1b9a510c4810f8a)) (q (w 0x18c641489df0c62 0x1a542e982c10b91 0x1a2c424887f1766 0xa5e18282968583) (w 0x12d621284750969 0x1e5a031c06312ed 0x25fc4a687af052e 0x23c439289e70d7a)))))))))) (q (q (q (q (q (w 0x122c40e84b70bba 0x20543e286df0b4a 0x17a45d98631096a 0x1a2c42f88490d2a) (w 0x25242c286930cca 0x217c4f342979442 0x122e34986650d16 0x204a24fc30b093d)) (q (w 0x127c40e8b4703ea 0x20643e287030b4a 0xa5c4a485850d16 0x1143be89531366) (w 0x12c40228a210962 0x127e4ec8830852f 0x2ab225ac3f11051 0x9dc03448f1851e))) (q (q (w 0xe160708384929b 0x199438485dd141d 0x122c178862b10be 0x269434a868b0d26) (w 0x2da44a9c4810b0a 0x205414b877d12ef 0x1142d0881d0fb6 0x17ac3cb497f8962)) (q (w 0x120414b888b0f5e 0x12c402285a1103a 0x1a2c42f897f0e06 0x237a2f5cb690b0a) (w 0x279c1fb869f0ca2 0x88a4bfc4810972 0x25fc330884910be 0x9bc3f242238902)))) (q (q (q (w 0x2e0439d883d0f06 0x217c34a86030446 0x3b434986650972 0x1a2c424848108a6) (w 0x253435e473b8b0a 0xe1415a8187036e 0x180c3cb80e10622 0x6fc39285850d2a)) (q (w 0x17ac36f89770e06 0x12c402285a1103a 0x1df414b88150fb6 0x9bc1ae438596d2) (w 0x2da42c245eb85e2 0xe1455486630d1a 0x1142d0881d0902 0x11cc0ad43858962))) (q (q (w 0x1a4418686950c56 0x109c44c415b8b0a 0x206413c824b05da 0x1a44186877d052e) (w 0xa5e1c289490b0a 0x11342d2891715b1 0x1143b985ad0f0a 0x120458543858962)) (q (w 0x114a331c9df0b4b 0xb0403381fd0576 0x212434a860316aa 0xb0624085850d16) (w 0xb04346c57f13a5 0x1f1c2808b57036e 0xe142ee83c30cc6 0x275c14b851d0d16))))) (q (q (w 0x277c24585ad0f92 0x199425880450aa6 0x25a2160c5850d26 0x1f1c2808571051e) (w 0x14b4214883d0d66 0xb0437c86591502 0x1474345885f1092 0x1f243a089d7052e)) (w 0x106425b848b0b5a 0x154c4ef84810972 0x1a4c33284b1008a 0x2c18b0a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2435096330065307287556),(3,5192923329040899391451792621715582),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,15975150599754777567237),(14,1040433780048076967),(19,515044718533180521813973803150),(20,56826646987983072070380302455355416580),(21,8412544059460069523593),(23,108313439338637),(24,103366442524805),(25,7342691439533838475398),(26,8412728708145175920793),(30,11437373169105750794247),(34,1153060607861522519),(41,13577312602189103489072),(42,1652879341253935148),(43,59848285192545700758487175),(45,1261038134985170951),(47,10920940892388331929607),(49,1261030437598470149),(52,89464347790445215033270289),(64,4828497940781706124901123862450710029774561296),(68,61662338058797494062751772),(69,130302598054029),(74,42540427911503047814777594804505133143),(78,9372085527155850346583),(79,57178967228476),(86,633902378470248622274725290071),(92,262474118076930293647676858374),(93,42041338537054265271732960408642986048),(100,8191075032089131950227),(101,77380587377125211902304409),(102,118759336607877),(103,55012803184930330922893340),(104,846764701547470995),(108,76472859994746112286384281),(125,1396163717401862163),(126,1139543211976958105),(128,1000352269977598010409617956893),(134,689133764974657566),(135,869299743725289634),(139,76773541770015293968515198),(143,277332120402588641210264829996),(150,345764107516461582118808967110381446242440),(151,1153061709319905473),(160,140204713058497),(161,1477237858758156356),(167,3894693116733389137702011645493312),(169,42374274379842584397282315899816312980),(171,8412530502476195242009),(173,344384532819623125796770864400790188326941),(174,14905541226988472623148),(175,1585329197751574557),(176,837758051981418645),(183,10551960982613777358867),(185,463918594066292761),(193,1153047960591581212),(204,7674552683927042113669),(205,123153758814262),(206,633902377437082317216204292249),(212,1491011),(213,125908712882382),(214,170982581846078),(215,1400689310483095607),(216,125908578181253),(220,89471284018418509091504132),(222,1139538264442904745),(223,572004985794191385),(225,127558718136453),(228,279808000370424893023302664236),(229,76472970675218252400263336),(230,1139537711398051865),(233,2150190453584585897409895756611588),(236,13208337187765825708079),(238,10846928735012546469894),(239,10847144907794660253702),(240,262474118076966323544475885574),(242,77078356138400933590827036),(249,572019281996030046),(250,1860056472676524126),(255,15101255813),(257,828762947890700311),(261,76473118411300978417803400),(265,3910984495092619116572),(267,348491185451032967698104604776149107007513),(268,4685941425712683999273),(271,42540427911503047814710034762713514009),(273,69825498636367),(274,102266259734690),(282,8707908163810620743848),(284,9445872508951200071767),(287,8892402627796626940069),(288,7674566190327676338225),(289,77078356079854138502127764),(290,13154820229),(293,62126769537065),(297,111225344855152481020543023),(299,860289795288826018),(300,7160265064088932836865018975232040),(301,402932209975983902825458077572425856057409),(305,72846599139315178533879943),(313,17614198003342906389431285462293594116),(321,277330607695589446404865884176),(322,869296994543542434),(329,837766848812695697),(330,1085469776657326242),(331,1139536061325385815),(332,1085473625552068770),(338,572019281996005463),(339,126457663250575),(340,1720444884026400827),(352,626470503857608636966541819968),(353,945879886450987568304639893526),(354,100617462030469),(361,10330568524684251570196),(373,1040457421158785193),(377,67103315944335515105501319),(378,1031430430090764457),(379,869298643609600157),(380,122106193731489567728869417),(381,851279847053607069),(383,1153060604506030237),(387,3837386689776091430920),(388,103910828679230),(390,3481969),(393,5152281742740121736583994464714894),(394,77078356066364232488550553),(395,9298023808193663434908),(405,1720444882952609823),(410,4888516330822665503396764843049092),(411,869299742987010207),(412,1148524020670759074),(415,869299739899117598),(417,9445881522747592007873),(419,860288145685758111),(420,633902378470253115977070035103),(424,1153060609002791128),(431,10920936392637465042952),(434,76472859994753809337565343),(436,8707908163810620702888),(438,129757741351045),(444,13154820249),(445,127004063023132),(446,80273342496835),(447,11806488200064943972400),(449,887298196832829572),(450,9334809159366584303656),(452,178125984538628),(455,31905204315343097281471152882992578624),(457,188025011888207),(460,12101532534548031938567),(462,1540287703248461831),(463,12027736550504854511622),(465,106115020169369),(466,1657386792662171728),(467,126457663250566),(468,9445881522748665536576),(474,67),(481,15053020595190753755202),(483,923326993851793540),(485,2941032),(486,932334193106534532),(488,139100905013276),(489,986377388634980484),(490,76169447894176891979350046),(491,119860593524899),(494,1697926886091186270),(500,140198336577566),(502,1153060606586691772),(503,1026924081281499293),(504,1657386792460492841),(508,111230030337156604477898832),(509,119860593524916),(511,77078355872688551347273756),(512,1860056472676393039),(514,477902286077402023408285507729),(518,5152286701149998147341654684778638),(522,111230621276992155660640304),(536,9445746397715132317841),(541,8264988121267895533622),(547,118210654806169),(571,32039965719552235623956508),(580,57181517627479),(582,846777347407683748),(587,77380661434357071364743270),(591,210023767433310),(597,1135029716073299998),(602,1657456611448856617),(611,77379554463065167451390111),(612,17114628150),(613,1153060608466002117),(618,138553096519884),(620,9335137994714465509540),(622,14429888665),(625,495453140528062505),(634,131952670482535),(645,1139516820744904867),(647,633902378470253127523485786271),(650,89464347848995859083894792),(651,1540282755446349903),(653,200118431744044),(655,1085495068914524333),(657,633901773564405263816883191967),(660,8412539543764673282180),(661,138554573168781),(664,1013428127618293917),(665,14647012062339038109705),(669,13503521126143398363182),(670,13503584177088541343790),(671,13503584176538181550126),(673,5172640919135053159612336301211735),(676,5172640916412756172437958048252049),(678,122113314206249757130063927),(679,12618144956902162227225),(680,1144045712428351662),(683,275399525353284115152982184329782869399123681207574557),(689,9335137992517187002513),(692,1441221704109482013),(693,2545947935142031040518),(694,2804215883863232135172),(709,139099496538217),(712,1540287703248216083),(715,12281954406),(722,1860056472005386327),(723,77077913200372033191690400),(732,1751936540138848260),(733,11437553313091718209561),(734,1769950938648330244),(735,1787965337157812228),(736,4503148070054836992469201363058833),(737,1751958533056086060),(738,1823994134176776196),(739,12080627766),(740,1842008532686258180),(741,129757943210053),(742,9445877019149038264446),(743,31435871731111196889497625),(744,207262103035942),(745,3547447),(746,572014883546783753),(748,3547409),(749,3252501),(750,1585336894333083677),(751,212945636025492529259076435972),(752,101715093749800),(754,2398355985746165415956),(755,3514649),(756,3547417),(757,1441187617906696221),(758,3547421),(759,3547423),(763,3006759),(765,3350823),(767,3449129),(768,2433128),(769,3547433),(770,1769972931565568044),(771,14352044320389790793794),(772,1783483730447679532),(773,14499618272979467206722),(774,1819512527466643500),(775,1842030525603495980),(778,33618463025369178410250211934500073319485191553053),(779,126459139391593),(780,255940360398085331339271859078903550620840227842007065),(782,61151911480016112704235382378603331625),(783,1139516820744904852),(784,3350847),(785,7010591510957722427527),(789,3547457),(790,3252549),(792,34897276987983054702655701041615273831490946334749),(793,3318085),(797,3449161),(798,3481929),(799,3514697),(800,3318111),(801,14942340130748496445506),(802,14610298737421724516418),(803,76473413554704755757129876),(804,80273342496875),(805,756685010740740136),(806,125354124558468),(807,14905446628856040898589),(808,3449175),(810,188574767890526),(811,3837386685925653028889),(812,262471399174585426130516852764),(813,12950091770787864870978),(814,864771401797632064),(815,138548264091780),(818,3514721),(819,1143994578694602878),(820,31435871654534059164729352),(821,3137895),(822,3481959),(823,17114726505),(824,197366028484630),(825,4021795574921199894572),(828,1139542662221144176),(829,1080944183911415920),(833,101167217877140),(834,103366442524825),(836,963850593599782998),(838,1157552105343942710),(839,57181114916931),(843,819735405523927094),(844,1035908187637710950),(845,1013428127618302111),(846,684627416702812184),(849,10920940888539839766533),(853,4685909891719199383577),(854,815244451555385360),(859,537325523583176502069211308166),(863,13577375657532561612848),(869,8264965591174996852832),(875,548888),(876,1008886589873487968),(882,140203839586358),(887,62870599741582824055120008),(888,58337349278957948676317332),(894,869295344739147911),(900,1441221704109383721),(904,1153045214162182304),(911,571992890830938150),(917,17114824758),(921,1441221704109490207),(923,140198202359836),(925,172882053737970667096524579343212705292313),(927,1477256001304002628),(929,55315034729915877442175000),(930,98965845491844),(932,1860034479222349855),(933,4888635188481643205669913334481065),(935,15053034108739421585474),(937,1031423831812808851),(939,13208440776058034642985),(941,105561572900928),(942,14942159953224739758086),(944,77380144848956864553558185),(945,15436415081),(947,1396149423549374502),(949,572004985794387999),(955,69824827285535),(961,10920940892388331790341),(968,1031425481885687956),(974,1135008823070081048),(979,1031424932129874068),(980,1148541615004549255),(986,59847953106111429574983815),(990,140204713017569),(991,17181941933),(997,7464555680224634095876149718294569),(1002,4103490941773863459829756626242697907696697388),(1004,17114234992),(1006,126455917502535),(1008,1080990366486749295),(1009,9445881522747859664950),(1010,945824577541333385854440710188),(1011,1612349146718330967),(1013,9445818456959444779215),(1015,1212485),(1017,175934544551984),(1022,1157564208629153856),(1029,1157564200911634496),(1035,13577312605488242360365),(1040,1157565308946088000),(1045,1157565308945825846),(1047,108202919607636518030991401),(1049,1008896482927444022),(1053,1441187618913443871),(1054,188023401332823),(1055,9297848146915528572982),(1056,1720444882952577055),(1057,1261055728110739464),(1058,7584096348),(1059,106115020071065),(1060,3383639),(1061,7047444454062500708488),(1062,3800452665381587591190),(1063,3383607),(1064,154485544902678),(1065,279253415144636436),(1066,1400689309610598431),(1067,1720444884228038718),(1068,4685864824933915475988),(1069,423386195406536712),(1070,140200618278976),(1071,3383679),(1072,1022608598670229528097451417655),(1073,572008835561480223),(1074,16175177908),(1075,15906275440),(1076,1134995623226376222),(1077,17114234982),(1078,139648245604478),(1079,140204712665276),(1080,14496997529),(1081,140754468872421),(1082,140750374174784),(1083,207264250781766),(1084,140204712665269),(1085,12101951383609444933640),(1086,14429880446),(1087,1540282755446136851),(1088,626465668671086741277997711400),(1089,5132043899280078874217462580453401),(1090,105561572507702),(1091,833265441161150488),(1092,57180913590294),(1093,1720444882952658999),(1094,140204712927420),(1095,226503757905980),(1096,57429843203460139597349006),(1097,10268876828),(1098,10330568524683177787400),(1099,67101249760377172994998414),(1100,111230510303786040438685744),(1101,100065827004470),(1102,1153060609002873020),(1103,131951664210032),(1104,262470492037476332793191841836),(1105,103366442524819),(1106,76473081517817778801025186),(1107,140754468479157),(1108,77078355922227602392293406),(1109,6420241645857945133211),(1110,12101573076292473487368),(1111,140754468380829),(1112,101715093667880),(1113,105015844151461),(1114,869296994543485073),(1115,1139511872942481556),(1116,139100570427549),(1117,7010591510958125162646),(1118,1031427680908943508),(1119,139101174407321),(1120,6383334645262242160775),(1121,2629736),(1122,3383655),(1123,846777347407683732),(1124,227055460081686),(1125,194070111248406),(1126,348491185451032967698104604776149107007512),(1127,3137879),(1128,12101532530699741241369),(1129,9372085481522493653016),(1130,125358956986572),(1131,31435871776160389450563592),(1132,572008833883758630),(1133,14647012062339038109700),(1134,1139514621721690274),(1135,1540300898059345990),(1136,122060488827037),(1137,1441221704109449264),(1138,3514711),(1139,846777897163399315),(1140,111230509966011120113688593),(1141,193521630584924),(1142,725166955677581328),(1143,77378373727307818400473245),(1144,72846488539946319787450513),(1145,1261030437330010129),(1146,76471310414200724954185792),(1147,12101573072442370629640),(1148,12101573072442370629657),(1149,12281757763),(1150,12101532525202183102489),(1151,16912465974),(1152,92368640614409),(1153,1261055728110739476),(1154,188023401275414),(1155,131956898398262),(1156,819741999438700567),(1157,153933305774085),(1158,1769493),(1159,153934379556886),(1160,1265541734411264025),(1161,1860038328989442073),(1162,1720444884227702831),(1163,9371909852130196578344),(1164,87421711728787),(1165,8855139752659871146012),(1166,12618144960200696913945),(1167,69825968455742),(1168,72845455238512379174199438),(1169,1441187618913329169),(1170,14496727109),(1171,8302007728900203405472),(1172,67133478506230489266533869761197375517),(1173,1720444882482896927),(1174,10920940892388331929625),(1175,10920981424784978264089),(1176,108203546837467972772487209),(1177,72845455265533977341075592),(1178,1720444884228038750),(1179,123709488136340),(1180,869298644079460514),(1181,1139516821281816738),(1182,13208945174268497936422),(1183,101167217803417),(1184,8301904129062719373460),(1185,1139542660073332848),(1186,12101573076290526978065),(1187,12101532530699741241361),(1189,12617973923),(1191,1031425481885515909),(1192,111225861386506744800010288),(1193,21103644626024374391973406112479518749),(1194,1396163716931960851),(1195,62645021449398492920792532976937656360),(1196,1135039057156775977),(1197,122113314174702019078856733),(1198,1080947483116970008),(1199,76473007559699200564543647),(1200,810734802868887639),(1201,9445881522745309937823),(1202,1148549857649959014),(1203,15100977305),(1205,1135007172259405847),(1206,13503584176538181550119),(1207,77077249176143168443449368),(1208,549694344805174999790585561236),(1209,1720444883154198590),(1210,123314603042287727034376258),(1212,1441214007528095785),(1213,131956831846505),(1214,1134994527540666500),(1216,1396149973036507155),(1217,3088681),(1218,725166955476254736),(1219,869298094457921700),(1220,103366240927781),(1221,118210385412150),(1222,139652406165558),(1223,62645082507102802847467968427729330201),(1224,118207969411100),(1225,12080431158),(1226,9372085532106606248124),(1227,13208337187766832390185),(1228,14496997533),(1229,1144031963700273247),(1230,548905),(1231,981897982156210240),(1232,1144034165945630846),(1233,15302320230),(1235,15302582326),(1236,1657386792460812368),(1237,1605653),(1238,14905446628855839596585),(1239,1396185707164459033),(1240,118210385723456),(1242,227057674731582),(1243,210015244132399),(1244,1720444882952527919),(1245,1396185707433091110),(1246,869298094457921684),(1247,1135006621900095622),(1248,139100368961693),(1249,139103321989301),(1250,106115557138460),(1251,1139516820879220884),(1252,2302056),(1253,16107995241),(1254,980554901272097694702830632989),(1255,12987985065750416695304),(1256,1139516820879220900),(1258,17614157431096058850378155918396276740),(1261,1720444882952659003),(1262,1157565308946219072),(1263,141295700803648),(1264,57176282546184),(1265,468396903785332744),(1266,12101532530699875459097),(1268,2435096331165020241924),(1269,108312969494662),(1270,12101532540045589946385),(1271,1026920230843105412),(1272,1540300897387995167),(1273,981902380337037398),(1274,57176282546196),(1275,3088713),(1276,106115557138606),(1277,13154820253),(1278,57178967212080),(1279,85770363125788),(1280,1720444883154100286),(1281,55616491349509745386070151),(1282,1153060609002479789),(1283,72845418376549429549342860),(1284,140204713058492),(1285,140197933531160),(1286,572008834085142576),(1288,111225344855152482161532969),(1289,1860056469454905366),(1290,106115154485405),(1291,89464348038150891455676424),(1292,106115490029721),(1293,14496997523),(1294,1144052854421200991),(1295,1477288986652753928),(1297,1396185707835744278),(1298,122408425186410819356295234),(1299,119688342092277903713206338),(1300,11806425149670295044137),(1302,193520556679197),(1303,981897982156013608),(1304,227056064061462),(1305,140754468872397),(1306,72845455265533977341075596),(1307,12987985065750416711748),(1308,1026922432013189160),(1309,153933305790471),(1311,1396151622303997977),(1312,130307430326404),(1313,53174799480540918853223811826013380628),(1314,7674638256168252850309),(1315,3088737),(1316,193520556818449),(1317,421971238626584764285693058253747426525224),(1318,1139543212245196964),(1319,139104396083425),(1320,1013409430416834584),(1321,1044961018638082117),(1322,100616589066280),(1323,207264452165712),(1325,103372012833948177145921623),(1326,15101255876),(1327,7464206541841990579492301730054210),(1328,1049447026616762533),(1329,626455392838612595821153370271),(1330,8412544059460069523588),(1331,720662261975318589),(1332,16107503721),(1333,140204712665245),(1334,274853518764904977228000968708),(1335,15101255828),(1336,227054990180374),(1337,106394327247869062666764312),(1338,999917878961578119),(1339,1540278906014588953),(1340,1031425481885687961),(1341,468422194700410905),(1342,1769605),(1343,9335065933273479258265),(1344,1720444884026613847),(1345,9445746397715736289433),(1346,9445881516150320652447),(1348,3080305),(1349,1139543212447015076),(1350,981897982156251268),(1351,1139543212245655740),(1352,6789194545579406163977),(1353,1031423831812808852),(1354,77078356138423475055640735),(1355,1697914238821498888),(1356,140204713058533),(1358,1080989259256963113),(1359,1135000025098764425),(1360,140754468479133),(1361,8449478083853298245780),(1363,1697904892972556313),(1364,193520556818509),(1365,138548129570897),(1366,72846488539946319787458735),(1367,1441187619047546897),(1368,14093884491596093202487),(1369,1441187618577842207),(1370,1153045214161264721),(1371,153933305790481),(1372,13577312605488242499632),(1373,945862962411823154380201713688),(1374,42540427911504256961989664066684395544),(1376,14429692057),(1377,1008926177124515936),(1378,1148522919883980959),(1379,3375208),(1380,125906229469337),(1381,139104396026081),(1383,76470978287233507569860753),(1384,111225344864159681416273961),(1385,1860043827621445670),(1386,1720444884026400823),(1387,140199007273000),(1388,7584096350),(1389,8781695141206715318406),(1390,1031427681043259561),(1391,4021795574921199894565),(1393,122113314174702019414515753),(1394,15089828501747556081668),(1395,596758434119240263244606505128),(1396,139650258681958),(1397,83571339952152),(1399,16108011625),(1400,1860034479021023257),(1401,9334809190150695092252),(1402,1477295583722504200),(1403,8265010639265696841782),(1404,1860056470931382303),(1405,8191327264457878585478),(1407,119687567288493311217205314),(1408,13503521126143398363185),(1410,1139514621721690279),(1411,6789226074075533926550),(1412,117661570228361),(1413,227056064118871),(1414,1396220894757969961),(1415,5131920104067335264631718816268438),(1417,125908712800453),(1419,141303419248704),(1420,13909417045358889328681),(1421,1139538264442970285),(1422,111225861386506744799698991),(1423,10920940892388331913241),(1424,10921215642752396894233),(1425,62870046285209169761992837),(1426,633898145016045481903791554720),(1427,68010047175512486482985108),(1428,68010047175525681025196180),(1429,1441214007528112175),(1430,1139543212245295273),(1431,72541784865505680842326128),(1432,1261021641035644935),(1434,1135007722082852996),(1435,72541415930626956034343024),(1436,1585329197751697425),(1437,1044936280432255139),(1439,1477295583722520644),(1442,1139536611148849264),(1443,1139537711398584407),(1446,153933305774097),(1447,127004867739688),(1449,131956832239721),(1450,933476915841682148304714448951),(1451,1085497268072390820),(1453,911162256478245234053829091376),(1454,111225344864159680141066285),(1456,93702081588658444217532423),(1457,9334881263145949872276),(1458,1035951070872674400),(1460,15302197353),(1461,513188515451931066940996574113486867013687),(1462,1153060604975890594),(1463,15436906601),(1464,15503483006),(1465,1441292635225989168),(1466,76473450461726246408978600),(1467,14496800915),(1468,77380144830941916288123055),(1471,57176282529800),(1472,2751668244),(1474,7748435121046539583480213828984897),(1476,633901773564405268764215738525),(1477,3080233),(1479,1157564208629399648),(1481,846764701413154949),(1483,122113314269304002955452476),(1484,127005807853622),(1486,127003793997848),(1487,38386604798997515785650196),(1488,207259619737620),(1489,1697904891965677588),(1490,1153060605781196962),(1491,77380587593336481553850530),(1492,810734254589788292),(1493,15237582615368918556697),(1494,127004868329512),(1495,123159664853140),(1496,127008626180150),(1497,188022797295683),(1498,117657945931873),(1499,213310356627460),(1500,139104395993268),(1501,1153060605781245980),(1502,1697926882869567510),(1503,1477262048617873416),(1504,1697904892435685401),(1505,5152358504997449748517294527144000),(1506,62870046294216368882516103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696278,get4 s2696278 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696278 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122e56c89430f99 0x23dc1d980670711 0x8443394663884e 0x198c1cb861d0a7e) (w 0x181c305862f0cee 0x14fe2138a5f0a26 0x1a44186848113be 0x11ec2c286930c7e)) (q (w 0x122c23f81210dae 0x12e421386308917 0x212434a85e91766 0x1a4c332868b10be) (w 0x14fa245c48b0b0a 0xc34349863f133a 0x277c29fc5850d22 0x182e240847f08f6))) (q (q (w 0x2b644ef448b8916 0x296c044879e8c63 0x161434588490572 0x5ac043868d0e16) (w 0x164c2da819f01ae 0x2d1a044c70b0962 0xc2c04486e71106 0x20f438586c11046)) (q (w 0x164c2da84270852 0x1a4c33284b90c62 0x1141c282c10916 0x161434588490962) (w 0xe1425880450c16 0xc2c16884048113 0x1db43e587bb067e 0x1f44375870f1336)))) (q (q (q (w 0x16f417089551056 0xe5c30e86770c0a 0xe64468806703f2 0xef422689cf0766) (w 0x154c24183bf0782 0x9c413583e102be 0x109425d83e50ac2 0x224554848113be)) (q (w 0x174c31f8665061a 0x161434a86930d22 0x13fc1c284b1008a 0x6dc26b4089870a) (w 0x158410083870a32 0x7e613d806d128e 0x1e12135c5b90c5d 0x1b92138c7730b5a))) (q (q (w 0x20a4160c64312b6 0x18ac14b8a990f0a 0x28b409086d70d2a 0x22425b847315b2) (w 0x1a4c33284b90836 0x20f452a42d18b0a 0x1a2c42489570ee2 0x1eea170c1210dae)) (q (w 0x256c585833f95d2 0x127c32182e112a6 0x12e4239841b05a2 0x1a543158089096e) (w 0x48436b868b10be 0x1a4c3328a2d02aa 0x18543b842d18b0a 0x18ac04487850af6))))) (q (q (q (q (w 0xc3434986650d2a 0xa5c54c85850d22 0x14fc25a82c085c3 0x22414b8a9905c2) (w 0x1a4418686950c56 0x199451681210dae 0x11fc24085850d26 0x139a160c2d108f6)) (q (w 0xb1c12381cf0a7a 0xb34158895f11ba 0x1db41cb886d0f46 0x1eec574810b0cfa) (w 0x20c42a9864312b6 0xb042da89171336 0xb44240847f08f6 0xa5c2588045089a))) (q (q (w 0x1a54315808906aa 0x48436b868b118a 0x16143498665145a 0x11ec23984b68217) (w 0x94e33982528583 0xd6c17882ef0c1e 0x9e41258975083e 0x1a4418686950c56)) (q (w 0x1a4c3328aa90972 0x94c32742d18b0a 0x15dc411425385e2 0x1a2c424883d05c3) (w 0x2cdc0c043858b42 0x2b3c1a780970332 0x1d9420c84290d82 0xb820ccc1850192)))) (q (q (q (w 0x11dc1f083b3072e 0x120c39681990976 0xe1423c847f08f6 0x1684414870b01ae) (w 0x199431f84b1008a 0x48436b85850d26 0x222c57941998216 0x24ac19f42e18f12)) (q (w 0x23c21c2c85f0e92 0x209c06b8acf0a02 0x1c3c3b687310d8a 0x14544fe43bd8a3a) (w 0xe141de87e504de 0x114441e83ad05c2 0x180c14b84290836 0x16d408588490d2a))) (q (q (w 0x217c258804506aa 0x12e420c80890d16 0x6642c286930cca 0x2c40388666870b) (w 0x2b3c1478097148a 0x1db420c84290d8a 0x10cc1de43bf830a 0x1b41d986c5072e)) (q (w 0xf644e783e11342 0x3241df84bb08ee 0x20c40c288e101ae 0x120c48b899b0e1e) (w 0x11e4240847f08f6 0x11340cc85b5070a 0xd5414b84b1008a 0x1a4c332863f0112)))))) (q (q (q (q (q (w 0x42c09086d70b0a 0x1dfa0cccad90193 0xe161d983970aee 0xef61f283e11422) (w 0xef423b851314bd 0x48436b84270976 0x16d40cc847f08f6 0x12c402280c90aa6)) (q (w 0x199431f808906aa 0x1614348830d0d26 0x18c01440c98216 0x20a437380298836) (w 0x2ecc34a85e90f0a 0x1b3a085c68b1092 0xa43754199931e 0x168424f819912a6))) (q (q (w 0x217c34a85e90216 0x199455484b90582 0x1a2c4248bb30d26 0x32425880450b0a) (w 0x2b9409440298112 0x28b403780630786 0x1fc437588310217 0x1a542f485a10332)) (q (w 0x120434986650582 0x42c373419988fe 0x6643f487851052 0x199416086950bd2) (w 0x114014847f0d26 0xa62c280c90962 0x4a422b803f13a9 0xb9400c8ae5024a)))) (q (q (q (w 0x9d432788a1013e 0x25d4321892904da 0x17a431587810d9e 0xb04348830d0d2a) (w 0x1a2c4248bb302be 0x199425c841f096e 0xb4200cc5850d26 0x21245d98019096a)) (q (w 0xb04348830d0d16 0x154c2c286930cca 0x193c2a687708033 0x12ec0ad826d0af6) (w 0x1e0432186950c56 0x1a4c332815f0eea 0x20404f410b8b0a 0x9b413a864f1142))) (q (q (w 0x175c32186950bda 0x1a4c332815f0c0e 0x94c1ad40818b0a 0x42c259808113fa) (w 0x1dd43c086cf0c86 0x23a40af86950c56 0x1a4418686930cca 0x15ec0d440818b0a)) (q (w 0xd6c17882ef0faa 0x20425a82790496 0x57c2da801908fe 0x11416080290aa6) (w 0x18ac04483550962 0xc3434986650d2a 0x6606485850d22 0xa628081f109d1))))) (q (q (q (q (w 0x6c441e864b0efe 0x2464258844d08d2 0x114429680e70722 0x1c543b88a8108a6) (w 0x88c0df854f0cb2 0x1e1437985a10f12 0x12c402287810d9e 0x2ecc42f8089052e)) (q (w 0x145c23b40819092 0x1a4c3328aa90972 0x217c24f88491766 0x1a72085c5850d16) (w 0x1b8429686d30052 0x2a044458b770362 0x212437586c7107a 0x1cec19f402990be))) (q (q (w 0x19945d98aa9107a 0x3e442f849f0d26 0x1614345884908a6 0x12c422684690052) (w 0x12dc08584510722 0x1a2c42486930cca 0x1b92014c5a10b0a 0x16d4373845301f2)) (q (w 0x12c402280810052 0x640648355052e 0x12dc34588491552 0x1a4c33284b90112) (w 0xe12014cad90b0a 0x2114213847707c2 0x1e0448b85a10f0a 0x12c4022844d0eea)))) (q (q (q (w 0x642c286930c7e 0x206014847b08fe 0x3042278a1f0895 0x11a40378b810252) (w 0x1a542f484b1089a 0x42e2c286930c7e 0x56e2d084810dd6 0x42e0ad810b0dcd)) (q (w 0x7ec2ae81d512d9 0x8cc310867d0666 0x25d43218211045e 0x56e21282e30faa) (w 0x163c07385270b81 0x1c7435a88ed08aa 0xe040d487470df6 0xbb444c88e902b6))) (q (q (w 0x9e41f8824b06b6 0x11ec24180810216 0xa423c848108fe 0x12c402280c90032) (w 0x180c3158089052e 0xc3434588490d2a 0x2d3a00cc5850d22 0x2b6a014c7150ed6)) (q (w 0x2a438f8071039e 0xa3c2a084330ee2 0x237451a857f012e 0xbb411d8ae7005e) (w 0x63428e84d116ae 0x10a4357851d0b1e 0x1d8c01482590972 0xa5c00c858b09d6))))))) (q (q (q (q (q (q (w 0x12c402285a10f12 0xa600c84ff0112 0xeac22888cf05c1 0x2243c482590972) (w 0x55425880450b42 0x6427580290ec6 0x64534801909fe 0x216c07c8b4e8053)) (q (w 0x1b3c3c485d50ec6 0x1142d080290032 0xa600c84ff0962 0x20627a89650b69) (w 0xd5425880450052 0x245a014c0190112 0xa404085a109fe 0x113404483550032))) (q (q (w 0x15ca00cc4b1008a 0x16b425c8419174e 0x16b409785cc8053 0xe8c56c879e8103) (w 0xe8c3cb40898032 0x268c3d740c98032 0x4be3a488748217 0x125a0adc3e90e61)) (q (w 0x63437741998aee 0x1b145b6807d0363 0x56c0cc87a30eda 0x642148b0b025e) (w 0x10642a980c90d16 0x161434986650972 0x56e16c8b62825f 0x4be09785a11039)))) (q (q (q (w 0xe4c0ef85f70a75 0x167407f8251107a 0x1f141918a130ba2 0x217c424801903ee) (w 0x154c06485850d16 0x3243e240ff825e 0x4be4dc864e8193 0x16143458b0b0215)) (q (w 0x227c0ad40ff81fe 0x1bbc085c7650f3e 0x66603e872d031a 0x1534327831f1655) (w 0x2b6440c42118c86 0x20404440ff81fe 0x2b643a488630eb6 0x94e2d6876084a3))) (q (q (w 0x141c28e8b2d0f1a 0x1a4c33284b90832 0x96404487cc84b3 0x161407f801915b2) (w 0x1bbc04c85508113 0x15c40c6807d1242 0x1ac43d182a116d6 0x2cb454c88730e2e)) (q (w 0x161425885070a3a 0x664360425986aa 0x10a4128808904b2 0x6425c8ad90832) (w 0x161434986650d16 0xb6445b408981fe 0xb64281820a8333 0x1aa437a870500fa))))) (q (q (q (q (w 0x212441e899280fb 0x6459685850d16 0x208a07fc08901fe 0x2b643db883d0afe) (w 0x3fc2c2868b1092 0xc644da40898112 0x16b406540ff86e2 0xe8c38b87390f3e)) (q (w 0x9661d187c484a3 0x21ca147c8b90e05 0x227c3d342978b5a 0x1e8a150c7b70f3e) (w 0xfe2168c3a31152 0x56a170c5110a26 0x56e38b871301ba 0x15140ad850f0f2d))) (q (q (w 0xbb41ac83190b3e 0x20742d08a331412 0x120c24084790032 0x161434a862b0112) (w 0x193c2a642e58192 0x1bb451686430667 0x56c16c88b9048e 0x1b5c38b87290e5a)) (q (w 0x28b42ab415b8242 0xb64147433f884e 0x20543cb8819067e 0x11fc09086d70032) (w 0x1a54315808908f6 0x1a4418686930cca 0x32617280c90b0a 0xe22147c9630b3d)))) (q (q (q (w 0x7e1dc83b3003e 0x1e8a172ca470b09 0x1e321c0cb2d1532 0xe160fb85e114f2) (w 0xef63cf889f1525 0x1ce435885490fb9 0xecc1cb807d0332 0xcfc449847707c2)) (q (w 0x26a425d81210dae 0xc3431f83bd11d2 0x1a4c332815b0d22 0x161434a862b0702) (w 0x120406482d1070a 0x22423f847b0906 0x1ab40d8407d8032 0x10a43cf810b0d82))) (q (q (w 0x2a4a085c419084e 0x42c03e87a310da 0x1a4c315866502b6 0xe041c285850d2a) (w 0x120400c80c905a2 0x224241847b08fe 0x3262bd871880fb 0x120440e807d0991)) (q (w 0x18b457f410b8112 0x56e1d983e1003e 0x22c43c5889b0f21 0x1f400c857b03ee) (w 0x21b43d341998216 0x42c0cc87bb0f46 0x224240801900fa 0x2260af821080fb)))))) (q (q (q (q (q (w 0x11da085c0f91209 0x115a0ccc55b07ca 0x1e6a0d8c4b9075a 0x6c2168c7c90c3e) (w 0x30c2df8a2d15fe 0x137c42e433f8036 0x21bc1f287cd0ab6 0xe0625d89d51412)) (q (w 0xe1630f8a6b0de9 0x27743238b391309 0x1e344578a09117a 0x12cc1c2871b0df2) (w 0x11fc23d84830702 0xc43f895508aa 0xf4168833f07a2 0x49409480c10036))) (q (q (w 0xb4607c82b90352 0xb42121c8bd0485 0x17a44248665061a 0x1a2c34986910ba6) (w 0x6457585850d2a 0x25ba168c59300fa 0x16845198a950692 0xb0404443498d9a)) (q (w 0x90a1c0c2b90352 0x1b1c0708311030e 0x107c121c6a70702 0x12e41a486e7085a) (w 0x199434a862b0032 0x1d2436486e30d26 0x1b4416885850d16 0x1b3454a434980fa)))) (q (q (q (w 0x1b9c47482428703 0xd2423c847f0702 0x6437186c90da2 0x1a2c3a486950c56) (w 0x1a4418686930cca 0x90e03e82d10b0a 0x199434588490361 0x20520d8c5850d26)) (q (w 0x212419f88291532 0x4a434986650d16 0xd262c286950bd2 0x1cb437685a1115d) (w 0xbfc37a43818e2e 0x22bc0f242ff8e72 0x7962d08a8505fe 0x1c2c18888bd1031))) (q (q (w 0xd241c081e50f3e 0x11e406087490352 0x1a2c2e9803d0362 0x1a542f481250252) (w 0xae412180f90b0a 0x26a20f2c01905a2 0x1a2c424833f084e 0x1a4418686930cca)) (q (w 0xbfe234899885a3 0x212422a8b470fb9 0x137c39b43498d16 0x19940cc84ba8703) (w 0x666348830d0d26 0xbfc3838381084e 0xc4aa84550692 0x11fc23d81e505a2))))) (q (q (q (q (w 0x4a401e801b0362 0x113412180f9024a 0x17a42e981a90962 0x161434588490d2a) (w 0x148a0d8c07d0572 0xa7407f41e58b5a 0x221c0f28a730326 0x1b2433286d1060a)) (q (w 0x1614431868b0d26 0x1b3436a801903ee 0x1f40d886eb0902 0x1c3c37887a281ff) (w 0x20c43b687d1067e 0xf422984811336 0x199409281290182 0x1a4c2e985e91092))) (q (q (w 0x3e42c286950d16 0x6a400c844d01fe 0x2aea07fc1b10572 0x1614345885f0362) (w 0x207207fc07d01fe 0x1c3c3d18311117a 0x304418803d067e 0x3e4092854f0252)) (q (w 0x17a4424866501fe 0x1a5434586930ba6 0xae40d481b10b0a 0x1f4505403d8032) (w 0x34c34e40ff807a 0xe1c02c83068363 0x70428384d90416 0x6436882cb0dbe)))) (q (q (q (w 0x1f4373803d0da6 0xa762bf86e08487 0x1f401e86d30486 0x90c152829c8487) (w 0x1f436980ff0dd6 0x1f436840ff807a 0x1d0c31181b08487 0xd3412182cb058a)) (q (w 0x120424186eb0d92 0x1f4369801901fe 0x110456740ff807a 0x90e16588b88363) (w 0x1f45a384890f31 0x120401e85c6853b 0x2c14163429d853a 0xbb404f83191176))) (q (q (w 0x2b7432642d18596 0x15942b3820d03d2 0x16342c780590b6a 0x231c06080d30256) (w 0x12c416582c505a2 0x161434a85e906aa 0xd34069814e85a3 0x1e9416582c511ea)) (q (w 0x199a064c0c910f2 0xb1447a86fd01a6 0x3244cd87bb0fa2 0xf454c87ae8193) (w 0xe5c0ad8844829f 0x1614349863f084e 0x12243d9814f0f6e 0x45a0a7c57b007a)))))))) (q (q (q (q (q (q (q (w 0xd1c31141138226 0xb1408982d0822f 0x3240a7899b0f76 0x113424484810906) (w 0xa7407f803d0032 0x15dc3d840c98d1e 0x1862089c0c9007a 0x1a542f482230582)) (q (w 0x2aa425c868b1092 0x53e2c286930cca 0x53c37b80e11769 0x1ecc14e807d089a) (w 0x3fc01e81130f76 0x3245cc87b080fb 0xf601e807d0902 0x15fc382814f104d))) (q (q (w 0x1a2c42f857b093e 0x90c06480ff0b0a 0x1f600c829d007a 0xf403e84810b2d) (w 0x23ec0d4403d8192 0x13cc01ec0c9007a 0x504337803c80fb 0x3fe5a386e08193)) (q (w 0x1ec43938863104d 0x644f882508227 0x1ebc55e889c8283 0x1e8c0a085ad09d6) (w 0x44c01486611092 0x16b459d80cb1336 0x13ac2268553053e 0x6407f82db007a)))) (q (q (q (w 0x13e403e80c90f3e 0x1e5a064c78d007a 0xf44bd85ad10e6 0x3263c680c9039a) (w 0x32e01e84ed0fb1 0x21aa07fc4f90f6d 0xeac46f40cb8196 0x198434f84b90ca2)) (q (w 0x1e6424088611116 0xf4275878b0f46 0x32603e80cb0192 0xea2065c07d0f31) (w 0x96436f41138b42 0xe8c3e34141965a 0x50400c414f8dc2 0xec425c41418192))) (q (q (w 0x2eac2f186610252 0x56e07c803d0902 0x2060ad80810fa1 0x120448488cb0051) (w 0x1eec3d881e5053e 0x504040873d0f4a 0xf427580190226 0x1a2a014c07d0192)) (q (w 0x15dc40940818e92 0x204a089c019165a 0x10a43564141965a 0x19840e784b9041a) (w 0x1b7c43088d905b2 0x12041918a0d04ce 0xf400c84eb103a 0x640898141165a))))) (q (q (q (q (w 0x44e014807d0192 0x44c0adcb2d0f5d 0x62089c0c90032 0x2cb440e41418282) (w 0x640a085770d56 0x1f4014811302b6 0x2bba014c0c90032 0x13e43e6407d89b6)) (q (w 0x229436f41138746 0x53c08986cd0daa 0x21e43e2407d80fa 0x114c2aa86548227) (w 0x2eac33084b91032 0x3e4089881d0902 0x1f600c803d00fa 0x13e43e687651149))) (q (q (w 0x1f43d7411395de 0x32401e80190226 0x272c01e407d8052 0x53e577803c8283) (w 0xb643a98b2f0415 0x13ac27c815b8dce 0x13e42bb883683cb 0x53c0e181e50d56)) (q (w 0xf427580190282 0x324014807d01fe 0x2cb40654029807a 0x6601e801916de) (w 0x102c01ecb1309a1 0x16b4129856f06a2 0x2de203ec51d053e 0x14a2064cb6d0512)))) (q (q (q (w 0xd1c45d80cb8c46 0x5061658a0516da 0x78c0f489ef16c5 0x1e62111c2c50596) (w 0x15fc00c425189e6 0xa200cc14f0052 0x1f1200cc0190afe 0x1ff411c86df01fa)) (q (w 0x195c3e340298032 0x1e5c45387730f4a 0x185c00c87fd0052 0x3f610c8b8e8053) (w 0x201c022877b0f5a 0xc8c04f414f8032 0xbb410f87af0473 0xd544b3858d0dbe))) (q (q (w 0x1e5c30b814f0b56 0x6440240298052 0x1eb407e87fc829f 0x201c022877b16ca) (w 0xe5c47e40fd8032 0x147452780fc84a7 0x643ca40298052 0x298459f857081fb)) (q (w 0x112412a825d070e 0x14741a388dd058e 0x2e1412d86830562 0x1d4416680dd127e) (w 0x217c34a8603171e 0x1614349863f0d16 0x96600c80450ffa 0x112c12dc0c11701)))))) (q (q (q (q (q (w 0x11a403783b7070e 0x18fc39182590dba 0xe5c345869315f2 0x2e3c3bd844d0b0a) (w 0x3f400c80450ffa 0xd743ae82f884b3 0x17a4315812b013e 0x163a12ec5850d2a)) (q (w 0x171432742898a3a 0x201c5b28258853b 0x2ee4014c0290032 0x72e0e587c484b3) (w 0xa412c89670dbd 0xe2407b826a85a3 0xf6c38180630252 0x1bc2c8825313ca))) (q (q (w 0x1a542f4899d072e 0x1a4c31f868b1092 0x1df416888130b0a 0xa412c85ab115e) (w 0xa60148acb0ec6 0x20ba12cc8c50fcd 0x2e0436e426b8796 0x9ac57b843b0182)) (q (w 0x1f0c29780fd060a 0xe5c3bd80451016 0xe5c4cb426b8032 0x1a2c46280190336) (w 0xd542da85930b0a 0x1143bd880d04d6 0xa45348019100e 0x1e2429787e68337)))) (q (q (q (w 0xb461a1854284d7 0x1a2c12cc52f04b1 0x1e8c33c82db8b0a 0x267a17cca6905a2) (w 0x1efc292819d062a 0x2f0a17fc7bd111a 0x1f4415284791506 0x2212183c46705fe)) (q (w 0xc1c36a865705b6 0x1e6453482f90f9a 0x1dbc0cd80290f2e 0x1f1c16d87cc85f3) (w 0xbe419fc5af1016 0x66c0148a690032 0xbe44e1819a85f3 0xd260ca84c485f3))) (q (q (w 0xa9448e84790e36 0x10ac359857b0fa2 0x195c4f287a50832 0x18fc3e283070daa) (w 0x161434586931092 0x1dcc3e387cd072e 0x66c0148a6905f2 0xa45348019067e)) (q (w 0x1fcc44642f98336 0x1e8a19fc279060f 0x1e7c13c833f082a 0x1a4418686950c56) (w 0xd36534876f0b0a 0x1e141358aa715ad 0xe061cb868b118a 0xa40cd834d05f1))))) (q (q (q (q (w 0xe164b386ce869b 0x1baa1d1c9670dcd 0x1a543158967060e 0x8cc1ae430784f2) (w 0x2b4454083df0ce6 0x8ce29784010d7e 0xe141d18279060e 0x217c34a862b0dae)) (q (w 0x1614348830d0d16 0xe8e5728634870b 0xea603181290712 0x1afc1008a8115bd) (w 0x27fc13c841d0a5e 0x27941ed83a90e16 0x267432b806f04a6 0x18fc18683850702))) (q (q (w 0x1a442f4860310be 0x161434a868b0d26 0x29a41a688af072e 0xd3617c819b0052) (w 0x66c1a685a31039 0x8c458f86de8703 0x1ebc1ef8673006a 0x100435f8ad11502)) (q (w 0x9e41c08b190a5e 0xc343be899d1032 0x1a2c348860310be 0xa453485850d2a) (w 0xd63cb819b05f2 0x8c6462826b0f09 0x28441d985190b95 0x75c012856c84d7)))) (q (q (q (w 0x279449782010846 0xe5c2c8806f04a6 0x11e40d284c08703 0x1064215883d0d8a) (w 0xe04375846704d6 0x180c1cb883704f2 0x18fc34588490d2a 0x1614348830d0d26)) (q (w 0xb3459441a5933a 0x1b9c233879f01ba 0x1c2a135c7b70e5a 0xf6c3cf83a913f6) (w 0x1bc12989e5070e 0x1a542f4839704d6 0x2be44ce86930c7e 0x1a2c11881a51632))) (q (q (w 0x9ae53485850b46 0x69413582790465 0x217c1868231133a 0x1a5434586910c56) (w 0xd42d18a690b0a 0x66c014850d069a 0x696409803585f2 0x1b844b380350f31)) (q (w 0x2342118c19b006a 0x193a119ca1114a6 0xd7438483990eba 0x270438283a91702) (w 0x6dc11984230f32 0x209c118806f0402 0x18fc18681a5067e 0x1a4431585e90c06))))))) (q (q (q (q (q (q (w 0x9e42c286950d26 0x1dfc3ef881f1046 0x14340cd82f9006a 0x1e5a014c02914d2) (w 0x66e36f803592ce 0xc341ee8ab50abd 0x1b520d2c52f0d22 0x8ce168823185fe)) (q (w 0x1baa0d2c1a50b09 0x66c0a7426b90da 0xb4628587388337 0x1f140a789c30f2d) (w 0x16ac04a800685f3 0x2a9a04ac797000f 0x174c07c83230586 0xb0e345885f0d2a))) (q (q (w 0x1b6445d80d316c5 0xb2c16286230d96 0xd2c53142ff8ea2 0xbfe3a882ff067f) (w 0xd2e39e857b0ed9 0x53c1aa87550129 0x50204ac02905f2 0x1ebc3cb8755058a)) (q (w 0x2540df82c30e4a 0xa42c2814f0b56 0x2565b782f90336 0x506092875d0665) (w 0x91c3d780f9073a 0x22bc5b6857b0e06 0x206440e85a30f2e 0x20143ed8755102a)))) (q (q (q (w 0x1a542f4862b0032 0x2d4c2c2868b1092 0xd3617c819b012a 0x34c0dd81170cf5) (w 0x27c17688c7091a 0x1e7c39682cb058a 0xb1a1c0c7650f6e 0xb14111833f0196)) (q (w 0x1c943d787971472 0xd340df82c30eaa 0x66c04a8b530b0a 0x25601481f705f2) (w 0x8c4056c3430159 0x67418a81aa8197 0x149c44685a308ce 0xaec273419d8f7a))) (q (q (w 0x36452d422394e2 0x88a06cc7650f9a 0x3642978223918a 0xa404a8acb072e) (w 0x1e5206cc8490572 0xa404a86dd1592 0x9ac46942318032 0x2b2c00c880b0196)) (q (w 0x32c06c8ac68197 0x36604a84f30462 0xaee3cf89c30f99 0x3642cc866b0fcd) (w 0x32c56582bb0a5e 0x36604a84f30462 0x64444080bb0f19 0x36423c8bc314fe))))) (q (q (q (q (w 0x32c2c982bb054a 0x8c42338acb03ee 0x111205dc029012a 0x2c9a065c46704d6) (w 0x1e7c44f8a5b05b2 0xae448280e710ae 0x1a2c424885f0646 0xb6c15040d98b0a)) (q (w 0xd540ce80cb01b2 0x2b2c27984670176 0x2ee01480950462 0x156c20c834912b9) (w 0xd3c251859f0a5a 0x18ac186883b0d92 0x1b9c54486950d22 0x223428c8b6d05da))) (q (q (w 0x1b3437587bd0b46 0x1a2c12c80cb8da2 0x1b2206cc6e70b0a 0x1bac152848f022e) (w 0x34c187857b0d3a 0x1e9c1628add0596 0x270c36a80d90da6 0x2ec36686e70da2)) (q (w 0xa427982311596 0x73c54840bb812a 0xe5c2f485cf112a 0x2a8c06085850d2a) (w 0xc1416a8833050a 0x1f0c3ca81c105ea 0x29ea06cc0190ea2 0x15ec3d68191872e)))) (q (q (q (w 0xbfc3d642318032 0x6fc16182a18e46 0x16143ca82311022 0x366279801901b2) (w 0x2b2c05689c30f45 0x15ec0c887a4815b 0x6440580ad0fa2 0xa404a80bb01b2)) (q (w 0xa941b28960815b 0xb444e1879f0f16 0xc3c1c7871a8323 0x2b74165848f01a6) (w 0x1e9415287a7058a 0x6443a087cd0f1a 0x364565839714f6 0xa404a80bb015a))) (q (q (w 0x2ec06c8acb15de 0x1f8a056c029012a 0x42a0c8c8370b46 0x1d74485410b9092) (w 0x8c62fa85f90b7a 0x774136824f06b5 0x7762f4862b0462 0x27fc12183ff0f75)) (q (w 0xc641a58b0e8463 0x2b7416582ed06b2 0x128c49e828e854b 0x1eec48481dd0b46) (w 0x8c415281a90e7a 0x171c51880e701ee 0xe5c2c8810b0322 0x36456581f70032)))))) (q (q (q (q (q (w 0x231442486950c56 0x19ea085c5850d16 0xb2c3d380d30c46 0x1cb43cf8319058a) (w 0xb0c12c83810f6e 0x1614345810b037e 0xa404a80d91596 0x2b2c57780bb015a)) (q (w 0xa404a80bb01b2 0x1e62056c813012b 0x25440386e112ce 0x45c34c40bb8032) (w 0x2d8c24680d30376 0xb141658b0711ba 0x1d6407380f90f62 0x201c4e1879881b3))) (q (q (w 0x502085c019012a 0x91c07c811796c2 0x60c2bd88dd0f62 0x209c2d1888d0f32) (w 0x208c3ac881f0fbe 0x6440380ad1596 0x1a542f485d30c56 0x25408587c70b0a)) (q (w 0x24540a041838176 0x1743d387b10646 0x1f7c09281290182 0x288c3d84191903e) (w 0x3640c887050486 0x60c0df87270f32 0x18ac2e985e910be 0x1f1c2c286950d16)))) (q (q (q (w 0x2b456588230216 0x25440380290176 0x2b2c57740298032 0x2544038029015a) (w 0x9ec03440298032 0xc74177809e80d3 0x161c55688dc812b 0x2ee1918af0815b)) (q (w 0x36604e85770051 0x1dca01ac035029d 0x1a542f489c3121e 0xd436f80f90b0a) (w 0x1eba085c797029e 0x281408581838396 0x6463cb814f0b56 0x53c2d582170dd5))) (q (q (w 0xc8c57886de8397 0x1a2c15c81530396 0x1e5c0a780350b0a 0x29420a9c19106aa) (w 0x72e0a785ab043e 0x77612e80f70251 0x1bdc2c6806f05da 0x17a436987710f66)) (q (w 0xa210bc5850d2a 0x72c10b82318afe 0x22bc0c8815306aa 0x1e5c0a780350b56) (w 0x60c169877c82a7 0x161434a85e90dbe 0x1e5c2d58a05006a 0x87c4664183829e))))) (q (q (q (q (w 0xbb411c814f0b56 0x1e5c0a785ab0b1a 0x54c060818306aa 0x72c2bf82168323) (w 0x3040c183550322 0xa42d588af02a6 0x54e0a780350f2e 0x1e5c4e182310f49)) (q (w 0x1e92085c10b029e 0x171457141838afe 0x49406180c500b6 0x6465d684b506f6) (w 0x1e240db8279163d 0xbb444682b7106e 0x180c2f4862b0322 0x1614348830d0d2a))) (q (q (w 0x3e405d81919172 0xa415c82df0336 0xd42c2868b0f2e 0xd541da8153029e) (w 0x15ec3c441cb8216 0x9e45b942178ee2 0x1a54315857f0f6e 0x42c1da81530b0a)) (q (w 0x87e01481cb042e 0x1bc3f989890401 0x87c2d1883704f2 0x180c3158797042e) (w 0x54c0a785850d2a 0x66c0e5810b076a 0x1d7448585c48397 0x1a542f481dc842f)))) (q (q (q (w 0x1bc38181dd8b0a 0x1614348830d096a 0x80210fc31105da 0x1a54301806f153a) (w 0x87c15a81b70b0a 0x1e5c0cd81cb0efa 0x72e08583b502a6 0x87e36783070dcd)) (q (w 0xa410f8b811759 0x18ac471421f8b0a 0x1b9c5ce82790d2a 0x2d3a118c5850d9e) (w 0x90e06085e91206 0x30410f82311702 0xed40a9810b0396 0x161434a87970052))) (q (q (w 0x2db201ac14f006a 0x1a085c221043a 0xa401a8b71114e 0x1e0a785ab0f2e) (w 0x8220a9c50b0e81 0x13a43a58b090556 0x32414a8541085e 0x259c36680c996da)) (q (w 0x42c00e85050b1a 0x3220e5c5ab140a 0x2814085801d0a0a 0x15fc39e40c98b56) (w 0x326064858c8217 0x161434580bb0216 0x11342d580070396 0xd43cb814f0052))))))))) (q (q (q (q (q (q (q (q (w 0xaac106400785f2 0x1c40c40358412 0x20c408b870e800f 0x45e15c81a901f2) (w 0xc4404f831f0aee 0x17a42e9862b05da 0x20720e5c5850d2a 0xa400381cb111a)) (q (w 0x66c17c8797029e 0xbe42c2868b0176 0x3b410b40078336 0x1c2bf87ae8397) (w 0x72c32740078052 0x85c30641cb824a 0x9b42bf81a90f66 0xd6c07b80ed05e2))) (q (q (w 0x18ac0928095013e 0x2562c286950bd2 0x366014801901b1 0x66c0e687550191) (w 0x11344e585ab16d2 0x1e003814f0052 0x3262c784cf0569 0x1f0c22688bf175d)) (q (w 0x2ec2076c01901fa 0x2a2434a85e905a6 0x3b406080dd0dba 0x11401487fd101a) (w 0x3b600c80fd0ef6 0x25c20c873f0151 0x6342c788dd015a 0x1d4413382770d76)))) (q (q (q (w 0x19c14e40ad8ef6 0x8041ab814f83a2 0xbc1cc80ad03f6 0x1c8c07d81b7070e) (w 0xc8c58d84d309a2 0x2e3c280851d13e2 0x20243eb8029000e 0x174c31580fd008a)) (q (w 0x1a2c42486950c06 0x13fc2c286930c7e 0x2b60aa80190ef6 0x2b40cdc5770b69) (w 0x3b41aa80450052 0xc441448006815b 0x2b40cd80190e02 0x3f45d880ed06aa))) (q (q (w 0x11600c8029008a 0xdfc0fd814f0401 0x210c36e40ad89fe 0x1b740378bb10032) (w 0x1a542f48029008a 0x643bd84ff0b0a 0x1f0c4528794808b 0x643a880070052)) (q (w 0x82c03a86d881db 0xa820a7c2d90ea6 0x15dc40881bf0176 0x53c36e85850d16) (w 0x3f4596880d09f2 0x11428181c301da 0x11601480070032 0x27409088210465))))) (q (q (q (q (w 0xa400c8b75168e 0x3e44f040ed800e 0x1b5427f80fd80de 0x259c2c683050ee6) (w 0x3f20a7c04501da 0x16ac3b986d514d2 0x3b44b3814f0b5e 0xc140c1414f808a)) (q (w 0x3b40a780290b1a 0x16bc0c140ed808a 0x53c014804501da 0x2d1c0ce809c81db) (w 0x6600380290032 0x6a453482390321 0xb7c36780f90572 0x6401489670572))) (q (q (w 0x27602280ed06aa 0x32c373827906fd 0x77448d837e8197 0x32c03780f90322) (w 0x18ac186809d096a 0x29a42c286950d22 0xae416f88b90352 0xd5400c802912ce)) (q (w 0xbb4565804501da 0xb7c1588045000e 0xd5400c89670572 0x2e7204ec04501da) (w 0x1141aa801912ce 0x1eea0a7c0ed0052 0xa437b857703ba 0xd5400c831105da)))) (q (q (q (w 0x12d40a7806f0afe 0x1a441868b4f133a 0x1c5658a690b0a 0x114076809d0052) (w 0x60e0e3836c829f 0xa20c8cb9d0051 0x9e4483419b969e 0x66c0c8806f0402)) (q (w 0x6dc2c286950c06 0x53c54782b514d2 0xd5400c8967013a 0xa4003804501da) (w 0x17941918bac813b 0x32a0a7c6cf01f2 0x18ac2f482d31596 0x53c27f85850d2a))) (q (q (w 0xa4003896705da 0xd5400c809d0182 0x1b3a065c04501da 0x29a42c286950486) (w 0x2b40db82ae829f 0x1b1c373803904f2 0x53c16984b50d3a 0x17a4301830d01f6)) (q (w 0x1a54348862b0ba6 0x29a410f85850646 0x6a416f80cb151e 0xa400389670572) (w 0x38407180d30182 0x3b41aa8019013a 0x2e045ce40ad808a 0x2b406080290336)))))) (q (q (q (q (q (w 0xd5400c8967013a 0x2bd200cc04501da 0x25c01a80af00b2 0x2adc3598287032a) (w 0xc4446e801d005e 0x27c438d838705fa 0x1a4c2f488490c7e 0x3e454486950d16)) (q (w 0x6f43d380c90f4a 0x54c4e182eb0a06 0x1e945d18a88805f 0x1f4401780c10afe) (w 0x1f3408986d50aee 0x3644b389c31596 0xa400380450032 0x79411c86ea805f))) (q (q (w 0x17a408b403585da 0x2a2434a862b0ba6 0x2ec447409d906e 0xbb401a809d0646) (w 0x28ea01ac2470622 0x290c5cb875d01ee 0x2a2434a862b0bd2 0x1bdc3d987b70f76)) (q (w 0x237400e80350da6 0x6f417682fd0622 0x760d481c10a06 0xbc4b387a70192) (w 0xbac0228acb0aee 0x6428181c301b2 0x7201ac029000e 0xbbc525401d8afe)))) (q (q (q (w 0xc3458e809f05e2 0xc8c34a86910ba6 0x56c13586c70b0a 0x2760fb86e303ca) (w 0x2e7c41b8ba11511 0x140c26d809d01f2 0x72c521409d8182 0x1a54192862b0bd2)) (q (w 0x1eec27c8a89012a 0x1b4c37b87b30f6e 0x7456e81a9013a 0x3841c1803903d6) (w 0x15dc01a80c101a6 0x146417581c31596 0x259c28181c109a6 0x1c022801901b2))) (q (q (w 0x2dc200ec02f0052 0x13e42c2868b0176 0x745a286cd0216 0x6406c8967005e) (w 0x1e0148007008a 0x228200cc5c30c21 0xca42cd401d863a 0x20a421382e08053)) (q (w 0xd6071894e805f 0x1163d985810ff5 0x10fa04ac29b0449 0x12fc1e483cf06a2) (w 0x1f0204ec4c3032a 0xba40b040ad800e 0x130c2c6844508e2 0x3bc2e4409d813a))))) (q (q (q (q (w 0x1e4a064c3c301d2 0x274457800708c6 0x36616788ba8197 0x1ffc071cacb0fed) (w 0x1c3c940ed89f2 0x22ec0b8847081ef 0x10fa07dc2cb068e 0x38e1e483cf01c6)) (q (w 0x1740f181410f55 0x14b43bc812904ca 0x156c50880e704ce 0x17a4186818106ba) (w 0x1a5434883190c56 0x25c3ff8a89013e 0x131420c80e30ac6 0x162428c858d05da))) (q (q (w 0x3b412387fb0fa6 0x200c19187aa81c7 0x1ffc3bc8a8501f6 0x18ac1ae827d04ee) (w 0x1d342c2809f0d2a 0xbb407181950d72 0x16343a688dd061e 0x15ec40140e381da)) (q (w 0x27c19083270f56 0x3b4071872101f7 0xbb400386ff0db6 0x3dc4e180ad0b1a) (w 0x119c04e84630196 0x9841a940cb813a 0x3ce079885881c7 0x1e4a085c0070e99)))) (q (q (q (w 0x44e00389c30b02 0x45e269823d06d1 0xe9a052c1590149 0x2720a7c4070022) (w 0x14d42ce409d892a 0x6c0924153890a 0x38453741598252 0x58612482bc82b7)) (q (w 0xc8c0b8c5790ccd 0x197c596864a8323 0x2a243a284ff0cf6 0x29bc344419b8b0a) (w 0x10ac0fc419d800e 0x32e24c80ca837b 0x6fe30786750a35 0x70e16a89390561))) (q (q (w 0x1a620e5c06f13c1 0x14745ab41cd8a5e 0x7762be868883a3 0x1c3b441e5800e) (w 0x12420fdc74d03f3 0x6cc26942098cb6 0x1a2426e8738841b 0x7e400780090026)) (q (w 0xe6c27341f98d9a 0x15e434441db83b6 0x1db42cf85b7000e 0x4c004852d0b2a) (w 0x87618c8479001e 0x1a2410fc5790ed9 0x3c0098009000e 0x1d1c512815c8443))))))) (q (q (q (q (q (q (w 0x8843b442318ebe 0x156c13a83e50462 0x12c42a9821d1572 0xc344228ad9084e) (w 0x13e41aa85850d22 0x494299812a843b 0xad424680c1019e 0x190c322864f0e72)) (q (w 0x1d1c0d9800f0012 0x33e17681f90ebe 0x1db210fc485043d 0x6642bc857d039a) (w 0x1a2410f80cf08ea 0x9b439a8769000e 0x18ac2f4835b04f2 0x2b64422869508da))) (q (q (w 0x4c27c809f0b0a 0x1d7c3a3800f0012 0x9fa067c21d084e 0x12040ee40198032) (w 0x4c0048ad90eda 0xb442864199801e 0xc341d28519041a 0x109c2a985850d22)) (q (w 0x13bc3b480cf0e82 0x4c0cc86990a5e 0x33e3b6800f0012 0x16620ccc5790215) (w 0x33c32641cd8652 0x3c00980090332 0x65c26340cf8ed2 0x15e40d2876c8333)))) (q (q (q (w 0x1a24067875108c6 0x4c00484ed000e 0x132c28441a5801e 0x29740ce82ad040e) (w 0x1c34481b50366 0x163400780130012 0x69413382790e6a 0x33c3a8855309b6)) (q (w 0x4c00481e4833b 0x15f43ac41a5801e 0x240038689033a 0x16320cec00f0026) (w 0x86c0ce874113f2 0x17140808358833b 0xec032819101d6 0x17a4165812b0d2e))) (q (q (w 0x27d434a87350c56 0x1d1c27c819b1702 0x2400386890ebe 0x304326800f0026) (w 0x7e40d9894b056a 0x1d440ce85af0cba 0x4c0078017019e 0x64404f41018012)) (q (w 0x1c34485810d2e 0xbb400780130012 0x4040d2869909da 0x1d440ce85af0cba) (w 0x24009800f019e 0x9f41ae41018ed2 0x33c0ad87508323 0x1a5a067c1fb0202))))) (q (q (q (q (w 0x33c3a241018b02 0x33e0098009001e 0x1a6208dc11b0b81 0x13b42c2419b8afa) (w 0x1a620cec57d0d32 0x217c0d2c57d10ae 0x199c191819d0d16 0x9fa080c1010af2)) (q (w 0x184c3a781f71672 0x1344302860f0a1a 0x156c46a8519045a 0x19242a984271572) (w 0xf341c183d306fa 0x199429780cf078e 0x1614348830d0d26 0x676242869909da))) (q (q (w 0xe0c0ce8a5d1585 0xf1c1e983cd0202 0x1a5c2be832d0652 0x1a62080c0cf0b02) (w 0x1a2c080857d03ea 0x15f434c84ed0b0a 0x13b40cd4101834a 0x1a2c42f81008337)) (q (w 0x4060b8819b0b0a 0x27cc0b8c0070cbd 0xf4c1e683c70202 0x15ac0954101819e) (w 0x7a4102419b8252 0x1ec344419d8596 0x2b4c2fe407580ea 0x69623f864280f7)))) (q (q (q (w 0x6d608a81190ccd 0x776207841308c1 0x4a20f2c06f142d 0x2c7a0fdc05d0082) (w 0xf6c1c4420589fe 0x4b412a87b4841b 0x11c2096c091081a 0x3942228495017a)) (q (w 0x2f6231844514fa 0x41e08881070e89 0x1d5a088c18f0f19 0x39210dc1d50ce2) (w 0x109c56840e5800a 0x1e6427b879f0fc2 0x24b40fd819a843b 0x1e3c368806f11a2))) (q (q (w 0x1dbc13c842709fa 0x18ec34386030bd2 0x1dbc2a9821d0d02 0x87e2c0878a843b) (w 0xfea10ec21d0f19 0x3dc3d042218292 0xa3449d889c81ef 0x8ce2be82508463)) (q (w 0x228211ec48715b1 0x8643c642439372 0x1b435880a90346 0x7540db807b03fa) (w 0x1e2c08b84d3046a 0x160453a839100a2 0x1e641198afb08c2 0x1e8c432876f0afa)))))) (q (q (q (q (q (w 0x11941c681070af2 0xbb4399878c80f7 0x1e842c783510b5a 0x45e2c286950c56) (w 0x219403d84a50e2e 0x8cc23285790f46 0x96c222407b9626 0x1ec36882358ede)) (q (w 0x1a8c0ea878a8493 0x2e0405a85bf0b02 0x161434a86030f1e 0xe6c32281290466) (w 0x23441db83f70842 0x1a5434985e90c7e 0x92423187950b0a 0x1e64119879b0f1e))) (q (q (w 0x2c4c23583870afa 0x1dbc03d86d100de 0x6dc43384d280f7 0x8cc2c0878b03ca) (w 0x1a54301857d0f32 0x8cc23286d10b0a 0x8d4124c76f0aa6 0x10240a78460846b)) (q (w 0x7742698369047e 0x8d4368810710ca 0x15f403d83cf0492 0x163a03dc38b071a) (w 0xc8c3d082330612 0x16043c585790f46 0x1e3403e87a0829f 0x219c03d8465029e)))) (q (q (q (w 0x1742df407b8aa6 0xb9425d407d80ca 0x77642f8856829f 0x8d625284a907f5) (w 0x9a118c5ad0461 0x9e1458193012e 0x22ca11fc4870971 0x61444b8181028e)) (q (w 0xeec01f839e8493 0x61c08d42518766 0x966197878a8237 0x90a12ec5bf1399) (w 0x8ac42f832b12e6 0x28342c2809f0d16 0x1962121c487064e 0x4a405a85c9018a))) (q (q (w 0xcd2130c3c30256 0x1bc3b781e9059e 0x1e2c113826100b2 0x247c198832f1142) (w 0x143cf879b0f1e 0xcac34a85e90072 0x162c2868b10be 0xc640cf85ad1711)) (q (w 0x11cc4b986f50f42 0x1614345885f000a 0x1e3415184870e72 0x1e3c3cd841b0486) (w 0x12dc11984270f3e 0x121c52486b11552 0x16b45d24005847e 0x33201cc7390f42))))) (q (q (q (q (w 0x33608380db08ca 0x2b643cf8867022d 0x1c5c3cb84431626 0x11e424a82350f2a) (w 0xe2c2bc87a30466 0x11943cb84431626 0x1dbc283807a81b7 0x139427081d50fc2)) (q (w 0x1e5c2be87990466 0x1e2c1c883cb00f7 0x110c06d858108c2 0x1e8c11980cd08ca) (w 0x7cc3ca40db8af2 0x442083c4790936 0xcbc38b81811562 0x19b435085990632))) (q (q (w 0x11841c8841109c2 0x1e643cf87e1020e 0x1344283876e820f 0x8cc272807b03aa) (w 0x1e8428e857d0f32 0x11841c883cb0f2e 0x36c2c0878b020e 0x8cc2bc87a30afa)) (q (w 0x247a03dc465019a 0x11e42548717065e 0x36c2c0878b00f6 0x1ee2bc87a30466) (w 0x2ea2066ca41149d 0x121c25b40db81be 0x41e1c5879681bf 0x23841fd41118886)))) (q (q (q (w 0x46423083a1022f 0x36c0028717046a 0x1a4c3328111088a 0x8cc03d86d10b0a) (w 0x3600680e483e7 0x194072c8db0c89 0x1e3c1fd83f5145a 0xcc23842278f36)) (q (w 0x16043c582270886 0x1774088873908c2 0x17a409586930cca 0x27d407385850d2a) (w 0x30411986d10dea 0x1ec22281f3001a 0x3a4032825c801b 0x3423c82350e2e))) (q (q (w 0x1bd44fa812b0076 0x1a4c2f4866503e6 0x1e6c3c785850d2a 0x304119807b0da2) (w 0xfea006c111088a 0x87a019c4950936 0x27d403d86d101e2 0x30411986d10077)) (q (w 0x27d436840e980f6 0x7ce11980c100f6 0x1ac3588195124d 0x7cc07384610256) (w 0x1c5c2c286950bd2 0x8cc03d86d101d2 0xcc22283fb0182 0x2f4088800d0f2a)))))))) (q (q (q (q (w 0x343ca807b02aa 0xee01d8716817b 0x8cc03d86d10a62 0x1c5c197885681d3) (w 0x118421c81190f3e 0xecc03583910d62 0x1a4c42f863f0776 0x3a420c85850d16)) (q (w 0x110c3cc878b070e 0x1bd406d857d0b02 0x343ca8033017a 0x8cc22280c10222) (w 0x5f2006c07b0da2 0x24446080571156 0x602019c1870232 0x1e3417b80970682))) (q (q (w 0x112435b82ed0472 0x1e2c00682330e72 0x15e06d81870b02 0x1b4402b80e70249) (w 0x161434a85e900f6 0xce39c80330466 0x1ac4332823f0e2e 0xe441dd805913da)) (q (w 0x18fc468876f0766 0x118c3ca85850d26 0x3403d86d10466 0x28b451b80e4817b) (w 0x2f437a85dd13ea 0xeec03285810f16 0x199431f879b0f1e 0x1b4411985850d26)))) (q (q (q (w 0x34231879500f6 0x39646d821e817b 0x12e451380e980ca 0x1e3c4fa8a2d0256) (w 0x199434a85e90f36 0x1b4411985850d26 0x34231879500f6 0x2f63f780bc8223)) (q (w 0x2441d0822102f9 0x2f406d80330232 0x16403586b1030e 0x1a4c332823f0e2e) (w 0x1ec36882330b0a 0x1bd400684630f2a 0x1a542f4812b0222 0x1ec36882330b0a))) (w 0x2f45c0876e817b 0x5ec07b0da2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2435096330065307287556),(2,871574774061147922157755686937),(3,2072663),(5,119860593524869),(6,118761685680255),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,262462633281657466569179332624),(14,21103644591356310488466182758950354988),(15,12102523335812707876934),(19,515044718680813029445344657553),(20,1720444882952609847),(21,8412544059460069523593),(23,1657456611449176161),(24,103366442524805),(25,302206468844542886189717072533062132162580),(26,125906430894213),(28,132504104632494),(29,7932910686496432005140),(30,1062977070777974990),(34,7181353014),(41,13577312602189103489072),(42,1652879341253935148),(43,4503227300635092202055863509237887),(45,1261038134985170951),(47,10920940892388331929607),(49,1261030437598470149),(52,89464680084040120937947153),(58,7895967656007152246870),(61,14429880473),(62,1787965337627672585),(64,1697904892637011999),(68,479170744036687511012086748975743252226077),(69,130302598054029),(74,8892168410377152118929),(78,9445872500154771898583),(79,57178967228476),(82,673467491848306707434458718216),(86,139102583783488),(92,262474118076930293647676858374),(93,15237582609869884022809),(94,67103316007396902856949780),(100,2150158270771006118226982751887364),(101,1153060607929049247),(102,9335137994166656082052),(103,1335409),(104,846764701547470995),(108,7121298996998146695318),(111,1585336894333091871),(113,9372022455321329352886),(114,119993820507387859185098756),(116,119993820507387859185098761),(118,1139534415145017430),(121,572004983512440852),(123,1753268),(125,7895674885192297185311),(126,468422193693663257),(127,131953610006582),(128,80273342496881),(131,13758931124),(133,16980295843),(134,689133764974657566),(135,869299743725289634),(137,139103321989303),(139,8191282222412546171037),(141,549710363957796167558068674705),(143,277332120402588641210264829996),(150,345764107516461581816024105375965100703879),(151,8195039304452594787686918367092765),(160,3568500366793346693032449944603238202729480198),(161,1477237858758156356),(167,57181114957904),(169,14093884491595690663998),(171,8412530502476195242009),(172,153933305790469),(173,123709488013469),(174,14905541226988472623148),(175,1585329197751574557),(176,1396149973036703791),(183,10551960982613777358867),(184,80273342496855),(185,463918594066292761),(193,129757741490309),(200,1441214007528095761),(204,77379554463065167451660447),(205,84627353320959184394584070),(206,55315034761450421757214855),(210,1002763471934474052089535889474),(212,1491011),(213,125908712882382),(214,170982581846078),(215,1400689310483095607),(216,626463251372917393179523915921),(218,9371914350785645805694),(220,89471284018418509091504132),(222,911223011752752159998190362641),(223,4021867631414518071340),(225,7121258459653295325332),(228,279808000370424893023302664236),(229,57177356312598),(230,1720444884026351671),(232,1139543212379906212),(233,2150190453584585897409895756611588),(236,13208337187765825708079),(237,13208364209916567019527),(238,1860056472676524094),(239,10847144907794660253702),(240,262474118076966323544475885574),(242,89464348038150891455676441),(250,1860056472676524126),(252,1335320),(253,153934245339143),(255,15101255813),(257,828762947890700311),(258,1333091880732491801),(260,2150173131189928875084353894891550),(261,76473118411300978417803400),(262,178126320082948),(264,53171412006152339592386521244270780445),(265,3910984495092619116572),(267,122414069709916001290829830),(268,4685941425712683999273),(269,4685981958108659130390),(270,4665429632222830456817478263382044),(271,14429880374),(272,7600977391659036942491),(273,1022571721747150195295640870967),(274,102266259734690),(280,9335137994714264248482),(281,14429880425),(282,1004420928095289503),(284,572014331643265079),(286,69826572460063),(287,1585336894332993567),(288,7674566190327676338225),(289,2576128494387740974112794529505311),(290,13154820229),(292,549698878498368492383027511438),(293,62126769537065),(296,812187197062890234389511913540),(297,99135754595085518851350553),(299,860289795288826018),(300,819754096751271967),(301,9999556633),(304,381133865108882176044598135225302042869766),(305,72846599139315178533879943),(312,9482765956958927716392),(313,17614198003342906389431285462293594116),(321,277330607695589446404865884176),(322,869296994543542434),(329,837766848812695697),(331,139104396026049),(332,1085473625552068770),(339,126457663250575),(340,1720444884026400827),(352,1585320401255981085),(354,100617462030469),(370,2891880),(377,67103315944335515105501319),(378,1031430430090764457),(381,851279847053607069),(390,3481969),(393,5152281742740121736583994464714894),(395,9298023808193663434908),(409,1000352269977598010409148071965),(411,869299742987010207),(412,1148524020670759074),(420,9445746397715199418513),(431,10920936392637465042952),(444,13154820249),(446,80273342496835),(447,11806488200064943972400),(449,887298196832829572),(457,188025011888207),(462,1540287703248461831),(465,11990775497364351410180),(466,1657386792662171728),(467,126457663250566),(488,139100905013276),(490,76169447894176891979350046),(491,119860593524899),(502,1153060606586691772),(503,1026924081281499293),(536,9445746397715132317841),(547,118210654806169),(571,32039965719552235623956508),(597,1135029716073299998),(618,138553096519884),(622,14429888665),(625,495453140528062505),(655,1085495068914524333),(661,138554573168781),(665,14647012062339038109705),(670,13503584177088541343790),(679,12618144956902162227225),(692,1441221704109482013),(722,1860056472005386327),(723,77077913200372033191690400),(732,1751936540138848260),(733,11437553313091718209561),(734,1769950938648330244),(735,1787965337157812228),(737,1751958533056086060),(738,1823994134176776196),(740,1842008532686258180),(745,3547447),(748,3547409),(749,3252501),(750,1585336894333083677),(751,212945636025492529259076435972),(755,3514649),(756,3547417),(757,1441187617906696221),(759,3547423),(765,3350823),(767,3449129),(768,2433128),(769,3547433),(770,1769972931565568044),(771,14352044320389790793794),(772,1783483730447679532),(774,1819512527466643500),(789,3547457),(793,3318085),(798,3481929),(799,3514697),(800,3318111),(801,14942340130748496445506),(802,14610298737421724516418),(804,80273342496875),(806,125354124558468),(807,14905446628856040898589),(812,262471399174585426130516852764),(814,864771401797632064),(815,138548264091780),(818,3514721),(819,1143994578694602878),(820,31435871654534059164729352),(829,1080944183911415920),(833,101167217877140),(834,103366442524825),(836,963850593599782998),(843,819735405523927094),(844,1035908187637710950),(845,1013428127618302111),(846,684627416702812184),(849,10920940888539839766533),(853,4685909891719199383577),(859,537325523583176502069211308166),(876,1008886589873487968),(900,1441221704109383721),(904,1153045214162182304),(917,17114824758),(930,98965845491844),(937,1031423831812808851),(942,14942159953224739758086),(945,15436415081),(947,1396149423549374502),(955,69824827285535),(961,10920940892388331790341),(968,1031425481885687956),(974,1135008823070081048),(979,1031424932129874068),(980,1148541615004549255),(986,59847953106111429574983815),(990,140204713017569),(1013,9445818456959444779215),(1015,1212485),(1022,1157564208629153856),(1035,13577312605488242360365),(1055,9297848146915528572982),(1056,1720444882952577055),(1058,7584096348),(1059,106115020071065),(1060,3383639),(1061,7047444454062500708488),(1062,3800452665381587591190),(1063,3383607),(1064,154485544902678),(1065,279253415144636436),(1066,1400689309610598431),(1067,1720444884228038718),(1071,3383679),(1076,1134995623226376222),(1080,14496997529),(1083,207264250781766),(1084,140204712665269),(1085,12101951383609444933640),(1086,14429880446),(1092,57180913590294),(1094,140204712927420),(1096,57429843203460139597349006),(1102,1153060609002873020),(1104,262470492037476332793191841836),(1105,103366442524819),(1107,140754468479157),(1110,12101573076292473487368),(1111,140754468380829),(1114,869296994543485073),(1116,139100570427549),(1121,2629736),(1122,3383655),(1124,227055460081686),(1128,12101532530699741241369),(1131,31435871776160389450563592),(1133,14647012062339038109700),(1134,1139514621721690274),(1137,1441221704109449264),(1138,3514711),(1139,846777897163399315),(1141,193521630584924),(1143,77378373727307818400473245),(1145,1261030437330010129),(1148,12101573072442370629657),(1151,16912465974),(1152,92368640614409),(1158,1769493),(1159,153934379556886),(1160,1265541734411264025),(1161,1860038328989442073),(1162,1720444884227702831),(1163,9371909852130196578344),(1165,8855139752659871146012),(1167,69825968455742),(1169,1441187618913329169),(1170,14496727109),(1174,10920940892388331929625),(1175,10920981424784978264089),(1176,108203546837467972772487209),(1177,72845455265533977341075592),(1178,1720444884228038750),(1179,123709488136340),(1180,869298644079460514),(1181,1139516821281816738),(1183,101167217803417),(1184,8301904129062719373460),(1186,12101573076290526978065),(1187,12101532530699741241361),(1192,111225861386506744800010288),(1194,1396163716931960851),(1196,1135039057156775977),(1197,122113314174702019078856733),(1203,15100977305),(1205,1135007172259405847),(1208,549694344805174999790585561236),(1209,1720444883154198590),(1212,1441214007528095785),(1214,1134994527540666500),(1216,1396149973036507155),(1217,3088681),(1219,869298094457921700),(1221,118210385412150),(1222,139652406165558),(1224,118207969411100),(1226,9372085532106606248124),(1228,14496997533),(1229,1144031963700273247),(1230,548905),(1235,15302582326),(1237,1605653),(1238,14905446628855839596585),(1239,1396185707164459033),(1240,118210385723456),(1243,210015244132399),(1244,1720444882952527919),(1245,1396185707433091110),(1246,869298094457921684),(1247,1135006621900095622),(1250,106115557138460),(1251,1139516820879220884),(1252,2302056),(1253,16107995241),(1254,980554901272097694702830632989),(1255,12987985065750416695304),(1256,1139516820879220900),(1258,17614157431096058850378155918396276740),(1261,1720444882952659003),(1263,141295700803648),(1264,57176282546184),(1265,468396903785332744),(1268,2435096331165020241924),(1269,108312969494662),(1270,12101532540045589946385),(1274,57176282546196),(1275,3088713),(1276,106115557138606),(1277,13154820253),(1280,1720444883154100286),(1281,55616491349509745386070151),(1283,72845418376549429549342860),(1286,572008834085142576),(1288,111225344855152482161532969),(1290,106115154485405),(1292,106115490029721),(1293,14496997523),(1294,1144052854421200991),(1298,122408425186410819356295234),(1299,119688342092277903713206338),(1300,11806425149670295044137),(1302,193520556679197),(1303,981897982156013608),(1305,140754468872397),(1306,72845455265533977341075596),(1309,153933305790471),(1311,1396151622303997977),(1316,193520556818449),(1318,1139543212245196964),(1323,207264452165712),(1326,15101255876),(1328,1049447026616762533),(1330,8412544059460069523588),(1331,720662261975318589),(1332,16107503721),(1334,274853518764904977228000968708),(1335,15101255828),(1338,999917878961578119),(1339,1540278906014588953),(1341,468422194700410905),(1342,1769605),(1348,3080305),(1349,1139543212447015076),(1350,981897982156251268),(1355,1697914238821498888),(1356,140204713058533),(1359,1135000025098764425),(1360,140754468479133),(1364,193520556818509),(1365,138548129570897),(1367,1441187619047546897),(1369,1441187618577842207),(1371,153933305790481),(1376,14429692057),(1378,1148522919883980959),(1379,3375208),(1381,139104396026081),(1383,76470978287233507569860753),(1384,111225344864159681416273961),(1386,1720444884026400823),(1388,7584096350),(1390,1031427681043259561),(1399,16108011625),(1400,1860034479021023257),(1408,13503521126143398363185),(1413,227056064118871),(1414,1396220894757969961),(1417,125908712800453),(1419,141303419248704),(1420,13909417045358889328681),(1424,10921215642752396894233),(1425,62870046285209169761992837),(1426,633898145016045481903791554720),(1430,1139543212245295273),(1432,1261021641035644935),(1434,1135007722082852996),(1446,153933305774097),(1450,933476915841682148304714448951),(1453,911162256478245234053829091376),(1454,111225344864159680141066285),(1463,15436906601),(1471,57176282529800),(1472,2751668244),(1477,3080233),(1481,846764701413154949),(1483,122113314269304002955452476),(1490,1153060605781196962),(1493,15237582615368918556697),(1499,213310356627460),(1501,1153060605781245980),(1502,1697926882869567510),(1503,1477262048617873416),(1504,1697904892435685401),(1506,62870046294216368882516103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696278 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6419b8085140d 0x60420b814701c6 0x160422f845b02fa 0x25206dc099030e) (w 0x1ce406d4095946a 0x106408b800d0b26 0x10a435884270f3e 0x342318795017a)) (q (w 0x4ac074864481c7 0x38c37a85dd13ea 0x1ec368879b0f1e 0x1a4c33286950bd2) (w 0x106c21082330b0a 0x342318795017a 0x8cc03d86d10076 0x38e22f800c817b))) (q (q (w 0x882074cbbd0b09 0x2660c0817f0132 0x1e340428a67013d 0x26043c5833d0236) (w 0x174c39c80990632 0x1743c780030dea 0x2adc35881590252 0x1a542f480c101c6)) (q (w 0x1ec36882330b0a 0x23c5914111817a 0x8fc0b687450832 0x44438b8487000a) (w 0x16434986650bde 0xc05b80b30dea 0x564094805d0f1e 0x1a542f48ab70d62)))) (q (q (q (w 0x8cc23187950b0a 0x2f403d86d1001a 0x121c193816e8167 0x61c0cf87170f1a) (w 0x1e3c37a80030166 0x4a402e81590bde 0x1a542f48ab70d62 0x118c3ca80bd0b0a)) (q (w 0x1ec368800d0466 0x2ce51389cc8007 0xc0618a2d0b7e 0x1e3c0ac812900ba) (w 0x17a403d86d10f36 0x161434986650d2a 0x8cc2318795017a 0x3945134003801a))) (q (q (w 0x48c4e7879b0f1e 0x199403d86d10006 0x2f42c286930c7e 0x3411984630f2a) (w 0x16fc0218bbe80bb 0x8cc3cd878f139a 0x17400684630f2a 0x48c05a80c1018a)) (q (w 0x199403d86d10006 0x2f42c286930c7e 0x10c0cd405d8466 0x2de21489ed0772) (w 0x106c18c89730c89 0xee42ed81870132 0x3bc02180c70e2e 0x48c3cd878f0002))))) (q (q (q (q (w 0x45a000c6f5016a 0x1e2c078871701b6 0x22b420c879f0b02 0x1ac4000819b0776) (w 0x273c02e86f5016e 0x199407180030246 0x1a4c2f4885f0c7e 0x2f42c286950d16)) (q (w 0x1ec36887390f1e 0x118c3ca82330b26 0x41c2244001801a 0x1b42001c0010182) (w 0x176119807b16fe 0x1e6c3c78a2700fa 0x118c3ca807b0da2 0x26600083d9001a))) (q (q (w 0x273405bc23305c9 0x1e6c3c7809900fa 0x34231879500ba 0x266001807b0da2) (w 0x2644fa80eb043d 0xc119807b0da2 0x1c5c17280048133 0x1e54119807b0da2)) (q (w 0x872002c00d08c6 0x51c3cf88b50526 0x2f14054817d086e 0x1440268005030e) (w 0x1ce422e857d074e 0x34231879500f6 0x26437a8087078a 0x215c3cf40058002)))) (q (q (q (w 0x254057404d8f32 0x51c18c804d086e 0x464048817d0302 0x1360c380870e72) (w 0x16403780330edd 0x13402b80e713c2 0x1b442c2868b10be 0x1bd4001823300f6)) (q (w 0x600280010132 0x8cc03d803b0da1 0x15f400040038006 0x1fbc4f640018006) (w 0x3042c286930c7e 0x4358806b00ba 0x1e54119807b0da2 0xe2000c00d08c6))) (q (q (w 0x17745dd40038676 0x1bc48780ef04c2 0x16b45d280d90ede 0xc34a85e90e72) (w 0x1e3c3cd82430f1a 0x2aa420d8ad90f3e 0x1e842c2823f01be 0x2dc368891f04b2)) (q (w 0x8cc000847908b2 0x1ec00684630f2a 0x1964321812e8007 0x217c4b98a0d013e) (w 0x1962002c5850d16 0xf2019c6430c9e 0x1e8429087970a0e 0xcc1ae89ad0ede)))))) (q (q (q (q (q (w 0x129434a862b0c86 0x276c213879f0952 0xc942c2868b10be 0x8d41ec841b000a) (w 0x423c80030e2e 0x3423187950466 0x163c6878f0f36 0x148451a81b107e5)) (q (w 0x1bd43d08187010e 0x28ca019c7390bba 0xcc00287a10b5a 0x11e405b8a490d62) (w 0x40018717046a 0x1e54213879f0832 0x1e5425b800d08c6 0x2dc23c800d08c6))) (q (q (w 0x11e405b84b90002 0x3423187950002 0x8dc12b400190fa 0xc8447f400385ce) (w 0x7443b24005864e 0x363b481b3019e 0x2e2a019c1010cf5 0xe603784ff152e)) (q (w 0x1de401dc0070f0d 0x24e40e28986807b 0xf24257404d821e 0x4245014057878a) (w 0x2c040b0805480bb 0xcec06c40558646 0x13619d804c80d7 0x6fa03dc5ad1541)))) (q (q (q (w 0x13dc12940958a22 0x2be289811e8133 0x58205bc4f703c9 0x13cc41240bd865a) (w 0x33e27f8786818f 0x130a06cc215062d 0x56c3cc40db893a 0x1ec206fc0070ff2)) (q (w 0x2542ad40e38b02 0xee410683b681cb 0x11ec23f847681df 0x4ec16c87a0820f) (w 0x35c0bf8145153e 0x43e13e88e28213 0x24da088c4f112a1 0xa141034117871a))) (q (q (w 0x46e16a81c105ea 0x47e40d81c10f41 0x24fc3d081c71035 0x51c08180be825f) (w 0x25c04882250cbe 0x40e04280d50ed2 0x200458c839300a9 0x154c21984d5094a)) (q (w 0x212434a85d3105a 0x1a2c42f802904de 0x9e441a893308f2 0x11e41ab88390b3a) (w 0x22444b88319069e 0x18ac3b48163010e 0x634345885f0d2a 0x21da02ac09705da))))) (q (q (q (q (w 0x197c40087b50722 0xdfc0a284790956 0x99c12a817b0302 0x25c02a80a91096) (w 0x18ac3b482ed05f6 0x63406a897d0d2a 0xaac01b40558e5e 0x6341f3816b00aa)) (q (w 0xc15a40d58e5e 0x135420481810492 0x22420acc18d0ed2 0x5640a481650006) (w 0x1da409d82dd01aa 0x2a415c83550f0e 0x1614397818d0156 0xbec0b540a981ae))) (q (q (w 0x5dc08440ab8ed2 0x6340b340d582ea 0x2ac16e80d50e5e 0x1cbc04b818d0276) (w 0x1e82055c2b906aa 0x197c0a2816505f6 0x6343b480ab00ee 0x2ae3978091012e)) (q (w 0x206a06ac105107d 0x41616c80d78f22 0x1a0c17480d90449 0x20d206cc0bf1146) (w 0x213456c88250a82 0xb1c13287b912d6 0x1cbc241804b008e 0x27e41b3836100fe)))) (q (q (q (w 0x1e1c01582b1006a 0x68c09f8941101e 0x992015c13d031e 0x14040f784e900a2) (w 0x209456c883504c6 0x27e41b3836111ae 0x113432f82b114ca 0x1b45558135019e)) (q (w 0xac3c381a30d86 0x203c0c7872f0906 0x22c26b40479282 0x206c1c681c7006e) (w 0x41401581a3026a 0x2b642ba88348057 0x10f422484cd099e 0xdac1b383cf0792))) (q (q (w 0xacc53282e902a2 0xac02380bf1146 0x68c0c7872f0906 0xae0828941101e) (w 0x1a5201bca570b09 0x23c54480a30bb2 0x169c0c0883512b2 0x12043978839068a)) (q (w 0x1da401b84790906 0x33c3c38aab0d86 0xe1c1bc403780b2 0x2c2c31c83b7008f) (w 0x15fc2408825072e 0x16406787b911fe 0x2504407802b0276 0x15c0c04051820a))))))) (q (q (q (q (q (q (w 0x1cbc0138337012e 0x20d42d388390eee 0x11343b48419084e 0xeea013c9f9101e) (w 0x1614349863f008e 0x228c3418051004e 0xdc03b80710cbe 0x33c015813b00b2)) (q (w 0x9e0828941101e 0x194c31e8925128d 0x120c0678aab08a6 0x63c40786c30e5e) (w 0x1e1c0d381310346 0xae01380e7020a 0x1ee201bc0351035 0x1ddc41c404781aa))) (q (q (w 0x11c56c88350b4e 0xdc4be872f0906 0x1da44388467101e 0x53a013c02b004e) (w 0x176413b8923014a 0x1a543618aab0c56 0x33c32f858500e2 0x1c3408280d90f0e)) (q (w 0xae3e780590ed2 0x12e40a789cf020d 0x18fc3f6882d1556 0x33c2c286930cca) (w 0x1cbc002809e806f 0x239c05f82ed028a 0x33c01b80710cbe 0xac0aa87cf00b2)))) (q (q (q (w 0x2a7c3a9881a800b 0x15f44004005800a 0x11e4fc89868057 0x14606780810b09) (w 0x200202bc967101d 0x15e441c40718af2 0x1fe190809e80ef 0x9e3e78847004d)) (q (w 0x12e423684750349 0x16143498665029e 0x106c16088a08103 0xd6c177808104d2) (w 0xd642f5895b145a 0x1a4c33286950c56 0x2ac054408b9716 0x29845aa408f819e))) (q (q (w 0x2b1422488390b06 0x40c02a8181056a 0x1c340478083010a 0x20b455786c30116) (w 0xb3406e87690fda 0x33c09b81390266 0x1e743e780510e5e 0x18ac23288010242)) (q (w 0x15c16b8b8b0d2a 0x28e43882d90f0e 0x1814033826f06bd 0x154c29e86770b7a) (w 0x14b4201859f0b6e 0xe741118b0b12aa 0x15dc412839703aa 0xc8c18f831b1072))))) (q (q (q (q (w 0x1fb441680a30632 0x1e7423288010962 0x174c06787cf0242 0x1a2c42486950c06) (w 0x1e1c02b82d71716 0x5a2033c87105b2 0x12b409640a382f2 0x51c26a865f044a)) (q (w 0x28c448846f028a 0x20c042810300aa 0x1b0c386808f010e 0x1fb44168aaf0116) (w 0x4cc25880dd0ed2 0x1cbc06781370272 0x4843ce87cf00a2 0x1a5431584651002))) (q (q (w 0x1e1c02b82d71716 0x156033887105b2 0x2282041c087011d 0x17ac25b841b08e6) (w 0xda045c95b0102 0x1c3404186c300da 0x129c26a83d90116 0xc7c18d8839095a)) (q (w 0x19c23c80550646 0x1a4c397862b0cca 0x33c5c580510d2a 0x4cc09c87cf0f0e) (w 0x20b43ce82d705b2 0x15c06e81210fda 0xde43884651002 0x6144be80050275)))) (q (q (q (w 0x374028872f025e 0xd5401b84651002 0x2aaa02ac87100ae 0x256c09d8081031a) (w 0x4bc4be862b000a 0x1445c5872f0d2a 0x1c340828787019e 0x200406e87ed105a)) (q (w 0x15c1aa803708ca 0x35c02a400590e2 0x9c01b80dd000a 0x21c4232880101ba) (w 0x16945634005806e 0x20e42bf8825018e 0x143dc84651002 0x14395887100ae))) (q (q (w 0x197c024819c800b 0x2874420402780d6 0x243a01bc8390e5e 0x27d2024c0f11222) (w 0x1714028c75d01d6 0x17a4031862b12b6 0x22202ac5850d2a 0x2dfc030828102a6)) (q (w 0x170c2e2875d0c22 0x238c4b980bd0c9e 0x18ac2e9885f0cca 0xbbc17880f501d6) (w 0x3a434a868b0d26 0x15e19185850472 0x15a030c57d1049 0x184400405580aa)))))) (q (q (q (q (q (w 0x161434588490a9e 0x3a407a805480af 0x265202ac2b90352 0x17ec33f8b010aa6) (w 0x1d9c1548a0103be 0xd5425880570426 0x1a2c42f82ed0b26 0x2f407480f50456)) (q (w 0xc8c2e9862b11c6 0x15411c85850d2a 0x19e20d84b880af 0x2cc2000c00101ed) (w 0x8b400c406b81ea 0xa9a00cc55b0abe 0xfac046406d8822 0xc12f884b0162))) (q (q (w 0x2001c9390602 0x34c0134081860a 0xa143d382c5008e 0x26fa013c76905ea) (w 0x1da449c81c31146 0x29ec3dc408385aa 0x1ba440d811f004e 0x20941cb80c7000a)) (q (w 0x140c08d4027800e 0x2260038769004e 0x20e0f581e70105 0x206a045c0071035) (w 0x9c00380830112 0x1bc1cb8668804f 0x143748787019e 0x20940e78047036e)))) (q (q (q (w 0x228c018865f03e2 0x11e16487691272 0x1ee43978b3507a9 0x20e402380f30107) (w 0x26f401880c10af6 0x1ee416487691272 0x2222018c0050dd2 0x206c01a8083091e)) (q (w 0x15ec163883901ce 0x1e1a01ac7b90592 0x14374804780de 0x20c0e789e28107) (w 0x20e0678787036e 0xaca044c0d3137d 0xb240f680890106 0x33c018833b006a))) (q (q (w 0x160440040318f72 0x49a018c7b90062 0x71440d403580de 0xd0419b8939055e) (w 0x3c442940838ed2 0x1ba418c80830e5e 0xa041c0c1000a 0x1b0c02c884b005a)) (q (w 0x1da442888f30252 0xd844fc83030632 0x1cbc00286e901e2 0xac41598683066e) (w 0x20c01887870ed2 0x180405b40038062 0x278407c802a805b 0x14374802d104a))))) (q (q (q (q (w 0xc406782b3036e 0x1ba403780890f0e 0xd2015c787000a 0x12740c040359392) (w 0x3c439788690136 0x27e4060803501ce 0xb40db82af0566 0x1e1c1aa857d104a)) (q (w 0x33c01880050dd2 0xe01584b10006 0xae002825b0dd1 0xd60028b810dd1) (w 0x18fc33289cf0165 0x1dc041c5850d26 0x20b401a80c511b6 0x1ba4407806f0fda))) (q (q (w 0x2714158408d800a 0xc0e5802b011a 0x33c00286e90f0e 0x3f43c340038062) (w 0x14374802b819e 0xe01880031002 0x3c4046c9c911e5 0x6240cf872f0d86)) (q (w 0x840168060811f 0x3d4400803513d2 0x1437487ed01f2 0x1b0c00286e9011a) (w 0x27a401188ac8043 0x20d43f6812916fe 0x1a4c31f86950bd2 0x17a402d806f0b0a)))) (q (q (q (w 0x1e1c06785850d2a 0x22b41c389fa806b 0x18fc41a870d008e 0x203c06785850d26) (w 0xa0a023c0050dd2 0xb41af82291372 0x1840378029105a 0x277c05089131002)) (q (w 0x217c34a86030aa6 0x1e1c06785850d16 0xa0a014c0050dd2 0xd7c11481d91376) (w 0x15f441281d5005a 0xa4240880100de 0x1a2c2e98603118a 0xddc4ef85850d2a))) (q (q (w 0x28402385530546 0x271441683550042 0x33c386880f011e 0x1e1c00286e90062) (w 0xce419b80368043 0x140428f40298ed2 0xb45788156805b 0x217c58688250052)) (q (w 0x161434a868b0ba6 0x20d418c80050dd2 0x1401a86e88053 0x203c01080290aa6) (w 0x8606787870062 0x143748bc11001 0xa60ad85850632 0x52c26287a90cbd)))))))) (q (q (q (q (q (q (q (w 0x7bc2a58264805b 0x197c04380930022 0xfbc0de81830d86 0x18fc34a86030f0e) (w 0x1614348830d0d26 0x5a40a480d1019e 0x3840b5852b106a 0x1b0c04288b5044a)) (q (w 0x20d410d8825037a 0xa407c816b0ed2 0x1a4c31f86950c06 0x33c2c28691061a) (w 0x1cbc0b483ef028e 0xc40ad88010eee 0x38400286e90f0e 0x271438680210342))) (q (q (w 0xd458b8b24806b 0xd543bb872f028e 0x68407081690ed2 0x84014815b1002) (w 0xc406789c50e1a 0x22d4053802c806b 0x23cc3618b93010e 0xd441c85a906ee)) (q (w 0x1da42c286950bd2 0x684070816b02d2 0x1ba40ad880101f2 0x1c340108029000a) (w 0x1e1c01880cf138a 0xa601588008043 0xc400286e90afa 0x20940ea80488057)))) (q (q (q (w 0x14374872f0056 0xc2015c7870062 0xa600286e90052 0x2002016c4a10861) (w 0x236c487403581fa 0x2e0434a80c50bd2 0xde03780831716 0x20b4407804780ee)) (q (w 0x12600286e90fda 0x1b40c083630985 0x127423184610afa 0x197c044811680ef) (w 0x206c03b81150232 0x1e1c01580290092 0x840018031019e 0x140e586e88053))) (q (q (w 0x21a2015c787019e 0xd5401580f1008e 0x1437487ed105a 0xc406780210052) (w 0xc406780350f0e 0x8600286e90f0e 0x1972014c5ab097d 0x289a015ca1b14fa)) (q (w 0x21544d7403191b6 0x11e2bc8836806b 0x2024c2c90001 0x9c0014077942a) (w 0x1437440039002 0x20e00387f8804f 0x1fda042c0070fe9 0x3440804087800e))))) (q (q (q (q (w 0x55c000408d9726 0x82c3a98074811f 0x28642f8ad48127 0x2051c1930301) (w 0x37400040a58562 0x2a60788128814f 0x85a055c0e10001 0x2eda067c64f01ea)) (q (w 0xc0c00040d58c0e 0x366342800081af 0x1e1c00385790ef1 0x1de2070c78901bb) (w 0x16043b840e98b02 0x275446d8a3a81e7 0x14cc4fa40f7818a 0x289c07980f716fe))) (q (q (w 0x1e043ba815f029e 0x17a4213855314d2 0x2a2434986650d2a 0x164c48b847d090a) (w 0x15f43b140e181c2 0x3f645c800081ef 0x284345410185be 0x40e0ad80008143)) (q (w 0x28ba014c4350051 0x26dc2af41058952 0x2d6c1ad41078a6e 0x1a4418686950c56) (w 0x456003882c8213 0x45e1cb84f314f5 0x208cc2d70001 0xabc000411b8376)))) (q (q (q (w 0x4b61598000823f 0x2097c2b50001 0x34c0004131856e 0x4ce16a800081a7) (w 0x209ac2d90001 0xb3400041378596 0x5160e080008273 0x20a3c1c70001)) (q (w 0xc4400041498556 0x54643880008297 0x20a9c4470001 0x2664000415591ba) (w 0x5663c8800082af 0x20adc9c70001 0x27ec000416193a2 0x5961f7800082c7))) (q (q (w 0x20b3c8790001 0x22bc0004169938a 0x5b6453800082d7 0x20b7c9670001) (w 0x1d4c000417589ba 0x5e6122800082ef 0x20bdcadd0001 0x2864000417d965a)) (q (w 0x136026800082ff 0x2002c0050001 0xac0004027804e 0xe00180008057) (w 0x2044c0890001 0x24c00040218042 0x24e23181aa8003 0x662050c52f0141)))))) (q (q (q (q (q (w 0x13cc2c241838b62 0x63e2c087b8830b 0x160405641939002 0xfb454641138226) (w 0x24ec2d7809d0e22 0x118c52e81ff032e 0x1eac38c873d0f4a 0x16043d641138226)) (q (w 0x64c08987f50333 0x113416780028227 0x1c3dc87cf0042 0xc94198832d0226) (w 0x3040964021848e 0x44e23080e7024e 0x1f02093c0811001 0x49e3e0812702fe))) (q (q (w 0xd6438485eb0039 0x4341c68178803b 0x13ac03a807f0276 0x92c3bc800102ee) (w 0x2a643ff4001814e 0x200406c82ed0002 0x13fc07d40018fee 0xbb40524075824e)) (q (w 0x17fc27f820080ff 0x1ae449182770c4e 0x4f409f818d00b2 0x3641768127014e) (w 0x42a384ae81f7 0x25c3d582650302 0xc6411287ff058e 0x5341338279039e)))) (q (q (q (w 0x8040fe835905d2 0x4ec3448059017e 0x248c35c818d00ba 0x2e2c34a862b0c06) (w 0x43407d846709fe 0x1d340db823b028e 0x3641768127014e 0x6053812d0e42)) (q (w 0x29c00081590ef1 0x16605381588003 0x1643bc80750001 0x605380a505da) (w 0x203a01bc4ff006d 0x1241634059810a 0x118c0a8405d809a 0x39c486812480eb))) (q (q (w 0x3dc2c286950bd2 0x21623180750d9e 0x106438a81950981 0xedc1d980f11202) (w 0x110c0608387024a 0xe442c08771088a 0x1a542f4846308c2 0x3dc2c286930c7e)) (q (w 0x1d604280750d9e 0x1c542c088410ee1 0x1e2403a8479093a 0x1614345885f0af2) (w 0x172201ec03d01ee 0x1294082403f807e 0x16144fb89ec80eb 0xec07b8778810b))))) (q (q (q (q (w 0x2fe01d80e8812f 0x1de43c38ac10201 0x2fe1aa80bf0076 0x1e1c544827102d5) (w 0x1adc03a82f281b3 0x59438a86af0716 0xd8c534823d128a 0x16b4138838706de)) (q (w 0x55c0b5816301fa 0x1b3c01e877b0e6a 0xc2c01d87791582 0x1a4c31f87870ee6) (w 0x3743c480bf01b2 0x1e14138889c80eb 0x2fe3c3808106aa 0x1d437980e115b1))) (q (q (w 0x1df405f803d0ef6 0x1e0402a80f2817f 0xec3bc80750de6 0x1e2405f8773012e) (w 0xf601e877b01ba 0x1de401e81750d9d 0x10e41a4403b8076 0x1d621383a4807b)) (q (w 0xc34345885f020d 0x13fc02f40978d22 0x2fe2d7816c80bf 0xc4a06ccacb0ffd) (w 0x5ec01d40dd848e 0xecc00d803e81c3 0x3d42dc401b8776 0x236c059403f81d6)))) (q (q (q (w 0x4ac0928a2d00ca 0xafa074c5e70cca 0x83c01d40eb835a 0x3d606b813081e7) (w 0x29207bc1450075 0x20400240a58232 0x2452052c0a7014a 0x1c37f40a78042)) (q (w 0x4060a5858e81f7 0x1eaa082c17d0c99 0x126c1eb4107800e 0x60c16f410d892a) (w 0x4342308113023a 0xae44f584630716 0x2a2c32f410d8242 0x1a5a089c9eb0066))) (q (q (w 0x23442c08419021a 0x1a4c1c885e90c7e 0xe1c0c280390d2a 0xec037869909d6) (w 0x44c28081f90a0e 0x43632680330706 0x43608681710d11 0x44e27581130c99)) (q (w 0x5c3a085dd0039 0x273c176814b0102 0x18ac31f8665025e 0x1a5434983950182) (w 0x199c5c580391702 0x1a6401d857900de 0x34526810b03f2 0x1b6432681130ed2))))))) (q (q (q (q (q (q (w 0xe1c4f58383021a 0x361be86490066 0x340a980070d11 0x41401d40178cbe) (w 0xcc00b869d1702 0x3600689ab0cbe 0x23200bc1950059 0xa4401d401d830e)) (q (w 0xe608d803a805b 0xea046c29f0075 0x4cc01d41058a0e 0x436143803a8217) (w 0xea03cc0790075 0x4dc01d407380e6 0x4660f1803a8227 0xea08dc1e90075))) (q (q (w 0x81c01d411d826a 0x49e0fb82de8077 0xdca095c10b0005 0x2ac07a41338216) (w 0xcbc07880ea81eb 0x3c607b812c81d7 0x4d6040810b023d 0x2c00880150019)) (q (w 0x4624d87ea8017 0x5641281730f71 0x36e231819701b5 0x3208ec11d0001) (w 0x260098009001e 0x3e30488db0281 0x392009c1d700bd 0x14943de405f8392)))) (q (q (q (w 0x48c2f881b881cb 0x1b7a01fc6a3007e 0x4ee3e28137814a 0xce03980790065) (w 0x782028c051042d 0xb8c117824f03a6 0x24b4102835b0f06 0x2e0427f827912f2)) (q (w 0x144c56a804480e7 0x17e40b805e80f3 0x201a057c24d015d 0x4400540df81be) (w 0x462d58029013a 0x4a2014c1d5104d 0x24a04ec07d11b6 0xcda049c4950936))) (q (q (w 0x24477413d8012 0x5060048154827f 0x1320a2c009159d 0x24118404d8012) (w 0x26004805c829b 0x4623180930021 0x2e202ec13d06e9 0xb402e40b98082)) (q (w 0x1ee2016c13f0312 0x3a202ec72f0eee 0x2d72074c2b90352 0x94456413f8456) (w 0x6c31b402580ca 0x20c412401b84a2 0x38e2be80e28107 0x20b456a80bf0f91))))) (q (q (q (q (w 0x54628980451062 0x29a0a9c0bf0f81 0x2002053c68b10be 0xe8c077415382a6) (w 0x157420c824082ab 0x48c0aa41598ab6 0x1eac2bc87ba8247 0x7fc00880cc82ab)) (q (w 0x20e2066c0ed14ba 0x15e4398407180e2 0x15e43e040ed8e42 0xe6c077416d8fa2) (w 0x182431985c500fa 0x1a4c31f84f30c1a 0x15e4418407d830a 0x41c3dc40ef8ff6))) (q (q (w 0x28940338642820f 0x1c12033ca2d0bba 0x82206fc82501be 0x54c3fa40c98192) (w 0x15e405f881082a7 0x1fda0b8c07102a6 0x1ffa0b9c81d0af2 0x4540224047808e)) (q (w 0x45608a87fa808b 0x54a0a8c1511011 0x842cc4177800e 0x5c40b640218a72) (w 0x1c3c2bc86fe82e3 0x3dc0828a8a82f3 0x5f629784e282f7 0x163a0bfc4ff0431)))) (q (q (q (w 0x5fc04181d10292 0x409c851d020e 0x1c08e80a5015a 0x200a0a4c175000a) (w 0x1c0a481819532 0x124a0a4c175000a 0x53c320846d00a6 0x40437f895b15b2)) (q (w 0x2acc508851911c6 0x1a54348862b061a 0x9e427f84270b0a 0x53e05680070ffe) (w 0x5240a7816f00b1 0x4740008139020e 0x140528007022a 0xbb4097400182ea))) (q (q (w 0x1c419184f3013e 0x2ac386400581ee 0x31c4128055000a 0x20b400086e90afa) (w 0x27a002c0711002 0x49c27f80c100fe 0xae419180051702 0x1c400086e906aa)) (q (w 0x15a002c801031e 0x1a2a02bc32310ae 0x113404181850b4a 0x1ba435581070afe) (w 0x166002844d0002 0x1fe08b85770105 0x1422680010dd2 0x41a052c0591072)))))) (q (q (q (q (q (w 0x113405281178af6 0x1602c8839000a 0x2f415f8981019d 0x18ac2e985e911c6) (w 0xc8c2c2809f0d2a 0x2962be80c680b3 0x1c3405280590325 0x1ba440080710206)) (q (w 0x203c000882d0fda 0xebc0944005800a 0x161430d88e514ee 0x214405d868b057e) (w 0x1ba400280f90646 0x113403f40bb8002 0x20e400086e9000a 0x46c101407f8176))) (q (q (w 0x304044835913ea 0x44c07080f105da 0x31c2c286950c56 0x113403f81070afe) (w 0x2ee00086e9000a 0xe5c09480230245 0x17a403780991702 0x1614349863f0d2a)) (q (w 0x15fc04180c70176 0x14226807f020e 0x163f680010dd2 0x3cc02580890259) (w 0x3dc082808d0076 0x25c02f40238216 0x199421385dd02be 0x14bc348830d0d26)))) (q (q (q (w 0x12e20c869a8077 0x144306405f902e 0x203c43480a700be 0x76c0e6872f0076) (w 0x1fb4374852f01d6 0x2943868071105a 0x217c46286950bd2 0x2a24348830d0d16)) (q (w 0x200407b810b01ea 0x143e78023106a 0x15f4412818f0002 0x2ac09740239002) (w 0xdc38681690077 0x6dc3e7882d0fda 0x2e2c34a8603016e 0x203c58b80da80bf))) (q (q (w 0x7542dd872f00be 0x2e2c34a85d30f9e 0x200400286e900c2 0x17e011800100e2) (w 0x20d403fc4fb02f9 0x2004038805f00c2 0x8e400818f0046 0x2c5c55b803d0d85)) (q (w 0x2eac464880f08f2 0x1a2c41c85e900ba 0x545c585770d2a 0x1243dc80f90256) (w 0x143e7844d0006 0x5600086e90046 0x3e409584fb0395 0x113400180490f72))))) (q (q (q (q (w 0x1ba40118015106a 0xe00287cf0002 0x1b54050857d0dc1 0x1c36d85790dd6) (w 0x1832002c6e71512 0x25c0e6881700ce 0x1994345885f0a5e 0x109c348830d0d26)) (q (w 0x5ec09a8004802b 0x16000800301ee 0x14011c5810da5 0xc00380010db6) (w 0xf60bd8002800b 0x16d40b580570e15 0x217c03c83550962 0x17600385850d16))) (q (q (w 0x17e2da816b0e01 0x1c2c2be80a10e09 0x16402e805f0206 0x1614345885f00f2) (w 0xae40d48579000e 0x15f4577405d86aa 0x7c319833280bf 0x84402983fd04da)) (q (w 0x5ac0bc801f82be 0x109c56c85b508da 0xae40d484b1108a 0x199431f86950c56) (w 0x1614348830d0d26 0x1c02380ef06aa 0xccc0ca80dc80a7 0x118402886c500da)))) (q (q (q (w 0x6d40bc806b169a 0x118c2be849d0182 0x204453781ff0206 0x11c51f80ed00a6) (w 0x1c1aa805d01de 0x18ac15c81a90af2 0x161434a85e90ba6 0x14001817b00be)) (q (w 0x121406a801a80a3 0x177456c80c50186 0x1be40af80e9002a 0x1f342da842702d6) (w 0x18fc15c81a9000e 0x12c42c286930cca 0x15e407b802f026a 0x17c2c28691061a))) (q (q (w 0x3dc09a87c2802b 0x65402580188037 0x73435980a70e36 0xe1c297894501d6) (w 0x2fc52e89b10f9a 0x1c00a81510036 0x18fc345885f0af2 0x1614348830d0d26)) (q (w 0x14001817b00be 0x4d40b6401580a2 0xc0038051002a 0x193c5cb401581ee) (w 0x42437b826d00ce 0x109c2da84b902d6 0x18ac3db81a90962 0xd5434986650d2a))))))))) (q (q (q (q (q (q (q (w 0x108c23580c88033 0x24d41d98b130286 0x38c03283910742 0x340738b7f08c2) (w 0x34c0498387024a 0x7fc2318a5d0182 0x15e400c87ad14de 0x17a400381550352)) (q (w 0x18fc345885f0d2a 0x6e3db8a890d26 0x3fc00d81350f49 0x54022817b0b02) (w 0x5600280f70006 0x11b40ab801f0dfd 0x109c42284690972 0x13e400387d30962))) (q (q (w 0x199431f86950c56 0x2a24348830d0d26 0x43404d80b0803f 0x740ab8033097a) (w 0x5ac0a2818b01a2 0x3ec35c80ab0296 0x13e43e98059021e 0x1ffc54486950c56)) (q (w 0x5c35c401d800e 0xbb406581910016 0x200c44685a301ca 0x1c8400f87f5003a) (w 0x1a542e9862b147e 0x2e00387ff1512 0x30407481671005 0x42c07e81310dfe)))) (q (q (q (w 0x2c05681770102 0xf43ff8a890d26 0x3dc00180070002 0x2e00a8115000a) (w 0x13cc04f820313e9 0xbb40a080c10232 0x3840788083015a 0x41c2bf81610226)) (q (w 0x3dc00280150016 0xc40fa40058006 0x2e15c81a90436 0x444212813f0129) (w 0xaa456887090496 0x217c34a862b04f2 0x1614348830d0d16 0x20444e40158a5e))) (q (q (w 0x5fc14b86d4802f 0x15e4375857d0dc2 0x1bac49886e0803b 0x161434588c50af2) (w 0x15f427f801d0dce 0x400280030046 0xfc0ea8704803b 0x2e04487803701fa)) (q (w 0x1c1aa8079024e 0x1a5430185e9133a 0x13fc2c2868b10be 0xdc37c401f8572) (w 0xae409387c901fa 0x7e4ce801f052e 0x26745c0803f121d 0x161434a86030bd2))))) (q (q (q (q (w 0x7c41381d509fe 0x193c0ae809e803f 0x19944ce80670bd6 0x1a5431587090d26) (w 0x1bda011c4ff0b0a 0x8c2c0812701fa 0x15f400f804506aa 0xc0028579003a)) (q (w 0x7c4c540318002 0xa5c01885790afa 0xc002801d0002 0x42be801f131a) (w 0x1400e85790006 0x238c0b5891a803f 0xc625883550b6a 0x9403a83e30015))) (q (q (w 0xec385852f115a 0x1a2c03780b7036e 0xf44349863f0c06 0x15e434a862b0062) (w 0x1a44186802f006e 0x2e4ce84ff0b0a 0x1c14456838702c5 0xdc005857d1046)) (q (w 0x1a4c31f899d00de 0x1614348830d005e 0x160400d400b89fe 0x1a44186802f0037) (w 0x9600584ff0b0a 0x1dc0b1887b0f6d 0x1edc11e85de8063 0x2d40dc815b03f6)))) (q (q (q (w 0x2e0448785f30182 0xc44c8806300ce 0x1c00580251316 0x180c2f4899d00de) (w 0x1a4c332863f0d2a 0x1614348830d005e 0xff4139400b89fe 0x243c56c88eb0086)) (q (w 0x5e40318a2d1702 0x23e4456838702c6 0x7c017800b008e 0x26740378003000e) (w 0x199431f86950bd2 0x1614348830d0d26 0x2e00284ff003a 0x16409380fd0e01))) (q (q (w 0xae44ce84ff06aa 0x1f0c3fe8016803f 0x14740804017803e 0x17ac2b4807c804b) (w 0x2d4012870100c6 0x26740378b810252 0x161434a85e90c56 0x201c2bc881109fe)) (q (w 0xdca012c0110afa 0x5340408049009a 0x943e187fd0063 0x201c01080170f5a) (w 0x4008857d1022 0x1a2c42f800b02a2 0x1427f801d0b0a 0x4600180070af2)))))) (q (q (q (q (q (w 0x15f438581dd01bd 0xc8c02c801f0206 0x1a2c42f8151133a 0x1c2bc84ff0b0a) (w 0x23442ac8158802f 0xd7c38d81950122 0xac53a83870a5e 0x26c405486b30126)) (q (w 0x1f0c0de846314ba 0x180c2f4806f0f9a 0xc34349863f0d2a 0x7e27f85850d22) (w 0x203403f857d100d 0x400b801f017e 0x2c002801d0006 0x13fc00d40178022))) (q (q (w 0x2fc0cc401b9316 0x2c0a880170036 0x742c2868b10be 0x1c2bc800509fe) (w 0x55200bc0110006 0x16042be892f0052 0x5c023817104f2 0x1a54301800b0022)) (q (w 0x15e427f801d0b0a 0x2e0028003000e 0x1bfc03d812701f9 0x1f4c36d82b9006e) (w 0x40437f4011800e 0xc200bc0070046 0x41c00b80ad0b5a 0x147408a80050022)))) (q (q (q (w 0x604000800b0006 0x4600180070016 0x13c23c80a31335 0x4940738009126a) (w 0x34c034800d0d72 0x1340db81470182 0x54056816102b6 0x180c2f4857f0106)) (q (w 0x1614345885f0d2a 0x1400887ff09f6 0xc003800b0db6 0x112a004c5930002) (w 0xdc1c386ff0156 0x41c234806f115a 0x12c43e981150012 0x13ec2c286930c7e))) (q (q (w 0x1b6c00280110ffe 0x400180070016 0xc7c031800e8013 0xd6c37f82e305e2) (w 0x9e407e824b00b6 0x18ac3e980ad024e 0x13ec2c286950bd2 0x59c15c80070db6)) (q (w 0x1400887ff022a 0x1c00488030002 0x200c08b800b0006 0x2c00180070012) (w 0x1f4c08a80588013 0x3f437f80d909f6 0x2fc00282b9024e 0x1b6c00481530fea))))) (q (q (q (q (w 0x400180070016 0xbb44618978801b 0x54c0068803111a 0x243fa80d909f6) (w 0x140058003000e 0x16144c18204801b 0x2ac0a5812f036e 0x3e00380d909f6)) (q (w 0x18ac301801300e5 0x16145c086950186 0x1bfc27d82790fa6 0x41c2bf8083001e) (w 0x54c06c8279001a 0x1b6c08a80090fea 0x1c00080050016 0x42c07a40018006))) (q (q (w 0x1600087c48007 0x2600081750dbd 0x1eba005c0010fee 0x363928001006a) (w 0x4402800b0002 0x46000881a801f 0x4e00080850d79 0xe1c009857d16dd)) (q (w 0x58c0b281870002 0x1c0a009c0010296 0x1a2c42f807900aa 0xafa00ac0010b0a) (w 0xc8c05e82bd0172 0x1a9450080ae802f 0xbbc00b85d3035e 0xc8c47183590456)))) (q (q (q (w 0x29b200bc001102a 0xafc56a80c50082 0x217c0748981057a 0x5c3128629109e) (w 0x2dbc38184db102a 0xc8c0088013002a 0x6a43d78001011e 0x27405940138002)) (q (w 0x19940748a2d018a 0x3c009800a802b 0x52005c0010fee 0x1f12007c0e90186) (w 0x440280010016 0x2e00087f70b02 0x1e402b80190f71 0x2a2427c868b10be))) (q (q (w 0x154c2c98009011e 0x43fb80010016 0x16040028001100a 0xdc2002c0010fee) (w 0x2606b8189027a 0x20404685ad0265 0x2c01c813c8017 0x409b400b826a)) (q (w 0x42c0800c8027 0x16cc0468008801b 0x1c34001802d0072 0x1c0a001c1690216) (w 0x42c00180fd0002 0xc34017800e8007 0x1a5434986910bd2 0x4400589cb0b0a))))))) (q (q (q (w 0x16040d485930006 0x40028013001a 0x201400085810f5e 0x23c09d40038002) (w 0x4001800506aa 0x43fb8001100a 0x1600380108007 0x33402c40038006)) (q (w 0x20543ed816b0e06 0xc05f87c50b56 0x20640ba86df0002 0x269a003c0010fee) (w 0x206c3fb80070002 0x21a003c0050002 0x436f81750002 0x13e402e4009804e))) (q (q (w 0x1c2a987af1036 0x47a005c0090002 0x180c51482ed1642 0x242c286950c56) (w 0x13ec191800704f2 0x4840058127000e 0x43d783550012 0x1e00087f70b02)) (q (w 0x440d80bf0f89 0xe00280070006 0xc000808b02e5 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h60 h64 h106 h110 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696278 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4131 u62 62),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1015 u28 28),(R u37 Z1971 37),Z3512⟩,⟨(R Z270 u5 5),Z1205,Z2388,Z3828⟩,⟨Z538,Z1537,Z2674,Z3952⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),(R u123 (R u121 Z3041 121) 123),Z4028⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4149,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R u36 Z2022 36),Z3612⟩,⟨Z353,Z1227,Z2417,Z3884⟩,⟨Z565,Z1559,Z2793,Z3971⟩,⟨Z819,Z1809,Z3292,(R (R Z4048 u26 26) u62 62)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1110 85),(R u106 Z2158 106),Z3661⟩,⟨Z459,(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2483 u110 110),Z3914⟩,⟨Z616,Z1587,Z2839,Z3988⟩,⟨Z924,(R u37 Z1876 37),Z3322,Z4069⟩⟩,⟨⟨Z152,(R u85 Z1170 85),(R Z2218 u105 105),Z3758⟩,⟨(R u106 Z504 106),Z1447,(R (R Z2615 u49 49) u59 59),Z3933⟩,⟨Z698,Z1635,(R Z2885 u64 64),Z4008⟩,⟨Z962,(R u37 Z1910 37),Z3428,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4135,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R u101 Z1986 101),Z3521⟩,⟨(R Z296 u69 69),Z1215,Z2394,Z3854⟩,⟨Z543,Z1541,(R (R Z2694 u100 100) u124 124),Z3956⟩,⟨Z806,(R (R Z1737 u42 42) u50 50),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4154,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),(R u36 Z2029 36),Z3618⟩,⟨Z400,Z1232,Z2426,Z3896⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1566,Z2802,Z3975⟩,⟨Z823,(R Z1815 u100 100),Z3300,Z4052⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1130 21),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3668⟩,⟨Z486,Z1421,(R Z2487 u110 110),Z3919⟩,⟨Z648,Z1595,Z2850,Z3992⟩,⟨Z930,(R u101 Z1891 101),Z3327,Z4073⟩⟩,⟨⟨Z158,Z1187,(R (R Z2274 u100 100) u124 124),Z3784⟩,⟨Z513,(R u85 Z1481 85),(R Z2643 u113 113),(R Z3938 u62 62)⟩,⟨(R Z720 u110 110),Z1647,Z2901,(R Z4014 u62 62)⟩,⟨Z970,(R u101 Z1934 101),Z3439,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4140,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),Z3545⟩,⟨Z331,Z1219,Z2404,Z3862⟩,⟨Z547,Z1545,(R u37 (R u21 Z2710 21) 37),Z3961⟩,⟨Z810,Z1765,(R (R Z3210 u110 110) u122 122),(R Z4037 u26 26)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),Z2046,Z3635⟩,⟨Z404,(R (R Z1337 u89 89) u122 122),Z2435,(R Z3901 u26 26)⟩,⟨Z598,Z1573,Z2812,Z3980⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1837 36),Z3310,Z4058⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1142 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3719⟩,⟨(R u106 Z492 106),Z1426,(R (R Z2588 u113 113) u122 122),(R Z3923 u26 26)⟩,⟨(R Z668 u69 69),Z1600,Z2858,Z4000⟩,⟨Z941,(R u101 Z1896 101),Z3337,Z4078⟩⟩,⟨⟨Z172,Z1195,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3792⟩,⟨Z518,Z1514,Z2654,Z3942⟩,⟨Z751,Z1653,Z2908,Z4018⟩,⟨Z982,(R u101 Z1941 101),Z3488,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4144 u50 50),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1064 85),Z2011,Z3577⟩,⟨Z335,Z1223,Z2412,Z3868⟩,⟨Z556,Z1553,Z2753,Z3965⟩,⟨Z814,(R u36 Z1774 36),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4043 u26 26)⟩⟩,⟨⟨⟨Z88,(R Z4167 u62 62),Z88,Z88⟩,(R u85 Z1106 85),Z2057,Z3652⟩,⟨(R u1 Z417 1),Z1341,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3908⟩,⟨Z611,Z1583,Z2824,(R Z3984 u26 26)⟩,⟨(R (R Z908 u26 26) u50 50),(R (R u36 Z1843 36) u44 44),Z3317,(R Z4063 u62 62)⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2203,Z3746⟩,⟨Z499,Z1434,(R Z2593 u122 122),Z3927⟩,⟨Z691,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2875,Z4004⟩,⟨Z954,Z1905,Z3399,Z4086⟩⟩,⟨⟨Z179,Z1200,Z2382,Z3821⟩,⟨Z522,Z1530,(R u60 (R u36 Z2664 36) 60),Z3946⟩,⟨Z766,Z1657,(R u123 (R u121 Z3037 121) 123),Z4024⟩,⟨Z995,(R u37 Z1960 37),Z3505,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4132,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1033,(R u37 Z1972 37),Z3515⟩,⟨Z284,Z1206,Z2389,Z3829⟩,⟨Z539,Z1538,Z2677,(R Z3953 u50 50)⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R (R u123 Z3050 123) u124 124),Z4029⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4150,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R u36 Z2023 36),Z3613⟩,⟨(R Z378 u16 16),Z1228,Z2418,Z3885⟩,⟨Z567,Z1560,Z2794,Z3972⟩,⟨Z820,(R Z1812 u100 100),Z3293,(R Z4049 u26 26)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1111 85),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3663⟩,⟨Z460,(R (R Z1366 u28 28) u59 59),(R Z2484 u110 110),(R Z3916 u62 62)⟩,⟨(R Z644 u5 5),Z1588,Z2840,Z3989⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),Z3323,Z4070⟩⟩,⟨⟨Z155,(R u85 Z1171 85),(R u106 Z2250 106),Z3760⟩,⟨(R u106 Z505 106),(R u21 Z1449 21),(R (R Z2616 u49 49) u59 59),Z3934⟩,⟨Z705,Z1639,Z2888,Z4009⟩,⟨Z967,(R u37 Z1911 37),Z3432,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u101 Z1987 101),Z3522⟩,⟨(R Z297 u69 69),Z1216,Z2395,Z3858⟩,⟨Z544,Z1542,(R (R Z2697 u100 100) u124 124),Z3957⟩,⟨Z807,(R u106 Z1755 106),(R (R Z3206 u122 122) u125 125),(R Z4034 u26 26)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4155,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),(R u36 Z2030 36),Z3619⟩,⟨Z401,Z1325,Z2427,Z3898⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1569,Z2803,Z3976⟩,⟨Z824,(R u36 Z1824 36),Z3304,Z4055⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1131 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3670⟩,⟨Z488,Z1422,Z2579,Z3920⟩,⟨Z650,Z1596,Z2851,Z3997⟩,⟨Z932,(R u101 Z1892 101),Z3328,Z4074⟩⟩,⟨⟨(R u36 Z159 36),Z1189,Z2276,Z3787⟩,⟨Z515,(R u85 Z1487 85),Z2647,Z3939⟩,⟨(R Z723 u110 110),Z1648,Z2903,Z4015⟩,⟨Z972,(R u101 Z1935 101),Z3447,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4141 u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3546⟩,⟨Z332,Z1220,Z2408,Z3863⟩,⟨Z550,Z1546,(R u37 (R u21 Z2716 21) 37),Z3962⟩,⟨Z811,(R u36 Z1770 36),Z3211,(R Z4040 u26 26)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),Z2047,Z3639⟩,⟨Z406,(R (R Z1338 u89 89) u122 122),Z2437,Z3903⟩,⟨Z601,Z1579,Z2813,Z3981⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1839 36) u44 44),(R Z3311 u124 124),Z4059⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3721⟩,⟨(R u106 Z495 106),Z1428,(R (R Z2589 u113 113) u122 122),Z3924⟩,⟨(R Z669 u69 69),Z1601,Z2859,(R Z4001 u50 50)⟩,⟨Z943,(R u101 Z1898 101),Z3339,Z4083⟩⟩,⟨⟨Z173,Z1196,Z2333,Z3816⟩,⟨Z519,(R (R Z1525 u26 26) u62 62),(R u60 (R u36 Z2655 36) 60),Z3943⟩,⟨Z758,Z1654,Z2910,Z4019⟩,⟨Z983,(R Z1957 u110 110),Z3495,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4146 u50 50) u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),(R u36 Z2016 36),Z3578⟩,⟨Z343,Z1224,Z2413,Z3880⟩,⟨Z557,Z1554,(R (R Z2778 u50 50) u62 62),Z3966⟩,⟨Z815,(R u36 Z1775 36),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4044 u26 26)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1107 85),(R Z2058 u100 100),Z3654⟩,⟨(R u65 Z434 65),Z1358,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3909⟩,⟨Z612,Z1584,Z2829,Z3985⟩,⟨Z920,(R (R u36 Z1844 36) u44 44),Z3318,Z4064⟩⟩,⟨⟨Z149,(R u85 Z1167 85),(R u123 Z2204 123),Z3752⟩,⟨(R u106 Z500 106),Z1437,Z2594,Z3930⟩,⟨(R Z692 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2880 u64 64),Z4005⟩,⟨Z956,(R u37 Z1906 37),Z3415,(R Z4087 u50 50)⟩⟩,⟨⟨Z181,Z1201,Z2383,Z3823⟩,⟨Z528,Z1532,(R u60 Z2665 60),Z3947⟩,⟨Z771,Z1658,(R u123 (R u121 Z3038 121) 123),Z4025⟩,⟨(R Z1011 u28 28),(R u37 Z1961 37),Z3506,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4133 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,Z1983,Z3517⟩,⟨Z287,Z1213,Z2390,Z3830⟩,⟨Z541,Z1539,Z2680,Z3954⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),Z4030⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4152 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2025,Z3614⟩,⟨(R Z379 u16 16),Z1229,Z2421,Z3886⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1562,Z2796,(R Z3973 u50 50)⟩,⟨Z821,(R Z1813 u100 100),Z3294,Z4050⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1112 85),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3665⟩,⟨Z470,(R u123 Z1387 123),(R Z2485 u110 110),Z3917⟩,⟨Z645,Z1589,Z2841,Z3990⟩,⟨Z927,(R u101 Z1889 101),Z3325,(R Z4071 u50 50)⟩⟩,⟨⟨(R u36 Z156 36),Z1180,(R u106 Z2253 106),Z3762⟩,⟨Z506,(R u21 Z1461 21),(R (R Z2618 u49 49) u59 59),Z3935⟩,⟨Z718,Z1641,Z2896,Z4010⟩,⟨Z968,(R u37 Z1913 37),Z3434,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4137,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u101 Z1995 101),Z3524⟩,⟨(R Z298 u69 69),Z1217,Z2399,Z3860⟩,⟨Z545,Z1543,(R (R Z2698 u100 100) u124 124),(R Z3959 u62 62)⟩,⟨Z808,(R u106 Z1758 106),(R (R (R Z3207 u110 110) u122 122) u125 125),(R Z4035 u26 26)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4158 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),Z2031,Z3620⟩,⟨Z402,Z1326,Z2428,Z3899⟩,⟨Z593,Z1571,Z2806,Z3977⟩,⟨Z830,(R u36 Z1825 36),Z3305,Z4056⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1133 21),Z2170,Z3680⟩,⟨(R u106 Z489 106),Z1423,Z2583,Z3921⟩,⟨Z657,Z1598,Z2852,Z3998⟩,⟨Z934,(R u101 Z1894 101),Z3333,Z4075⟩⟩,⟨⟨(R u36 Z160 36),Z1191,(R u37 Z2278 37),Z3789⟩,⟨Z516,Z1500,(R u60 Z2652 60),Z3940⟩,⟨(R Z746 u16 16),Z1650,Z2906,Z4016⟩,⟨Z979,(R u101 Z1937 101),Z3458,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4142 u50 50),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u101 Z2000 101),Z3572⟩,⟨Z333,Z1221,Z2409,Z3864⟩,⟨Z551,Z1547,(R u101 (R u85 Z2736 85) 101),Z3963⟩,⟨Z812,(R u36 Z1771 36),Z3231,(R Z4041 u26 26)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4163 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),Z2051,Z3641⟩,⟨(R u1 Z408 1),(R (R Z1339 u89 89) u122 122),(R (R Z2456 u44 44) u64 64),Z3904⟩,⟨Z609,Z1580,Z2814,Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1840 36) u44 44),(R Z3315 u124 124),Z4060⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3722⟩,⟨Z497,Z1431,(R (R Z2591 u113 113) u122 122),Z3925⟩,⟨Z671,Z1606,Z2865,(R Z4002 u50 50)⟩,⟨Z945,(R u101 Z1901 101),Z3341,Z4084⟩⟩,⟨⟨Z175,Z1197,Z2344,Z3817⟩,⟨Z520,Z1527,(R u60 Z2656 60),(R Z3944 u26 26)⟩,⟨Z764,Z1655,Z2911,Z4020⟩,⟨Z985,Z1958,Z3500,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4147 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u36 Z2017 36),Z3579⟩,⟨Z344,Z1225,Z2415,Z3881⟩,⟨Z559,Z1557,Z2790,Z3967⟩,⟨Z816,Z1785,(R (R Z3236 u59 59) u64 64),(R Z4045 u26 26)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1108 85),(R Z2059 u100 100),Z3656⟩,⟨(R u65 Z437 65),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2478,(R Z3910 u50 50)⟩,⟨Z614,Z1585,Z2830,Z3986⟩,⟨Z922,(R u37 Z1873 37),Z3319,Z4065⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1168 85),Z2205,Z3755⟩,⟨(R u106 Z501 106),(R Z1442 u124 124),Z2601,Z3931⟩,⟨(R Z694 u16 16),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2881 u64 64),Z4006⟩,⟨Z957,(R u37 Z1907 37),Z3417,(R Z4088 u50 50)⟩⟩,⟨⟨Z184,Z1202,Z2385,Z3824⟩,⟨Z531,Z1533,(R u36 Z2666 36),Z3948⟩,⟨Z772,Z1659,(R u123 (R u121 Z3039 121) 123),(R Z4026 u50 50)⟩,⟨(R Z1013 u28 28),(R u37 Z1969 37),Z3508,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4134,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u101 Z1985 101),Z3519⟩,⟨Z288,Z1214,Z2392,Z3832⟩,⟨Z542,Z1540,Z2686,Z3955⟩,⟨Z805,Z1712,Z3199,(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4153,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R u36 Z2028 36),Z3616⟩,⟨Z395,Z1230,Z2424,Z3895⟩,⟨(R (R Z589 u28 28) u44 44),Z1563,Z2797,Z3974⟩,⟨Z822,(R Z1814 u100 100),Z3299,Z4051⟩⟩,⟨⟨(R u65 Z115 65),Z1129,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3666⟩,⟨(R (R Z484 u26 26) u42 42),(R Z1388 u89 89),Z2486,Z3918⟩,⟨Z647,Z1591,Z2842,Z3991⟩,⟨Z929,(R u101 Z1890 101),Z3326,Z4072⟩⟩,⟨⟨(R u36 Z157 36),Z1182,(R u106 Z2262 106),Z3763⟩,⟨Z512,(R u85 Z1475 85),(R Z2619 u59 59),Z3936⟩,⟨(R Z719 u110 110),Z1646,Z2900,(R Z4013 u62 62)⟩,⟨Z969,(R u101 Z1932 101),Z3437,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4139 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u101 Z1996 101),Z3525⟩,⟨Z300,Z1218,Z2401,Z3861⟩,⟨Z546,Z1544,Z2700,Z3960⟩,⟨Z809,(R Z1761 u100 100),(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4036 u26 26)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4159 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),Z2045,Z3632⟩,⟨Z403,(R (R Z1336 u89 89) u122 122),Z2429,Z3900⟩,⟨Z594,Z1572,Z2811,(R Z3979 u62 62)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1828 36),Z3306,(R Z4057 u50 50)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),Z2188,Z3716⟩,⟨Z491,Z1425,Z2586,Z3922⟩,⟨(R Z665 u69 69),Z1599,Z2855,Z3999⟩,⟨Z936,(R u101 Z1895 101),Z3335,(R Z4077 u62 62)⟩⟩,⟨⟨(R u36 Z161 36),Z1193,(R u101 Z2317 101),Z3791⟩,⟨Z517,Z1503,(R u36 Z2653 36),Z3941⟩,⟨(R Z747 u16 16),Z1651,Z2907,(R Z4017 u26 26)⟩,⟨Z981,(R u101 Z1938 101),Z3467,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4143 u50 50),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),Z2009,Z3575⟩,⟨Z334,Z1222,Z2411,Z3866⟩,⟨Z555,Z1550,(R u101 (R u85 Z2742 85) 101),(R Z3964 u26 26)⟩,⟨Z813,(R u36 Z1773 36),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z4042 u26 26) u50 50)⟩⟩,⟨⟨⟨Z87,Z4164,Z87,Z87⟩,(R u85 Z1104 85),Z2053,Z3651⟩,⟨(R u1 Z411 1),(R Z1340 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3905⟩,⟨Z610,Z1582,Z2815,(R Z3983 u26 26)⟩,⟨Z883,(R (R u36 Z1842 36) u44 44),(R Z3316 u124 124),Z4061⟩⟩,⟨⟨Z139,(R u85 Z1157 85),(R (R Z2195 u44 44) u59 59),Z3724⟩,⟨(R u106 Z498 106),Z1432,(R (R Z2592 u113 113) u122 122),Z3926⟩,⟨Z690,(R (R Z1628 u28 28) u64 64),Z2869,Z4003⟩,⟨Z946,(R u101 (R Z1904 u69 69) 101),Z3372,Z4085⟩⟩,⟨⟨Z178,Z1199,(R (R Z2354 u42 42) u62 62),Z3820⟩,⟨Z521,Z1529,(R u36 Z2657 36),Z3945⟩,⟨Z765,Z1656,(R u123 (R u121 Z3036 121) 123),Z4021⟩,⟨Z989,(R u37 Z1959 37),Z3501,(R Z4125 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),Z2019,Z3602⟩,⟨(R Z349 u69 69),Z1226,Z2416,Z3883⟩,⟨Z564,Z1558,Z2792,Z3968⟩,⟨Z817,Z1791,(R Z3261 u125 125),(R Z4046 u26 26)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1109 85),(R Z2060 u100 100),Z3658⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2482 u110 110),Z3913⟩,⟨Z615,Z1586,Z2832,Z3987⟩,⟨Z923,(R u37 Z1874 37),Z3321,Z4066⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1169 85),(R u123 Z2206 123),Z3756⟩,⟨(R u106 Z503 106),(R Z1445 u124 124),Z2613,(R Z3932 u50 50)⟩,⟨(R Z695 u16 16),Z1634,(R Z2884 u64 64),Z4007⟩,⟨Z959,(R u37 Z1908 37),Z3427,Z4089⟩⟩,⟨⟨(R Z190 u100 100),Z1203,Z2387,Z3825⟩,⟨Z532,Z1536,(R u60 (R u36 Z2667 36) 60),Z3951⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3040 121) 123),Z4027⟩,⟨(R Z1014 u28 28),(R u37 Z1970 37),Z3510,Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
