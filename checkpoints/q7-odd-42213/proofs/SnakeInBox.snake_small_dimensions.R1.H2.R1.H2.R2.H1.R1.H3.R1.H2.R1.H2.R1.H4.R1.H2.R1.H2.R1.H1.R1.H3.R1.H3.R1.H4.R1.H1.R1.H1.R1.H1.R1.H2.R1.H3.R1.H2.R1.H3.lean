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
private def s2742549 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (lf 29139809902597) (lf 141300197744817) (lf 132507192058063)) (node (node (lf 92919001391241) (lf 1925155) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 14027432077) (lf 141304358904033)) (node (node (lf 99516339626117) (lf 14362001475) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783057) (lf 1558297154291458074) (lf 3260715)) (node (lf 981871590655615122) (lf 35738222026805) (lf 1612349146718330950) (lf 3359079))) (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 8412490009117514285188) (lf 6778626117) (lf 13577312605488242360368)) (node (node (lf 9961593105864873598982) (lf 117659019165736) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315234853) (lf 13893165199) (lf 3260675)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 69825498701911) (lf 3522871)) (node (lf 86321998758028) (lf 106115557138605) (lf 7584161893) (lf 3482023))) (node (node (node (lf 4764917767) (lf 100066161770526) (lf 4764917767) (lf 4764917767)) (lf 127004935774343) (lf 963883583311200390) (lf 1024101)) (node (node (lf 936828446616682632) (lf 126455917625396) (lf 936828446616682632) (lf 936828446616682632)) (lf 3288719399) (lf 132506252353743) (lf 3178773)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (lf 170427993604118) (lf 140202833862815) (lf 3408201)) (node (lf 999903581552459918) (lf 35738356211759) (lf 131957033582760) (lf 3383707))) (node (node (node (lf 2751537159) (lf 12080930868) (lf 2751537159) (lf 2751537159)) (lf 10920940892388331913224) (lf 1695939) (lf 17181941996)) (node (node (lf 29138736029701) (lf 131953610063926) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 52232641372183) (lf 3244321)) (node (node (lf 828746454143238280) (lf 16107044971) (lf 828746454143238280) (lf 828746454143238280)) (lf 106115288703129) (lf 140752589668568) (lf 3424599)) (node (lf 6510092317) (lf 106115691307167) (lf 132507057823917) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 88255274378863047984037892) (lf 869299194305118384) (lf 140203773452495)) (node (node (lf 15944059559941) (lf 16107462768) (lf 15944059559941) (lf 15944059559941)) (lf 1532077) (lf 1062963875027648652) (lf 141304224686273)) (node (node (lf 6641530511650192507012) (lf 15301640259) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 97318390276241) (lf 53332555816989) (lf 3178801)) (node (lf 1946378261) (lf 35738221977629) (lf 1071984270166769830) (lf 3539303))) (node (node (node (lf 78582687194285503361908741) (lf 117658213859356) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628003282983) (lf 13758931077) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 15771959336) (lf 96217938927759) (lf 96217938927759)) (lf 11879686309) (lf 8781650092566125265038) (lf 3391749)) (node (node (lf 100615582834835) (lf 125358687682646) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 69825364451415) (lf 3326271)) (node (lf 1302559) (lf 139101174472877) (lf 7047258153) (lf 3408249))) (node (node (node (lf 11208302727) (lf 117658348077086) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 1477237857751449668) (lf 2089175)) (node (node (lf 1543675923) (lf 12080578612) (lf 1543675923) (lf 1543675923)) (lf 7449600047) (lf 123709085556881) (lf 3277079)) (node (node (lf 7896026202252887867526) (lf 126459138850916) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015777091735) (lf 140202699579551) (lf 3539273)) (node (lf 6509813789) (lf 69823350956063) (lf 909419) (lf 3539327))) (node (node (node (lf 2751537157) (lf 12886237248) (lf 2751537157) (lf 2751537157)) (lf 128104984289445) (lf 1925339) (lf 140754468831420)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 1540282755446259734) (lf 3211559)) (node (node (lf 972878684850651272) (lf 16912449643) (lf 972878684850651272) (lf 972878684850651272)) (lf 864792845495992472) (lf 1876069) (lf 3440987)) (node (lf 6510092305) (lf 140200551866527) (lf 139104127590573) (lf 9664659472)))) (node (node (node (node (lf 1204359) (lf 10201530392) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 1153027620231119024) (lf 9372026984762366017742)) (node (node (lf 95118293082253) (lf 16912769148) (lf 95118293082253) (lf 95118293082253)) (lf 1925295) (lf 7449862223) (lf 1157564759124345024)) (node (node (lf 30238650343447) (lf 1925187) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833297) (lf 12839492374438441861196) (lf 3424565)) (node (lf 4093878293) (lf 68723570810909) (lf 7047274597) (lf 3309933))) (node (node (node (lf 13221568645) (lf 15771861020) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 5839118407) (lf 9445818464107210014896)) (node (node (lf 113810124955783) (lf 139649252048936) (lf 113810124955783) (lf 113810124955783)) (lf 12684992677) (lf 6510223437) (lf 3522821)) (node (node (lf 118208171548823) (lf 131955757547606) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524820) (lf 123710025195735) (lf 3440961)) (node (lf 105014032031887) (lf 139100905971869) (lf 8121032745) (lf 3506553))) (node (node (node (lf 13355835527) (lf 15771877406) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 1477237857751433224) (lf 1761463)) (node (node (lf 10403094675) (lf 12214362166) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 1080978823360118928) (lf 3473689)) (node (node (lf 1677893641) (lf 138553766936676) (lf 1677893641) (lf 1677893641)) (lf 855785096552431766) (lf 1843297) (lf 3260747)) (node (lf 4362330129) (lf 69823216672815) (lf 62129722662989) (lf 10939924496))) (node (node (node (lf 2751668233) (lf 14362001443) (lf 2751668233) (lf 2751668233)) (lf 128104984289417) (lf 6241787981) (lf 210015244632126)) (node (node (lf 10537312403) (lf 125357211287616) (lf 10537312403) (lf 10537312403)) (lf 62126769446953) (lf 999917878962077846) (lf 3375401)) (node (node (lf 87421711769747) (lf 16107110512) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 130307497435301) (lf 3211615)) (node (lf 303139) (lf 9371810785588751548590) (lf 1957999) (lf 86871619387416)))) (node (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 581699) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 100066832859176) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 16040730831) (lf 3187075)) (node (node (lf 47832447000599) (lf 16107724912) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 1826911) (lf 3359031)) (node (lf 85837127663780156267462668) (lf 139101174472891) (lf 8121032807) (lf 3342703))) (node (node (node (lf 13221666949) (lf 139648446742556) (lf 13221666949) (lf 13221666949)) (lf 96218610196615) (lf 118211393151111) (lf 9445818463007429755056)) (node (node (lf 82209907429028706310520840) (lf 13087703092) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 15906349229) (lf 6510223377) (lf 3211535)) (node (node (lf 100615985488019) (lf 125359358771296) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 140202833862871) (lf 3195205)) (node (lf 122606218043535) (lf 9298023808194401632412) (lf 132506789404841) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 139648580960286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10920688686960707141640) (lf 1695949) (lf 8389500989)) (node (node (lf 15944596496403) (lf 125356540198966) (lf 15944596496403) (lf 15944596496403)) (lf 12819226767) (lf 14497120404) (lf 3293467)) (node (node (lf 119307280507017) (lf 131956831289446) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 141302345490649) (lf 3359055)) (node (lf 4362313753) (lf 106115691405471) (lf 62129722466349) (lf 105562780467216))) (node (node (node (lf 92919001325703) (lf 15301640227) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 7315628109) (lf 1153061708313116862)) (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 91882494649641645491191824) (lf 15101272217) (lf 3522857)) (node (node (lf 102815008776339) (lf 17046683768) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 129757741613220) (lf 3473761)) (node (lf 1351717) (lf 1441187619047702576) (lf 110620845065368920025317422) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 117657945423896) (lf 155653) (lf 155653)) (lf 55528894308389) (lf 106115557171377) (lf 132507192058031)) (node (node (lf 756683911430455428) (lf 1335403) (lf 756683911430455428) (lf 756683911430455428)) (lf 483373) (lf 15906480325) (lf 141304358904001)) (node (node (lf 10537312389) (lf 14362894422) (lf 10537312389) (lf 10537312389)) (lf 132504104607919) (lf 14967070875) (lf 3309867)) (node (lf 981886983818403986) (lf 35738222026781) (lf 1612349146718330918) (lf 3424615))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 8412526040113556504708) (lf 6778560517) (lf 13577312604388730732592)) (node (node (lf 87420906365063) (lf 123156577386536) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 16040845519) (lf 3293443)) (node (node (lf 47832446984199) (lf 17046683715) (lf 47832446984199) (lf 47832446984199)) (lf 33538661720085) (lf 53332690001951) (lf 3391803)) (node (lf 103364630364308) (lf 106115557138589) (lf 62129454227497) (lf 3506545))) (node (node (node (lf 4765048839) (lf 105563719991326) (lf 4765048839) (lf 4765048839)) (lf 100617059360903) (lf 1035941177349128326) (lf 1024053)) (node (node (lf 936845489248256140) (lf 12080472116) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228259887) (lf 123709085573265) (lf 3277077)) (node (node (lf 118209782210711) (lf 15033368672) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036613654) (lf 122610245099679) (lf 3424585)) (node (lf 999903581552427150) (lf 35738356211743) (lf 131957033566376) (lf 3441023))) (node (node (node (lf 1140924421) (lf 12214255651) (lf 1140924421) (lf 1140924421)) (lf 92919941079177) (lf 1794255) (lf 140754468831420)) (node (node (lf 29139004465157) (lf 12214796342) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 188022797295686) (lf 3326241)) (node (node (lf 972861642219094152) (lf 16108052592) (lf 972861642219094152) (lf 972861642219094152)) (lf 101716973658265) (lf 140752589668560) (lf 3473751)) (node (lf 4362280977) (lf 140200686117039) (lf 139104396091597) (lf 126453501706256)))) (node (node (node (node (lf 1204357) (lf 10201423896) (lf 1204357) (lf 1204357)) (lf 88255274414894044026257412) (lf 9445602264933595545776) (lf 140203773452463)) (node (node (lf 86321394720901) (lf 983075) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 5436465223) (lf 141304224555201)) (node (node (lf 1237015) (lf 15302418532) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 68725987057741) (lf 3211569)) (node (lf 4093878299) (lf 68723839311925) (lf 1908841) (lf 3342697))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 15369543813) (lf 141303419314385)) (node (node (lf 113810124972175) (lf 131952670539816) (lf 113810124972175) (lf 113810124972175)) (lf 12685025453) (lf 1712209) (lf 3449251)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 101716973625493) (lf 69825364418639) (lf 3350935)) (node (lf 4228112407) (lf 139101174472861) (lf 8121098345) (lf 3424633))) (node (node (node (lf 13355786375) (lf 123155906297886) (lf 13355786375) (lf 13355786375)) (lf 8486322024707362447522) (lf 1477224662940811272) (lf 2089143)) (node (node (lf 1812127763) (lf 138550545711156) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 132505178579089) (lf 3326231)) (node (node (lf 7896026205551422750854) (lf 15772450916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639127) (lf 140202699514015) (lf 3162443)) (node (lf 2080579601) (lf 34638576148511) (lf 1941739) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 1053962173398220994) (lf 2089087)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 14564384967) (lf 3227943)) (node (node (lf 1269787) (lf 16913358972) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 59930162274341) (lf 3178845)) (node (lf 10625612833327407104016) (lf 105015642808479) (lf 130307497500845) (lf 138548129792016)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 1153027620096901296) (lf 8855513644349823500462)) (node (node (lf 112710479126669) (lf 17046683683) (lf 112710479126669) (lf 112710479126669)) (lf 1532067) (lf 100949364644900102929432590) (lf 1157564758318907584)) (node (node (lf 47830836387863) (lf 1597547) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 12839366271999406604316) (lf 3473717)) (node (lf 6241361941) (lf 95509714830349899919622172) (lf 66528037642343) (lf 3211631))) (node (node (node (lf 11074117765) (lf 131951865233436) (lf 11074117765) (lf 11074117765)) (lf 88859811084653856798556166) (lf 6912925767) (lf 8892402629997261095088)) (node (node (lf 113811198828687) (lf 100067638165556) (lf 113811198828687) (lf 113811198828687)) (lf 11611185293) (lf 7583965261) (lf 3547567)) (node (node (lf 100615582834823) (lf 14362280022) (lf 100615582834823) (lf 100615582834823)) (lf 101167217803412) (lf 140202833862875) (lf 3522881)) (node (lf 122606218076303) (lf 139100905906333) (lf 108807751488355205487820840) (lf 3539321))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 26940786663433) (lf 745549) (lf 139653413519542)) (node (node (lf 10403111059) (lf 13087719478) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 14564237461) (lf 3490073)) (node (node (lf 1261021641035644936) (lf 139653278580836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719541) (lf 6510338129) (lf 3293515)) (node (lf 6509813777) (lf 69823216672799) (lf 62129722662957) (lf 92368640737296))) (node (node (node (lf 79790579942186610048679940) (lf 14362632278) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160329) (lf 7315529805) (lf 210015244501054)) (node (node (lf 12147925139) (lf 126456722931776) (lf 12147925139) (lf 12147925139)) (lf 62125695639569) (lf 15101272279) (lf 3424553)) (node (node (lf 102815008792731) (lf 138554572243056) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 129757943210180) (lf 3318163)) (node (lf 319523) (lf 1581121) (lf 69826572574823) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 10940022812) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 1614019) (lf 62129722499121)) (node (node (lf 774704907479523460) (lf 105564391079976) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 14027448463) (lf 3195139)) (node (node (lf 47830836371475) (lf 983107) (lf 47830836371475) (lf 47830836371475)) (lf 7084346957107568115856) (lf 53332690034775) (lf 3424567)) (node (lf 86322065875085) (lf 103916399665309) (lf 66527500754985) (lf 3375473))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 127007486173319) (lf 1024121)) (node (node (lf 97316511015053) (lf 117659824472116) (lf 97316511015053) (lf 97316511015053)) (lf 15906218125) (lf 7583965201) (lf 3490065)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 34638307581975) (lf 123710025162911) (lf 3227973)) (node (lf 855771350710796430) (lf 1564735) (lf 132506789388457) (lf 3416479))) (node (node (node (lf 1122313) (lf 11274616867) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 1679555) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 126456051843126) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 1605780) (lf 3522845)) (node (node (lf 119309428007063) (lf 15436021862) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 141302345441489) (lf 3211601)) (node (lf 6509797401) (lf 140200686117051) (lf 110016824868412175078228012) (lf 9664225296))) (node (node (node (lf 84122371432581) (lf 15302156388) (lf 84122371432581) (lf 84122371432581)) (lf 8560118005452542083208) (lf 100344827939109294114897932) (lf 141304359002353)) (node (node (lf 99516071190661) (lf 12885884992) (lf 99516071190661) (lf 99516071190661)) (lf 106114751783081) (lf 123159866687640) (lf 3162411)) (node (node (lf 120407194820755) (lf 139654889193596) (lf 120407194820755) (lf 120407194820755)) (lf 12819325083) (lf 1062977070777794724) (lf 3490145)) (node (lf 29140078370853) (lf 106115691421881) (lf 110621361578709332567638062) (lf 100065759117336))))) (node (node (node (node (node (lf 548869) (lf 123155503644696) (lf 548869) (lf 548869)) (lf 55528088969221) (lf 141300197728433) (lf 140203907735759)) (node (node (lf 756688309476966532) (lf 1925283) (lf 756688309476966532) (lf 756688309476966532)) (lf 10994736881380318609442) (lf 13758931085) (lf 141304358772929)) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (lf 132503030849681) (lf 14899962010) (lf 3326251)) (node (lf 981886983952621714) (lf 68723570860085) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 2483200005) (lf 10469531676) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 11953940561512599404548) (lf 141303419363565)) (node (node (lf 96216999387271) (lf 125355600674856) (lf 96216999387271) (lf 96216999387271)) (lf 7315234829) (lf 14966972559) (lf 3326211)) (node (node (lf 84022336846697872777953286) (lf 17047249022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387141674136010772) (lf 69825498701903) (lf 3440955)) (node (lf 103364630364300) (lf 139101174472885) (lf 8121032805) (lf 3252619))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (lf 127005338427527) (lf 5436399625) (lf 827445)) (node (node (lf 936845489248256136) (lf 15772057652) (lf 936845489248256136) (lf 936845489248256136)) (lf 7449485359) (lf 132505178595473) (lf 3162391)) (node (node (lf 118209782145159) (lf 138553498501216) (lf 118209782145159) (lf 118209782145159)) (lf 1396149973036613654) (lf 140202699612319) (lf 3457353)) (node (lf 2080612377) (lf 69823350956087) (lf 1925227) (lf 3473791))) (node (node (node (lf 22541666164741) (lf 12215148598) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 1925327) (lf 17181941948)) (node (node (lf 10182728842672787832836) (lf 138550679928886) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62125695688745) (lf 188022797295638) (lf 3178789)) (node (node (lf 972878684850667668) (lf 983147) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115288604825) (lf 1153045214564909264) (lf 3490135)) (node (lf 6509764625) (lf 140200686117023) (lf 139104396091565) (lf 15771762704)))) (node (node (node (node (lf 1335429) (lf 15771828248) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 1153027620231151800) (lf 131407143362735)) (node (node (lf 95117487743109) (lf 1335416) (lf 95117487743109) (lf 95117487743109)) (lf 1433763) (lf 7449747535) (lf 141303419248833)) (node (node (lf 30238247673875) (lf 15435874371) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 53332555702301) (lf 3375413)) (node (lf 6241361947) (lf 35738221912093) (lf 62129454243941) (lf 3178861))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1026932878448541828) (lf 141303419314353)) (node (node (lf 113811198713999) (lf 11275272232) (lf 113811198713999) (lf 113811198713999)) (lf 11879686285) (lf 6510223439) (lf 3482023)) (node (node (lf 87421443301511) (lf 14362173526) (lf 87421443301511) (lf 87421443301511)) (lf 103915996881045) (lf 69825364418591) (lf 3375425)) (node (lf 87421577519247) (lf 103915996946589) (lf 66528037642281) (lf 3449251))) (node (node (node (lf 10134610055) (lf 125354929586206) (lf 10134610055) (lf 10134610055)) (lf 8486285992611741450374) (lf 1477237857080344584) (lf 1892567)) (node (node (lf 1234000593027235859) (lf 139650057355316) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12819243183) (lf 132506252353681) (lf 3375385)) (node (node (lf 1253401) (lf 131956697071716) (lf 1253401) (lf 1253401)) (lf 12819292327) (lf 9371954918371161194702) (lf 3195211)) (node (lf 4362330137) (lf 69823216705591) (lf 1958123) (lf 85771570872336))) (node (node (node (lf 1677860873) (lf 1335363) (lf 1677860873) (lf 1677860873)) (lf 128105521160357) (lf 1679437) (lf 69826438225983)) (node (node (lf 10268876947) (lf 117660629778496) (lf 10268876947) (lf 10268876947)) (lf 62126769446957) (lf 14564384919) (lf 3309863)) (node (node (lf 10404224882845128286226) (lf 17046683755) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864792845495894168) (lf 130307766132933) (lf 3277149)) (node (lf 10625756948515482959888) (lf 140200551833759) (lf 8855504637150434525356) (lf 139647641436176)))) (node (node (node (node (lf 1597575) (lf 139648178307096) (lf 1597575) (lf 1597575)) (lf 125906229469349) (lf 1597507) (lf 9372026984762365821102)) (node (node (lf 112711552868493) (lf 17046986878) (lf 112711552868493) (lf 112711552868493)) (lf 1925307) (lf 14027448519) (lf 1157563658807279808)) (node (node (lf 30238247673863) (lf 1925315) (lf 30238247673863) (lf 30238247673863)) (lf 132504104607913) (lf 12839492372788972978204) (lf 3506485)) (node (lf 4093878285) (lf 106115557187765) (lf 7584161895) (lf 3285391))) (node (node (node (lf 13221601413) (lf 10469965852) (lf 13221601413) (lf 13221601413)) (lf 88859811120685952352403462) (lf 5839052807) (lf 9445818464107209818288)) (node (node (lf 927837191354310790) (lf 105565196386356) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 62128917192781) (lf 3383707)) (node (node (lf 118207768879239) (lf 138552827412566) (lf 118207768879239) (lf 118207768879239)) (lf 103366241058964) (lf 123710025195679) (lf 3547567)) (node (lf 122608365592731) (lf 7084401006900703232156) (lf 132506789404901) (lf 3187075))) (node (node (node (lf 13355901063) (lf 10604183582) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 745551) (lf 25233924200)) (node (node (lf 84672462880915) (lf 117659958689846) (lf 84672462880915) (lf 84672462880915)) (lf 11745419407) (lf 1769668) (lf 3522841)) (node (node (lf 84122774184073) (lf 15435915366) (lf 84122774184073) (lf 84122774184073)) (lf 101717107974313) (lf 1585320401457348688) (lf 3342667)) (node (lf 6510092319) (lf 96114251522628260181950494) (lf 68727060930637) (lf 98965710602256))) (node (node (node (lf 84122371432583) (lf 15033172003) (lf 84122371432583) (lf 84122371432583)) (lf 6789194545579406164104) (lf 6241755205) (lf 1720444884026638398)) (node (node (lf 86321931657349) (lf 12885778496) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446929) (lf 14564384921) (lf 3457321)) (node (node (lf 120407194837147) (lf 139654083887216) (lf 120407194837147) (lf 120407194837147)) (lf 1414164371881811994) (lf 129757943210148) (lf 3375457)) (node (lf 1351843) (lf 4362592305) (lf 69826572574799) (lf 10939990040)))) (node (node (node (node (lf 1089541) (lf 92369446043676) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 1630403) (lf 13577312605488510992464)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 14966972615) (lf 3227907)) (node (node (lf 47832446984211) (lf 1597560) (lf 47832446984211) (lf 47832446984211)) (lf 8855301943827497320616) (lf 69825498701915) (lf 3473719)) (node (lf 103914386186381) (lf 139100906021045) (lf 7047274537) (lf 3441009))) (node (node (node (lf 7231862348606289805445) (lf 92369580261406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100616656707719) (lf 127008023044231) (lf 991333)) (node (node (lf 114910844559501) (lf 123157382692916) (lf 114910844559501) (lf 114910844559501)) (lf 8707709976289488437388) (lf 62128917192721) (lf 3391763)) (node (node (lf 118209782145171) (lf 15033262176) (lf 118209782145171) (lf 118209782145171)) (lf 170428463505446) (lf 140202833862863) (lf 3342661)) (node (lf 999886538786652302) (lf 35738356244535) (lf 131957033582820) (lf 3506557))) (node (node (node (lf 22541666164743) (lf 11275624488) (lf 22541666164743) (lf 22541666164743)) (lf 10920940888539839889416) (lf 1794253) (lf 1711436585126035516)) (node (node (lf 15944596496389) (lf 12214689846) (lf 15944596496389) (lf 15944596496389)) (lf 16040452239) (lf 14497120404) (lf 3178785)) (node (node (lf 101715094446217) (lf 138553901154406) (lf 101715094446217) (lf 101715094446217)) (lf 101717107875993) (lf 1153045214564909264) (lf 3359063)) (node (lf 4362313745) (lf 106115691372719) (lf 139104396091621) (lf 13087408144))) (node (node (node (lf 92918464454789) (lf 15435874339) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034123400) (lf 14027432133) (lf 141304359002337)) (node (node (lf 10268876933) (lf 138551351017536) (lf 10268876933) (lf 10268876933)) (lf 97318524493969) (lf 1794139) (lf 3195179)) (node (lf 120409073901723) (lf 104466222637210) (lf 1892455) (lf 3514795)) (node (lf 24741763391493) (lf 106115691421873) (lf 110621361574202983892762670) (lf 105563317338136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 141300197695665) (lf 140203907735727)) (node (node (lf 1155085) (lf 16107044899) (lf 1155085) (lf 1155085)) (lf 1433773) (lf 15906480269) (lf 141304224686305)) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (lf 106114751766697) (lf 68725987057755) (lf 3391789)) (node (lf 1286173) (lf 35738221977645) (lf 13208364209916567142438) (lf 3506535))) (node (node (node (lf 4630814725) (lf 13087506460) (lf 4630814725) (lf 4630814725)) (lf 30239724216359) (lf 15369609413) (lf 132507192107217)) (node (node (lf 113809185431687) (lf 126455112319016) (lf 113809185431687) (lf 113809185431687)) (lf 90673421238059478307602444) (lf 16040714383) (lf 3350935)) (node (node (lf 87421443301523) (lf 123159664394326) (lf 87421443301523) (lf 87421443301523)) (lf 103916265447589) (lf 69825498701855) (lf 3277117)) (node (lf 103364630315148) (lf 106115557073053) (lf 66527500738601) (lf 3375481))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 7047012361) (lf 2089191)) (node (node (lf 936845489248239752) (lf 131953475846196) (lf 936845489248239752) (lf 936845489248239752)) (lf 7449468967) (lf 132506252353741) (lf 3211543)) (node (node (lf 6715326495144419672198) (lf 139653010145376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091751) (lf 122609976598687) (lf 3490121)) (node (lf 4362330141) (lf 69823350956079) (lf 893035) (lf 3506559))) (node (node (node (lf 1677795333) (lf 12885426211) (lf 1677795333) (lf 1677795333)) (lf 97318121824393) (lf 1794243) (lf 16980476092)) (node (node (lf 10182836931262867980292) (lf 139650191573046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62126769446959) (lf 188022327394326) (lf 3227941)) (node (node (lf 972878684850667656) (lf 1925240) (lf 972878684850667656) (lf 972878684850667656)) (lf 864792845495992488) (lf 140752589619408) (lf 3539287)) (node (lf 6510092313) (lf 105015911309471) (lf 139104127590605) (lf 131951059927056)))) (node (node (node (node (lf 1597573) (lf 131951596797976) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 1153027620231151792) (lf 140203773255855)) (node (node (lf 112709673787525) (lf 16912449571) (lf 112709673787525) (lf 112709673787525)) (lf 1532079) (lf 5302181903) (lf 1157564759124345056)) (node (node (lf 47830433718291) (lf 15436636262) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 68725987057693) (lf 3391797)) (node (lf 1946329101) (lf 68723570810925) (lf 66527500755045) (lf 3195245))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 1630279) (lf 9445818464107210014928)) (node (node (lf 96217938911367) (lf 138549740404776) (lf 96217938911367) (lf 96217938911367)) (lf 15906250925) (lf 7583965263) (lf 3514795)) (node (node (lf 100615985504407) (lf 15772336214) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524836) (lf 105785658228184424664121374) (lf 3408193)) (node (lf 105014032031895) (lf 139100905971885) (lf 7584161833) (lf 3473785))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 8486322024707295297670) (lf 1477237857751449608) (lf 1892535)) (node (node (lf 10134659219) (lf 105565330604086) (lf 10134659219) (lf 10134659219)) (lf 11879702671) (lf 1080987069898670284) (lf 3408153)) (node (node (lf 1677910025) (lf 15301804132) (lf 1677910025) (lf 1677910025)) (lf 12282290327) (lf 9371950412022486253726) (lf 3244363)) (node (lf 6509813785) (lf 69823216705567) (lf 1941613) (lf 86871082516496))) (node (node (node (lf 2751602697) (lf 1597603) (lf 2751602697) (lf 2751602697)) (lf 128105521225897) (lf 5436448837) (lf 210015244632158)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 35737416572945) (lf 14967038151) (lf 3326247)) (node (node (lf 10404369013426501156891) (lf 17047576702) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 864792845361676440) (lf 128108474179749) (lf 3293533)) (node (lf 1335331) (lf 140200551768223) (lf 9298240007368015970476) (lf 85772107743256)))) (node (node (node (node (lf 1335443) (lf 86871887822876) (lf 1335443) (lf 1335443)) (lf 125905424130181) (lf 565315) (lf 1974385)) (node (node (lf 95118293049477) (lf 98967321215016) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064430754) (lf 14966989007) (lf 3162371)) (node (node (lf 47830433718279) (lf 16107044931) (lf 47830433718279) (lf 47830433718279)) (lf 132503030800529) (lf 12839492374438441746460) (lf 3522869)) (node (lf 6241624093) (lf 106115557187741) (lf 62129454243881) (lf 3309935))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 100617059377319) (lf 56630687883271) (lf 9445818464106941382832)) (node (node (lf 1187857) (lf 12080144436) (lf 1187857) (lf 1187857)) (lf 12684992653) (lf 7584096337) (lf 3211529)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 123710025162959) (lf 3178821)) (node (lf 105014031999119) (lf 9298023808194401697964) (lf 128108608659625) (lf 3219847))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 57727649128457) (lf 12175328519692063703106) (lf 2072701)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 1769620) (lf 3277083)) (node (node (lf 101715094462613) (lf 15772467302) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974297) (lf 123710025179345) (lf 3490125)) (node (lf 1946361873) (lf 106115691405495) (lf 68727060930605) (lf 100065222246416))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123428) (lf 7315497029) (lf 141304358756543)) (node (node (lf 99516339658901) (lf 15772155968) (lf 99516339658901) (lf 99516339658901)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 3506473)) (node (node (lf 102814874558611) (lf 16912449656) (lf 102814874558611) (lf 102814874558611)) (lf 12819341499) (lf 127558718357668) (lf 3408225)) (node (lf 1368227) (lf 4362575921) (lf 69826572574767) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 6641602578041397330052) (lf 1613893) (lf 13577312605488510992432)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315267629) (lf 16040714439) (lf 3252619)) (node (node (lf 47830836371463) (lf 16912449603) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497320592) (lf 53332690001999) (lf 3506487)) (node (lf 846763051944411276) (lf 139100906021021) (lf 66528037642341) (lf 3457393))) (node (node (node (lf 1105927) (lf 98966650126366) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 1035945575865442498) (lf 991285)) (node (node (lf 792713258540826760) (lf 125356405981236) (lf 792713258540826760) (lf 792713258540826760)) (lf 1433647) (lf 101553901350691461298487312) (lf 3490067)) (node (node (lf 100615985488007) (lf 15772418144) (lf 100615985488007) (lf 100615985488007)) (lf 170428463505430) (lf 123710025097375) (lf 3375433)) (node (lf 999903581552459926) (lf 69823350956091) (lf 128108541542568) (lf 3359103))) (node (node (node (lf 1677795335) (lf 12080021539) (lf 1677795335) (lf 1677795335)) (lf 10920940892388331929608) (lf 1925325) (lf 141304224653501)) (node (node (lf 29139004497941) (lf 15772074038) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715618958) (lf 1761367) (lf 3211553)) (node (node (lf 119309428007049) (lf 139653412798566) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703145) (lf 123709958062288) (lf 3408215)) (node (lf 6509797393) (lf 106115691372703) (lf 132507057823949) (lf 117657408552976))) (node (node (node (lf 92919001325701) (lf 15436374118) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034107016) (lf 15906513101) (lf 141304359002305)) (node (node (lf 12147957909) (lf 139650862661696) (lf 12147957909) (lf 12147957909)) (lf 132503030849705) (lf 6241869851) (lf 3244331)) (node (lf 837756402579759250) (lf 1548349) (lf 61029808136231) (lf 3539297)) (node (lf 55528357437477) (lf 141300197744825) (lf 140203907735783) (lf 10201096216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x199a4bec43309c5 0xeb419b497f86fe 0x19ca10cc1010432 0xf8c14b498187a6) (w 0x15425443db87b6 0xb440c2853f0386 0x159a4c1c28f059a 0x121404e49858d0a)) (q (w 0xe8c1b08330930f 0x262e3e0875c9313 0x1e142c2498d8e7e 0x13a4356c7630d5a) (w 0x263e219859d045a 0x1b344c8c7c10e31 0x149c4c04993867e 0xf44113833c932b))) (q (q (w 0x1bfc1048285132f 0x1a7434c869f0dca 0x19c2372c0070d2e 0xe421649998be6) (w 0x198426a84d70bba 0x1aac3e186729337 0x48419f46ab8ec2 0x267e3e087be933b)) (q (w 0x2686093812d0035 0x22fa4d1c6ab09c9 0x269646388cb0bba 0x269e1b183611135) (w 0x26a61ec83e1052d 0x135a4d5c67f0cc9 0x1eec39749ad81fe 0x26c62ee8660935f)))) (q (q (q (w 0x26ce47e88f911e2 0x115c35c87b70e99 0x600280010142 0x1647d83651159) (w 0x2054050c3a51355 0x1eb438846b99026 0x26d632488cc8e23 0x23ea4dbc5930c41)) (q (w 0x26e64bb89790cfe 0x26ee44d835d119d 0x26ec1ad83651131 0x1dee3be877a9377) (w 0x233a4d7c9af0e1d 0x1ff24dec8ff0c96 0x26fe4d387f706be 0x83410a894b052d))) (q (q (w 0xf1433949c183ea 0x271633e86649387 0x207a363c6c70249 0xc1c14b49c781fe) (w 0x210c1b2883c9393 0x27362e786669397 0x1e044e7c7c10f35 0x274e07f88c893a3)) (q (w 0x225a4eac5dd0cd1 0x269e4d388b506ca 0x231a4ebc0ff1199 0x1dcc3a949d981fe) (w 0x276e14284570e06 0x6a4eec0f30661 0x123c27149df81e6 0x278618a840a891f))))) (q (q (q (q (w 0x10424f1c3a50cc9 0x1a9c38249e587ca 0x8f41a84705850a 0x19924f4c3df13cf) (w 0x3e44e349eb8762 0x225c1ae88b2938f 0xd8c1ab889893db 0xd7441049ed93da)) (q (w 0x1a9c36549ef903a 0x27c615482968d97 0x6a387c7bb0e1d 0x201a48ec88d123a) (w 0x6a4f9c80f0b3e 0xec419849f582e2 0xd424fcc10513ef 0x85419a49fb846e))) (q (q (w 0x7d40fb827a93fb 0x1eae3d687aa93ff 0x1f043c047318e62 0x280e2ee862e9403) (w 0x1efa381c7030509 0x1d7427247bf939e 0x211c00d49cf8d6a 0x4d409588479076)) (q (w 0x26844244a058262 0x268650288731206 0x104a502c65110c9 0x1c641a04a078756) (w 0x41c4ef4a098d6a 0x282e320880693bf 0x1532506c3c50679 0x6ec24e8a0f8a06)))) (q (q (q (w 0x7543f8449d8386 0x1abc3b284e29423 0xf14290833d0e3e 0x1d863d687608d5f) (w 0x28562718a138f86 0x1ad635a875d09c5 0x1c6a3aec7ad0e85 0xcf438dc7c30f5a)) (q (w 0x1e9434e4a178ce6 0x17ba50cc0070dfe 0x286e2b98577056a 0x1bca50ec3af052d) (w 0x287e3ce86f38f5a 0x1cfa50ec39d1439 0x138a510c4490d6a 0x5d42824a238a42))) (q (q (w 0x289e2f38574944b 0xe7e1cf83b3052d 0x70c0de837b07e1 0x1a9635386a49453) (w 0x1d92353c41f0ae5 0x28ae38f87658efa 0x285a516c0ef0661 0x28ac1a04a17878a)) (q (w 0x1d1e3be8746945f 0x28c612f844f0dee 0x26a236ac6b30da9 0x28ce2098411074e) (w 0x1a7634f869d000d 0x1e6234fc173037d 0x1c440e4a358e0a 0x1be635986f8946f)))))) (q (q (q (q (q (w 0xa5a390c6b30e41 0x16bc2274a398476 0x28f60388a3b896e 0x1c5a51fc1730349) (w 0x286414246b38d66 0x286610d832e8e2f 0xa12520c4b70891 0x1c422646ff8dfe)) (q (w 0x1d3e3a784569487 0xa5a522c395052d 0x1e7a523c3ad0736 0x1514512479f8f42) (w 0x292e15883309493 0xaf23a2c7a10e89 0x6cc05f4a4d8122 0x294604581a6949f))) (q (q (w 0x294e038806d0fa5 0xd0a52ac5e90ae9 0x76c4114a578222 0x1a52dc1e714b3) (w 0x295a34bc6990d2e 0x1e8437a469987a6 0x139a52bc6d10deb 0x1ac3ef4a5d945e)) (q (w 0x17e41df8a3494bf 0x28d633786730592 0x15da530c0d709ad 0x5c40d14a638856) (w 0x299e04880c294cb 0x69c0d1808b13e9 0xc4406144d389a6 0x29a621584dc93eb)))) (q (q (q (w 0x22c2535c10b0385 0x352536c8a10a42 0x29c60788a6f82e2 0x302539c2f11065) (w 0x12042674a7580f6 0x1bc253bc0c5017e 0x1c6638c8a798f82 0x6ea53dc1750345)) (q (w 0x22c53a4a7d82e2 0xede1bc83b694ff 0x2912540c10b09cd 0x1efc30f4a458742) (w 0x2a0e2fb82e50cde 0x97a542c41f09b9 0xf243394a1f943e 0x1c412f4a878a5a))) (q (q (w 0x2912545c5af1513 0x2a36208840d0602 0x113a157c2af0cc5 0x2a40624a8f8976) (w 0x2a4e2f9866e9523 0x69a54ac7ad0f85 0x13cc26c4a978122 0xe944b58a449533)) (q (w 0xe5c1d382969537 0x1ce63db8738872f 0x2a761448221065d 0x277a54fc2b3034d) (w 0x263422649df883a 0x1eb63d6879c931b 0xcca550c79b0c41 0x3ec551c169005e))))) (q (q (q (q (w 0x2a9e2968980954b 0xcca554c3030821 0x2a543c14aab81fe 0x104c18789a88f07) (w 0x1e843c24a95881a 0x1e8629d85648f0b 0x2ab626085370ac9 0x13623c0ca790f01)) (q (w 0x3fc1984a798062 0x1d0a558c37f155f 0x114431187438f5a 0xb7a3d6c06f0976) (w 0xc3c14b4ab38152 0x103420983d707ba 0x2ade4c587a6956b 0x1a2c3324ab989ca))) (q (q (w 0x2af61eb82969577 0x68a55fc17306f9 0x13e40b24ac182e6 0x2b1621989309587) (w 0x70a4f8c2cd13e1 0x3fc26c4ac78a32 0x2b2e20f84509593 0x159a566c4bb08a1)) (q (w 0x121c04f4acf88fe 0x1a96352800695a3 0x2912569c06f08a1 0x169c4a64ad58606) (w 0xf745224ad78b5a 0x161a56cc4130822 0x2a40e14adb8866 0x2b7e10e833295bb)))) (q (q (q (w 0x17cc3108743089d 0x292c19947438976 0x2c004814a9497 0x2b8e2f9861e95c3) (w 0x70a399c7350e65 0x2b961f5835105aa 0x1612573c2cb06a1 0x284c2724ae98866)) (q (w 0x1042509c52d150e 0xce45024aeb9352 0x2bb60fa8aaa940b 0x2bbe1d48399052d) (w 0x1042578c52d107d 0xd42573c3dd15ce 0x15b43304af387be 0x2bd627c89ac8adb))) (q (q (w 0x2ad257bc5cb0cc1 0x104a56acad915aa 0xcc256cc3a1061e 0xacc1104af9874a) (w 0xd44c34afb8066 0x2bee0fa8afa930f 0x1842125c1f70495 0x173430946118b9a)) (q (w 0x10fe20e843e8c27 0x1102221c41d0885 0x106c216441d883a 0x9260fb8248885b) (w 0x932127c1f7049d 0x173430a424d83ee 0x17b62e585ec8883 0x8822f7c5cb0bdd))))))) (q (q (q (q (q (q (w 0x7d410f422183ea 0x88e0fa8222843f 0x27c230ac4f51591 0x3dc4c449f183ea) (w 0x176e2e385da9313 0x8ca11ac1f30469 0x105c212423383e6 0x17ee2e485fa884b)) (q (w 0x17e22fec5c90bf9 0x7c410445f98b92 0x82e0f8820a8413 0x2ba24f4c13f13d1) (w 0xebc1574ac98b22 0x2a761498a9c855f 0x123a4cdc4671335 0xbcc3d6448f8a56))) (q (q (w 0xb3e16789828f5b 0x1d0a269c41b09a5 0x7c437247438b2a 0x1a8e35180068dcb) (w 0x1a34dc69b000d 0x1aa401440078d42 0xa635880288d43 0x332354c6bd0199)) (q (w 0x1bec14240cd8d7e 0x1af637e82848d63 0xa9a142c7010509 0x1c8c1ba42a78e0e) (w 0xdd639283748d7f 0x115a37dc74b08ad 0x1d4422b46fd8e9a 0x1c1e3a984568e03)))) (q (q (q (w 0x11ea22bc75508ad 0x1d64249447b8eae 0x14063b485008927 0x1a82249c7c10925) (w 0x1eec35446a18f76 0xa9e3dd82a68d53 0x1aea35fc7bb0d7d 0x1df436946bb8efa)) (q (w 0x3363be80cc8da7 0x1b6a23dc77d08f5 0x1cd401446db8e6a 0x1b163da86c48053) (w 0x1bea358c7b50d61 0x1edc3c746fb8f6a 0x1a6e3db869a8e47 0x1bf235ec7b70d79))) (q (q (w 0x1e9437346fd8f6e 0x1bae3d286ea8dcf 0x1a392c7a50e75 0x1e5414240078f2a) (w 0x1c063ca8700850b 0x1dba36cc7730db1 0x1dcc35147358ee6 0x1c1e3b987068d47)) (q (w 0x1bba394c72b0e51 0x1cac37146ef8e56 0x1cae48a801a8dc7 0x6a230c4610035) (w 0x21ac00d441b8836 0x1d2e489801a8e77 0x6a20ac4150035 0x119c00d445b88b6))))) (q (q (q (q (w 0x1d3644f801a88cf 0x6a3a8c90b0035 0x248400d475391d6 0x1d5e492801a8eab) (w 0x6a3acc9190035 0x234c00d47699206 0x1dce487801a8edf 0x6a3bec8010035)) (q (w 0x22e400d478f920e 0x1e963ee801a8f2b 0x11aa00dc8270035 0x21bc23540198032) (w 0x3e007846a8f6b 0x1ed200ac01508d5 0x2214395446b910a 0x1cee0f7873a8e57))) (q (q (w 0x10523a5c8830e95 0xd644f4441590da 0x1d3642e874c8f6b 0x1d4a3a8c87b0ea1) (w 0x22443aa475390d2 0x1d5e44a87568eab 0x1da23acc8890eb1 0x21943b7476990e6)) (q (w 0x1dce43f87728edf 0x1e3a3bec7f50ef9 0x21843ca478f90ee 0x1e963e887a48f2b) (w 0x266a00dc81b0035 0x16bc3d647b788ba 0xb3e00882ce8f5b 0xccc525802f0441)))) (q (q (q (w 0x5400c891c8f77 0x106a3e0c967001e 0x24723e8c1330252 0x26723eec1330252) (w 0x1c8419f48018786 0x2a9c435c7c9104f 0xcca436c12107a6 0x14f400a486f842a)) (q (w 0xae433248838a66 0x230244fc5ed110b 0x17cc46048b98866 0xf0c47348d3918e) (w 0x84c19948eb8792 0x163c2cf89589207 0x227e44f8660920f 0x18ec485c63d12a1))) (q (q (w 0x244e31f88be921f 0xc3455e49158c7a 0x2466209840d0602 0xc04490c3dd0821) (w 0x136a48cc91915de 0xb6405f4925883e 0xdc1974983859a 0xa5c4ceca9d1337)) (q (w 0x104c20682af059a 0x12dc22842af95f2 0x8a4117871693d3 0xabe1d282ae8453) (w 0xa5a38bc99d0661 0x1a724cec30d0602 0x8b42c14a9d821a 0x14743394aa78be6)))))) (q (q (q (q (q (w 0x69c57d8334957b 0x27364e6862295f7 0x2bf62e385c90c3d 0x2bfe0f981f104b5) (w 0x352580c5431449 0x2c0e07781710276 0x22344b3899d0fd1 0x1c1c3c885da960b)) (q (w 0x436086833e8f23 0x253a583c65111c5 0xcba2d1c5ad0b46 0x28c0e14b0986a6) (w 0x2c360828afa9617 0x9440ed863d105a 0x1e00386c2961f 0x27a361c2a90441))) (q (q (w 0x18f44a94b11890a 0x2c5631e88d89627 0x233a58bc63d11e1 0x17cc2c14b198ca2) (w 0x2c7632888209637 0x2c7e241803b0859 0x1052590c22d0b09 0x2422591c0f3020e)) (q (w 0x18f44944b258c7a 0x76c5868834964f 0x2ca6326895a961b 0x135a586c2511619) (w 0x150c3e04b2b820a 0x2c3c5864b2d8a8e 0x2c3e2f98580961b 0x3c00a80190ea5)))) (q (q (q (w 0xe941d88a5a965f 0x8ac1a04b0d961a 0x3c00a87569663 0xf942074b3392de) (w 0x2c2e0a08b0a966b 0x2cde0518091017d 0x19ca59cc65111b1 0x45454e43cf879e)) (q (w 0x107c06b84da822b 0x2cee088833e953b 0x19ca59ec64d11e5 0x19244bc4b3f933e) (w 0x2d0e1dd840e9683 0x136c24280350859 0x243a242c105034e 0x19044a74b45961a))) (q (q (w 0x2c345a28977168f 0x4ec0a0891c961b 0xb0c1628674968b 0x2cd63418b348587) (w 0xbe617c86b10e11 0xcc25a4c3cd0679 0xfac5594b4b86a6 0x1e00380e69567)) (q (w 0x39e1d283a3106d 0x1eca5a6c3a51695 0x152442b4b4f8daa 0x1c412e454992f6) (w 0x2d4e1d2866296a3 0x2d561a983a5065d 0x2394467868911c1 0x245c34488e896af))))) (q (q (q (q (w 0xe9419a4b59923e 0x2d762e4866e96b7 0x23e25afc3bf0ce5 0x25d25b0c67b0cfe) (w 0x2d865b088ff0d12 0x25cc47e868312f5 0x2d3c32a4b6196c2 0x1bd43d78654969f)) (q (w 0x113a5b2c25d16c7 0xec20d4b6780e2 0x2dae25c845096d3 0x9725b6c0f30ea1) (w 0x543a84b6f804a 0x9825b8c00f0032 0x1d52032c20500ca 0x295c1304b73820e))) (q (q (w 0x2dd63a387b094af 0x2a6e1d288911535 0x2da25bbc10509b5 0x1cc432a4b6983ea) (w 0x2de63d986548e63 0x198a597c8f7165d 0x30a5bdc3af0bca 0x19925bec0ab098a)) (q (w 0xba43814b7f8cf6 0xec419a42e385c6 0x19ec5bd4b81820a 0x3c00a87689707) (w 0x102a5c2c92f0032 0x2cfc3964b8787ba 0x2e2e58389329713 0x24ca5c6c22504b9)))) (q (q (q (w 0x267c4e14b8f8ca2 0x2e4e4c8833e9723 0x2d2a5cacb411265 0x9725cbc3a3020a) (w 0x8b412e47818f02 0x2e6e32089769733 0x103a3c0c7810b09 0x17c43374b9d8632)) (q (w 0x265638d8994973f 0x3cc26b4ba18d32 0x215c293897a9747 0x2e9e007842c974b) (w 0x1e225d4c3c5067d 0x14743a74bab8e42 0x1c8419e4bad8a4a 0x25bc00c8b32975f))) (q (q (w 0x2ec624a84ce9667 0xc3e1878303052d 0xf6a5d9c1f5065d 0xc3c2054bb596f6) (w 0x414083801a976f 0x2eee18280c29773 0x258c00c80150eb1 0x2efe5c9872c977b)) (q (w 0x2e4a5dcc0f31771 0x266c1984bc1878a 0x2f0e32089529337 0x19825e2c093034d) (w 0x2a40614bc78bc6 0xcc25e5c3051793 0x2fa5e6c105148e 0x4444244bcf8146)))))))) (q (q (q (q (q (q (q (w 0x2ede38b8bb697a3 0x23625b5c06d16d5 0xcd25e9c8a506aa 0xf0c19f4bd5820a) (w 0x120c2164bd78222 0x2f6e217844a97b3 0x1236246848b0b01 0x11225eec42f0891)) (q (w 0x30a5efc419082e 0x1f025f0c0c50056 0x34c0c24be388fa 0x2f960918232830b) (w 0x30c062802b013d 0x2fa6085835097cf 0x5a25f5c0f70661 0x13405a4bed81fa))) (q (q (w 0x1a1c330404d894a 0x2fc628c84e297df 0xe64577830f1241 0x10cc3a14ab5956a) (w 0x2fce2e7857a8e87 0x167e452859f1155 0x2ad25fac24306a1 0x4b40b34ab58d12)) (q (w 0xf6c2064bf780ea 0x16644534bf995b2 0xec2b7822097f7 0x594023816897fb) (w 0x3006525822097ff 0x199a601c091018d 0x18fc44b4c058bd2 0x178410d8574980f)))) (q (q (q (w 0x30262d588aa8bc3 0x302e07a807b02c1 0x13a2606c7830b05 0x8941a84c0f8866) (w 0x26ae1d589aa9823 0x124a609c11909c9 0x262c2fa8431091e 0x124e3df861c891f)) (q (w 0x135a3dfc06d0e85 0x1b45664c1589e6 0x305e4c584e6959b 0x93260cc2d10cf1) (w 0x1cfc2274c1b8596 0xd4402781c2983b 0x30863c18670983f 0xcf250cc3ad1431))) (q (q (w 0x4642734c2383e6 0x112c03687da984b 0x105c20c84ab099a 0x30a61e28922984f) (w 0xe626a803909ad 0x1052614cc2911d1 0xf143554c2b81a2 0x209c3b34c2d8a42)) (q (w 0x30c608c8c25185f 0x70a619c6070cf1 0x30aa61ac67905ba 0x3ec20a4c2b81fa) (w 0xd841d2833101d6 0x18ec48f863f116e 0x30e631f891a986f 0x278a61bcc371235))))) (q (q (q (q (w 0x18ec2d5891f16b2 0x262c3d383f30caa 0x13cc4808419184a 0x22da61dcb2309ae) (w 0x246c61d8c3d8c7e 0x30de61b87ff11a2 0x105c20c85ab1481 0x30ee3d887471483)) (q (w 0xd7c44e85ad0caa 0x19945ac8b230662 0x22dc31d891f074a 0x30dc48283f31872) (w 0x30fe2d58654986f 0x2c8c61e4c3b9876 0x31062ee8b249647 0x1952621c6870cc2))) (q (q (w 0x16ac55bcc25156e 0x311e2668562988b 0x30ec48b4c498d0e 0xec452884149897) (w 0x7a441287db02e2 0x2cc0e14c4d83c2 0xd8c10a83368167 0x288c29086aa989f)) (q (w 0x313461e4c518832 0x247a626c8e91856 0x31366268c538c76 0x23a462681d51089) (w 0x315618280be989b 0x112a626cc4d1209 0x2dd42264c5780b6 0x18fc4d688b698b3)))) (q (q (q (w 0x313462ec4f918b7 0x317e29e8678989b 0xe946294c618c0a 0x30ae61583610662) (w 0x105c20c85b10899 0x31961d5866498c7 0x313431f8c2b116d 0x8541af83369857)) (q (w 0x318c5ba8654989b 0x136a5bac0710b62 0x14fc0594c638856 0x319e2a086788167) (w 0x31a6302854b0cf1 0x31ae3d3898b1849 0x17a4636c3a90cc5 0xdb410a8b2498df))) (q (q (w 0x3441d88331066a 0x311620c8c4498e3 0x164c2f98c210b01 0x3114480864d121a) (w 0x17742ba4c738832 0x31c40ec882498eb 0x30dc4748c2b0ffe 0x2c92615cc3d18a6)) (q (w 0x105459184db0856 0x130c2b24b239856 0x30ae04081608acb 0x298a61bc6030c65) (w 0xf4c59d4c71843a 0x1e1c3b28c2498ef 0x2c8e591891a98f3 0x157263dc4830bd9)))))) (q (q (q (q (q (w 0x314263ec4ab0a32 0x14844e14c7f878a 0x245c33d8c529903 0xd9413e4c839876) (w 0x18ec5ac4c8580f2 0x1d8c3a28a4118fe 0x106464189231446 0x2d62520c8d11236)) (q (w 0x79c31d8b599876 0x135a641c91b0ffe 0x13d462d4c8781f2 0x321a645c9011913) (w 0x322c48d4c8d89ea 0x323e4d484089917 0x29065208c8b1905 0x2be2641cc891235))) (q (q (w 0x1e9c32a4c8986c2 0x314e629891a9917 0x314c3308c411895 0x245a520c91b1482) (w 0x2bd43ff8c43188a 0x19841bc82b9076a 0x30c2620c3f30cca 0x316c48d4c318832)) (q (w 0x1ffc520890509f2 0x19f449183c51862 0x2414468891b1882 0x278c61e4c419482) (w 0x246c62088e90d16 0x321a620ca41120a 0x24146208c4589f2 0x30a46184c919482)))) (q (q (q (w 0x22da614c68b0cfa 0x1ffc614863f13d6 0x234448d8c411922 0x3192618ca41120a) (w 0x14ec0c04c418d16 0x13cc2b041818a06 0x440c0868b1923 0x31cc48b41819882)) (q (w 0x19244918c43078a 0x24043ff818111d2 0x246c52089051862 0x19a20c0c8d11646) (w 0x1a2c2b04b23959e 0x60427b8c5a9887 0x241448d8c311202 0x16ac48b41819482))) (q (q (w 0x29062558c2717be 0x68a0c0c18118a5 0x15042b14bdf8746 0xf1461489231863) (w 0x2f5c19f891f108a 0x1d9c39081190c76 0x1d145208419184a 0x13cc4808c250ec6)) (q (w 0x18e2422c8d10832 0x1a2c4f14a41862a 0x18fc48f88b71853 0x211642288e90c76) (w 0x211642284f90ffd 0xd8c62dc0ff10dd 0x325634389b09927 0x2c96592863b123e))))) (q (q (q (q (w 0x135a64bc2bb0bdd 0xf146394845908a 0x104a639c6491246 0xe94345835f0626) (w 0x1b43ed8c7311d2 0x1d1c612844d1202 0x22743d387b11316 0x18ec48f8b750caa)) (q (w 0x105c20c80ff0ffe 0x2c9448b88450b56 0xf141fc441791a2 0x211629985048fb7) (w 0x2c9624b84990cf1 0x135220bc4171879 0x4645d44c7388fa 0xbd425d86209933))) (q (q (w 0x17be15c85ee9937 0x188220bc4171235 0x28042c24c9d85e2 0x32861e28670993f) (w 0x25f2651c10b067d 0x8b43574ca58a42 0x132c04980c6994f 0x16ec5ba889c9953)) (q (w 0x32b62c586549957 0x15d2657cb751235 0x32ac657889d042a 0x18f448f89090bba) (w 0x246c61e891b0c76 0x246c20b89051896 0x105c0f08904913b 0x22dc62980a111d2)))) (q (q (q (w 0x3dc0d14c3d9872 0x22743ff81810762 0x60661c88b718a6 0x6060c08c3d1049) (w 0xd841d28b590819 0x31fc62888e90776 0x30e445b81811246 0x195c44e87ff11a2)) (q (w 0x246c20b890518a6 0x3fc27a84d68303 0x227464187fe882f 0x19440c0c1811202) (w 0x2276327890c904b 0x1982468c68713a9 0x19825acc5dd0cf6 0x166444e4c398cfa))) (q (q (w 0x19444804c3d8302 0x241432589231446 0x19543d3898b18ba 0x312e48d81810832) (w 0x30f66258c3d1235 0xcca540c98b1501 0x2c3a625c21501d6 0x32ac5014c518832)) (q (w 0x241448b8c270d0e 0x192c491852118a2 0x1d1c27185810be2 0x1e9c3d8898b1402) (w 0x247c48485990caa 0x1ffc20c863b0c7a 0x24060c08901187a 0xcc20bcc17906f9))))))) (q (q (q (q (q (q (w 0x240444e490986aa 0x21ba412c8250302 0x2dd43ff489d86aa 0xfa455f4901987a) (w 0xc1414b8a47122f 0xb4422049238622 0x280e10a832e85a3 0x18c24e4c2fb1391)) (q (w 0x19a41cf860305fe 0x8ec17f827c96eb 0x1624326841c984f 0xf341e889da98a3) (w 0x317601d821e98a7 0x208a63fc5730562 0x53c2274c838762 0x7a40ea87ce829f))) (q (q (w 0x28460f38a109957 0x32be1d586890cd1 0x1df2658c39f0ccd 0x203400780150032) (w 0x32d61bd81829967 0x32de2cc85ab12b1 0x264465cc119067d 0x32f61bb82969977)) (q (w 0x32fe33286610572 0x2ef64b1800f1779 0xae019802b04e9 0x15e265accb50379) (w 0x2cc41044cc18bd6 0x1bfc35186e70246 0x129c30942098e06 0x1484272461385ba)))) (q (q (q (w 0x33164cf8a869987 0x21f2574c1f315d1 0x331e4438b1b9636 0x7c60f881f316a1) (w 0x216c2db85bb198d 0x1be42c581f303e2 0x7c63d38a010f66 0x222a5a8c1071205)) (q (w 0x18f443c4cc78c76 0x2d54665c2151993 0x33364458cc7111e 0x27e440cc1e11031) (w 0x219c1aa8cc7111e 0x2ff426d4ccd999a 0x333407f8aab1496 0x3322666c7f306ae))) (q (q (w 0x224c32a81f183e2 0x162c4458ccd0c96 0x7c457a87f2999b 0x222c3258893195a) (w 0x33220f8cccd10ea 0xb413d4cad913a 0x332c13d402d8426 0xd3c016873b008e)) (q (w 0x222c1aa81f1019e 0x287431d888e805b 0xcbc445888103de 0xb3413b434f86aa) (w 0x7c41a7823706a2 0x284a016c02d06aa 0x332c01641f18226 0xb64458cad1116))))) (q (q (q (q (w 0x2ba21a7c35516a1 0x139239dc7a71402 0x18f44454a138a32 0x332e2178058995b) (w 0xb4666c5b110b5 0x2ba443e402d9116 0x2804328864f10e2 0xb444586550f4e)) (q (w 0x333e290866e805b 0x2bfa57cc0ff15f1 0x21f2668c5ad05e2 0x334e42d859b0c9a) (w 0x335643c821518e9 0x224a66bc58b0b4a 0x7cc5068cd98c92 0x1c743c2858299b7))) (q (q (w 0x16ac66b888699bb 0x28344c88c8a99af 0x224c2d581f319bf 0x19f4445888710ce) (w 0xb443186870d16 0xd0408c887099c3 0x333266dc1f319b6 0x335e32a8ccd99ae)) (q (w 0x336c671c9910f4e 0x218c57a87f319b7 0x33844f14ce5805a 0x308a670cce510ce) (w 0x4641a04ce58776 0x3386670888a99cf 0x103a674c21b14a9 0x1ecc37c8aff05c2)))) (q (q (q (w 0xd7c42d8cd30caa 0xeec1e28867074a 0x222c438802d10c6 0x334c6718c2299a7) (w 0x3364445802d10c6 0x338c1a04cd390e2 0x222c3f98cd30232 0x334e0f9802d10c6)) (q (w 0x21f4574c59b15d1 0x335c3d38a010c8e 0x2834449864910e2 0xd8442d886719c6) (w 0x222c0f98cd306c6 0x2ba2669c02d10c6 0x3352574c7a71402 0x216c39d858b0b1e))) (q (q (w 0x224c324887115d2 0xc545db473b9116 0x7bc1d2840b13aa 0x335a0f7ccd31102) (w 0x21f239dc88b0e76 0x1cee449873b0c8e 0x283243eccd71115 0x33940f7488183e6)) (q (w 0x1ecc390888110ce 0x1cec016886310fa 0x1cee666888a83df 0xb8443383a50815) (w 0x221c6698aff19a2 0x308c1dd86f903de 0x222c43e87b30e42 0x1cee39d802d10c6)))))) (q (q (q (q (q (w 0x21d440cc3b11031 0x3fc627488199c2 0x21e439d885b1102 0xe945014881995a) (w 0x32b443c888110ce 0x1cee669873b10b6 0x33241d28cd31405 0xb8420548819116)) (q (w 0x1be46118aff0776 0x335c2d687b30e42 0x218c1d2888110b6 0x7bc4438cd3005a) (w 0x192443841ef9116 0x336c43348818232 0x218c39d87f303de 0x30aa0f7c88b005a))) (q (q (w 0x1954445473b81fe 0x1022574c9910f4e 0x216a57fcaff05c2 0xeec57f8bb79406) (w 0x1ecc39086f91846 0x222c31e88790caa 0x2bfe0168863074a 0x1ecc37c8cd1176d)) (q (w 0x219c31e865510f2 0x303243cc88b15fe 0x21e25dbc9990be6 0x21d457f88671032) (w 0x193458d481999c2 0x195443887a71402 0xd843f9888b0232 0x218c0f983c510ce)))) (q (q (q (w 0x22043f94871805a 0x1be4668885b06c6 0x219c44586550f66 0xd0443888930cfe) (w 0x7cc40c8ae91846 0x1fce0f7802d10c6 0x222c4338cdf1125 0x1fcc44386890cf6)) (q (w 0x7bc016886303e6 0x26443d3887c8fe7 0xb443181f3141a 0x16ac445402d9126) (w 0x7bc34481f3910e 0xb433d81f29033 0x7bc3f9881910ce 0x7be38d8670805b))) (q (q (w 0xd8c61541f3878a 0xd7c1ca8a028e37 0x29141ed8aa88fe7 0x223a40ccbf915b2) (w 0x582016c02d198e 0x187242dc13300f2 0x18fc44548638be2 0x121c15d85ec90cf)) (q (w 0x21d66168cc290e3 0x2a4243cc3650819 0x13e426b487d85fa 0x221e24b85669103) (w 0x972445c10b09c9 0x131c31c488f80b6 0x16c22848938bc6 0xb4433885e9553))))) (q (q (q (q (w 0x1ffe61e87fe805b 0x325a026c1b90099 0x19fc63741b9890e 0x219e1aa890290bf) (w 0x309a481c58f0b09 0xd8c6254ae98b72 0x216e1ae885a95ff 0x2c3a58dc597154d)) (q (w 0x118c167458d8b1a 0x2b561a98ad4859f 0x20623c8c5c70f21 0x1a0c5da48198d06) (w 0x24663458918961f 0x2dd2247c52b091d 0x12bc2474b758b72 0x166c2d38948891f))) (q (q (w 0x2fe62d88bfa976b 0xd02438c871034d 0x120c3344bfb845a 0x10cc08784e6981b) (w 0x309e16285829847 0x1e9a61ec4330b01 0x4640a946b58d6a 0x2dc64a58b709897)) (q (w 0x31be472864b12f5 0x13925f5c36317d5 0x18f44bc4c97821e 0x1bf43b8852e995b) (w 0x1dc621984e68a5f 0xd025d5cbab0681 0xa6c1054cc7823a 0x3fc6008aaa8417)))) (q (q (q (w 0x332627c81689803 0x253a666c90f12ed 0x33466668641121e 0x18ec4b34cd3874a) (w 0x136a66bc96b19ab 0x148c49b4cd9885a 0x148442c45278a4e 0x2532293c5271092)) (q (w 0x2a6a66dc5ab0b4a 0x21bc6694ce199aa 0x2472669c36101fe 0x4842724ce38c7a) (w 0x33ae31e896699cb 0x334c1984ced9296 0x24e2669c36101fe 0x14b42724cef8c7a))) (q (q (w 0x250a679c12119e3 0x18ec4a24cf599de 0x33e631d894299ef 0x24d267dc361155d) (w 0x643d24cfd8c76 0x33fe3f28015001e 0x158a443c8870ac1 0x13cc26a4d01898e)) (q (w 0x188414f87909a07 0x2efc1fc4d058c3a 0xadc65e4bbf878a 0x6f40d081a305b2) (w 0x15c2784cbd837e 0x12c278405780a6 0x14a43374d07808e 0x33c60898cf09a13))))))))) (q (q (q (q (q (q (q (q (w 0x276a475c8eb0d55 0x342e01685290a56 0x343626484c3001d 0x343e44f85e90cc1) (w 0x8a251ac02d1469 0xb434b4229805a 0x1a6e016869a8d2f 0x1a72352c02d0d49)) (q (w 0xb4351469d805a 0x1c0e01687028d47 0x1bfa382c02d0e09 0xb435846ff805a) (w 0x1af601686bc8d63 0x276a142c02d0509 0xb417149db805a 0xbe601682f885c7))) (q (q (w 0x452003c02d000d 0xb46294115805a 0xb6016820898a7 0x82640884f51265) (w 0x344607480f51239 0x344e35186ed0465 0x18ca68ac7010ed9 0x188268bc2b50552)) (q (w 0x543c74d19896e 0x346e49f8019001e 0x204268ec6a508ad 0x195268fc8070c7a) (w 0x160a690c79d0f56 0x195411687a71402 0x9f401782769a47 0x349e27b85669a4b)))) (q (q (q (w 0xae615d82b9034d 0x162451cc1f71471 0x1bec3b585129a53 0x193422184f08a27) (w 0x267404680be8ed7 0x10c42714d2b80f6 0x1b1a697c52b1a5b 0xd5419746c78d36)) (q (w 0xb1616285f89a63 0x34ce07d835715bd 0x1f0a69ac10709b5 0xc544544d378de6) (w 0x172c3314d3992c6 0x16c42d58d389a77 0x34fe31f89669a7b 0x25aa025c04b0839))) (q (q (w 0xff469d8d418c76 0x20321fec9670802 0x80c5b8440181ee 0x351631f88c49a87) (w 0x351e0b380cf02d1 0x352609481330e55 0x34e62c9859b1a71 0x18fc4b58b531189)) (q (w 0x259c5a9c5cb0c76 0x352c3448d409a97 0x15f42e04d4d92ce 0x96c6a7c1f90aea) (w 0x22a44b185970b96 0x35240388cb29aa3 0x117c2e085750076 0x15f42e5846908ca))))) (q (q (q (q (w 0x22a411688df06a2 0x262c678403b844a 0x24bc42886550f4e 0x1cac328896f027e) (w 0x2d2c65980cf0c96 0x117c145821f1a92 0xd442cb846908ca 0x894454822d11be)) (q (w 0x2d2c10e8d449697 0x172c01d857912ce 0x353c130403b92c6 0x172c1708d510076) (w 0x35344b1859707fa 0x101c20288a91296 0x1ebc32a89668077 0x258c2cb803b0dea))) (q (q (w 0xee6a588a91a9a 0x97a1fec5d713b5 0x194446f45d7845a 0x25ac54d8d3a9697) (w 0x33ac01d4cf18522 0x33ae69f88c48077 0x25ac54d867f1a75 0x19fc5a94d498522)) (q (w 0x35364b38cd512d6 0x346c25e8d21136d 0xb8469c8b530d16 0x11a4232831319fe) (w 0x35344b785f308be 0x25ac01d831512c6 0x10cc224403b92ce 0xee66a803a897b)))) (q (q (q (w 0x1f924dbc42f0b11 0x113c454806d0626 0x2d4e4b38d3d16ce 0x335606d83cd0059) (w 0x348601d864f12ad 0x335269cc63d16e1 0x32e462581fb0402 0x25bc197892f118a)) (q (w 0x9840fc86470c9a 0x2a2c0388569044e 0x171417088a90b86 0x258c20384051222) (w 0x1be436a87210c5a 0xec4ab86550f66 0x348446f858b1a96 0x11942348cb312ce))) (q (q (w 0x16dc69c45c588be 0x119423489670b8a 0x171601d895708be 0x193446f8ce7125d) (w 0x10bc2c4864f044a 0x33fc4b184bb16a6 0x17142e68313062a 0x1ec43a387b30e42)) (q (w 0xec4ab8d3d0caa 0x11942348cb312ce 0x350c462403b88be 0x9840fc832f0aea) (w 0x1be401d88a900e2 0xb8469e86550f66 0x352c20384050b96 0x11942348cb312ce)))))) (q (q (q (q (q (w 0x15ca01dc5c508be 0x582202c57518ba 0x10ac01e45c581ea 0x10ac2bc49118116) (w 0x317608e84e496a7 0xcc266ac06f04bd 0x23141b080ff19c2 0xee01d82911a7e)) (q (w 0x15602a80511451 0x133431786871a81 0x259c2e585cd0c5f 0xa44145831b063a) (w 0x7544284ce18076 0x7540e1885099cf 0x9242a68053009e 0x191c327864d07e2))) (q (q (w 0x119414a85cd0b12 0xa44670893f08d2 0x152027c03b11ee 0x8944288c510522) (w 0x137c35781d50a9a 0x24fc23484650b9a 0x13c21788f719c2 0x13e01d88df12de)) (q (w 0x193c027864d125d 0xd5c600404f8c8e 0x11a631e894a80a7 0xc7402785b519d9) (w 0x13e01d82910516 0x1abe02785b719d9 0xa444a589c10ae9 0x1eca14ac5cb052a)))) (q (q (q (w 0xa5446249c1975e 0x13c5d7c63f0c7a 0x20c2027c6af12ce 0x26644b144018802) (w 0x255a357c7e5062e 0x267c0278c019332 0x314601d88f7078a 0x2fac4b5838b1189)) (q (w 0x78c418880d0cce 0x258c18b87e503ba 0x172c3ed837f18a2 0x1ccc01d88f705c2) (w 0x1abc4ab4beb8f66 0xd42357c99f009e 0x305a628c35d025e 0x338602789570866))) (q (q (w 0x25f25d7cbaf12cd 0x26bc1fc4ced9316 0x33fe1168a0c935f 0x24fa690c7b30e42) (w 0xc6c2e585cd0c5e 0x2ebc148828b063a 0x237a18dc03b12ce 0x1ecc390865119fe)) (q (w 0x255c454859b0caa 0x23dc4b38baf009e 0x804130462f8076 0x18bc652892e99ff) (w 0xc6c32a87a71316 0x13c4ab89670b36 0x339a18dcbaf1152 0x18be01d88f707da))))) (q (q (q (q (w 0x329618d864b12dd 0x15d44978ac91295 0xcf24a5c5cb0c92 0x34f646f8ce78776) (w 0x280412d81f91295 0x1ecc3d3822d0df2 0xb84652865511be 0x13c4ab88a90b36)) (q (w 0xc6e5d7831b12de 0x252e21b812309cd 0x259a5d7c97d125d 0x8b469e431b8636) (w 0x13c4ab862f11be 0x18be32a87b30e42 0x19e43248519175d 0x262c3178baf8b9a))) (q (q (w 0x255c4b386550f4e 0x18be18d858b009e 0x255a200c1e10801 0x1e9c4c5804f175e) (w 0x19644b54baf8caa 0x258c25b8d3b0c46 0xdfc0f487e5062e 0x1e7c5d783bb07f2)) (q (w 0x19543d987af0e66 0x162c01d88f705c2 0x259c18d862f1152 0x3a40938c2a8c5f) (w 0x6ec33b81bc8cb3 0x4b406081610336 0x6b40d046778146 0x29fc04580f51856)))) (q (q (q (w 0x133c32c86770e56 0x78440688511062 0x119422f81e703aa 0x9c4137855111ee) (w 0xa2c148831f063a 0xec18d862f0c5a 0x24fc33e8cd684e3 0x2bdc6a0427184e2)) (q (w 0x117e4b3827184e2 0x117c4b78beb0f4d 0x259c18d858b0caa 0xc6c2c58cde88cb) (w 0x23dc4b3845f12de 0x1194454822d0076 0x982232c04f12ae 0x11945a5462f80e2))) (q (q (w 0xb8455883f888cb 0x162c398803b11ee 0x18ba32cc9670636 0x1abc19788a903f2) (w 0x1be41fc81e306fe 0x19543d987a70e66 0xd441dd8659101a 0x259c18d858b05c2)) (q (w 0x117c4b7803b11ee 0x195467087a68cb3 0x24bc4b3831b0b16 0x119632c810b08ca) (w 0x196601d81d911ed 0x20c44b389eb1a81 0xa2c18e862d0cb2 0x203418d82910076))))))) (q (q (q (q (q (q (w 0xc6c232826f06ae 0x11961dd8be884df 0x9be4b3826f1a89 0xc7432a86af0f4d) (w 0xa2c148831f016e 0x259c01d831b0b16 0x237c1e2845f12de 0x23dc22f896f04de)) (q (w 0x16ec234428b8076 0xa2e14589670636 0x22a4148cd210ca9 0x162c13788df0516) (w 0x259c02789570636 0x117c4b7803b11ee 0x124133824c84df 0xa2e64f87a684cf))) (q (q (w 0x166413782250caa 0xc6e02789570866 0x9bc1128a0d11bd 0x1ecc390803b11ee) (w 0x255c2cc86550ca2 0x24bc138896f009e 0x1c143cc403b8636 0x9be0f38400809f)) (q (w 0x13a201dc03b12cd 0x12dc2198595029e 0x9c62908554829f 0x274461e431b896e) (w 0x174c2e889da863b 0x10cc50a8a92863f 0x266469b8a8a8803 0x117e17883c5045a)))) (q (q (q (w 0x22a2234c0510885 0x1cf42124295852a 0x13cc2af46598d4a 0xba413046778a76) (w 0x4e453846af83fe 0x8bc21b89028e57 0x1cf61d88666886f 0xefc33849039062)) (q (w 0x1cf62e5873c93a3 0x1a72558c07108a1 0x199a5a5c6ff0456 0x76c47b88310756) (w 0xfe25d7c5cb03ce 0x172c61c4be985e2 0x20c439e8d4497d7 0x17dc37f4ca583b2))) (q (q (w 0x338621784e299bf 0x187269bcb3f0f4d 0x195269dc621053e 0x34dc32a4d3d9572) (w 0x34fe1ac84109a6f 0x23dc4b38ca51019 0x24fc4b58af70d16 0x350e21a869c994b)) (q (w 0x25ac6528baf1019 0x1c0a406c9670c76 0x34fa5d7c3c7077e 0x28046454ca587be) (w 0x259c2f985871a7f 0x352c5f789629a97 0x8944ab892f0866 0x4bc1a8864f0ca2))))) (q (q (q (q (w 0x172c1dd83c910a2 0x3002428c80d06ae 0x19543d3899f0c9e 0x1f92428c85112ce) (w 0x1a1c31a84cd03ba 0x172c2e6885112c6 0x23dc39e88310076 0x25ac3458cf08077)) (q (w 0x172c4bf83f88b9b 0xd8c27c81668e7b 0x1f94651880d0102 0x1cf417882f51152) (w 0x23dc4b587330e42 0x2de44b3473d8b9a 0xec46f83c50e7a 0xee2e688f712d6))) (q (q (w 0xec4b1868715ed 0xee4b3863b12d6 0x35122e6c10314d1 0xee4b3893f0076) (w 0x25bc49f8beb1a81 0xa5201dc9670076 0x162c4b385b10b4a 0x259c6a2803b052b)) (q (w 0x1cf65c887a68077 0x9bc41889f71a81 0x1cf446f835703c2 0xec4b78655101a) (w 0xe94333426f92ce 0x172c13788f719ae 0x9be01d896f0a42 0x2a4a39ec7bb02c1)))) (q (q (q (w 0x20c63d387e5933e 0x1954428cced0f4d 0x259c1378d449153 0x171603f85c484df) (w 0xec2e581e11205 0x23dc4b38d41118a 0xec31d8d488077 0xee4b388c504de)) (q (w 0x392137c1230d39 0xea072c6970d82 0x203201dc9670c7e 0x351401d892f082e) (w 0xa8c311403b92ce 0x1b0625b85548b97 0xee01d829519d5 0x17602e811702a5))) (q (q (w 0x45e41789eb12b9 0xa5646c864b12a5 0x203622b852916bd 0x320a462c3b115f5) (w 0x1ac13048df874a 0x215c1a98af291ef 0x18744b0490391ca 0x24fe1d889c4925f)) (q (w 0x82e12e820b04bd 0xd0a4abc1730375 0x23322bfc6710afe 0x259e45989638c96) (w 0xe4e1c982850e4d 0x20543f7893f1025 0x27da393c7f9100a 0x235a4b5c0f706ae)))))) (q (q (q (q (q (w 0xbc457e496f8c96 0x1ae635c87f892ff 0x2dba57bc64b11c9 0x941304afb803e) (w 0xd5c4724025803e 0x1d402c4b6f9026 0x24fc4104b798146 0xe1c192493f91ae)) (q (w 0xa7c1304b9183f6 0x80c0fd86e497d7 0x300605180588dcb 0x233a1b9c3730ce5) (w 0x592641c8210756 0xb9437f4ca386b6 0x11e42ed4cd785d6 0x115c377823499d7))) (q (q (w 0x30c2678c4310866 0x2a6c19b4c318d0a 0x1a244774d4186c2 0x1a2c4a34d458d0e) (w 0x19fc33e88ee9a93 0x352c6a488fe9a97 0x33608e80cc9a93 0x11326a6c11d09cd)) (q (w 0x161a6a7c43500c2 0x2d5445e4d51845a 0x354e4a288d711de 0xcfa6aac5b50ae5) (w 0x191c4794d57823a 0x9c011825c9ab3 0x23026adccc70d4a 0x23fa6aec8cd0c8e)))) (q (q (q (w 0x322646688151912 0xa5a1edc03b07b5 0xec4d442978076 0x28ce01d8a329353) (w 0x291a1cfc03b073d 0xec50d4a478076 0x291601d8a449437 0x2a521cbc03b072d)) (q (w 0xec56a4a958076 0x27c601d89f095ab 0x2bba575c03b15d5 0xec50e4aef8076) (w 0x2a3601d8a8c943b 0xaba007c03b001d 0xec4ce42af8076 0x5601d8014933b))) (q (q (w 0x220a00cc03b0031 0xec5d348838076 0x2f3601d8bcc974f 0x2062187c03b061d) (w 0xec58748198076 0x2ad601d8ab4961f 0x32fa48cc03b1231 0xec4e44cbf8076)) (q (w 0x2dd601d8b749393 0x32c2491c03b1245 0xec6864cb18076 0x32f601d8cbc9a1b) (w 0x34a2647c03b191d 0xec6954d298076 0xee01d8a389a57 0x1b1e3ff80c90d8d))))) (q (q (q (q (w 0x18742fe82e50c45 0x10343058a9a9473 0x357e34283e50cf2 0x2b526b0c1270ea9) (w 0x42c3b84ad58d1a 0x3046608825c9ac7 0x1e524b7c96f128d 0x4fc1a84d65801e)) (q (w 0x208432588389acf 0x35ae17886229ad3 0x14ba6b6c33b04b5 0xf2e62989db0796) (w 0x199c24382b90bd9 0x1d52297c1a716fe 0xec429745ed8032 0x35926b7c0f70a5f))) (q (q (w 0xf6a6b2c019002a 0x35c62068413060e 0x35ce4d489c90811 0x35c46bac3991391) (w 0x19fc430883f13ca 0x2c3c4f04d7786ca 0x3c00c874c93c3 0xf6c4e48410961f)) (q (w 0x19fc6b883a90732 0x2ecc33f89e09ae3 0x11dc30e49e1874a 0x323c108827e9af3) (w 0xf5c4e44c8f86ca 0x24826bdc413081a 0x35ec1cc8aef1392 0x30ce1f78c329243)))) (q (q (q (w 0xfbc14b4d7d943a 0x2c465a81c29aff 0x22c01e40b1825a 0x36062db8576996b) (w 0x17b600780150bd9 0x360e1c083870e05 0x15ea6c2c1390ea1 0xcca6c3c5bb0bba)) (q (w 0x184c0e14d8983ea 0xa5c32383e90cf2 0x30d61f78c349b17 0x363600b800d0edd) (w 0x5c414b80970edd 0x36340d381a302e6 0x18742f88678812f 0x362e61a8d8a9b1b))) (q (q (w 0x2dfe33d8d7d16fd 0x2fa6bec2151b01 0x69c0d6839f05fa 0x2fa6c0c08b0342) (w 0x4cc4f34d8f8152 0xbfc185829693cf 0x21941cf80968617 0x36460b98296812f)) (q (w 0xe7c0d381a30122 0x365632788f29b27 0x34c26cbc64b1131 0xf9c14b4d99842a) (w 0x193c4af43e787d6 0x32966ba8ca49b37 0x1ff26bac3eb1439 0x152c5974d9d8d72)))))))) (q (q (q (q (q (q (q (w 0x25ac44b4d9f8a8a 0x1626d0c899103a 0x32f211cc239015e 0x12ac2284da382e2) (w 0x130c26485ec9b4b 0x2c3e00a8b0e9b4f 0xa5a1ebc3d7052d 0x35ca6d4c39f1582)) (q (w 0x102418381a302e6 0x235c5a689449ae7 0x4fc09c87529b57 0x287411b83eb06a2) (w 0x36b643488671212 0x6fa6b3c23d1acd 0x359c3a980cf01a2 0x34c44cd820d07ce))) (q (q (w 0x32946bd40cf90d2 0x35ee02d8274994b 0x582652c68b1949 0x368a6d7c079025a) (w 0x35d44f34da3824e 0x3ec3a98869019e 0x8fc13340cf81d6 0x31442048161046e)) (q (w 0x26a2075c3df025e 0x21e42098267860e 0xe644e48aea90f3 0x21e643c89e78752) (w 0xf741eb4d758d16 0x26942dd863087af 0x1e3a6d8c8c7117e 0x1df26d9c139027e)))) (q (q (q (w 0xf9c6b389fb0272 0x219c4848a4b143a 0x36d63f887f51026 0x368a6dbc5f70ce1) (w 0xf9c6284da3802e 0x34c410683e698a3 0x36ee1f589fa9b73 0x35926dcca1d1b71)) (q (w 0x25a6dec5350a7e 0x162204bc23b0482 0x35d44674dbf8c4e 0x13042b14dc19376) (w 0xa5a6e2c6871b87 0x23f234fc3e70d3e 0x37026e3c68d0d0e 0x17dc30f4dc190ca))) (q (q (w 0x10cc4c684e29b93 0x372e1508622931b 0x5926e6c30f081d 0x4e448e4dcf825e) (w 0x72442a4dd1827e 0x37561088a549ba7 0x375e093812d1239 0x376626184c90f81)) (q (w 0x1e6a48bc917052d 0x1ab46124ddb982e 0x377629f87c08d5b 0x227c330847f0ac5) (w 0x24726efc67d0a82 0x15143e04de180f2 0x37960f287e89bc7 0x2cda6f3c0491239))))) (q (q (q (q (w 0x10c460e4b3780ee 0x16ec2ba4de9891e 0xb340e14deb8bba 0xb2c50e8a029bdb) (w 0x1dba501c27b04fe 0x1e43aa4def824e 0x2b3c3304df180fe 0x27fc5014acf913e)) (q (w 0x17dc6894a03842a 0x2cda6f9c67100ce 0x17541fe4b378612 0x37d6004822287fb) (w 0x37de40f83ab1169 0x2f726fcc58912b5 0x8546f54dfb8956 0x14cc29e87c09bfb))) (q (q (w 0x378e2a58de29bff 0x1d62617cc2f0ee1 0xb9c6e44e0180f2 0x35860968d609b93) (w 0x1632701c5f10b11 0xb843114e058866 0x107c5f94e078956 0x38260b8891c97e7)) (q (w 0x160a6f7c12d1bdd 0x4fc3aa45839842 0x6bc0d141398272 0x3072610cd73035f) (w 0x69a60ec433182e 0x14842004d738372 0x383626385669c17 0x9da707c1750341)))) (q (q (q (w 0x380a708c1f503ee 0xc2413a4e03885e 0x31460408c510422 0xa5a709c5e70f81) (w 0x250a70ac30905fa 0x23ec4dc868b0a42 0x193c4714e178cae 0x386e24c87c09c33)) (q (w 0x198270ec4ab0891 0x192c4bc4e1f8bce 0x3602711c52d1c43 0x2044328def01ea) (w 0x49c09687529b03 0x389617a87429bdf 0x2222713c39f0cc9 0x10326f5c1f51bd6))) (q (q (w 0x99e4f3841304ce 0x1392372c2010dc9 0x14420e49e7945e 0x128c2538a28945f) (w 0x12e45694e298c1a 0x38b642f83da9c57 0x54a717c7c7173d 0x17944d44a5794ae)) (q (w 0xa5a331c6630816 0x16844b84e31815e 0x2bbc20745a1929e 0x169c63a887a9c67) (w 0x169e2c581f510ba 0x9f22cfcad70b3d 0x225a56bc9ff1392 0x384271ac8c70b5a)))))) (q (q (q (q (q (w 0x9da708c7f506ca 0x8546ea89c90076 0x321420e4e378fe6 0x34a42ee8495100e) (w 0x2bbc30186370c62 0xea401d83151c22 0xec56b4c858732 0x38460978ae695af)) (q (w 0x329266eccdd0681 0x169c4444ca586b2 0x22622d3c5ad04a2 0x164c4a44e398c9e) (w 0xfa414b4e3b929a 0x38fe1828a909c7b 0x20aa720cabf052d 0xaa42ba4e4383b2))) (q (q (w 0x89470142a9880a 0xfa61f48d7e9c07 0x15d26bfc433194d 0x1a8c6c14e458b6a) (w 0xf9c7204e47844e 0x227a720c6670bd2 0x2a8244fc66108fe 0x2a86257848f0bea)) (q (w 0xc9207ac0f514a1 0x1d448e49af935e 0x2c4601a8b1094a3 0x224a724c4f30071) (w 0x16b44bf48938d0e 0x27861af89e092ff 0x175a725c59315c5 0x291c48b45d78b36)))) (q (q (q (w 0x21e61b28878922f 0x34aa490c3591241 0x370444c4d2b801a 0x2d365a68dac9b83) (w 0x36d2058c0110161 0xd6c0754dad86aa 0x18263048e2881d7 0xff2628c35d18a1)) (q (w 0x171c18f43fd8b8e 0x36d62db8e36863f 0x37a2118c231184d 0xce44754c27895e) (w 0x33c621a8cf091d7 0x28d204bc23f012d 0x33c5a64a3596ba 0x2d360828330819f))) (q (q (w 0x2c26f4c5911879 0xd946ba40b188c6 0x3a60748da29aeb 0x36d2133c68b04cd) (w 0x15046af4da386be 0x23ae33588ea9abf 0x3602678c41919e1 0xe7c7204d81825e)) (q (w 0x33e1ae80ce9b6b 0x2562714c0711895 0x1f0271bc5af0b3a 0x14d46ee4e418c1e) (w 0x39366198e269bbb 0x1a7e1f38add0d3d 0xdf256ec54116fd 0xd6c55a437d82fa))))) (q (q (q (q (w 0x1c5e1ce87169c9f 0x18da728c4c30ac5 0x199a729ccbf059a 0x4bc39e487190e2) (w 0x37b4514473d86ae 0x39566ee85629bdb 0x1c1272bc79f0e39 0x19d2173c2ed05ce)) (q (w 0x28741984705878a 0x396e4c381a69cb3 0x2ed4452858f114d 0x228c2cd893a8b1f) (w 0x228c2d68940976b 0x16c42d288a49cbb 0x30262d88c089cbf 0x19d22d3c5a710b9))) (q (q (w 0x148451189c11c06 0x380e3d3899f1316 0x380a730c5350ac1 0x31fc7224e63878a) (w 0x37ac2ee8b7498ff 0x1992732c6870c2e 0x16644a44e67943a 0x76441c4e698b4a)) (q (w 0x39b632388949cd7 0x180c574804b1a51 0x241c71d4ae9851e 0x38ee322894e920f) (w 0x31cc5de4e6f9192 0x39c67308567110e 0x16d42ee8c7f11a1 0x39d607884d69ce7)))) (q (q (q (w 0x18da6aec5211ab9 0x39cc71d4e778c06 0x2ace5cf8ab29cf3 0x188c73dc5cf0cc1) (w 0x16bc17984bb1cfb 0x3a0631f88b29cff 0x22143304e838c9e 0x3a0e7418e18910b)) (q (w 0x2332742c63f1169 0x3a2631f8e878c8e 0x2332745c303081d 0x16c432a4e8d8c7e) (w 0x3a4623a84249d1f 0x1392749c63f118d 0x18fc3fc4d5d9aba 0x1a1c33d89469d2b))) (q (q (w 0x3a667478c069d2f 0x3a6e0458103034d 0x70a509ca130abd 0x3a7e29f8e9d8156) (w 0x70c750c4970189 0x109c2bc4ea38156 0x18fc45e4ea58bce 0x349415a82229d4f)) (q (w 0x330c4bc422384ee 0xb361668296856b 0x20d2692c5b71c75 0x12cc30e4ea983b2) (w 0x3ab603e80be9d57 0x1f52757c21714c5 0x133473b4eb1899a 0x3ace3438e27062e))))))) (q (q (q (q (q (q (w 0x3ad61c1838d0e05 0x174421084b308f5 0x3ade29485008843 0x342422b85d11d55) (w 0x3aae4c58cc28ba3 0x140275cc47d0859 0x1c1c685851702da 0x360c25986d90e6a)) (q (w 0x199c2e78dc90c46 0xdfc1c3838107ee 0x14d4282416d8cae 0xe1e03b8c008703) (w 0xfde1bf83f71399 0x312a280c64f0ff5 0x10d41a18d571be6 0x31ac39086d5133e))) (q (q (w 0x60461f87b30f4e 0x1f5228bc1190672 0x7640f1881f1d66 0x79c45e85b910c2) (w 0x22d41e28517118e 0x3a24128857d0c7e 0x240a446d99d06 0x36f404f81c30016)) (q (w 0x2a443e80bf0992 0x19941d583a915de 0x526345831310c2 0xeec0a48d5d1179) (w 0x1b441f87d51976 0x262c6258cf300b6 0x137c3d987a70daa 0x18fc36c81190672)))) (q (q (q (w 0x19920a4c57d1d06 0x36c4301873595de 0x30fc4638689062a 0x273643086570c7a) (w 0x18fc4e681491d0d 0x3c43ca41498db2 0x18fc71488968db3 0x52474c87b30daa)) (q (w 0x3c453241499d06 0x36a4078891c94cb 0x3abc2c4823b0482 0x253c2f8842f1baa) (w 0x2234322867109ce 0x1f24692883510aa 0xf1438f87210eca 0x5245d481cd03b2))) (q (q (w 0x52447d8e830232 0x349608c89ce89cf 0x139c6c1c64712f1 0x148469244e78292) (w 0x253c2db82789b63 0xec6f9c64503f2 0xdfc1d48399064a 0x7040b580cc9d13)) (q (w 0x14644d480a91a26 0x264469288550682 0xafc3868715038a 0xea45778e89106a) (w 0x1fa41898abb0756 0xce40c0857d111a 0x4640a9805b04a2 0x54c02f806700da))))) (q (q (q (q (w 0x5ec0e0405f8232 0x183428c8a270032 0xb7c48e84e5129e 0x9ac03b807d0c8a) (w 0x2bbc74480a904e6 0x223413383130cca 0x75c41a40cd8d16 0x1fa433283ab04d7)) (q (w 0xeec1128855019a 0x262c65c834119e6 0x1b3c366870f1322 0x17e345811900be) (w 0x125c16f8d910381 0x24c34484cf0932 0x33605f80c50cca 0x90459b80a31352))) (q (q (w 0x3a6c5328313123a 0x20d43f488550756 0x16c0ed81e5039e 0x250c446811902a6) (w 0x36c4366427380be 0x360c02f894304e6 0x2324741814909ce 0x1b4c714405f8292)) (q (w 0x360a139c8ad0e3e 0x23ec08c82731752 0x139e02f81491d06 0x54c368879f1cfd) (w 0x2c14187806b12e2 0xeec33284110732 0x22b408c82731972 0x360a035c88d0d16)))) (q (q (q (w 0x464366898b1986 0xdac03589431c52 0x17c0a48339115a 0x22c202fc4e71d06) (w 0x320440a406b8c8e 0xd0402184e88293 0x18fc40840438246 0x17e02f82738ff2)) (q (w 0x139e5d48be51419 0x189c13c804b0b11 0x16e42b18dc50c52 0x189c6fa841c8c4f) (w 0x16e42b18dbf1b8a 0x189e3278820883b 0x250a314c5ab0c39 0x6420d46cf8c7e))) (q (q (w 0x109c369c46b002a 0x13ec26b47158856 0x2f9632788d6944f 0x1142111c2ff0445) (w 0x36fe255855b150a 0x289a20cc41909c5 0x1cdc2124df58aa2 0x27a427d8a849cff)) (q (w 0x22ca542c0710b5e 0x325448a4e898c9e 0x12ac4928ab09d67 0x26dc6124ebb8ac6) (w 0x30c04987c10c1a 0x37546d482fd0152 0x37644468e3b0b6e 0x2a1c42a8519144a)))))) (q (q (q (q (q (w 0x1c843e4871f0eca 0x78c3f488351752 0x364c11d89430232 0x2a1c42a81e30fd2) (w 0x4645d487210f92 0x1d94272888d106a 0x330c08c8ba90e3e 0x23ec5d4871f0eca)) (q (w 0x391a4dbc1190c7e 0xc8c0a882590456 0xbc438e8bbf0dea 0x23ec4b888ad1752) (w 0x35c4db863f12ca 0x37c19c81810232 0x88a0a8c0db01c2 0x39947138b750476))) (q (q (w 0x330a111c5b90d0e 0x88c73c42598232 0x1c7c3b282591286 0x223441a88fb1752) (w 0x46406f81510c7e 0x30fc5e087a682a3 0x8ac00342238232 0x1c7611188c6800f)) (q (w 0x1d9412c8c951179 0x46448a833f0e3e 0x232445a871d078a 0xce402f836902a2) (w 0x7ec01641519d06 0x1aac15a402d8406 0x96629081190cd6 0xfc48e8e9b1bc9)))) (q (q (q (w 0x215453289e71a26 0x46412c83d107a6 0x250c29083390302 0xeac2be82511882) (w 0x10241808d92856b 0xf4c42a81e50fd2 0x250c1d582590776 0xad41b5888d1882)) (q (w 0xce406b863f106a 0x38406f8e8302a2 0x1e9a02fc05f01b6 0x39ec31440db9976) (w 0x146433685630956 0x1ebc3cf8d2501b6 0x231c3458c3f0f4e 0x30fc6d887a681c3))) (q (q (w 0x38646380e1117a 0xec5f78c950839 0x146433283a90732 0x22f434484df1a4a) (w 0x3844e687a71b62 0x26740eb87d481c3 0x19941d4839915d6 0x21843458c41103e)) (q (w 0x262c08c8d5c84b3 0xad412c88bc856b 0x1e9c4c58cf3107e 0x2324070836b1d32) (w 0x3a0c19c815100be 0xf4c4d1405f8afa 0x54661684e481c3 0x1dd212cc5af1561))))) (q (q (q (q (w 0x191c41c42b59d56 0xce40c0802c86d3 0x191c31f8978805b 0xfbc16f441d80be) (w 0x182c11d82fd0152 0x17c743460b9b26 0xde41da405f883a 0xd401880c0876b)) (q (w 0xd615087908063 0x139a38ec52909c9 0x392273c6ff0dd6 0x176466f40e58ffe) (w 0x335c25986230c42 0x47c27245d98e9e 0x7c072411f8d3a 0x39602f8272803f))) (q (q (w 0x35aa139c6c709c9 0x19842b385cf0956 0x4bc543884a8dd7 0x23fc2968842936f) (w 0x33524e6c5191886 0x10bc1c349e785e6 0x12ac23e844909a2 0x2a1e20f80b10abe)) (q (w 0x37ca5bac0a30181 0x1acc1fc832505c2 0xbf402a4bc18e66 0x157c2c4827909a2) (w 0x17c42db8ea50162 0x270c338894f0a32 0x13e419281f90c8a 0xf145e087c907e6)))) (q (q (q (w 0x156471824112f2 0xdd46ec816b0701 0x1fa435e80a3018a 0xb8417a82ed0dd2) (w 0x28341fc82c10466 0x1c3c38889910e5e 0x9442be80550e1a 0xf1401f897112ca)) (q (w 0x33cc42a897911c6 0xf141c48bc10ece 0x247447188350482 0x3e40ae863f12f2) (w 0x39406b80ed01fa 0x378202ac3f306ce 0x15426b42ed80fe 0x15607284f90c9e))) (q (q (w 0x157a17ac07902cd 0x146475280b109a2 0x2fdc4cf89c3129e 0x2154396864503f2) (w 0xbc40e383f9135e 0xf141c482f5115a 0x25c4471891d106a 0x3f407c863f12f2)) (q (w 0x135c27c80d701da 0x39427c864f00aa 0xbd605280be80ab 0xdd61e981211345) (w 0x31cc28c8ddd10aa 0x238c3458c430ace 0x193c31f897911f6 0x15602a80e509f2)))))))))) (q (q (q (q (q (q (w 0x2fc427c8a8709a9 0x1f521c0c387085e 0x1d1c1c086e983ba 0x16ac3d387b11316) (w 0xe0612088c7187e 0x14b409088eb09c9 0x3e41c083668e1f 0xfcc07680fd0f2a)) (q (w 0x2324459870f107e 0x2fdc3744381919a 0x1e544e384f90702 0x20fc07280ed01fa) (w 0xe0646688b30e1e 0x29412280751995 0x2bbc26886ab09d2 0x20fc33283d30242))) (q (q (w 0x221c63985191b7a 0x22d43458c430ace 0x3b407e87950702 0x233443080e509f2) (w 0x135c32780551166 0x247202ac0e509f2 0x71c42a43818c7e 0x4b431f86e9906a)) (q (w 0x3b407e80f90702 0x15407284f909ae 0x238c07088548e23 0x4b44e6863f12f2) (w 0x13e407680fd0702 0x193c38888810216 0x2452070c05501ca 0x3f4388c4dd0856)))) (q (q (q (w 0x20fc093812d0f2a 0x1042397c4f90e1e 0x55c26889830602 0x321c577809f02aa) (w 0x2b843328d0f09ae 0x159c4438c731b7a 0x1cbc45a868b1886 0x218446688c91166)) (q (w 0x137c27c805501c2 0x2cc202ac64f01ca 0xd946d740e18246 0x15436788bc82ab) (w 0x11ac20d84d480ab 0x131c00a800f0032 0x13e42b388870f6e 0x39402a81578d0e))) (q (q (w 0x55c45e46cf8d9e 0x15607280550d9e 0x104420982d315dd 0x1cbe70f8de28d9f) (w 0x70c0dd85030305 0x135c076841b015e 0xdd2475c4d50072 0x16d463f49a38a42)) (q (w 0x42c47549af8bba 0x23ae16f82250682 0x1f8a543c64b11c5 0x283c0e14ae18972) (w 0x283e0548ea30376 0x2522598c63d10f5 0x18f44264bc18c7a 0x195c31e89b297e3))))) (q (q (q (q (w 0xc541af86629367 0xd841574663874a 0x20064c88800985b 0x20d2620c64712b5) (w 0x1b43f44c7f8392 0x2be61b08af89997 0x64007810909b5 0x32fa66ac5e70e2a)) (q (w 0x268c4274cd787de 0x10cc1168a5c9347 0x344e1dd833e94bb 0x191c33c85bf1ca5) (w 0x16fe260853d0c0a 0x882302c22d1591 0xe945aa83531336 0x36be2a58c329abb))) (q (q (w 0x1fea6dec63d1149 0x2a8c0294de18c96 0x2a8e07f84f906ae 0x30e426d8b1f0665) (w 0x5fc4228d38963f 0x2f1c4f58add0b7e 0x1c5c58f80f31662 0xce4589814d06da)) (q (w 0x1c5e1b68b1e8b7f 0x16fc14ac63d0529 0xf8e1f18c5e963f 0xcba598c63f10c1) (w 0x317e0fa83a506be 0x5fc00580f319b1 0x2f1c56e8d39108a 0x2c4c733828f13d6)))) (q (q (q (w 0x75c62487d882ff 0xf9c6b3875295bb 0x2c4c29e8dc499b3 0x350607f8d409a73) (w 0x24524c2c4f91309 0x1c5426a4dc58142 0x13e462185331bcb 0x22e411686ac9be7)) (q (w 0x225c4b386471182 0x19ac32b863f1b3a 0x2846f98c0907e6 0x2bd464383b49c3f) (w 0xed627c89c5108a 0x391e11684330d59 0xbd2729c63d1299 0x399623382f580ea))) (q (q (w 0x221a73ccc291d25 0x183c1f14e7b89f2 0xf8c5988aee87c7 0x3a321f1c9c50142) (w 0x37cc44f460f874a 0x18fc35c489f930a 0x160235cc66b0cae 0x22e433c85f118f2)) (q (w 0x218432383db1182 0x261605088850c7e 0x2614598c63f12cd 0x32da4c2c0a10cd6) (w 0x14cc35c89850c8e 0x28444f8dc519aa 0x2ef235ccc391356 0x227e44283b51cf6)))))) (q (q (q (q (q (w 0x3b418082f50835 0x135c01c8aef1622 0x13543328d0f18ca 0x39ec2b38c7309a2) (w 0x229a17ac88d09f2 0x261671b88ab0b2a 0x391a5dec0d702a5 0xc0c5774c798b3a)) (q (w 0x31a46d78e3c9a1f 0x23ac0af8a0e98d3 0xb7c11283410216 0x20bc0ed880891d7) (w 0x1cf607f873c9b5f 0x30b46e2c1db100d 0x22fc4f5882d10f6 0x30b40f088f0985b))) (q (q (w 0x24e445f89eb105a 0x26ca616c63f0c7a 0x206a4d9c6170142 0x9ca6f9c7f503b6) (w 0xe946034273804a 0x38f657c8c069c6f 0x3a0e06182b717cd 0x312616c9b11859)) (q (w 0xc1414b4e8785c2 0x24541d28b169d33 0x238467988529d7b 0x3af675e86649d7f) (w 0x3b063f781df0f95 0x229a761c2f11ca5 0x22c4428c64710a2 0x35a4302882e9d8b)))) (q (q (q (w 0x27ac41688390c8e 0x19543d38a01122a 0x173c6c64ec78b3e 0x198466b85190aa6) (w 0x22ac458883d1d8a 0x7540f08ec710ba 0x3af432a87af0f3e 0x301a6c6cc2d0b3e)) (q (w 0x784762c81d13d6 0x1fbc39e88169d8f 0x1f6c48a89eb1042 0x7847638e5305e2) (w 0xdfc6c681e703aa 0x3af432a87b30e66 0x36363328c2d0b3e 0x3a4a71bce371135))) (q (q (w 0x30b447c8ebd874a 0x183e30788fe9d8f 0x20ba708c35b1c21 0x237c6fb4ec98c8e) (w 0x2f9c59284ce9bef 0x38b4577899d0152 0xe9443087d5107e 0x19842f388850732)) (q (w 0x19e425b88629c5b 0x21a44218d9f19ae 0x61c0ef81c91c5a 0x173c2f3863f1bee) (w 0x19543d7879f0cc2 0x3634616860f0b5a 0x183e3328e371d8e 0x2bca431c4b71595))))) (q (q (w 0x137c4754acb825e 0x1ecc39080a90cd6 0x1e9c4cf8521173e 0x384420888b30caa) (w 0x1f5441f830107c2 0x77c0e48aef0ff2 0x37dc4308e3503b6 0xe941cc83ab0c7e)) (w 0x475cc2d0c1e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262470492037476321796196261893),(2,833250051756654632),(3,1338775222962880103470760982626308),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1033125766064871907334),(18,10920940892388331790341),(20,130868728892618215167950853),(21,6789194545579405975685),(22,421967749017621098016838501415330152333316),(24,936857034120347781),(26,307042076661112988414421516325),(28,1769605),(29,1040433780048076967),(33,12618969113984703586311),(37,117661570228361),(38,122607224676495),(39,1652879341253935148),(41,8412539555860442194052),(42,9372085527155850346583),(43,999917878961823879),(46,10330568516986596392967),(47,9335092931777203462169),(50,89464348029139843910148101),(53,127004868329512),(75,626467481580236849407107170358),(80,140204712665269),(88,8191286701271551254663),(89,8301967182757513912470),(102,189337539268499030550780447406139063588781943015194760),(103,5131999333136506991178339826475072),(109,1697904892435685401),(112,1396163716931985415),(114,1139537711398584407),(115,869298644079050780),(116,999886538988003475),(117,58337607596429223683891348),(122,846763051877277829),(134,1396149973036507155),(138,14647012062339038109700),(139,9445768893167710289948),(143,983027757818548724375283187716),(156,9297983259302731743356),(164,945862962411823154380201713688),(167,846850122957836592375927595033),(168,38386973864500974041096214),(170,7121204408210355814535),(171,139104395993241),(182,172796459857216143176223220741025316934411137499291378570561290258),(188,855787295844065427),(191,42540427911503047814773085157094047865),(192,1491011),(194,981886983952621719),(215,7047503000308706107540),(220,138554573168781),(247,170982581846078),(248,572004985794191385),(249,1400689310483095607),(260,119305065381912),(261,6004316231099598000573751083728900),(268,828761848849604741),(271,810742502202318980),(272,1026915284316102788),(273,38387859393784905019613209),(276,2150190453584585897409895756611588),(280,13208337187765825708079),(281,10847144907794660253702),(282,10847144912193109417990),(284,59848285192545700758487175),(292,819750800968704134),(293,1035927981531660455),(294,1035923583082487942),(295,1035927981531652230),(300,12101573063096387575833),(307,76472859994754359093379231),(309,85769960235025),(311,119989097627488584571437060),(312,12987079838376689066064),(313,3813830340553041655467887170220472337780875270),(322,1806001728584532012),(325,1697914241036107814),(328,38387859353261304466300969),(330,125352782274614),(331,102266259734690),(339,126034501461787381667758092),(340,8707908163810620743848),(343,633901773084789919550507647138),(346,1589840493960421398),(348,130303739011220),(353,1720444882952527919),(354,13503521126143398363185),(358,860289795288826018),(359,68009752131199995640766599),(360,1144046262788145329),(369,14905446628855839596585),(371,15089945617330784911409),(374,761192459464155256),(378,77380587588825182794621048),(380,277330607695589446404865884176),(389,1085469776657326242),(391,1085473625552068770),(397,12987079847173117673559),(398,1661888742619406423),(399,279807395833728110513388732462),(423,100617462030469),(436,127004063023132),(441,1720444882952626235),(442,572008835561480223),(446,986392784616775839),(448,80273342496821),(451,59848063818106017361830023),(457,307041168638452088749129302044),(459,869298643609600157),(463,1139514621251829917),(474,77078356066364232488550553),(475,9298023808193998979227),(485,144295676237479092629783422816950273032236),(487,1720444882952609823),(491,869299743725289634),(493,1148524020670759074),(497,77380661434348273728495737),(499,860288145685758111),(500,1148522919883980959),(507,111230509966011118972837949),(510,309519165997544756919495245870),(512,572019281996005463),(514,8707908163810620702888),(522,80273342496835),(523,14429888665),(524,188022797295683),(525,887298196832829572),(526,76473081297118850762317849),(528,15827815377532200001548),(530,1459221259950268420),(534,125358017388676),(539,108203325431501441642864647),(543,126458200178887),(544,1144046262788145326),(545,126457663250566),(555,15053020595190753755202),(557,923326993851793540),(559,38387564200831634093973529),(560,932334193106534532),(562,828762947890700311),(563,986377388634980484),(564,126457663250575),(565,119860593524899),(573,129661279064764051601522700),(578,125356943515805),(582,1612345848116158543),(583,1860056472676393039),(585,14130714927699797540944),(590,628941247698974383220349649038),(606,12101532543345400348740),(617,537325523583176502069211308166),(627,421971238626584764285693058253747426525224),(640,127003793997848),(649,262472305979671133941301526556),(651,21103948884452861031378072112126435348),(659,1144031963700273247),(663,9408979013654069616788),(676,9298163434072474353694),(690,9445746397715736682641),(694,1153060608466002117),(703,945879886450987568304639893526),(705,4685968447862754230310),(710,13208440776058035019846),(711,1035953269896061033),(719,1080989266169765993),(720,131956697137257),(721,125351909728297),(723,1139503075641204841),(735,2854839791214862071382872922326213489034977305),(738,6789163013784072274053),(741,111225344837124888237309997),(742,125908578181253),(744,4549872033103966266778950729452905511210565698),(747,89464975227449398050234376),(748,539068416266718458409151141001978421133353),(749,13429788191944442740780),(752,1085495068914524333),(758,1135026966690889852),(759,1135039063399170237),(764,13503521126143398363182),(765,13503584177088541343790),(766,13503584176538181550126),(770,13208332683068834242601),(772,72241841050086835198615702),(773,5172640916412756172437958048252049),(775,5192923323900750602897675491401792),(776,1144046262788341966),(777,131957436235919),(778,118210654806169),(787,127004062433308),(788,13577348635934931648592),(791,10920940892388331913241),(812,30225949706249592599789572),(817,633901773564405263816883191967),(827,123709488234655),(843,1751936540138848260),(844,11437553313091718209561),(845,1769950938648330244),(846,1787965337157812228),(847,549700692145365843257385468049),(848,126033025614159698469126149),(849,1823994134176776196),(850,1842008532686258180),(851,129757943210053),(852,1878015339741216787),(853,188574767759422),(854,31435871731111196889497625),(855,89464348029149190027550728),(856,1751958533056086060),(857,3547445),(858,207264250781766),(860,5192928284428276713674549576540247),(861,3514641),(862,1769972931565568044),(863,1878035133500973082),(864,1585329197751713884),(865,1026918033095172228),(866,3186967),(867,16321605477540953281576964),(869,3350807),(871,77380587377133459179102370),(873,981897982156251268),(874,3547417),(876,6641535013599545688116),(877,3547421),(881,3350817),(882,421971238626495623837783361260723659489286),(883,3252517),(884,86871888560193),(885,7464560635916788929011450322100265),(887,3350823),(889,3449129),(890,3481897),(892,3547433),(893,14352044320389790793794),(894,14499618272979467206722),(895,1783483730447679532),(896,14794766178158820032578),(897,1819512527466643500),(898,14093884489946221781047),(899,14942340130748496445506),(903,572004985794387999),(904,972876485491728505),(906,125908712800453),(907,42374274379842584397282315899816312980),(908,2548009),(909,6678482547142590365841),(910,1540300897656692758),(912,3547447),(913,3219821),(914,3252549),(915,45943830283361617287807000),(916,3350847),(917,100615985537171),(919,77380661434350473825214584),(920,21542936680),(921,3547457),(922,1153060605781196962),(924,3219781),(925,6789217063576670486673),(926,8412539555860442243225),(929,38387564200843728251920392),(930,3481929),(931,3514697),(933,80273342496875),(934,756685010740740136),(935,14610298737421724516418),(936,1026900988382969956),(937,864771401797632064),(938,1134987379439861884),(939,1143994578694602878),(940,1080944183911415920),(942,3449161),(944,3449175),(946,3514711),(948,963850593599782998),(949,8191327264457878585478),(951,819735405523927094),(952,188023401275414),(953,1035908187637710950),(957,3514721),(958,684627416702812184),(960,31435871654534059164729352),(961,3137895),(962,3481959),(967,1008886589873487968),(968,307042076661112988414421516332),(970,810728206269186100),(975,3481969),(976,9445746394417134698655),(978,657604719426961424),(981,3449209),(982,508966136084504593),(986,869295344739147911),(987,1153060609002791128),(989,8412544059460069523593),(991,38387564200843728251985937),(992,119860593524856),(1000,7268841412844082880644),(1005,11806488200064943972400),(1006,824242854582845560),(1010,1860056472676524126),(1017,1031430430090764457),(1023,548888),(1024,1860034479222349855),(1030,67798375979968114178987276804064550971),(1036,9408924951217289207970),(1042,991299),(1043,238048428613654),(1048,1697926886091186270),(1058,140202833830042),(1059,711649014467035166),(1064,13909993541847267074088),(1069,824251650810216583),(1071,1148557008569901229),(1073,12101951383609444933640),(1075,824258248953725061),(1077,210560637919254),(1078,69824827285535),(1079,1031425481885687956),(1080,9335133490564545355924),(1082,4685909891719199383574),(1084,77380587377125211902304409),(1086,7674633757517367353480),(1088,15100747924),(1089,1148541615004549255),(1090,17181941933),(1091,140752589619407),(1093,188026622558295),(1095,10921089541962360733732),(1097,9335137996365679403184),(1102,1031424932129874068),(1103,5192928284428276713673449998065776),(1108,544992736429457495),(1116,1035926876180766772),(1122,9335079421529151479956),(1128,1139543212245655740),(1129,8855473082259450224692),(1135,1139514621720789020),(1141,42540427869402507049811784722606121024),(1147,89464347790445215033270289),(1152,8120721449),(1153,623980117149097099099533393950),(1155,1080990369707925609),(1156,846777347407683732),(1157,138553766936697),(1159,16913301625),(1160,69217054412140212074381445),(1161,125356406153316),(1162,15302295673),(1163,77075699505508196780597405),(1164,76472859994754360032903313),(1166,80273342496888),(1168,9445872482560169549986),(1169,631422264494694302494345109649),(1170,1212485),(1175,111230030337156604477898832),(1183,77078355872688551347273756),(1189,1540287703248461831),(1195,7010605008561659625614),(1201,100617394569268),(1203,98964502659124),(1205,1139511323186667673),(1207,123153758814262),(1214,188023401332823),(1215,13577348635934729969705),(1216,1720444882952577055),(1217,860283745827127432),(1218,131956831748201),(1219,108313439240333),(1220,106115020071065),(1221,3383639),(1222,3837386689776091430920),(1223,3800452665381587591190),(1224,3383607),(1225,154485544902678),(1226,1400689309610598431),(1227,1396185707164590121),(1228,1720444884228038718),(1229,103366442524805),(1230,869296994543485073),(1231,3383679),(1232,689133764974657566),(1233,69519064370981704043257911),(1234,8744567407048492089396),(1235,833250047998459944),(1236,869299742987010207),(1237,140204712665245),(1238,14496997529),(1239,76473450461726243993059496),(1240,140754468872421),(1241,77380661434357068076097600),(1242,118209580613684),(1243,7748435121046539583480213828984897),(1244,1157494381789249600),(1245,833250047998476328),(1246,105561572507702),(1247,833265441161150488),(1248,207262103035942),(1249,1720444882952658999),(1250,140204712927420),(1251,84122639171612),(1252,869296994543542434),(1253,6826006960130593456158),(1254,628950012817071502500660174912),(1255,227055460081686),(1256,1720444884026400827),(1257,84122639728692),(1258,1153060609002873020),(1259,1143998427991883828),(1260,1080948033208582196),(1261,262470492037476332793191841836),(1262,103366442524819),(1263,896315842521899142),(1264,9408979020801700700329),(1265,140754468479157),(1266,9445881489759491457183),(1267,10920981455571303841809),(1268,12101573076292473487368),(1269,140754468380829),(1270,833250047327371304),(1271,6825997952930667626524),(1272,105015844151461),(1273,8855464059666629992472),(1274,8892267487367984693388),(1275,1139511872942481556),(1276,139100570427549),(1277,7010591510958125162646),(1278,1031427680908943508),(1279,1044936279962443912),(1280,3383655),(1281,76473118411300978417803400),(1282,14429905059),(1283,9445872482560236716189),(1284,227052842434582),(1285,125354527137816),(1286,1396185707835744294),(1287,42207532655818064223487422192606650504),(1288,86871619936321),(1289,12618586375094706823190),(1290,210562785665094),(1291,572008834085085222),(1292,1031425481885720733),(1293,9298240004618901356740),(1294,1139514621721690274),(1295,13614165527149926465544),(1296,3837346153530684653636),(1297,1540300898059345990),(1298,122060488827037),(1299,123159664853140),(1300,628940642424331266672783704206),(1301,2810167),(1302,846777897163399315),(1303,117661570228367),(1304,31435023104310517017395208),(1305,77378373727307818400473245),(1306,945824577541333385854440710188),(1307,756690501184462857),(1308,61151911480016112704235382378603331625),(1309,12101573072442370629640),(1310,12101573072442370629657),(1311,846779544954445964),(1312,77380144848956864553558185),(1313,12101532525202183102489),(1314,869298644079460514),(1315,851279847053607069),(1316,140202430685341),(1317,101167217877140),(1318,71333560125763489279221905),(1319,67404108413587084887031944),(1320,5645361291824506896504),(1321,92368640614409),(1322,1139538264442904740),(1323,257506036793989630105254789128),(1324,864776896872185881),(1325,105563586043929),(1326,463918594066292758),(1327,7895855029175781105673),(1328,1769493),(1329,127558718095493),(1330,103364764606611),(1331,7674638263315883761806),(1332,125908578107525),(1333,999903581552361495),(1334,9371909852130196578344),(1335,716158662482231443),(1336,87421711728787),(1337,8855139752659871146012),(1338,7674534665130284777605),(1339,72543814246061062355009672),(1340,118757189034117),(1341,986391683158745236),(1342,7010478906672111837326),(1343,7674552683927042113669),(1344,227059285286982),(1345,38387564223371075324862505),(1346,6653185011818487575593795547635737),(1347,17113743414),(1348,10920940892388331929625),(1349,10920981424784978264089),(1350,77378373754333815486300305),(1351,12101573076290661130248),(1352,7674638264415529607304),(1353,1720444884228038750),(1354,77380144655277889709949087),(1355,846771848238760081),(1356,123709488136340),(1357,869298644079460476),(1358,565269),(1359,846771848775704724),(1360,4685981958660562739248),(1361,8412728708145175920793),(1362,972878686729740421),(1363,108203546837467972772487209),(1364,1477256001304002628),(1365,101167217803417),(1366,9445818456959042117839),(1367,103366442524825),(1368,12101532530699741241369),(1369,7748333607848509722282904150597726),(1370,9335137974922451017890),(1371,4464580488032411901977),(1372,207264250781718),(1373,139103321989308),(1374,1720444883154198590),(1375,855787295844065437),(1376,846779544954445972),(1377,1013411081497002132),(1378,1080981565830127687),(1379,855771350442295391),(1380,1612345298226176038),(1381,7121271975399778410649),(1382,12101573076290526978065),(1383,9445872508401713160408),(1384,1067447680156934276),(1385,12101532530699741241361),(1386,8892344059559316725922),(1387,574474000815780175537224622216),(1388,9445818439364708311213),(1389,13208364209916567281702),(1390,626470505961068938350718853145),(1391,1031425481885515909),(1392,1035907085978312785),(1393,111225861386506744800010288),(1394,8191183131675536384150),(1395,9445602261634725044374),(1396,4888635188481643205669913334481065),(1397,77378373727307819071586463),(1398,101167217795225),(1399,1139516821281816738),(1400,6641539505101927538740),(1402,15100977305),(1403,140204644991030),(1404,139101174407321),(1405,10920940888539839766533),(1406,1657386792460812336),(1407,1031423831812808851),(1408,120410952949917),(1409,968373436358566035),(1410,869296994543140880),(1411,14429388854),(1412,869298094457921700),(1413,8191322747111201710215),(1414,1026920227352682521),(1415,981897982156013608),(1416,108313439338637),(1417,139653278580857),(1418,125356540370998),(1419,125357211459648),(1420,118210385412150),(1421,13208440776058034642985),(1422,118207969411100),(1423,348491185451032967698104604776149107548185),(1424,13208337187766832390185),(1425,9445872500154570481852),(1426,1153061706366836926),(1427,125358687854678),(1428,14429388902),(1429,14496997533),(1430,1004420928095117432),(1431,981897982156210240),(1432,98964503207990),(1433,1144034165945630846),(1434,9408924951217557602463),(1435,6383334645262242160775),(1436,125358754791478),(1437,1396149973036556313),(1438,118210385723456),(1439,227057674731582),(1440,14429438072),(1441,1153027620096835647),(1442,968361341193584760),(1443,15301845112),(1444,1396185707433091110),(1445,17613609726801645310645872814238875652),(1446,103366442524829),(1447,18858582120),(1448,101167217844357),(1449,129757741351045),(1450,1139516820879220900),(1451,9482446177196128600118),(1452,140204713058533),(1453,1139516820744863892),(1454,210015244607582),(1455,1720444882952659003),(1456,1157494381789184064),(1457,19932323944),(1458,4464580462741496823816),(1459,12101532530699875459097),(1460,108312969494662),(1461,12101532540045589946385),(1462,8412530531066719535204),(1463,9297992278594801811480),(1464,1026940575633997924),(1465,9297974246605583335548),(1466,7674561686727914750087),(1467,13154820253),(1468,59847953106113079178043527),(1469,1153060609002479789),(1470,8892262985418564313228),(1471,77078356138423475055640735),(1472,139100368961693),(1473,1148557009375109293),(1474,981902380337037398),(1475,77378373745326616365891759),(1476,176480139853886),(1477,8053768246),(1478,10921224649951181832200),(1479,12281905238),(1480,11363487112520941248532),(1481,227053312335894),(1482,8456699990),(1483,106115154485405),(1484,89464348038150891455676424),(1485,16912416869),(1486,9445818439365111021713),(1488,4685909874125201203225),(1489,14496997523),(1490,9372080983420290474079),(1491,1026940575633998021),(1492,1396185707835744278),(1493,197366028484630),(1494,119688342092277903713206338),(1495,14905541226988472623148),(1496,1080987069898653895),(1497,103366442524835),(1498,8486511172590022500448),(1499,4685981958661636341798),(1500,99515802632220),(1501,8892267488467496321164),(1502,1261089810957910024),(1503,4685765761687045406742),(1504,126459139006566),(1505,139653278580861),(1506,923341288241266833),(1507,140754468872397),(1508,7674638264415529607308),(1509,8892267488468435869836),(1510,828761848916754589),(1511,6493970066010503446663),(1512,7895918079571503816727),(1513,8412548563055132721192),(1514,103366241058973),(1515,1396151622303997977),(1516,130307430326404),(1517,1477290084553752584),(1518,1477290086164463684),(1519,869294244422172820),(1520,936845489248256133),(1521,981899631557910648),(1522,127008626180150),(1523,62871669684270893469147278),(1524,11806425149670295044137),(1525,89464532510089730620424200),(1526,972878684850552965),(1527,139104396083425),(1528,125354929758238),(1529,1044961018638082117),(1530,7010591510958125006983),(1531,7969822189595405721735),(1532,126455112474729),(1533,1396172513025007638),(1534,1049447026616762533),(1535,972878684850651271),(1536,59847953106111429574983815),(1537,7674638263315883761800),(1538,139103590383789),(1539,98967321780264),(1540,131952670613609),(1541,6789108968389319204997),(1542,1153060606586691772),(1543,1540287703718486038),(1544,6004063715513162776193889242218504),(1545,1540282755446136857),(1546,15101255828),(1547,227054990180374),(1548,9445881505702812721327),(1549,1035925232349929606),(1550,3837386685927330594824),(1551,67102393580122876247457927),(1552,3914970574576367126245598779596948),(1553,1540287703248216083),(1554,1540278906014588953),(1555,4685981958660562739208),(1556,139103321989301),(1557,6789163011584847675537),(1558,9445872508951200071801),(1559,463918594536169494),(1560,1148541613997826207),(1561,9445881516150320652447),(1562,9445881505701805940886),(1563,72846488539946319787458735),(1564,140204713017569),(1565,66528037576771),(1566,1612349146718330967),(1567,25233924209),(1568,17113743462),(1569,1139534415682797761),(1570,15100780697),(1571,1153054010859307153),(1572,1139543211977195665),(1573,10330568524683177787400),(1574,8449478083853298245780),(1575,8449455562006065258644),(1576,567031852584698718711627063441),(1577,2576128490155799620174094440783916),(1578,8892118853186917335176),(1579,1477255999693307972),(1580,1697914238821498888),(1581,1031425481885687961),(1582,1540282755446136851),(1583,1139516820744904867),(1584,9445881516150522241214),(1585,15369142405),(1586,140754468479133),(1587,9445881514501254660255),(1588,77380661380295180246335647),(1589,1697904892972556313),(1590,1153060608667033773),(1591,138546921832502),(1592,127558718234757),(1593,14497226957),(1594,1139543212447015076),(1595,1396185707164459033),(1596,463918594066292761),(1597,1080994217999245484),(1598,1153045214161264721),(1599,85769960824863),(1600,14093884482798926438455),(1601,9334903781686459678748),(1602,348491185451042873032619328034278568919064),(1603,14496800921),(1604,76776124264632268005736472),(1605,27649843304),(1606,14429692057),(1607,38552257027463477718431273704848826504),(1608,140752589668567),(1609,125906229469337),(1610,139104396026081),(1611,1540282755445891091),(1612,11437553330685716389913),(1613,13577312605488242237457),(1614,111225344864159681416273961),(1615,1860043827621445670),(1616,1720444884026400823),(1617,7969862735186191630484),(1618,76472859994753809337565343),(1619,314467903397401868480129982505),(1620,8892253978219175354504),(1621,86871083065409),(1622,17046683749),(1623,1139543212715155613),(1624,1139540459775082653),(1625,981897982155882520),(1626,59243416400319521383055493),(1627,131956831363177),(1628,1396163717401862169),(1629,1860034479021023257),(1630,67101360449850463841599636),(1631,1153060605646979234),(1632,1031437027764445348),(1633,1540300898059345942),(1634,1860056470931382303),(1635,1396163716931960851),(1636,1013411081496985736),(1637,79172890468361),(1638,16913301628),(1639,1720444884026662999),(1640,2064612),(1641,106115020169369),(1642,626469297182805269617078141080),(1644,31905204315343097281471152882992578624),(1645,131956697145449),(1646,4058752127205888016406),(1647,119688342123810798424244268),(1648,188029843783767),(1649,80273342496869),(1650,1540282755446136863),(1651,170437120548902),(1652,1139538264442970285),(1653,13429788191944442880044),(1654,227056064118871),(1655,125359358943328),(1656,262470492369517728868474404903),(1657,1540300897387995167),(1658,15302656096),(1659,138553498476640),(1660,15033409632),(1661,106115490029721),(1662,138552827387990),(1663,89464347812967061796225029),(1664,1153054010859307213),(1665,15101255876),(1666,500916249433740747871160036878566971506754),(1667,999917878961578119),(1668,1720444884026613847),(1669,2576128491667288936085707345477676),(1670,1013429776952729733),(1671,9335137974922786513058),(1672,707149264137011320),(1673,170437120548886),(1674,12876304794493026664514),(1675,8892402627796626940069),(1676,13577312605488242499632),(1677,1008926177124515936),(1678,262470492037476332790507159556),(1679,15302066200),(1680,13909417045358889328681),(1681,4464607518978239553577),(1682,1860038328989442073),(1683,1153045214095081625),(1684,71939646596761015184359593),(1685,58337533764408135539343493),(1686,188022797295695),(1687,188025011888207),(1688,846777347407683748),(1689,1031424932129742981),(1690,13154820229),(1691,572023680109625406),(1692,76473450448213247295209593),(1693,13577312605488242360365),(1694,544992735825420310),(1695,24093073512),(1696,7121258459652959707260),(1697,14647106646730057334788),(1698,1157564208629153856),(1699,972878684850643080),(1700,1157564200911634496),(1701,1157565308946088000),(1702,1540278906014588947),(1703,12101532534548031938567),(1704,108202919607636518030991401),(1705,67705896988974545163960372),(1706,1085497268072390852),(1707,1396163717401862163),(1708,140200618278976),(1709,556753465871342752221904209435695251767302),(1710,76472970675218252400263336),(1711,631419243803530814097991131260),(1712,9297875169613139968124),(1713,188026622632023),(1714,981897982156111924),(1715,7010591510957722427527),(1716,85770363125788),(1717,111225344855152482161532969),(1718,732891937652792580756763607063),(1719,9408979013654069616793),(1720,9408978994412817555618),(1721,9298240007364928577684),(1722,76472859994746112286384281),(1723,631425891714888518797667762206),(1724,111225344864159681416372293),(1725,6789194545579406163977),(1726,1040457421158785193),(1727,38387195238940657437827113),(1728,626448742861052901885496926262),(1729,15503179896),(1730,68915523942520203527618660),(1731,9335137994714465509540),(1732,101167217795220),(1733,633902377990552182424973074582),(1735,6494042131301458346120),(1736,6420241645857945133211),(1737,76470978287233507569860753),(1738,105565398024256),(1739,140199007273000),(1740,1031427681043259561),(1741,139650258681958),(1742,5608377720134768689176),(1744,76470756885714495001133084),(1745,76473081517817778801025186),(1746,1477295583722504200),(1747,9298172442926566744188),(1748,76470978332271153245298836),(1749,67706967156864590407270454),(1750,453140764507470868012605882392),(1751,1035913686403563617),(1752,15237582615368918556697),(1753,8264965591174996852832),(1754,76473007523665454468161693),(1755,1720444884227702831),(1756,626455392838612595821153370271),(1757,6789226074075533926550),(1758,125355600846888),(1759,99141399848278304091865096),(1760,626465668671086741277997711400),(1761,1153054010859307215),(1762,1026904284635865117),(1763,1157557610485874752),(1764,111225861386506744799698991),(1765,111225344837124887364870181),(1766,77380144655278989490208930),(1767,7969822202789947973780),(1768,824246153117728888),(1769,86869472452637),(1770,1139538264442904745),(1771,716156463525953656),(1772,1013429776952729720),(1773,202865734369302),(1774,1013432525396369528),(1775,9408979020254294057119),(1776,140197933531160),(1777,1148540514217484408),(1778,125908712882382),(1779,752181411314696312),(1780,1612349146651205719),(1781,1139536611148849264),(1782,628940642424331268322051145870),(1783,7084265880767993774144),(1784,9297920205609078169724),(1785,89620667891809),(1786,117657945931873),(1787,1139514613868953628),(1788,8781695123062088728678),(1789,1477295590098141252),(1790,1139543212245295273),(1791,1148541615004549240),(1792,72541784865505680842326128),(1793,933476915841682148304714448951),(1794,13208440776058035019863),(1795,13577744987886713667688),(1796,5866771765802279403640),(1797,572019281996030039),(1798,1153054010859258061),(1799,986375740105851020),(1800,9445602261084432228505),(1801,9335119980317432725624),(1802,837766848812695697),(1803,9482765930569507987520),(1804,15503130678),(1805,1076480171736399992),(1806,1477295583722520644),(1807,42374274409554355483544258979526811735),(1808,12281954424),(1809,824224708882522143),(1810,38387564200843729392771080),(1811,1153060604506030237),(1812,10330568524684251570196),(1813,12101532540045590077457),(1815,235311528403038),(1816,6862963503626974257287),(1817,77380587377136757714043042),(1819,9334903773993703571496),(1820,127004867739688),(1821,15301804085),(1822,9334921788394361004072),(1823,8892267488468435869832),(1824,9408915957763271942264),(1825,1008892084880941081),(1826,1085497268072390820),(1827,3837386685925653028889),(1828,15101255813),(1829,111225861422538290866479152),(1830,633902378470253124222132150429),(1831,9335137974922383736985),(1832,1153045214564835473),(1833,131956697145456),(1834,9445746390018349588600),(1835,3023159),(1836,9334881263145949872276),(1837,7268863936340046282896),(1838,8855446054064213532768),(1839,125355600846953),(1840,1153045214363582623),(1841,933476915841682148304714473527),(1842,4442283510990026319052137879928964),(1843,1153060604975890594),(1844,126459139006569),(1845,1144000075715321881),(1846,15503483006),(1847,15302295672),(1848,9445813953359414288496),(1849,76473450461726246408978600),(1850,14496800915),(1851,77380144830941916288123055),(1852,9335133488915613163632),(1853,140752589545625),(1854,111230621276984458475077680),(1855,1747451636101980164),(1856,100067638714422),(1857,62871669742819887648219278),(1858,105565196853312),(1859,936828446616649777),(1860,127005673046068),(1861,9445818439365111021743),(1862,139650057355385),(1863,25233924137),(1864,1459221261091119108),(1865,131953475919984),(1866,98966248038424),(1867,1157564208629399648),(1868,8892168410377017901201),(1869,103364630290565),(1870,8191286718314182787217),(1871,8301967182756440096913),(1872,8228180198764080906376),(1873,62568921720526025079791752),(1874,139103590523044),(1875,123157382897760),(1876,85769960562713),(1877,1860056471602651158),(1878,6494015102006911402117),(1879,127558718136453),(1880,8892344068355207364624),(1881,1139543211976851577),(1882,14905446628856040898589),(1883,15495837029652341907482),(1884,125358352932996),(1885,812166045325699510258421276697),(1886,9335133471323158683760),(1887,103372012833948177145921623),(1888,702645114417979416),(1889,8855464042620441206825),(1890,9445872468812112396316),(1892,140198202359836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742549,get4 s2742549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a74034892508a1 0x123c35a874f086a 0x23a42aa850d0a12 0x1ec43bd874711ea) (w 0x262c2908c5d01fe 0x10cc6ca48e98f4e 0x12dc47488cf0d6a 0x37dc45a81db0ffa)) (q (w 0x16b429086550c7e 0x30b471b88eb11f2 0x33ec463460f8c1e 0x193c47048e98c7e) (w 0x183e307866491d7 0x3a4a579cbb310c1 0x183c0f0883313d6 0x33b44604b9f985a))) (q (q (w 0x1e9c31f88cd0c8e 0x39f25d9c5ad0caa 0x1ebc3cf8bb30aa6 0x2ece17885ad0caa) (w 0x1a7437f84b71b95 0x252c12d8cc70042 0xef4417822d0bae 0xa5c6b482bf0c8e)) (q (w 0xebc1ce88391036 0x1ffc0f08bb313d6 0x262c37c872103ce 0x1ecc39983f90f4e) (w 0x1ebc3cf8afd06fe 0x862d682f10caa 0x22cc68c864f11a5 0x1f6c3d7879f0c7e)))) (q (q (q (w 0x19543d987330042 0x78476282f10b5a 0x183c5cf8c2d06fe 0x193c3f2882e8dff) (w 0x1e9c37f89eb1042 0x1ccc01087db0a42 0xbc42d686550f66 0x2e7c1bf81e11d8a)) (q (w 0x136a010c6650c1e 0x8b4145460f81fe 0x191c49d86550866 0x3974451864b11ae) (w 0xa2e0108947185a 0x1bfe41589eb1d4d 0x2bf601083a51d4d 0x24ea5cfc0211d4d))) (q (q (w 0x70c32785190802 0x20143f080a9025e 0xf240ec81dd1096 0x1f6c1fc88d70776) (w 0x21dc5cf8a1d0e62 0xbc4145837f1cba 0x30b44a08afd11de 0x8437f80211146)) (q (w 0x41443840218cca 0x5426280c48517 0x5d43a6809300ea 0x68c07a81a714ca) (w 0x41429746ff81f2 0x139408d811e8e63 0x47e68a85148237 0x15440108689162d))))) (q (q (q (q (w 0x65c0c983248a2b 0x2e7e74488c095fb 0x22fa5d9caf91199 0x18f4478863f15f2) (w 0x345603a816099af 0x18f4478867f12a5 0x76c4074d8d8a42 0x1c8402186a49b3f)) (q (w 0x262c62e84190f66 0x14342aa40438f4e 0x18f46e24419896a 0xa2e1d5828a896b) (w 0x254c07287e51291 0x23c4416867f0516 0x19543d3863d129a 0x145466b84b50b3e))) (q (q (w 0x23ca25ac5510042 0x363425a451581ca 0x25b225ac5510042 0x25fc4b0459f96ba) (w 0x2d761828c369293 0x233266bc1051189 0x80e0fc82031702 0x288e3e187611445)) (q (w 0x20b431f8cd7117d 0x12d631e84b503c2 0x2d5a66bc52119d9 0x1a42124d8d8c9e) (w 0x371625b8a3b0892 0x28e42fe82810f21 0x1cdc3c98dc50866 0x34142e486fb0dfa)))) (q (q (q (w 0x1ec43a38901096e 0xa0632a87af0f3e 0x226a6e5c36113f1 0x1a2475e4e2d9c7a) (w 0xa02474c68911d2 0x262c20c85091a5a 0x1dec25b85550f4e 0x3a3271ac6550f62)) (q (w 0x195c71a88391b96 0xcec59f4dcb8ad2 0x10c03489e91ab6 0x123c27284570e42) (w 0x1ecc37c87b10e8e 0x38d632a87a71316 0x38de0b08361173d 0x18fc71b80ff173d))) (q (q (w 0xc21289e900b6 0x13940858e35024a 0x1cdc3648dc5086a 0x72428486fb0e02) (w 0x1ffc3a3898b0832 0x267c33f859f029a 0x1ec43bd84b70aaa 0x100432a87a7091e)) (q (w 0x1a4175825e8d93 0x7aa71ec69b0d7a 0xf3471e86df13ce 0x6ac3ff8c5d0676) (w 0x271c02d8e3693cf 0xc212863f13d2 0x1b7439c86c5024a 0x42c0a681eb0dbe)))))) (q (q (q (q (q (w 0x7e42bc40038356 0x188c130841f0b9e 0x6ae179806f15a6 0x1ecc37c89e71381) (w 0x1762362c7a71316 0x38da08dc3cf0236 0x1af41b98325138e 0x46c0f586c70dbe)) (q (w 0x94c02d80690d8a 0x27a42fb82eb04aa 0x11e423a861d0c46 0x1ffc3d986b3023e) (w 0x42c27184350802 0x12dc2aa848f09ca 0x53433f859f0ef6 0x1ec43a387af0f3e))) (q (q (w 0x1e9c4c58657133e 0x279c001411b8caa 0x114c55e8d090592 0x139421a81ab0236) (w 0x372c20086c909c6 0x15a42cf88e9096e 0x262c3d986f9096a 0x1ec43a387a7133e)) (q (w 0x53432a87af0f3e 0x1544010867f1c5a 0x46e31f8bb28007 0x356c3cc85851471) (w 0x148408d42538ffe 0x1544010867f0006 0x2d5c1ab81608007 0x115c45a804301fe)))) (q (q (q (w 0x143457e805b00d2 0x1acc2aa84510a12 0x1ec43bd87470f66 0x23d40a687ff0caa) (w 0x233c19d8e028087 0x10c222825d0c9e 0x39142b981f9083e 0x1394479810b0b6a)) (q (w 0x1be469784e312fa 0x19543d3898b0f66 0x1b82021c8f916c2 0xdd462e81eb0d3a) (w 0x195c6c6411b8ffe 0x46c034825c83d7 0x38ac0f58e030676 0x39142b981f9083e))) (q (q (w 0x139421a88f30b6a 0x177402184e312fa 0x8432b8b6111f2 0x1ecc37c84b50aa2) (w 0x1ec43a387a71316 0xc716814d0caa 0x46e34b87368087 0x185c349897d1ab1)) (q (w 0x262c2a880210086 0x10e00186550f4e 0x18423b822d04a5 0x192c51d8449119e) (w 0x18647f814d0866 0x184479864711fd 0x147c2b4851b0502 0x28043d887471c5a))))) (q (q (q (q (w 0x1ecc39086f90f4e 0x8432b852116c2 0xc02185530aa2 0x12d432a87af0f3e) (w 0x2e5c60988e08007 0x20cc4be895901ca 0x2d846cf880f0a42 0x19543d3898b0cae)) (q (w 0x154401086890006 0x2e5c60988988087 0x53c40e88a701ca 0x137c3fb8a6d03b6) (w 0x1ec43a387a71316 0x10d471a850080c3 0x36bc37d87371b8a 0x123c20084190a12))) (q (q (w 0x202c40a85210636 0x1d1c3d3818703b6 0x30ec32a87b10ef6 0x257c08280e483d7) (w 0x205441c814f150a 0x1e9c4c5855109be 0x3920a7c7b10e8e 0x94e3f788091656)) (q (w 0x94c558841f09a9 0x1ec43a3814f0802 0x8433f8061096e 0x53e2a884df09f6) (w 0x28f42708bbd1509 0x53c290881500e2 0x19fc021806103d6 0x1b5425a85690042)))) (q (q (q (w 0x19543d887470f66 0x10e2a884df0006 0x25f44798db11b19 0x262c32b8b610a42) (w 0x41428a40618ffa 0x18451e8a850866 0x10c44d87fd14b6 0x154401084df0006)) (q (w 0x19543d887470f4e 0x226c34488aa8007 0x18631f88c08087 0x30220a7ce0716e9) (w 0x7ae2a880210d12 0xc0f585b11135 0x7ae0fc8e448007 0x2562129cd9b11cd))) (q (q (w 0x16d45ae42558c8e 0x1fb44af80f91b26 0x177441c889510b2 0x26bc4be88a686e7) (w 0x12d418286ff0762 0x2a432a87a71316 0x207442e80f91b26 0x1f4c0ea883d03c2)) (q (w 0x1a4a1bac00303d2 0x1544010837510a2 0xdd6001865507e6 0x189a1e7cd2d023d) (w 0x20e441785b51cc6 0x193c42044198866 0x216442785b51cc6 0x13861828a0e88a7))))))) (q (q (q (q (q (q (w 0x21fc3f18db507ce 0xecc1d889af06ce 0x58422985dd0cce 0x106407c84e50216) (w 0x1124228843300b6 0x195c2aa83cf08ea 0x1d1c4c583f309be 0x7840ea87b10ef6)) (q (w 0xc0f387ff03d2 0x8433d859f096a 0x19543d3899f0aa2 0x20bc0f5826088a7) (w 0xb8c2718433088a 0x1ecc37c883916be 0x1e9c4cf859f1316 0x1c1467841eb8caa))) (q (q (w 0x213c6c982bf0bf2 0x7e4722887f15c2 0x2d7c171825f04c2 0x1be4219844506e6) (w 0x267c2cf85dd0f66 0x12b425586550f4e 0x138c07c87970962 0x12b4258870703d6)) (q (w 0x7840ea898b08a6 0xc0f387ff03d2 0x167c25a85dd06ea 0x267c2a880210cf6) (w 0x10620f5c6550f4e 0x1e9c4c584e303c2 0x131459942e38caa 0xdce1b987ed0996)))) (q (q (q (w 0x391446d896b1171 0x1bbc11a825b03f2 0x9cc2fc8b910f32 0x270c51a83c707ea) (w 0x1be417186730cde 0x79c4cf87b30d66 0x25f422a85dd03aa 0x262c27184e50082)) (q (w 0x25f41b986550f4e 0x262c25a81eb09fa 0x7840ea86550f4e 0x19ec1ba800303d2) (w 0x952020c5510042 0x10434986b5158a 0xfcc2a8802109be 0xf52020c0030caa))) (q (q (w 0x33ac14182a11ada 0x1e4c3cc87230e52 0xb24272897d0bfa 0xfdc1e783f908aa) (w 0x34642aa8d6b08f2 0x7840ea8657096e 0x19ac17881e70ffe 0x841f986170d26)) (q (w 0xdd4020897f0aa2 0x1ec43bd87af0f3e 0x1ccc37c87a71316 0x15a400186550f66) (w 0x41474a4041896a 0x154426f84fb09ae 0x1040f381e10fde 0x18ac2b940418006))))) (q (q (q (q (w 0x112402d841f018a 0x10cc0548305089e 0x289407c83731b26 0x149c41c88950fda) (w 0x146426f867b0bba 0x10cc76441eb8a42 0x35ac14084770892 0x1d1c2b4881d1066)) (q (w 0x19543d7879f0f62 0x95628d851f0a42 0x191c0e18d63114d 0x1f4c6c980a907de) (w 0x9ce07c885d107a 0x191c0e18d6312b1 0x1f9c6c980a907de 0x1012140c88910a6))) (q (q (w 0x191c1d983b10b82 0xa046b585cf0cce 0x195c12a80f904e6 0x1ebc3cf87a71316) (w 0x154c0f586930a32 0x7540f081e90082 0x12d432a87b10e8e 0x1544010800307e6)) (q (w 0x199c1d88e9483d7 0x19ec4078d6b0b9e 0x7ac3fb87ef102a 0x78402085210aa6) (w 0x19543d7879f03ce 0x10600185510042 0x16c400181e11039 0x18fc6d041eb8082)))) (q (q (q (w 0x1bfa12ac1870e1e 0x2a418284050762 0x7a43e98d93050e 0xc4588255107a) (w 0x1544010867b0b4e 0x162c2ee81eb01f2 0x1042d884b50082 0x1fda0f5c0411812)) (q (w 0x16c40f5800303ce 0x21e441f40038082 0xc66989148083 0x1f646f7873a83d7) (w 0x94442189a7116a 0x9ce0f58b1684ab 0x30aa140c88b02c1 0x75458b4283825e))) (q (q (w 0x222c38d42c983d6 0x1f6431f88b501fe 0x1e9c4c581e103be 0x270c46642e38caa) (w 0x207c3ea88b90c16 0x27a182c861107e 0x2fc06284810056 0x2a417e823b0102)) (q (w 0x1f3440b882f050e 0xd8c6c489f71cb2 0x1ad4219863f060a 0xb2417187a7133e) (w 0x7a432a800303d6 0x3fc48a402b84e6 0x78458b402b8056 0x1714538875285c7)))))) (q (q (q (q (q (w 0x233c07c885b025e 0x94442188231376 0x1f341418816860b 0x20414042839042) (w 0xa063d3898b1956 0x1f8a1b9cd811855 0xa041b987d70c9e 0x27b2140c1e90506)) (q (w 0x1ad421982810c7e 0xe1a140c00304a2 0x205c11e813319c2 0x3e400d88210f9a) (w 0x7a414080fd01da 0xb2401582e3060a 0x19543d3898b0006 0x1a24520402b83d6))) (q (q (w 0x1a2431f804083d7 0xac30b8deb1bfa 0xc6fe8e850006 0x1060e481e10056) (w 0x323c13e823b15dd 0x100446085b70503 0x35dc1898081119a 0x231c41f88610faa)) (q (w 0xc66983650c7e 0x1040ef81c90056 0x22d45a882548083 0x77c020863f134e) (w 0xc12881e10392 0x9564c58ce48083 0x308453285c50f29 0x22d440f883f02aa)))) (q (q (q (w 0x271c6fb8c4f15e6 0x954128863f134e 0x19543d3802b0082 0x10cc4ac41558006) (w 0xd8c4fb42c98d6a 0xc1641988c705c7 0x2041b185b71405 0xdd63e6881f105e)) (q (w 0x182c2db8e631199 0x218441f87d51172 0x1ad4219837505c6 0x5540f4863f138e) (w 0x1e9c001804104aa 0x2e7a0aac02b0caa 0x1e9c4c5897d0c7e 0xac0018dfd0caa))) (q (q (w 0xdcc3f1425582aa 0x238432782c8879f 0x95612a81550caa 0x20e4200864f105d) (w 0x233a164c8210c96 0x34c0a543d59b2a 0x16240b080d38482 0x1f5c46d80810b6e)) (q (w 0x102443f83d68297 0x193c3f183130122 0x52e0d481d30296 0xdce42083730fad) (w 0x3ae32780eb109d 0x236c2db80970b11 0x17c40a580eb1082 0x69c0d182530cde))))) (q (q (q (q (w 0x10cc1ea89ab0756 0xb2407c86b5085e 0x94426f89bb04aa 0x554020802b133e) (w 0x3ae00186550f4e 0x3f4076823d0035 0x205c3e6828318a2 0x944410881b13de)) (q (w 0xbf416d8a0e8297 0x2046c98d810b12 0x1f5c2db80970c16 0x3e4432884111b6) (w 0x193c1e7884e812f 0x10bc219809706ba 0x7a40a580f90d6a 0x55402080eb03aa))) (q (q (w 0x1954001855109be 0xeec59f402b8056 0x334c47840418812 0x3ae4fc882c812f) (w 0x26c20a5c9f91045 0x276444e41558d12 0xa02129c8e1118e 0x9562db80810626)) (q (w 0x2332137c11d04dd 0x2552140ccd31aee 0x24ba164c5c91bd2 0x3aa1e7c5c70b92) (w 0x316c45a40eb86c6 0x35c21eac251134e 0x20ec12888431396 0xd8c4fc881687ef)))) (q (q (q (w 0xfde1fb883f03c2 0x78431e80eb117d 0x3ae001863f04e6 0x1cc35b8d4d0d35) (w 0x252c224844f0046 0x2302011c7ff0866 0xb8c43087d50c16 0x262c3a3802306ea)) (q (w 0x271c32a87a70f62 0xf541fb81e103d2 0x944075863f0502 0x148c290814d0006) (w 0x20e2011c02b0aa6 0x23fc1b189f903c2 0x8c31f8281119a 0xac29185210006))) (q (q (w 0x27e44b183728047 0x7840f489c70506 0x18fc4f68281137a 0x148400182510046) (w 0x205a011c02b0a46 0x1fc442181db1356 0x1ce2198c6a8057 0x1f32075c1190ee1)) (q (w 0x19fc4d5840f0626 0x27f4297428187ca 0xa0441188b5020a 0x73c0f28df70056) (w 0x195c31f8d9d03b6 0xae33580230006 0x27f2140c67b1c99 0x1fbc39881050762)))))))) (q (q (q (q (q (q (q (w 0x18fc0f381e10ff2 0xae01180030056 0x102171c6890cc5 0x26fc4fc8ec10626) (w 0x1e9c31f87f9074a 0x1ff400182510caa 0x8c01588150a42 0x195469287a68083)) (q (w 0x89406643738082 0xeec03b8b370146 0x3a6c65c87570682 0x1fb41d58a650626) (w 0x149c44a88ff1072 0x1ecc39083730a42 0x4640ed81e50caa 0xc2a884df0082))) (q (q (w 0xac0a440418056 0x10432a87a7133e 0xae02081e70046 0x3782020c63d100d) (w 0x1df2066c02b0046 0x16c4c6414981e6 0x16ec6c38a03083e 0xd5431e8807042a)) (q (w 0x1fec001863f0ff2 0xdce011880f0056 0xdcc1bac64f1011 0xdce011802b0ff6) (w 0x20541b9840106e9 0xac01187fb019a 0xdce0118e94819b 0xd3c6d68d670291)))) (q (q (q (w 0x1fc41f6837306aa 0x3342908523102a 0x8c3fd80030cae 0xd544fc40cd8056) (w 0x39445480608293 0xac59843738046 0x359a1b9c3730a42 0x1f9446d437587ce)) (q (w 0x2d5c32a80e50f4e 0x26a4204866506be 0x239c3b78521166e 0x26ac74d8a650626) (w 0x208464188410fae 0xc32b8865119e 0x76c0f3802b0046 0x8e06681e5039e))) (q (q (w 0x296c40b87b51771 0xdcc46f81491212 0x79c0ed81cf0046 0x1664011c003019a) (w 0x26ca066c0610057 0x25c40343738cf6 0x268a04bc5a51bfa 0x23cc43f895f05c6)) (q (w 0xfb640087a687ab 0x368a1fbc5ab11f1 0x32dc2d588f91112 0x111665b80228833) (w 0xd8c57f8e011405 0x162c2d58453901e 0xdcc01583d488ab 0x236a015c003019a))))) (q (q (q (q (w 0xae011802b0b32 0x1a241b28c850825 0x24542b48e85062a 0x25c072858b09be) (w 0x25e01580030046 0x2134478887b05c5 0x17c0e78dfd0c7a 0xc0158097029a)) (q (w 0x39a46fe80cc8057 0x270a04bc0230006 0x180c694842f1446 0x207c2908cb1051e) (w 0x37ac6ea863f119a 0xc48a86470bba 0x78430b80230b16 0x33604b802b1d02))) (q (q (w 0xd8c4fc85a51059 0x3346fe80411bfa 0xc01581e703c2 0x336222802b8046) (w 0x23c4416835f13f1 0x3944f981db0c7a 0xac011800304e6 0x9544294273819a)) (q (w 0x16ac1b288890fce 0x20ca12ac1c903be 0x34c13e42e38b56 0xc4c4ff8161191e) (w 0x199c2f3809d0102 0x3e41d581a70346 0xfdc1b2825505c6 0x106475780e51baa)))) (q (q (q (w 0xc26f80cd04e6 0x33601580230b16 0x3e431f85ab0609 0xac06681e105c6) (w 0x1152069c0030046 0x34c07289f31d5e 0xac06681e7196e 0xe011858b0006)) (q (w 0x1264011c7150ae5 0x1a240f586310f6e 0x39da015c5dd062a 0x3612066ce6705fe) (w 0xf9c4fd80d39ace 0x7ae1aa8b7b1cce 0x8dc11e8b6d1cb1 0x230211bc34f06aa))) (q (q (w 0x193c04b42558b32 0xa04bc4450006 0x102001c0970c9e 0xc6a28c2d02ae) (w 0x233c72388f2812f 0x25c48a89e31136 0x25e2c780031a8a 0x235c139c2911d2d)) (q (w 0xc49d80211146 0x2024302880685ff 0x2262182c7f70ff6 0x20ba039c8a700e6) (w 0x1954690837383b2 0xc1458f8073162a 0x19543d38a0115ea 0xbfc34389eb07e6)))))) (q (q (q (q (q (w 0x1ce04b89150b1e 0x351204bc00319dd 0x228c5da88d704e6 0x9ce001893b0042) (w 0x9ca17fc4331485 0x1ce03985dd17de 0x12fc21282ef19fd 0x1bf43a7875b0e4a)) (q (w 0x14a4226844f08de 0xc75342738a56 0x2ff470e863287ab 0x136c16582d7083e) (w 0x17741f38a1d06a2 0x26dc39e8a4b0662 0x21dc1ab80ff1556 0x1d1c3d3899f1d2e))) (q (q (w 0x846a286550f62 0x41472142d78006 0x1c4226841f09ba 0x212c16b880509f6) (w 0x1e9c3d88cc50e8e 0x228c26f86550866 0xc0108d451d2e 0x177433342d787aa)) (q (w 0x11163518eb487ef 0xc49d8bb505ad 0x11e675982d780e6 0x2dec24ccd5d162d) (w 0xb5c03984790d0e 0x25f2039c2d7192a 0x2bd4020427384e6 0x2032256c2d708f2)))) (q (q (q (w 0x108c24682290d4a 0x10dc56482c90d5e 0x764416422988de 0xbfc5b382290593) (w 0x240421980711846 0x28044c587b30df2 0x1ec43a387a7133e 0x2c7c5e084378caa)) (q (w 0x1cc1f98dbd095a 0xb5c23c868713d6 0x1ce16b8c9517f2 0x354216bca011879) (w 0x307c3c744799a7e 0xd4c08380f31b66 0x11e446b8dab07be 0x1464296884b07aa))) (q (q (w 0x352447784010be6 0x10cc45180210cae 0x10cc59044798006 0x1e9c500800312de) (w 0xfcc349866b0caa 0x84451894108f2 0x1cc60480031276 0x12362f98c3c88f3)) (q (w 0xf8c70f44ad9162 0xb5e2f982d6896b 0x39e425fc6550f4e 0x138e60484b51d1a) (w 0x179c73d83b5165d 0x158228acc39110a 0x145447f84010a32 0x12fc4de451b89f2))))) (q (q (q (q (w 0x23e428d87fd1c8e 0x24540308c0909c6 0x138e603847900e6 0x352447984bf11f1) (w 0xc271851f8d16 0x138e23c80731812 0x138e2718c2908f1 0x149e70286051379)) (q (w 0x23fc20085190ac5 0x2d9c46784ab0c96 0x23c428d87fd1c8e 0x1ec450087470a4e) (w 0x23e421986550f4e 0x3024271889b11e6 0xc28f847900e6 0x138e23c80731812))) (q (q (w 0xc14702864b1029 0xa52182c807101e 0xc1414ac4371c8e 0x2bd432a87a71402) (w 0x302448a89eb1b7a 0xc16271847900e6 0x10de61c85e7113d 0x25d46628e7110a5)) (q (w 0x10de27c83f3086e 0x1e9c21b84f90dd5 0x3a5432a87af0f3e 0x305a21bcc09180e) (w 0x31ac6cb41138226 0x1e9c50088ab095a 0x9cc4ba451b8866 0x10cc46388e10c96)))) (q (q (q (w 0x8bc100865884e7 0x12fc545826112ce 0x2d9c237827305e2 0x2404723807105fe) (w 0x10cc611851b1292 0x1ecc37c85690006 0x1ec43a387a71316 0x10dc32a87af0f3e)) (q (w 0x302423c84e3060a 0x2bd43fb443780e6 0x149e57a880e8a3f 0x71c33c85410fe1) (w 0x187c1fc85f10776 0x30e44e285cf06fe 0x27ac57a87ef102a 0x1ebc3cf87b30e66))) (q (q (w 0x12ac2b1452f85e2 0x100464e85190aa7 0x147c293852f0be6 0x147e32a87af0f3e) (w 0x392c1308d090069 0x35a417884af0be6 0x2d9c23781d91066 0x2404723807105fe)) (q (w 0x1d1c3cf851f0a36 0x1ec43d786f9133e 0x10cc32a87b30f4e 0x10dc4f585690cae) (w 0x11e40398c09060a 0x1634458403589c6 0x2d9a182c8ab114a 0x308c03882ff0452))))))) (q (q (q (q (q (q (w 0x2384429873d101e 0x25344ba8605198a 0x267c4c587b30df2 0xc1448087b10e8e) (w 0x10cc32a87a71402 0xa5410182608453 0x239c551881500e2 0x1ecc37c89530c0a)) (q (w 0x138c48a822905e2 0x19543d38a01060a 0xd433e84331812 0x201a101c07308f2) (w 0x1e4455182a10c5e 0x327468488d908e6 0x17cc702848f1c96 0x8a417882031a42))) (q (q (w 0x267c3cf83051202 0x1e9c3d786f91402 0x195c21986550f66 0x19f427180731812) (w 0x80e48a8479006a 0x8a650084ad1155 0x35ac22485cf0d4d 0x8bc0138658852b)) (q (w 0x2d9c54582610966 0x10cc611807105fe 0x25f428c855e8543 0x205427c82950956) (w 0x15a44ba82f10542 0x262c3d986f90866 0x1e7c3d887470f4e 0xa5648086550f5e)))) (q (q (q (w 0x3a4c07f83571b9d 0x2384429880f09f2 0x7645bb8832860b 0x1c417f841f04e6) (w 0x1be42b48003060a 0x1ec43a3898b0f66 0x348466289011292 0x1ebc3cf8229052a)) (q (w 0x302432a867d0f4e 0x32c0cc81ec84e7 0xa9409285110192 0x1b2c371876d0546) (w 0x8bc22b87010f22 0x161c6848c9d08e6 0x392c1508c9b182e 0x9cc178848f0be6))) (q (q (w 0x240414a8cc51a42 0x1d1c3cf82291292 0x1b6c4c58a01133e 0x1e9c3d887af0df2) (w 0x195c21986550f66 0x15a433e8c090006 0x1cc2e080350406 0x2f0401ac4e308f2)) (q (w 0x158c2a0884e8193 0x35ac40484ab039a 0x19f437585cf09f2 0xd403040cb9872) (w 0x11e401a880915ea 0x35ac5f98ab0824b 0xd44685888a8333 0x7b61dd83bf078e))))) (q (q (q (q (w 0xc8c0a9810f02d9 0x236c0f683f90712 0xdbc46081fb1932 0x2a844aa890d07e6) (w 0x229c038814d05e2 0x5b45c0837282db 0x8940fc81990966 0x1c40f88a8b04c2)) (q (w 0x324065895f024a 0x1be44c587470f3e 0x1eac39987210daa 0x1ecc3d387b10f5e) (w 0x229c4ac82f10caa 0x170423c84e3006a 0xd603980031812 0x201c31f8af5117d))) (q (q (w 0x31f431040738c7a 0x17cc3d7879f1062 0x32e28a87fc8193 0x32432a4125896a) (w 0x5b64eb88148193 0x25a0cccaf51229 0x317c430407380e6 0x25c614891483db)) (q (w 0x34e40bf4203962e 0x31aa0bfc9150d0e 0x1c8408c83c50afe 0x8a63d3899f0f66) (w 0x1e3c4fd80f31cb1 0xd541a78d671b66 0xfac6dc427390ee 0x9ce43b8273052b)))) (q (q (q (w 0x25c31e887b02fd 0x21ec1a781ea82ff 0x18f442688d91226 0x1a1c0bf81f10452) (w 0x1cc01a8655012e 0xb220f5ce690406 0x19f431f88bf13d6 0xc31e893912a6)) (q (w 0x20ca150c20300e6 0x231c0a482a383b2 0x34c1a842a591c2 0x2f4c1a78237052a) (w 0x213446c863f117e 0x7c4114863d10f6 0x7ac48386550542 0xd4128820300e6))) (q (q (w 0x7ae1f186b881a7 0xed46f240cb8196 0x17a433e84f91cf6 0xcec2c342379872) (w 0x35d475f4295982e 0xa52150c88911f2 0xa842f982959402 0xd40698c950866)) (q (w 0x22f2150c98b0672 0x34c31f88051926 0x3222182c003006a 0xc6a480cb02da) (w 0xa8464540cb992a 0x166431f83050196 0x30a447c42a181a6 0x1e0c61e4323918e)))))) (q (q (q (q (q (w 0xc8c2f982a10ce2 0x18fc18280cb192a 0x22d2150c0d30b32 0x27346218dc1019e) (w 0xc8c20082a10a32 0x18fc12880cb0cd6 0x34c18284f9192a 0x5b426b40cb806a)) (q (w 0xd8c0b240cf89f2 0x42c4cc88c713b2 0x262c4cf83c50ee2 0x94a150c6550f4e) (w 0x8dc06782a1097e 0x18fc27c80cb07e6 0x34c1828c950b32 0x154c30e40cb806a))) (q (q (w 0xfbc2a086790be2 0x1ebc3cf81c70fe2 0x173c733880f187e 0x20543938c390cfa) (w 0x1fe43fa80030cae 0x19543d382d7019f 0x1fe461487fd101e 0x18fc1828c950196)) (q (w 0x35ea065c0d30b32 0x1b543568c4b044a 0x35c32a87b30866 0xd7c6a989c9189a) (w 0x22f410a87f3074a 0x21dc32b88ef0c7e 0x10cc55b42538006 0xc32588d70543)))) (q (q (q (w 0x212c13988d6860b 0x251c0f8822904e7 0x195431f88bd060a 0x94e2cc800304a6) (w 0x32540f58c291199 0x192c15088ce83d7 0xc6a481eb11fe 0x34c065863f04a6)) (q (w 0x329457841eb806a 0x30a446388b30802 0x336442141ed83da 0xd5429680f3075e) (w 0x100444e834f1b32 0x21a447c88b5119e 0x32542198ab703da 0x32c0f5863f04a6))) (q (q (w 0x325465b803501a6 0xd406980cb04a6 0x3ae4c580ea83d7 0x35a40a4893f11cd) (w 0xc075896703b2 0xa92075c6550f4e 0x18fc075822905ae 0x94c64a86550f4e)) (q (w 0x32c0f5803501a6 0x32c1298c95196e 0x2f04065c03501a6 0x18fc57a88c081a7) (w 0xc065893b1012 0x8341ba877281d7 0x287472c8d3101e6 0x236c1a783551b76))))) (q (q (q (q (w 0x7ae43f810b0232 0x32c49d8c2900c1 0x76408b41ed8006 0x257c33e863f1182) (w 0x23cc001893b0cae 0x45e07580cb03da 0x20bc0a48ba911b5 0x18fc46081eb03b2)) (q (w 0x1c8408b81f1109e 0x7b447986550f66 0xd6065803501d6 0xd40698c95196d) (w 0xd600180cb1276 0x2872069c2f311ed 0x32ea075c65f186e 0x191c01a4117878a))) (q (q (w 0x66404b414980aa 0x273c28c8adc8333 0x19543d38c291046 0x10408c868713d6) (w 0x7ae48a80970332 0x7ac0f6c4991629 0x245404b868716f6 0x1a1c2df881483d7)) (q (w 0x32ec0204229812e 0xce438b8229078a 0x25c0cc86550f4e 0x8a60f583f3122a) (w 0x1fec129c1d91041 0xa9632780348543 0x7ac11483058542 0x25c0cc868713d6)))) (q (q (q (w 0x38a445241eb922a 0x1b5402081ed0c7a 0x2dec0cc86550f66 0x7b604b89150d0e) (w 0x1040ec8a371895 0x66432a87b30daa 0x245404b868713d6 0x1060f580d703da)) (q (w 0x7b4020864f0541 0x1a1c4f581eb01ae 0x25c0cc8915006a 0x2c5c0508b128083) (w 0x7fc15341eb922a 0x108418f89db05d6 0x64c0c781891d6e 0xf441e688230322))) (q (q (w 0x32ec714848f13f2 0x23d447888f906da 0x7ac61487fd1136 0x1eac3d887a7122a) (w 0x19543d487b30daa 0xce402080970332 0x30a415288ce83d7 0x20940f58097122a)) (q (w 0x7b632788ce83d7 0x7fe4fc81d906d1 0x8a640a867d0a5d 0x2072152c64f04a5) (w 0xc8e46282a783b2 0xda60ec863d1059 0x3b0c130436f8762 0x19543d986f900e2))))))))) (q (q (q (q (q (q (q (q (w 0xc8c1b7833503f2 0x7ac020891500e6 0x1fdc114880e8647 0x38a40ec8d688453) (w 0x1b5401a822900d6 0xa2035c6550f66 0x89c6ad8069040a 0x17644ed84570d3a)) (q (w 0x62c0ca8eb70842 0x355c1c68383032e 0x1eac3d883c50fb6 0x1ecc37c87210e66) (w 0x140417887af0f3e 0x1df43f7848f007e 0x1fdc403880b101e 0xa9a014c6550f4e))) (q (q (w 0xb1c11a418b820a 0x1a8c35286ed0ba2 0xbc424780651512 0x764087882d1066) (w 0x267c37c807102a6 0x1ebc3cf89490f4e 0x19543d986d500ba 0x1ac014818b1c52)) (q (w 0x35c0798107020a 0x209402081eb0646 0x1b5448a80350afa 0x25c0cc86550f66) (w 0x10631e87508053 0x176149828f1ccd 0x9e2032cc5f10d1 0x1624574804b064e)))) (q (q (q (w 0x33418586030982 0x2bd43fa804b9cce 0x17401d85b90cca 0x12a066c68716f6) (w 0x2dec02e803b0b72 0x193c432404b8d0e 0x12e025866480bb 0x19543d3811700ba)) (q (w 0x137c343817f019a 0xa448a8097006a 0xc9c13e40cd8406 0x191c42c410f84f2) (w 0x7646ef883882ff 0x5fe1d881cd02fe 0xd40bf89c51625 0x80c0668915012e))) (q (q (w 0x19543d3811700e6 0xa92066c0730406 0x242458a417f8762 0x245401a80cd02fe) (w 0xa603982030052 0x1cc014810506d1 0x522014c203122a 0x21ea066c0350006)) (q (w 0x53402f804b0b4a 0x336c3438e5f00e6 0xa404b803509be 0x199c2b883348053) (w 0x137c57c8a268097 0x17e00183d511de 0x1ecc36a8e2917c9 0x35c07f8805187e))))) (q (q (q (q (w 0xd46a2894100be 0xc1ea88a30042 0x12ac55480be80bf 0x199c50e80eb0152) (w 0x21dc17082ef0fc2 0x1a422240739146 0x9841fc8097844e 0x2c446a7807304b6)) (q (w 0x212c6ab81f9083e 0xf1467485750ae6 0x3a5c2da85dd19e6 0x24f448280350052) (w 0x1c8439983d50042 0x1e9c4c587b30df2 0x16c432a87b10e8e 0x1ce0c380031146))) (q (q (w 0x1cc075c6470d25 0x17c1f98021006a 0xec41fb802880e7 0x1cc07580031056) (w 0xf545f2805f07e6 0x8600180350042 0x1f6c12d809704c1 0x368c753405f8b62)) (q (w 0x21dc014803511de 0x1e43c740738006 0x25e1b18aff1406 0x251c0f8811704e5) (w 0x201432a87a70c8e 0x37f44a085ab012e 0x16dc757807307aa 0xd401480030042)))) (q (q (q (w 0x5346a581248043 0xc73980e500aa 0x3aea039c029006a 0x262c3a384e50a32) (w 0x46432a87a70f62 0xe9444d87fd0b62 0x840398af50cca 0x1a74236874e812f)) (q (w 0x974170822b17ce 0x2a419981f904c2 0xce40c083af143a 0x6243ec8eb70662) (w 0x36406e88430326 0x38a40e281d71b7e 0x1eac36a86f90e8e 0x195461387b30f62))) (q (q (w 0xdb460488f900e2 0x352444d88f50ffa 0x61c04b868b0d0e 0x840398af50006) (w 0xdb40a540978672 0x25c46f86650d16 0xce4010807315ea 0x16c45a78e28812f)) (q (w 0x35c614889b0ffa 0x840398af5012e 0x35c36a8e28812f 0x21a432a8b5b0f66) (w 0x7d42d3885d0fea 0x840398af5012e 0x19941d281ec812f 0x840398097006a)))))) (q (q (q (q (q (w 0x1cc34581ec80e7 0x1ce04b80350042 0xc072823700a9 0x1fda001c029006a) (w 0xce41b689f9054e 0x1cc1f9800315ea 0xbc43ed40978042 0x1f6a067c0cf101e)) (q (w 0x33c0ff81d914e6 0x19543d98733012e 0xdb44fc83211812 0xc01a8af50672) (w 0x3254010807307e6 0x25e010802906fe 0x2bd419c836d0662 0x8403983f30006))) (q (q (w 0xc57a8500819f 0x1cc01a802107e6 0xc1d8825281d7 0xd4075864f07e6) (w 0x3ae0108073019e 0xd2092c21d16a5 0x38e401a41498a02 0x98417888ea8297)) (q (w 0x1be40a5814900e2 0x30240fc86550f66 0x33c07588d1066a 0x1cc1f9800315ea) (w 0x33e01a80290042 0xcba075c18b0fed 0xfc178805f03f2 0x25243be87ef101e)))) (q (q (q (w 0x1e7c6ab80eb1c52 0x1ccc39086d50df2 0x19541e287b30f5e 0x25c4688c0900d6) (w 0x2bd419c818106da 0x41c07980d70052 0xfcc00180cf020a 0xc1202fc02100e6)) (q (w 0x17c1f98003020a 0xfcc0018af5019e 0x2b5a001c02100e6 0x31cc26883990102) (w 0x369202fc5671576 0x43c061806b80b6 0x75c3ec82fd0152 0x237c50e803b1622))) (q (q (w 0x210c20f839d0762 0x1ec44c5874719e6 0x12c4678c3f0f4e 0x35f42db8dd5113a) (w 0x9e2032c0651852 0x312c3ec805b029e 0x210c36a879f03ae 0x30fc1e987b30f5e)) (q (w 0x90432788cf0a2e 0x4143a988231622 0x23fc03280d701e6 0x23e420c87fd0c8e) (w 0x3abc64a82510afa 0x173c6148d7d1baa 0x2bd42db82150aea 0xa40108003019a))))) (q (q (q (q (w 0x1ac5f34065806a 0x1f2c17080a9021e 0x1ccc3a381dd07f2 0x1c3c3d987b10fe2) (w 0x20543f78655078a 0x1ae1d8837f08aa 0x1e9c32a81d905c5 0x107c0358e6b022e)) (q (w 0xe7401d83b11afa 0x287415085b71baa 0x2274025803b8762 0x191c0328af51d4a) (w 0x8546be8021192a 0xc2db8eaf019a 0xea025c0350052 0x1dc13c403b8c9e))) (q (q (w 0xfe40ee82e10f96 0x1ae32a87b30e66 0x1ac1c6838309cd 0x1ebc390879f1b92) (w 0x1fbc32a83c50f66 0x202c22a845302da 0x1ae10a832104a2 0x39ac1e285170545)) (q (w 0x16dc128857d00d6 0x3664150824101ae 0x3cc082841b0076 0x3abc64a86470096) (w 0x15d42e78ea51afa 0x33457a85b7042a 0xd401480210006 0x45c736403b80ca)))) (q (q (q (w 0x1742d586550f4e 0x19401d8deb0fea 0x8400180cd15ea 0x23ea001c0350052) (w 0xc73740218d12 0x25c470b84008053 0x8432b89b912b6 0xee0018e3a806b)) (q (w 0x1ac4384404b9192 0x19639f844c80bb 0x245558b691a69 0x14e02983570016) (w 0x250c035c1db1069 0x2be40f088fa80e7 0x25e4f58003106a 0x25c066c1db1021))) (q (q (w 0x27ac0018943106a 0x79c40840978052 0x329c4718053019f 0x19ec4a188ad12f2) (w 0x25c01a84330052 0x15ac6b540538006 0x1d1c3cd825b0892 0x1e243c38a010df2)) (q (w 0xbc4219822d0c0a 0x1a4c25b864b11c6 0x250c4a788ad12e2 0xc04b803507e6) (w 0xc4ad8053130a 0x14e0ec88fa806b 0x20d457a88111852 0xa44f580350006))))))) (q (q (q (q (q (q (w 0x1c1c5d786708053 0x342425984af0ba6 0x1e6c3e28c9d0c3e 0x17cc7028a010f0a) (w 0x26144b8897905e2 0x253c456895b11f6 0x1a1c33e891b12ca 0xc01a80290d16)) (q (w 0xd60f088348053 0x3ae41a8af90199 0x3aa087c0031b05 0x43c33586930516) (w 0xa402580031286 0x1212025c0970006 0x232400180350762 0x25c02580210076))) (q (q (w 0x39ba01dc0031286 0x238a025c00315ea 0x14c40840979c42 0x39400189eb106a) (w 0x30a401d80290096 0xec014804b01ca 0xdb44fc8ea88097 0x193c001881111f6)) (q (w 0x39401d804b0d16 0x15401d8af50052 0xec2a8804b0cfa 0x18c350403b8052) (w 0x81c21180e30112 0x14e1e686728097 0x18e4b084b7079d 0x24b2044c10715bd)))) (q (q (q (w 0x2d2a075c8dd0ca2 0x16bc68c410f844e 0x52e18882968293 0x2a545758395061d) (w 0xc476414f95b2 0x62e31f88ba82ff 0xfc20cac35913f5 0x1794636419985b6)) (q (w 0x2a44ce8e3283d7 0x7fe2988c9083db 0x18fc49942038d16 0x80c4f188bb040b) (w 0xb843a142038d16 0x2ad420887e912e2 0x25e403883d71232 0x81e345888d12b6))) (q (q (w 0x7b4114ca6b1839 0x158c42a84ab09a2 0x25c420085191c46 0xa44d880710b3a) (w 0xfec446895b12f2 0x192c22e8463040e 0x39433283a90732 0x80c34589e3029a)) (q (w 0x248445641ed84a2 0x7b4103c68b111a 0x20440ab82f483db 0xc0f6822b8d16) (w 0xd4c15741ed8406 0x39401442039242 0xa634589210406 0xe9410d83d70819))))) (q (q (q (q (w 0x8a2101cb5506a6 0x158c42a84ab0936 0x100403885191c46 0x26144ad897112f2) (w 0x33541eb864b0456 0x26c433286610752 0x3940018c65040e 0x24840f680290406)) (q (w 0xc44640298d16 0x62c5c740298052 0xa60148c290ca2 0x62e2ba82b30809) (w 0x153a101ca0510e5 0x2bbc7088ae7026e 0x221c2b384d11646 0x192c0f6868b0ac2))) (q (q (w 0xa41ad89191c9e 0x7b4001820283db 0xa40a684f90456 0x125400a84428053) (w 0x11ac20d8d0283db 0x132468680150032 0x55c63984d08407 0x158444385310406)) (q (w 0x81e27b868b1a4e 0x1582114c5370ac9 0x165425e422b8a62 0x51409e841a846b) (w 0x9ce1d489a8846f 0x30520bcc39902f1 0xb0419e428b820a 0xa8632487568527)))) (q (q (q (w 0x8a611482030acd 0xa8e0018c150ed1 0x6aa152c63b0ea9 0x20c0b041ab8976) (w 0xd7c52283308107 0xabe00188ba854f 0x18ec31f8d4110c1 0xfe2160c28d03ea)) (q (w 0x177472242c78716 0xb8e31d889085b7 0xc1643982f58006 0x218217ac2f51119) (w 0x5c3b4863f082e 0x15e2185c013001a 0xc2a191c1f50bba 0xbd63fa888d05ea))) (q (q (w 0x267c4cc8465182d 0x21841b08aec8617 0xda631f8794867b 0xcca1b7c1e705e9) (w 0xdce0fa80131772 0x21a21bac63b1239 0x2f52160c36f0582 0x37cc31f88610746)) (q (w 0xdbc43481f50582 0x17602e82f68583 0x2232160c2c11119 0xf34338436f85c6) (w 0xf341e8831e8707 0x225218fc6710c52 0x21dc27986490192 0x164c00187690582)))))) (q (q (q (q (q (w 0x4c00b800d123a 0x9dc2b685bc8193 0x7d468182a30652 0x2474001876903ee) (w 0x19940098017001a 0x32417082f110ba 0xb0443b86170afa 0x324326887e8193)) (q (w 0x3448e80030ed2 0x1992064c013002e 0xa3406488691536 0x76417a40c98cae) (w 0x21dc064868b0ea6 0x5c009801b0582 0x3448e82e3001a 0x21da064c013002e))) (q (q (w 0xc1406482c10516 0x4c00b800d123a 0x7d6328876e8193 0x4c48e80c906d1) (w 0x1a7a064c017001a 0x19343b941438286 0xa8e1ba8754851b 0x1952160c6150f29)) (q (w 0x247432687730b26 0x19344cc877285c7 0xb8c3d3899f060b 0x7d43248757078a) (w 0x247431f82c083eb 0xbda160c0c90836 0x1704385825103ca 0x173c14f85730d7a)))) (q (q (q (w 0x346418f861d16e2 0x10543a58617096e 0x116c230841b08ce 0x1e9c4cf85f30192) (w 0x164c32a87af0f3e 0x149428e891d0ee6 0xb8c6818d1a85c7 0x119c23081f50836)) (q (w 0x1df41e883cd08b6 0x19443b7864d0582 0x1f943b941f58192 0x19543d381f50c9a) (w 0x247432687730b26 0xb06435867283eb 0xa320fac1f50609 0x7d2146c91d0b26))) (q (q (w 0x247432a87a7133e 0x67a0fac2a1051a 0xc48e428d8122 0xa9600182a48543) (w 0xac454f42e3923a 0x137215cc2b90af2 0xb8c5c2430589f2 0x119c230845b03ea)) (q (w 0x14fc05841f58192 0xc7e2d7897085c7 0xca61aa823d04e9 0x204a1b4c67d0ac1) (w 0x13621c5c0030c76 0x327c378438d81fa 0x31c24d80be873b 0xb1e17882c68753))))) (q (q (q (q (w 0x5b64bc863f02d9 0xed624f84a309e1 0x18ba1dfc0711731 0xacc58843cf8b62) (w 0x6841db81a68567 0xf562378424876f 0xc121f1c5430e29 0xb2c600430581f2)) (q (w 0xfc6051849d141e 0x135c29880d10a09 0x13cc26b80390212 0xfde21384dc8213) (w 0x105626484c31ac9 0x4ae09a812b0f29 0x10661168bab1635 0x232a210c68d1361))) (q (q (w 0x108621084238c76 0x109612e833b0ce5 0x108a21bc1751ac9 0x2bbc4ea42af855e) (w 0x5cc0cf44438606 0x114e0c389c6888b 0x355212ac64d04a9 0x269222ac7150bbe)) (q (w 0x185c2b484658c76 0x1bc05f87d488e7 0x8b40fc839d04ba 0x22cc0c585750552) (w 0x1944683842f00a2 0x230412a876b09e2 0x4ac23988970c9a 0x271a028c4f50856)))) (q (q (q (w 0x22f441f84d70392 0x13d402885310a86 0x73c41f40518e2a 0x150c12ec8bd0317) (w 0x2bec10542a98a62 0x42c4598153045a 0x1d3c27886e70ca2 0x113424584b1085e)) (q (w 0x1b5437c87471562 0x22dc32a87b30f62 0x23042b482551186 0x82e038841f0c9a) (w 0x22d40f18eb10abd 0xaa410588bd0842 0x1fe438a84fd112e 0x2c0440f420b80a2))) (q (q (w 0x22f40e781db107e 0x1fe438a820b09e6 0x2fec459405180a2 0x82e430810b046e) (w 0xefc0fc84650ae9 0x15a412a86511166 0x1ecc37c864d1182 0x95427a87f90caa)) (q (w 0x97211bc8970c2e 0x13c212ec5370a8e 0x1d1c226842f0416 0x19543d987b10e42) (w 0x974038841f04aa 0x225c215864d1182 0x13c2105c23700a2 0x101468b849703da)))))))) (q (q (q (q (q (w 0x4ac23983b50aea 0x118c11b820b0ff2 0x109c215864d00a2 0x207c0f088bc80a3) (w 0x7b62118c8d192a 0x7b445a802b0845 0xe32015c05109ea 0x267c4cc40518856)) (q (w 0x150c2a38d6483db 0x8de09d87948417 0x3a0a12ec6890885 0x27c2154c3010152) (w 0xe360de81c302e6 0x27a1cec67b178d 0x1a2439a42b7856e 0x101607e8a78876b))) (q (q (w 0x4ac07e84f50e21 0x72441f412b9192 0x14c41058421917a 0x1c542138c8d103e) (w 0x110e27a891509aa 0x234c44b85bb0055 0x9542c28581045a 0xae48a864d1182)) (q (w 0x13c4459842f1a7e 0x13d426a84430ca2 0x192446682550256 0x14dc2a384208887) (w 0xf4c0e1883e8843 0x1e143e286710776 0x13c421784a10b02 0x108646088d30842)))) (q (q (q (w 0x8b42b985bb112d 0x230412a85850056 0x18ec46585dd0c9a 0x13c42178d3f122a) (w 0x110c32888b30842 0x23343268c8d103e 0x13d409582550c92 0x20fc1e98d368057)) (q (w 0x22cc01585190a8e 0x233412a84430ca2 0x3e40b1402b8c92 0xae01588c88257) (w 0x8da0b1c1030db1 0x109c48a42378282 0x3832210c8c909aa 0x28946b244438d1a))) (q (q (w 0x504278843908cb 0x58c0e7883f0416 0xac3fc842109ae 0x11e60ed881e88e7) (w 0x11ce01587f908e6 0x122e29885371ac9 0x123e01581c50ff1 0x75c3ea84150ced)) (q (w 0x123c41f802b0ff2 0x61c0848473117a 0x42623988bd0056 0x266220acbdd09e1) (w 0x504463883f07a6 0x10bc3ea84f1099a 0x1d1c228844900da 0x19543d387b1133e))))) (q (q (q (w 0x22cc20f855f0956 0x193432884d51182 0x122c084881f02c6 0x135c2108473117a) (w 0xac3fc88c904aa 0x8e46c881bc8213 0x8e60a080a3166e 0xe5c05483e10385)) (q (w 0x136c26981e7116a 0x22f401587f910c2 0x10860b1810909e6 0x68418981ad017d) (w 0x8dc0f3808b116a 0x22f401587f90842 0x8e40b1810909e6 0x73c41f823790c2))) (q (w 0x114402d8b6b0faa 0x2ac444b8449085e 0x22f432a87b10e8e 0x1fe4464825509e6) (w 0x1fe423c81090056 0x42427988bd0056 0x473 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262470492037476321796196261893),(1,16979533911),(2,833250051756654632),(3,1338775222962880103470760982626308),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1033125766064871907334),(16,1157564208629350464),(17,1062977070777974990),(18,10920940892388331790341),(20,139103321989303),(21,118209580834868),(22,421967749017621098016838501415330152333316),(24,936857034120347781),(26,85769960824897),(28,1769605),(29,139103523110999),(32,1026900988382969977),(33,9482765956958927716392),(37,15385039450175134900229),(38,122607224676495),(39,1652879341253935148),(40,125908578148485),(41,1720444882952609847),(42,9372085527155850346583),(43,999917878961823879),(46,262462633281657466569179332624),(47,23386847568271685356858805827785327971229158940825),(48,126455917781094),(49,1657456611449176161),(50,1855540225779466248),(53,85769960824857),(57,123155772276761),(65,455612714986823063460968972420),(68,125906430894213),(75,8456699958),(80,140204712665269),(88,8191286701271551254663),(89,8301967182757513912470),(100,1335409),(101,1139537157682946135),(102,83570937569309),(103,83570937569345),(105,89464680084040120937947153),(109,1697904892435685401),(112,1396163716931985415),(114,1139537711398584407),(115,869298644079050780),(116,999886538988003475),(117,7181353014),(122,846763051877277829),(132,972895729092649012),(134,1396149973036507155),(135,2150098843603716459575852614696964),(137,1860034479557697561),(138,14647012062339038109700),(139,15237582609869884022809),(141,1463706163987136516),(143,307041169708493860410606764060),(146,129757741490309),(149,972863841443692680),(156,9297983259302731743356),(161,549710363957796167558068674705),(164,13577312605487772336169),(165,8892168410377152118929),(167,77380144655275690485366943),(168,38386973864500974041096214),(170,139104396026049),(171,139104395993241),(177,810734254589788212),(182,139647976980504),(188,9334921800491270922387),(191,1139528366354800704),(192,1491011),(194,981886983952621719),(197,810734800855269401),(202,7121298996998146695318),(204,9372022455321329352886),(213,911223011752752159998190362641),(215,7047503000308706107540),(220,138554573168781),(245,1153060609002578093),(246,1860056472676524094),(247,170982581846078),(248,572004985794191385),(249,1400689310483095607),(250,80273342496881),(255,140752589643991),(257,8302016736099592421521),(258,14362001461),(259,1139534415212847257),(260,119305065381912),(261,8228216242956611608628),(268,828761848849604741),(271,810742502202318980),(272,1026915284316102788),(273,38387859393784905019613209),(276,9445746395516713492625),(277,1153045214363582679),(280,13208337187765825708079),(281,10847144907794660253702),(282,12101573075742046683204),(283,302206468844542886189717072533062132162612),(284,67103315899281371587706932),(292,819750800968704134),(293,1035927981531660455),(294,1035923583082487942),(295,1035927981531652230),(297,819740898450915353),(298,968372884052189236),(300,12101573063096387575833),(302,9335137994714264248482),(307,76472859994754359093379231),(309,85769960235025),(311,14647106643980540108804),(312,12987079838376689066064),(313,9334921801041160978591),(320,77078356138423473780547741),(321,3732381837958938151758736755228688),(322,1806001728584532012),(325,123709488013469),(326,6936754980772325261457),(328,38387859353261304466300969),(329,1396149973036703791),(330,1022571721747150195295640870967),(331,102266259734690),(336,1139490979067232343),(337,138548264091780),(338,657599221734514775),(339,7121258459653295325332),(340,515044718680813029445344657553),(343,117659824758836),(345,108312969576589),(346,1589840493960421398),(347,918838238302544004),(348,1031432078418485396),(352,572008833883758614),(353,1720444882952527919),(354,13503521126143398363185),(355,96718677764131257546350633),(356,1026906483658858521),(358,860289795288826018),(359,68009752131199995640766599),(360,1144046262788145329),(363,15237582624166152822871),(365,1139543212379906212),(369,8301967165713808564359),(371,15089945617330784911409),(374,761192459464155256),(378,1335320),(380,277330607695589446404865884176),(383,99135754595085518851350553),(386,123708212748441),(389,8377090783557078043452415968731206),(391,1085473625552068770),(397,12987079847173117673559),(398,1661888742619406423),(399,131949449257001),(401,1139543212245418147),(404,55315034761450421757214855),(414,106113812078644),(423,100617462030469),(436,1148557008301703384),(439,2064547),(441,101167217795100),(442,80273342496893),(446,986392784616775839),(448,80273342496821),(449,1720444884026351671),(451,59848063818106017361830023),(453,83571004596248),(454,67101913879195372605325454),(457,307041168638452088749129302044),(459,869298643609600157),(462,140204713058509),(463,1139514621251829917),(468,932341889620869256),(474,1139543209829318818),(475,76169410996188443938291852),(479,89464348038150891455676441),(485,144295676237479092629783422816950273032236),(487,10921017453581997211673),(490,1459221260285812740),(491,869299743725289634),(493,1148524020670759074),(497,8449613206687204286623),(499,860288145685758111),(500,1148522919883980959),(502,1697904892637011999),(504,42207532655818064186521871503011676295),(507,125908578574484),(510,309519165997544756919495245870),(512,572019281996005463),(514,118757524578437),(522,812155769124159868485784698948),(523,14429888665),(524,4685981958108659130390),(525,887298196832829572),(526,76473081297118850762317849),(529,138550545686580),(530,63476640706440619343634452076992585736),(534,125358017388676),(539,62267206792470830632886324),(543,126458200178887),(544,1144046262788145326),(545,1085491219751608513),(546,6936818032266821402764),(553,86321931657268),(554,8892371100950639263949),(555,15053020595190753755202),(557,923326993851793540),(559,38387564200831634093973529),(560,932334193106534532),(562,67102983966003578233135156),(563,986377388634980484),(564,126457663250575),(565,119860593524899),(572,810733701343641625),(573,129661279064764051601522700),(578,125356943515805),(582,13208440776058102145111),(585,14130714927699797540944),(590,628941247698974383220349649038),(617,537325523583176502069211308166),(624,42207877481547381159018756632776679560),(649,262472305979671133941301526556),(676,9298163434072474353694),(705,4685968447862754230310),(720,131956697137257),(721,125351909728297),(741,111225344837124888237309997),(742,125908578181253),(747,89464975227449398050234376),(748,539068416266718458409151141001978421133353),(749,13429788191944442740780),(752,1085495068914524333),(758,1135026966690889852),(759,1135039063399170237),(765,13503584177088541343790),(772,72241841050086835198615702),(775,13154820249),(776,1144046262788341966),(777,131957436235919),(778,118210654806169),(788,13577348635934931648592),(791,10920940892388331913241),(827,123709488234655),(843,1751936540138848260),(844,11437553313091718209561),(845,1769950938648330244),(846,1787965337157812228),(847,549700692145365843257385468049),(849,1823994134176776196),(850,1842008532686258180),(852,1878015339741216787),(853,188574767759422),(854,31435871731111196889497625),(856,1751958533056086060),(857,3547445),(858,207264250781766),(861,3514641),(862,1769972931565568044),(863,1878035133500973082),(864,1585329197751713884),(865,1026918033095172228),(871,77380587377133459179102370),(873,981897982156251268),(874,3547417),(882,421971238626495623837783361260723659489286),(884,86871888560193),(887,3350823),(889,3449129),(890,3481897),(892,3547433),(893,14352044320389790793794),(897,1819512527466643500),(899,14942340130748496445506),(906,125908712800453),(908,2548009),(910,1540300897656692758),(912,3547447),(917,100615985537171),(919,77380661434350473825214584),(921,3547457),(930,3481929),(931,3514697),(934,756685010740740136),(935,14610298737421724516418),(936,1026900988382969956),(937,864771401797632064),(938,1134987379439861884),(940,1080944183911415920),(942,3449161),(944,3449175),(946,3514711),(948,963850593599782998),(951,819735405523927094),(952,188023401275414),(953,1035908187637710950),(957,3514721),(958,684627416702812184),(960,31435871654534059164729352),(967,1008886589873487968),(968,307042076661112988414421516332),(970,810728206269186100),(975,3481969),(976,9445746394417134698655),(978,657604719426961424),(981,3449209),(982,508966136084504593),(987,1153060609002791128),(989,8412544059460069523593),(991,38387564200843728251985937),(992,119860593524856),(1000,7268841412844082880644),(1005,11806488200064943972400),(1006,824242854582845560),(1010,1860056472676524126),(1017,1031430430090764457),(1036,9408924951217289207970),(1043,238048428613654),(1058,140202833830042),(1059,711649014467035166),(1071,1148557008569901229),(1073,12101951383609444933640),(1075,824258248953725061),(1078,69824827285535),(1079,1031425481885687956),(1080,9335133490564545355924),(1082,4685909891719199383574),(1086,7674633757517367353480),(1088,15100747924),(1089,1148541615004549255),(1090,17181941933),(1091,140752589619407),(1095,10921089541962360733732),(1097,9335137996365679403184),(1102,1031424932129874068),(1153,623980117149097099099533393950),(1157,138553766936697),(1159,16913301625),(1160,69217054412140212074381445),(1163,77075699505508196780597405),(1166,80273342496888),(1169,631422264494694302494345109649),(1170,1212485),(1189,1540287703248461831),(1195,7010605008561659625614),(1205,1139511323186667673),(1214,188023401332823),(1216,1720444882952577055),(1217,860283745827127432),(1219,108313439240333),(1220,106115020071065),(1221,3383639),(1223,3800452665381587591190),(1224,3383607),(1225,154485544902678),(1226,1400689309610598431),(1227,1396185707164590121),(1228,1720444884228038718),(1229,103366442524805),(1230,869296994543485073),(1231,3383679),(1232,689133764974657566),(1236,869299742987010207),(1237,140204712665245),(1238,14496997529),(1240,140754468872421),(1242,118209580613684),(1244,1157494381789249600),(1252,869296994543542434),(1255,227055460081686),(1256,1720444884026400827),(1257,84122639728692),(1258,1153060609002873020),(1261,262470492037476332793191841836),(1262,103366442524819),(1263,896315842521899142),(1264,9408979020801700700329),(1265,140754468479157),(1266,9445881489759491457183),(1268,12101573076292473487368),(1269,140754468380829),(1274,8892267487367984693388),(1276,139100570427549),(1280,3383655),(1283,9445872482560236716189),(1284,227052842434582),(1285,125354527137816),(1286,1396185707835744294),(1287,42207532655818064223487422192606650504),(1288,86871619936321),(1289,12618586375094706823190),(1290,210562785665094),(1291,572008834085085222),(1292,1031425481885720733),(1293,9298240004618901356740),(1294,1139514621721690274),(1295,13614165527149926465544),(1296,3837346153530684653636),(1298,122060488827037),(1300,628940642424331266672783704206),(1301,2810167),(1302,846777897163399315),(1303,117661570228367),(1304,31435023104310517017395208),(1305,77378373727307818400473245),(1311,846779544954445964),(1314,869298644079460514),(1315,851279847053607069),(1316,140202430685341),(1317,101167217877140),(1318,71333560125763489279221905),(1319,67404108413587084887031944),(1320,5645361291824506896504),(1321,92368640614409),(1322,1139538264442904740),(1323,257506036793989630105254789128),(1324,864776896872185881),(1325,105563586043929),(1326,463918594066292758),(1327,7895855029175781105673),(1328,1769493),(1329,127558718095493),(1330,103364764606611),(1331,7674638263315883761806),(1332,125908578107525),(1335,716158662482231443),(1338,7674534665130284777605),(1339,72543814246061062355009672),(1341,986391683158745236),(1342,7010478906672111837326),(1343,7674552683927042113669),(1344,227059285286982),(1345,38387564223371075324862505),(1347,17113743414),(1348,10920940892388331929625),(1349,10920981424784978264089),(1350,77378373754333815486300305),(1351,12101573076290661130248),(1352,7674638264415529607304),(1353,1720444884228038750),(1354,77380144655277889709949087),(1355,846771848238760081),(1356,123709488136340),(1357,869298644079460476),(1358,565269),(1362,972878686729740421),(1363,108203546837467972772487209),(1365,101167217803417),(1366,9445818456959042117839),(1367,103366442524825),(1368,12101532530699741241369),(1369,7748333607848509722282904150597726),(1370,9335137974922451017890),(1371,4464580488032411901977),(1372,207264250781718),(1373,139103321989308),(1375,855787295844065437),(1376,846779544954445972),(1377,1013411081497002132),(1379,855771350442295391),(1381,7121271975399778410649),(1382,12101573076290526978065),(1383,9445872508401713160408),(1384,1067447680156934276),(1386,8892344059559316725922),(1389,13208364209916567281702),(1391,1031425481885515909),(1393,111225861386506744800010288),(1394,8191183131675536384150),(1397,77378373727307819071586463),(1399,1139516821281816738),(1402,15100977305),(1403,140204644991030),(1407,1031423831812808851),(1408,120410952949917),(1409,968373436358566035),(1410,869296994543140880),(1411,14429388854),(1412,869298094457921700),(1413,8191322747111201710215),(1414,1026920227352682521),(1415,981897982156013608),(1416,108313439338637),(1417,139653278580857),(1418,125356540370998),(1420,118210385412150),(1422,118207969411100),(1424,13208337187766832390185),(1426,1153061706366836926),(1427,125358687854678),(1428,14429388902),(1429,14496997533),(1430,1004420928095117432),(1434,9408924951217557602463),(1435,6383334645262242160775),(1436,125358754791478),(1437,1396149973036556313),(1438,118210385723456),(1440,14429438072),(1441,1153027620096835647),(1442,968361341193584760),(1443,15301845112),(1444,1396185707433091110),(1446,103366442524829),(1447,18858582120),(1450,1139516820879220900),(1452,140204713058533),(1454,72846488539946319787450513),(1456,1157494381789184064),(1457,19932323944),(1458,4464580462741496823816),(1459,12101532530699875459097),(1460,108312969494662),(1463,9297992278594801811480),(1465,9297974246605583335548),(1466,7674561686727914750087),(1467,13154820253),(1468,59847953106113079178043527),(1470,8892262985418564313228),(1471,77078356138423475055640735),(1473,1148557009375109293),(1474,981902380337037398),(1475,77378373745326616365891759),(1476,176480139853886),(1477,8053768246),(1478,10921224649951181832200),(1481,227053312335894),(1482,8456699990),(1483,106115154485405),(1485,16912416869),(1486,9445818439365111021713),(1488,4685909874125201203225),(1489,14496997523),(1490,9372080983420290474079),(1491,1026940575633998021),(1494,119688342092277903713206338),(1495,14905541226988472623148),(1496,1080987069898653895),(1498,8486511172590022500448),(1499,4685981958661636341798),(1500,99515802632220),(1501,8892267488467496321164),(1503,4685765761687045406742),(1505,139653278580861),(1506,923341288241266833),(1507,140754468872397),(1508,7674638264415529607308),(1509,8892267488468435869836),(1510,828761848916754589),(1511,6493970066010503446663),(1512,7895918079571503816727),(1515,1396151622303997977),(1516,130307430326404),(1517,1477290084553752584),(1519,869294244422172820),(1520,936845489248256133),(1521,981899631557910648),(1524,11806425149670295044137),(1525,89464532510089730620424200),(1526,972878684850552965),(1527,139104396083425),(1528,125354929758238),(1530,7010591510958125006983),(1531,7969822189595405721735),(1532,126455112474729),(1534,1049447026616762533),(1535,972878684850651271),(1536,59847953106111429574983815),(1537,7674638263315883761800),(1538,139103590383789),(1540,131952670613609),(1541,6789108968389319204997),(1542,1153060606586691772),(1543,1540287703718486038),(1544,6004063715513162776193889242218504),(1546,15101255828),(1547,227054990180374),(1548,9445881505702812721327),(1549,1035925232349929606),(1550,3837386685927330594824),(1553,1540287703248216083),(1554,1540278906014588953),(1555,4685981958660562739208),(1557,6789163011584847675537),(1559,463918594536169494),(1560,1148541613997826207),(1561,9445881516150320652447),(1562,9445881505701805940886),(1564,140204713017569),(1567,25233924209),(1568,17113743462),(1570,15100780697),(1571,1153054010859307153),(1572,1139543211977195665),(1573,10330568524683177787400),(1577,2576128490155799620174094440783916),(1578,8892118853186917335176),(1579,1477255999693307972),(1580,1697914238821498888),(1582,1540282755446136851),(1584,9445881516150522241214),(1585,15369142405),(1586,140754468479133),(1587,9445881514501254660255),(1588,77380661380295180246335647),(1591,138546921832502),(1592,127558718234757),(1593,14497226957),(1594,1139543212447015076),(1595,1396185707164459033),(1596,463918594066292761),(1597,1080994217999245484),(1599,85769960824863),(1600,14093884482798926438455),(1603,14496800921),(1605,27649843304),(1606,14429692057),(1608,140752589668567),(1610,139104396026081),(1611,1540282755445891091),(1613,13577312605488242237457),(1614,111225344864159681416273961),(1616,1720444884026400823),(1617,7969862735186191630484),(1620,8892253978219175354504),(1622,17046683749),(1623,1139543212715155613),(1625,981897982155882520),(1626,59243416400319521383055493),(1627,131956831363177),(1630,67101360449850463841599636),(1631,1153060605646979234),(1632,1031437027764445348),(1633,1540300898059345942),(1635,1396163716931960851),(1636,1013411081496985736),(1637,79172890468361),(1638,16913301628),(1639,1720444884026662999),(1640,2064612),(1641,106115020169369),(1643,1860056472005386327),(1645,131956697145449),(1646,4058752127205888016406),(1647,119688342123810798424244268),(1649,80273342496869),(1651,170437120548902),(1652,1139538264442970285),(1654,227056064118871),(1655,125359358943328),(1657,1540300897387995167),(1658,15302656096),(1659,138553498476640),(1660,15033409632),(1661,106115490029721),(1662,138552827387990),(1664,1153054010859307213),(1665,15101255876),(1666,500916249433740747871160036878566971506754),(1667,999917878961578119),(1671,9335137974922786513058),(1672,707149264137011320),(1673,170437120548886),(1674,6789090952341408063623),(1678,262470492037476332790507159556),(1679,15302066200),(1680,13909417045358889328681),(1681,4464607518978239553577),(1682,1860038328989442073),(1685,58337533764408135539343493),(1687,188025011888207),(1689,1031424932129742981),(1691,572023680109625406),(1693,13577312605488242360365),(1694,544992735825420310),(1697,14647106646730057334788),(1698,1157564208629153856),(1699,972878684850643080),(1711,631419243803530814097991131260),(1712,9297875169613139968124),(1714,981897982156111924),(1715,7010591510957722427527),(1717,111225344855152482161532969),(1719,9408979013654069616793),(1721,9298240007364928577684),(1724,111225344864159681416372293),(1727,38387195238940657437827113),(1729,15503179896),(1733,633902377990552182424973074582),(1735,6494042131301458346120),(1737,76470978287233507569860753),(1740,1031427681043259561),(1747,9298172442926566744188),(1748,76470978332271153245298836),(1752,15237582615368918556697),(1755,1720444884227702831),(1757,6789226074075533926550),(1761,1153054010859307215),(1763,1157557610485874752),(1766,77380144655278989490208930),(1767,7969822202789947973780),(1768,824246153117728888),(1769,86869472452637),(1770,1139538264442904745),(1771,716156463525953656),(1772,1013429776952729720),(1773,202865734369302),(1774,1013432525396369528),(1777,1148540514217484408),(1778,125908712882382),(1779,752181411314696312),(1782,628940642424331268322051145870),(1784,9297920205609078169724),(1785,89620667891809),(1786,117657945931873),(1787,1139514613868953628),(1788,8781695123062088728678),(1789,1477295590098141252),(1791,1148541615004549240),(1793,933476915841682148304714448951),(1796,5866771765802279403640),(1797,572019281996030039),(1798,1153054010859258061),(1799,986375740105851020),(1801,9335119980317432725624),(1802,837766848812695697),(1804,15503130678),(1805,1076480171736399992),(1808,12281954424),(1810,38387564200843729392771080),(1811,1153060604506030237),(1812,10330568524684251570196),(1815,235311528403038),(1816,6862963503626974257287),(1821,15301804085),(1823,8892267488468435869832),(1824,9408915957763271942264),(1828,15101255813),(1829,111225861422538290866479152),(1831,9335137974922383736985),(1832,1153045214564835473),(1833,131956697145456),(1834,9445746390018349588600),(1835,3023159),(1837,7268863936340046282896),(1839,125355600846953),(1840,1153045214363582623),(1842,4442283510990026319052137879928964),(1850,14496800915),(1853,140752589545625),(1855,1747451636101980164),(1859,936828446616649777),(1861,9445818439365111021743),(1863,25233924137),(1864,1459221261091119108),(1868,8892168410377017901201),(1869,103364630290565),(1870,8191286718314182787217),(1871,8301967182756440096913),(1872,8228180198764080906376),(1873,62568921720526025079791752),(1876,85769960562713),(1877,1860056471602651158),(1878,6494015102006911402117),(1883,15495837029652341907482),(1884,125358352932996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f401581db0ff1 0x8e2210c10909e6 0x10dc0de4239924a 0x8dc0a080a30872) (w 0x1b43ea823902c6 0x1fe40e7883f00b6 0x42427988bd0056 0x1e52036c421103e)) (q (w 0x26a459b80911d5a 0x2ac0de81c302e2 0x1f541898a251aca 0x79c0f2810b116a) (w 0x1b54430806d02a6 0x19540e7883f0f66 0x232401587f904aa 0x207c08484f3117a))) (q (q (w 0x339c0e1406d8842 0x23046b2822d0156 0x1944459864d144a 0x7940a987d50216) (w 0x207c036889700e2 0x1fe40e7883f0842 0x1ecc36a87210056 0x95427988bd0caa)) (q (w 0x2df2036c1091192 0x66418789a90122 0x6f40e184a902e6 0x2ac32884ed09d6) (w 0x52e5e5814a846f 0x4243358861046d 0x12dc46384ab08ca 0x22f403684b90faa)))) (q (q (q (w 0x1fe423c810909e6 0x42427988bd0056 0x22f401587f90316 0x422036c10909e6) (w 0x2ac21b423789da 0x69a11cc1c3037e 0x8e44d48091074e 0x76c45a883f103e)) (q (w 0x1f5443081e7039e 0x35c01587f903ca 0x42427988bd00da 0xeac211406d846e) (w 0x24c0f381a7116a 0xac0c587f8846f 0x62e08484f3117a 0x8e64608999118d))) (q (q (w 0x8e4265814b0185 0x6f40e181730776 0x24c43081410146 0x52c0b182368297) (w 0x1fe432a87a7133e 0x13cc45e82550056 0x108440f81091192 0x1b60c5864d00da)) (q (w 0x1fe403681e50fa9 0x42427988bd0056 0x22f40e787f880db 0x52e015810909e6) (w 0x24c0d38bcb072d 0x30a0b1c86102c6 0x132c18c81630146 0xe5c51f41638126))))) (q (q (q (q (w 0x23020c5c301133a 0x58c4638a930c9a 0x79c0ed88b5103e 0x267c0a5883f0416) (w 0x7943ea86550f4e 0x22f412a806d0a32 0x1fe408484f31192 0x1eca015c9b50056)) (q (w 0x135a036c655104e 0xf145db41098412 0x58e2db8dd48297 0x82e1bb82ab0599) (w 0x8de4ce83d912ad 0x20a211cca5302a5 0x122212ac80301be 0xcd2047c429011e))) (q (q (w 0x7d43ac42cd81e6 0x16c462c8e8e86ef 0x324444442180e2 0x5d429a81bc8193) (w 0xc31d89728847 0xc31d88ae886f 0x86c1d783348873 0x11961c58802875f)) (q (w 0x2282239c63b10ad 0x86c66044798872 0x291410d8b088917 0x73440b448f87ae) (w 0x3bc08083768933 0x12b63218976893f 0xc7e604831f1159 0x12c607680fd1239)))) (q (q (q (w 0x12d622c845d0a99 0x13a25ec12d1a29 0x13e1e282c50526 0x322149c1730381) (w 0x15f406542c58646 0xc8e29983688197 0x34aa0cac3dd0329 0xf640bc42898512)) (q (w 0x4ae27c812a82f3 0x1b3a1b4c3dd091d 0x1a2463241f783ee 0x80e2618202891f) (w 0xbfa25fc1031221 0x165424642ff8b3a 0x138e0648d8a891b 0x53a16bc59505ad))) (q (q (w 0x16741df414f8d1a 0x139e2ca8c1c877f 0x2572275c5af0bb1 0x45c4bd44ed8b32) (w 0x140629a856289fb 0x5c4288c00f06ed 0x16c4457451582ea 0x336c18a8e5e8a2f)) (q (w 0x69c158803c8a37 0x69a158c47d076e 0x44042451d8762 0x14ec2b0400b8016) (w 0x2162668bba8023 0xc495828b00c1 0x130c29b855e80c3 0x186030895a8a3f)))))) (q (q (q (q (q (w 0x1132065c0cb106d 0x232a1eac44f07aa 0x18fc4bb45258c7e 0x37c40b083631196) (w 0x149e07c81bf02e2 0x52a297c3c5185d 0x1c641a1414b845a 0x46c1ea43439516)) (q (w 0xf562cb8ae28237 0x9da2a9c42b1531 0xd7c10a87f31392 0x243c10a88ca8aab) (w 0x87448745658c7e 0x15ae1908aab1196 0x1d540b9812701a9 0x224405480a3052e))) (q (q (w 0x13a2b6c09101ee 0x150c49a8d211a5e 0x25a430b84c50bda 0xba44c587b30e42) (w 0x14643d3899f00a6 0x19d417889731c7e 0xfbc28c83f912f6 0x24c0dd8cbd0776)) (q (w 0x1ecc3998891033a 0x2a41bf87a7133e 0x300421786b4809f 0x14642a48755126a) (w 0x6ec0e187db02e2 0x2fc4c182e10596 0xdfc52380a9009e 0x35843d987331122)))) (q (q (q (w 0xf2027c85701ee 0x11f40d3804f064e 0xe34105833481ef 0x22442f684970386) (w 0x67c10581ba871b 0xd9c07b838d02ea 0xfcc457889102c2 0x215c06080bf0672)) (q (w 0x69a07bc0f90caa 0x1526448838d948e 0x6840d881b30a4d 0x2a40b0854906ce) (w 0x6ce19c83f310ae 0x5c40cf8a470a49 0x22440d9807b0eaa 0x67e42b80a30152))) (q (q (w 0x25dc1b1886f121d 0x14960ef87ea8367 0x1134293c41f0c1d 0x25742198ced0e7e) (w 0x2394637864f0a42 0x25140b0805b0a2e 0x70a2a4c1b31586 0xaa44d480a9096a)) (q (w 0x20644bd886d10ae 0x224425584b712e6 0x15fe54d894509be 0x1ec43a3852708a1) (w 0x292c2a4857f0caa 0x1ec03a875513ba 0x145c0b0805b0a4a 0x6cc41b8ac3128a))))) (q (q (q (q (w 0x22448741b392ee 0x35840e488568a4b 0x26b427c89450a4a 0x6ce4bb81b3106e) (w 0x149647e81e1106d 0x215a293c1e90fd5 0x1d5406a817103aa 0x149447e852700ea)) (q (w 0x149e323897a8a4b 0x19522a4ca9b1611 0x25121f6c51707da 0x192449a457f95ea) (w 0x23f44c481b28b0b 0x145c0cf80f68367 0x194c5fe8e0281ef 0xcd41f484db12f6))) (q (q (w 0x2442b6804f0386 0x78441b80f70116 0x3fc44881e90fd6 0x215c0af815b06ae) (w 0x5345b788fd07da 0xd8474784f5126a 0x25dc1b188af0afe 0xba42eb419f935a)) (q (w 0x1e4c34d86bd00d2 0x19e434a86170bf6 0x33b466385f10922 0x10cc116894b052a) (w 0xef44bd864712ba 0x67c1dd83c50782 0x24d42a8891f12d2 0x23f40a68b6f09ea)))) (q (q (q (w 0x1ecc37c87210a2e 0xd8474787a71316 0x25dc1b188af0afe 0x6d40d1419f935a) (w 0xa5c2a583f0836b 0x5c40b985ed0eaa 0x13c0da81bb0a06 0x24c04580910ada)) (q (w 0x7843f5883701ee 0x154407f889103d2 0xfb442b815f02b6 0x24d40a68b6f11fa) (w 0x15fc1b08e8f09ea 0x26b44bb8363115e 0x14940b0404f833e 0xfb442b856b1ac2))) (q (q (w 0x13c27a893501fe 0x26b44bb857f07e6 0x3dc2b2833281ef 0x6cc027897701fe) (w 0x26b427a893501fe 0x335c645404f809e 0x25ec327895d09da 0x13c47284f5126a)) (q (w 0x2bdc4d689770afe 0x11c194404f809e 0x260207bc1950eaa 0x56e4bd8857174a) (w 0x160a0cac64d12b9 0x10a426e419f845a 0x6d61888e988367 0x27d214ac5b116cd))))))) (q (q (q (q (q (q (w 0x13342af42e98122 0x232401582ae8653 0xabe15d8ad08057 0x172127c049049d) (w 0x17630e8621053e 0x2c214fc4a108d1 0x2fc24084cf092e 0x2c60518075018a)) (q (w 0x260c0628481013d 0x212215dc2870602 0xc061dd83e51676 0x175a1dec53d1b85) (w 0xf06170831914be 0xaa1f6ca450055 0x14f45c243a5874a 0x3cc07b43f18a66))) (q (q (w 0x272444e834f0a92 0x2dca07bc8910fe6 0x224452282a713ba 0x2adc47242a786be) (w 0x204c487856501ee 0x257421984ed009e 0x16dc2aa40f78006 0xd3e001889101ee)) (q (w 0xa9e120823b054d 0x243a234c003121d 0x3dc00182a7069e 0x1c4219878081ef) (w 0x13c40988af0a2e 0x2574112854903f2 0x27744cd8755048e 0x91e1a98891148a)))) (q (q (q (w 0x239442b81391205 0x266c12381c50273 0x20dc1a98891148a 0x13c40988e5172e) (w 0x4e42968d3c848f 0x25ec085890f0112 0x23941a9864b06a2 0xa9e03888ae8273)) (q (w 0x2d921a7c04f1026 0x22bc0fc834f044a 0x3cc5b9434f8a2e 0x12441a783328923) (w 0xf7409c83530486 0x25dc4728517048e 0x4e432889348273 0x1c40a9413991ca))) (q (q (w 0xcbc10d890a8487 0x22441f089a9148a 0xd3e0e28856848f 0x20dc0278813048e) (w 0x7140734247820a 0x26a442b804f1026 0x91c44883311496 0xf765b183be848f)) (q (w 0x1fac42b899d1b1d 0xacc44881d7038a 0x2243aa84db0016 0xe54073804f1026) (w 0xcc454d83330746 0x90a005c90f0922 0x14ec0e14243969e 0x42c0888857015e))))) (q (q (q (q (w 0xccc54d80d70486 0x25741ee81f9065e 0x13c40988af0c9a 0x2c12385170272) (w 0x91e0ed88368487 0x13c4098945020a 0x14960ed89448567 0x39a299c04f1026)) (q (w 0x2514159833103b6 0x90e02788130486 0x374294869d09d5 0x38a427283cd01b2) (w 0x1b544c5879f067e 0x1ecc3d387af0e42 0x25ec4b98655184e 0x25a442b8d5f029e))) (q (q (w 0x1c408c8891123e 0x13c4098c7912ba 0x145c4578533038a 0x90c49a800b007e) (w 0x2e02788130272 0x2c0738b4d106d 0x13c0f288128017 0x2dda121c7eb128a)) (q (w 0x20dc15389e9083e 0x19543d8874712e6 0x13c40989450a2e 0xa6c16182f8854f) (w 0x14c4b483dd0bae 0x349449a819500e2 0x1be430b8b61016e 0x19543d3899f0f66)))) (q (q (q (w 0x13c40988af0a2e 0x8c45a482f88567 0x8b41ee85d70536 0x24d4038864d12ba) (w 0x1be450082b30a42 0x19543d987a70e42 0x185c18c840f16c2 0xfcc12180b7054e)) (q (w 0x145c4a280e712d2 0x22bc02788130272 0xf6c4d4815a816f 0x16d42f0415b9122) (w 0x79454b87ea8463 0x19543d3899f02b6 0x204c09c8945016e 0x4140738517009e))) (q (q (w 0x36c49a40b7906e 0x19541dd804f1026 0x220c3aa40db8516 0xb7a0adc1770ac6) (w 0x29400a82450c1a 0x4943f587550126 0x1be445784850356 0x1e7c3d887470f66)) (q (w 0x299428b86550f5e 0x6e44b981a302ea 0x267414b8105034e 0x25740d587eb0122) (w 0x69c44889730832 0x1ecc37c80db0232 0x1ebc3cf87b10e8e 0x12140b985170caa)))))) (q (q (q (q (q (w 0x24d443688570346 0x204c45781390516 0x20dc05b8105009e 0x371c6e640a581ce) (w 0x21b442b8173014a 0x4140d1889107e6 0x2dc06d828b126a 0x4e428b80e7106e)) (q (w 0x150460c8916814b 0x267405e815a82ef 0x72c3f58e9b0126 0x103c156817710ae) (w 0x2244052897b0d0a 0x204c08281a70346 0x20dc05b80db009e 0x29609c851701ce))) (q (q (w 0x204a05bcc791269 0x2f6052804f069e 0x4644b98ab9187d 0x36c22a890a81b7) (w 0x17b426485630a32 0x204c05b895d126a 0x14fc72840b7809e 0x75c3f580bd02b7)) (q (w 0x5de0278813014a 0x1d1c7148a9d08a1 0x1c43d987b10daa 0x14d42b184ab0caa) (w 0x24d405e8177016e 0x1fac45781390a2e 0x13c40980a503ae 0x5de1e686be816f)))) (q (q (q (w 0x5dc27580e10d39 0x36406e81890322 0x1c8436a879f1c52 0x1ea43d7852b0a52) (w 0x25ec06d89730f66 0x2dc342868d1d1e 0x22bc09c891f12d2 0x13c4098935014a)) (q (w 0x29402788130a4a 0x70c1ff8560816f 0x13cc278864d053e 0x12442a940db8a76) (w 0x36c09d81410eaa 0x2f405b85331216 0x2964bb80a50016 0x2a40e0819d1795))) (q (q (w 0x2f6343855c816f 0x36e26182cf0189 0x267418689a90525 0x392407683768273) (w 0x564552413b89ae 0x2e8c01c875282b3 0x40c07883768487 0x40e08a8bac81e3)) (q (w 0x289208ac99518ed 0x10dc498429b8a6a 0xace3248974854f 0xaa161c00312e5) (w 0xd4c01542cf8c7e 0x124023835085f3 0xd4e5cb802a869f 0xc0c18783971581))))) (q (q (q (q (w 0x24d407b800a872f 0x3de02788128017 0x249a1eec0031255 0xc49444378006) (w 0x3a6c53281f488a3 0x145e54189da83eb 0x1982249c493199d 0x2c34015452597b2)) (q (w 0x14f64cf8ca08a67 0xaa198c3310055 0xfbc0e040ff81fe 0x291c14645498152) (w 0x3bc0b88549122e 0x152e08c8bd0851b 0x27a2a9c2f1177d 0xab606280c1055a))) (q (q (w 0x144600c80150a21 0x14540d0808b09a1 0x41401545158012 0x1414068841a8aab) (w 0x39fa068c4d50072 0x73444d455d8df6 0x6d45f04565907a 0x15b61d1802a8ad7)) (q (w 0xf661d183d9157d 0x22b22bfcaaf0055 0x136a2c6c8af0c76 0x1944450458f8852) (w 0x165e4cd802a8b27 0xdaa187c30f1669 0xe8e20784110746 0x167e2088d0f0819)))) (q (q (q (w 0xb3a2d3c64d17f1 0x22c2167c36d13f2 0x14f43d345bf8c92 0xa2e145802a8a7b) (w 0x2c3a05ec4c70179 0x82c05f45c58a8e 0x4141c6420b8382 0x7ae34481ea820b)) (q (w 0xe362198599156d 0xaa1b0c3610055 0x83401543ad875a 0xcbe197802a841b) (w 0xaa199c3330055 0xe5401542198432 0xe861d0802a872b 0xaa19ac3350055))) (q (q (w 0x4040154337866e 0x3be077802a8203 0xaa079c0f30055 0x41c01540fb81f6) (w 0xcae195802a820f 0xaa1afc35f0055 0x84c015436386c6 0xd561aa802a8427)) (q (w 0xaa1abc3570055 0x854015439b8736 0x86e10d802a842b 0xdaa10ec21d0055) (w 0xc841b3436b8642 0x87e190821e86cf 0xaa193c3270055 0xec4015432d865a)))))))) (q (q (q (q (q (q (q (w 0x171e4d6802a8763 0xaa2e8ca470055 0x292c01545d38c2a 0x17b650e802a8bb3) (w 0xaa2fccadf0055 0x2cac01545fb951a 0x1816581802a8bfb 0xaa305c8670055)) (q (w 0x1eec015460f90de 0x188e5aa802a8c2b 0xaa313cb830055 0x1214015463396ee) (w 0x286050802a890b 0xaa073c0e70055 0x2ee40154653979a 0x198e4f5802a8cb3))) (q (q (w 0xaa338ca190055 0x278c015468597be 0x1a8657a802a8d37 0xaa20bc4170055) (w 0x248c01546a795fe 0x1ad6669802a8d5f 0xaa35bc9df0055 0x25ac01546b99a66)) (q (w 0x1b165bf802a8d7f 0xaa363c9170055 0x366401546c9945a 0x1b3e56a802a8d97) (w 0xaa36ccd6f0055 0x27e401546db93c2 0x1b7e674802a8dbb 0x1072370ccfb0055)))) (q (q (q (w 0xc8402a441d8642 0x496092802a80ab 0xaa371cc710055 0xdcc015414f829e) (w 0x39619080e486e7 0xaa1dbc321076d 0xda401546e793ba 0x122e245802a86d3)) (q (w 0xaa2f0c5e10055 0xc8415843af875e 0xc8624f802a8563 0xaa044c0890055) (w 0x13c015449f8a3a 0x3de07b802a809f 0xaa121c2430055 0xb34015400b8016))) (q (q (w 0x5660ac802a859b 0xaa248c4910055 0x8c401540a5814a 0xa36146802a8463) (w 0xaa1ecc3d90055 0x132c063402b820a 0x1476323892a820b 0x1bae2e88a970d8d)) (q (w 0x312376c39b0669 0xb2e2e882cb05aa 0xfb216ac4f31bc9 0x42c0b042a98552) (w 0x1d94227877100b6 0x12dc59087870e8e 0x382c04b84330b2a 0x2df404140979882))))) (q (q (q (q (w 0x27c1dc87c10606 0xde40b8817b052e 0x24744468dd701aa 0x27e327895a8107) (w 0x1e8206ac5f30a79 0x5c41bb417b8d1a 0xee62cc86548607 0x24d4227c65111c9)) (q (w 0xa4328817e8a7b 0x221c60686d28b33 0x3924577868b0456 0x219446784f31a06) (w 0x235a2ccc59911aa 0x166449386d38ca2 0x18fc052453d8a7a 0x166631f800a814b))) (q (q (w 0x23f405284df06b2 0xf4429e800311ca 0xcca052c2bf078e 0x42c31f815301ae) (w 0x7ec5f543c789e2 0x1bf6344859e8a7b 0x1bfe1d8855510e1 0x24d4380c63b1265)) (q (w 0x3fc1988705874a 0x1b84476470986c2 0x2a52370c8ed0e0a 0x9ce344859f04e6) (w 0x14722cfc1e11051 0x1c2228ec8a10b36 0x26845374205840a 0x166e42480ff0ed2)))) (q (q (q (w 0x1b840ea86a1124d 0x1c3e07f81648e0b 0x1f7c25e859b0b3d 0x1c3c27c892703d2) (w 0x1b8407f821d1342 0x1c1407f83331092 0x81610288ec8b37 0x1b6e49886db19f9)) (q (w 0x2e140e785451091 0x1b6a370c4cb164a 0x20a236dc8ed0c7e 0x1c8418081db0746) (w 0x200c46a86550f66 0xe8e34186370b16 0xfc42ef85e3121d 0x249c34186350cf2))) (q (q (w 0x1ecc39083010746 0x162c40188d50caa 0x1f7a180c6830c6e 0xfc21d1c6e103ca) (w 0x19e41d18927098e 0x152c28e806c8747 0x1a0c1d183bb07ca 0xf02036c80311aa)) (q (w 0x191c28e892b16c6 0xc021d1c8a111aa 0x1b640183a300da 0xf9431f83ed081d) (w 0x14741168cdd0a96 0x17c42ff86071256 0x1b6c45083a300da 0x23b4341887311aa)))))) (q (q (q (q (q (w 0x192c10288031262 0x2c9c499406d9266 0xc0631d87ea840b 0x21521d1c43719ed) (w 0x8b46fc41f183e2 0x21b442a43c1844a 0xda417c835087e3 0x152e64b86a48a3b)) (q (w 0x171a2ffc5e70959 0x8e22e3c4f30c7e 0x181e53083298652 0x1d340d9863f020d) (w 0x260444c8145027a 0x14dc458883d161e 0x13cc28c85390a76 0x169c32a87a7133e))) (q (q (w 0x29842798328827b 0x19543d986d50216 0x13cc2e387f70b4e 0x14c4303413d827a) (w 0x1b54279810b027a 0x1fdc2d386550f66 0x12ac2af413d8b8e 0x10bc26a841f0892)) (q (w 0x1d1c279814589e2 0x4f42d386550f62 0x19444c08898827b 0x146429d883d0367) (w 0x267c32488b1027a 0x4f62d386550f4e 0x19543d3899f0365 0x1a2c2c641b38b4e)))) (q (q (q (w 0x6cc28c85650ac2 0x171c3fb84f30352 0x107c0a084148367 0x132428884d501a2) (w 0x217411c86770956 0x34629d80d709e6 0x14ec068810b0289 0x6cc2df40d189e6)) (q (w 0x1ecc36a80d1107a 0x169c32a87b10e8e 0x135c09e85c70fee 0x147c3e940d189e6) (w 0x344681841f159a 0x1ec43a3813d1156 0x171c3fb85a70caa 0x1a0463040d189e6))) (q (q (w 0x3460688478827b 0x516357808b16f9 0x6ce049807b0561 0x3a6a11cc5430b89) (w 0x10e42c942b18756 0x22bc64682ce8653 0xca421c88a10c76 0x10c33142cf87e6)) (q (w 0x18ec4578c3f0c7e 0x134c11c8b0a8653 0x121441e87d3084e 0xffc60481cf159a) (w 0x1b743448043083e 0x21742fe86630c66 0x32343fb80d11146 0x226c1d584391142))))) (q (q (q (q (w 0x1ec43a3863b115e 0x10e31f82cf0652 0x228c02181db1039 0x105c3fb404381a2) (w 0x18fc21c88a10086 0x4040d34043915a 0x12dc31440d18116 0x1a1c1d886688473)) (q (w 0xca60018b26859f 0x221a20ac68b0d35 0xc41a44398d16 0x1fa206fc0df04aa) (w 0x37742b18dd903ae 0x116441a81c510aa 0x95631f868b08c6 0x12ac6ec8ccb09cd))) (q (q (w 0x21542478e5512e2 0x46420e886d12b6 0x26ac31f893312f2 0x39ec231845904aa) (w 0x95621c84f30d16 0x324221ccc0f1265 0x204400188030a6e 0x9563458e7b04aa)) (q (w 0x224a1b2c3650085 0x24c2224ccdb0a36 0x11e60018451192a 0x8ac6f28449174d) (w 0x16ac23c8d0309e6 0x162c12a868b0b4a 0x8ac6f285248893 0x1a2c6818e4909e6)))) (q (q (q (w 0x11242d0447984aa 0x13e4002805e8a37 0x16bc4ad80e502c6 0x25c418f89330b2a) (w 0x95434583f30a36 0x17e22484790b16 0x1edc4ad84f901c9 0x24cc4a787c10b22)) (q (w 0x162c34583151126 0x112423c805f192a 0xec494416384aa 0x32540b180430b52) (w 0x38ea02fc47900be 0x1f020b1c68b1362 0x18fc0b1431f8a62 0x54c6ec8cca82c7))) (q (q (w 0x305c28c86cd0ac6 0x37c4ad84330802 0x1a2c08c80e512e2 0xeac22e863f02c6) (w 0x179c71d40df9576 0x24cc06f89791872 0x37e31f88110c7e 0x12ac2f88ddb0c39)) (q (w 0x11266ff85630cf2 0x146405484d10ac5 0xb7c0e2840110aa 0xfec224861112f2) (w 0x1ab4112811912e2 0x215216fc95b0866 0x272416f8267038a 0x20d44ad8c790086))))))) (q (q (q (q (q (q (w 0x24cc072805f1022 0x19842e78c650c7e 0x37c3328aef0732 0x58c064868b04aa) (w 0x8ac6f28ace80bf 0x954345805f09e6 0x3b4732405f82c6 0xadc288899d09ae)) (q (w 0x159c0288c7309a2 0xeac57784f9159e 0x32402f8abb0732 0x1054345825502c6) (w 0x17e1b1857e80a3 0x204447d86ff1d51 0x1a1c02f82050006 0x23ea02fc0510cca))) (q (q (w 0x76440840df9d52 0xec40018163906a 0x14400188fb00be 0x38ec02fc6a1040a) (w 0x24ca02fc05f0c7e 0x17e194805f0076 0x30e419188871c25 0x46429742558cfa)) (q (w 0xadc157866684cf 0xabe06280bf0992 0x154132843f070d 0x28c12a8367055e) (w 0x17c171807517ee 0x7744a187e909f2 0x3b448e83f303c2 0x71c42a8dd70672)))) (q (q (q (w 0x3f407c883513a6 0x2b1c200425589be 0x10fc02c895b068e 0x2fdc4b8897900aa) (w 0x192c17180750146 0x21543f484f902ae 0x7840e381dd1286 0x247412a88e30fba)) (q (w 0x3f407c80ed106a 0x220402cc4df13a6 0x22c75c84da81fb 0x20417e887d017e) (w 0x22346c980a90076 0x247424b8a7e84ab 0x70c0ba81710a9a 0x3a448e42658376))) (q (q (w 0x1646318254856f 0x315426742559bae 0x118c22e8b110062 0xa3c143818309b6) (w 0x152443a89788063 0x60e09788e30216 0x5444bc858f1bc5 0x16401881830a32)) (q (w 0x4bc47181270216 0x3f44a18dd700f6 0x136a018c0a904aa 0x15ca0a8c08d1622) (w 0x26c421585dd0c5a 0x3a0c1c3170076 0x6b402684cb0a0a 0x54405f80c716fa))))) (q (q (q (q (w 0x5446eb41838306 0x199c1bc820a82a3 0xec70a830918f6 0x2fc24b84db0856) (w 0x1ec44680ab14ea 0x6b402685048417 0x10a400784cf14ea 0x60c0a8820b09b6)) (q (w 0x1ec07e82550062 0xea018cdd700b2 0x165c48e403b8102 0x22346dd85d10d92) (w 0x182a026c3551ace 0x1360268dd10202 0x10c03e80771239 0x4c4018893280b3))) (q (q (w 0xe2c32888028063 0x54631d881081fb 0x256a0c1c6cb0085 0x6b649989790802) (w 0x82e028802911a9 0x17cc0f7c1ef067d 0xb7e20b870884ab 0x24e2171c27f0085)) (q (w 0x16c42d280430c1e 0xca62b683368647 0x9fa1a3c2150085 0x1a9c10a85bb05da) (w 0x9fe26287c0842b 0x38fc3578c030d8d 0x12d46eb81c285db 0xb7c26f82a90ad6)))) (q (q (q (w 0xfb405483950ada 0x22341b085fb0d1e 0x1b8c0414379874a 0x12f41bc84cb0c56) (w 0x17ec347821513a6 0xd842a887e9160a 0xe9444683951352 0x15b40ef88348107)) (q (w 0x8540418b46842b 0x20e1d283a112ee 0x13a10ac3610661 0x31fc42a43798c76) (w 0x8541d28378870f 0xf6c1b084108733 0xe8610a833d0742 0x20d420ac1df0fd1))) (q (q (w 0x22042b683991286 0xcf41d08395133a 0x20c4a1433d842a 0xe94027863b0107) (w 0xcf619e8881042a 0x15b41cc83871285 0xcf41cac881042a 0xb7c04b8042867b)) (q (w 0x1a0c4b886b506c2 0x85444083950106 0x250a041c399067a 0x20e44080830732) (w 0x20a03cc0790085 0x1ef432e408381fe 0x8561168a30812f 0xa24063849b0169)))))) (q (q (q (q (q (w 0x2d603d8287061a 0x59a13dc27b0085 0xe8c4a14289826a 0x3822186c64905bf) (w 0xcf60e181bf0146 0x256a052c0a51b6d 0xc121b0c5950b56 0x4a4099801b0fa2)) (q (w 0x18ec07b415982b2 0x7640e387f0872b 0xe6424c87ee8733 0x212c0e688048733) (w 0x75440b43a19422 0x1ec3e7443f83c2 0x112640b884703ba 0x74400d807b0f99))) (q (q (w 0x5a40948449038e 0x13e407f816517fe 0xf9c608416986ae 0x74619985d903f2) (w 0x5a407f84f91b9d 0x17641f3416986ae 0xd5c5614449869e 0xd5c0ac816908a6)) (q (w 0x5a40c3814d05ea 0xd5c0b484531992 0x5640ea894282b3 0x211a0b4c12f10aa) (w 0xde223cc78f03aa 0x5a409b81d5086e 0x1ae40b48bf102b2 0x4bc099812908f2)))) (q (q (q (w 0xbc199413782b2 0x4dc1ab80fb02c2 0x1124537878e805f 0xbd41ab845302c2) (w 0x1be40e840fb829a 0xc8c0b4ce8f0f66 0xd5c0a682f500b6 0x58461589430086)) (q (w 0x20ac0ee87e106ae 0x56409b802f01f6 0xbe0ac884b01fe 0x10c41a85b102d1) (w 0xbd419c843f0506 0x16c0f481e1029a 0x4dc01780ff02c2 0x1afc1bc40fb86ae))) (q (q (w 0x2a4132416981f6 0x21543f4844907d6 0xbd427a865302d2 0x5840f48159029a) (w 0x4dc01780ff02ca 0xbe07d864b06ae 0x20ac35f8cf9009d 0x56401781c703aa)) (q (w 0xe2c1458802805f 0xbc0d481cd0742 0x18ec36e885681f7 0x4fc5fa40fb81f6) (w 0x136c19983eb16d2 0x15541b986530e56 0x13245ba4137830e 0x3a7c0dd80150336))))) (q (q (q (q (w 0x28c14d834d0092 0x3ee09b80fa82b3 0x4de3e581e70fc1 0xbc07d80cf1285) (w 0x130c264851482cb 0x4040458be1010a 0x185406041698152 0x13408085f90116)) (q (w 0x2a414d8dd11bb2 0x223432940c187d6 0x73440840c18182 0x594060810190aa) (w 0x2042060c02f01f6 0x1fa20cdc0fb005e 0x7760cd81d183c6 0x772060c0fb0182))) (q (q (w 0x24c5ba41dd81f6 0xf9c34f834f1bba 0x133444680a305d2 0x2f2c04987c084cb) (w 0x3a7c026824d0536 0x994266864f06a2 0x864364891c8507 0x8661f583e70ba2)) (q (w 0x99644682650506 0x247210cc88d0431 0x93460d8a6f02d2 0x8643278351009a) (w 0xcc2026c2650642 0xd441a781590596 0x299c361832e82b3 0xf9c2e88671166e)))) (q (q (q (w 0x108c6ec815907d6 0x223402680090146 0x7740cd81cd10aa 0x13607d81650182) (w 0x20bc414863b0195 0x19440b1846503b2 0x136017804d0c9e 0x1944060c0031051)) (q (w 0x18ec0b140cb906e 0x58c0ec80cb005e 0xbc0b180fd005e 0x3ee2f282ce8197) (w 0x3f601780fd1021 0x3ec2aa83af0dfd 0x179c33340fb8196 0x29ec6d480b30a22))) (q (q (w 0xf9c09f83b10aaa 0xcc18140b38dfe 0xc8424f83350346 0x198a059c0b30762) (w 0x32c07d80b30d0e 0x21cc29d8c488167 0x32444680030f4a 0x2cc00b800d0026)) (q (w 0x692059c0fd03c6 0x174404882e90362 0x32626683eb07ce 0x2afc0498bcb052d) (w 0xcf40518ddd05d2 0x1334068891d1ba2 0x24c6ee40fb8192 0x174405b80a9010a))))))))) (q (q (q (q (q (q (q (q (w 0x3bc0d140b7899a 0x2dc07d80ef82e2 0x68a05bc7e90192 0x3a7c00a40c98aaa) (w 0x106c26d40fb827e 0x15540d3809301f6 0x3bc06880c902ea 0x3462aa81a68193)) (q (w 0x32606483e70122 0x2140ce834b0375 0xeb42e883e70152 0x7041a481bc810b) (w 0x32c04280c881df 0x32c05b8301009a 0xdbc05980fd03c6 0x1c5466840858166))) (q (q (w 0x56c2aa850109b6 0x192c05986910196 0x3ba05bc08507e6 0xddc0ba85350146) (w 0x2dc26485150a22 0x32c2aa872b02b6 0x2cc02680850d22 0x1fa2042c3f30c96)) (q (w 0x78c05980850602 0x193c49d408581fa 0x2de1d886668167 0x250c06585cf19ee) (w 0x32607e81e7010a 0x1e7c0648e4b0165 0x25041788c3f0f5e 0x192c4a383550086)))) (q (q (q (w 0x79c02680851286 0x6d455940b381fa 0x89419a86ed0ba2 0x267c1e78a8903f2) (w 0x3a3c3d987a70df2 0x21dc1aa80430aaa 0x78c09b80cb1286 0x2143258947005e)) (q (w 0x2cc07e81e7009a 0x3241fa8d368193 0x2144a1864b128e 0x364a064c0fd03ce) (w 0x24418882bd0656 0x10dc0a182870bca 0x33dc43b89430762 0x4dc06580c90a32))) (q (q (w 0x2144a1802f03c6 0x2cc07e81e7009a 0x2cc3278bb48167 0x3f40f380851286) (w 0x402026c04d06aa 0x216017804d0c76 0x215c001828b1091 0x40407e81cd010a)) (q (w 0xbc02683a10732 0x13600188d4805f 0x216298853708d5 0xf1c0a3817b06d9) (w 0x13cc213808509e2 0x2160a6833916d2 0xa8a059c4710a25 0x3265b4837718ea))))) (q (q (q (q (w 0x194425580850edd 0x10bc36a87471562 0xee421087b30f62 0x1c43b9858b083e) (w 0x16d417a85bb0086 0xddc48e841b0192 0xa4028876e810b 0x22443438e0c8193)) (q (w 0x21421684f306ea 0x2232042c41b06ee 0x106c0428769054a 0x32e6718750810b) (w 0x79c6f98caf0ea5 0x22442ee80850f1e 0x32c17a814d06ee 0x21648e863b0836))) (q (q (w 0x1d5404282c50081 0x76c3c74041911a 0x6e00d87550192 0x1a2400d863f0cc5) (w 0x11843e0875506ee 0x6e020845b08ce 0x6c65983810105 0x10422d846708c2)) (q (w 0x174c15087688037 0x3263aa80850702 0x116c3aa80030f81 0x106020846108ce) (w 0x1e3c06481e70ef9 0x21400d87531a06 0x107200dc0410ed2 0x1a041de4041829a)))) (q (q (q (w 0x32622c8454810b 0x2d2065c4f90275 0x2b406d40b58012 0x36e16c82ba815b) (w 0xa32077c22b0451 0x15b415440fb802e 0x4de006814481fb 0x10a016c2010059)) (q (w 0xc24021413b860e 0x51610780428287 0x10a0a3c20d0085 0xc4c021415985f6) (w 0x59618a804282b7 0x10a0b4c5bb0085 0x16e4021417b8b6e 0x6761ac80428337))) (q (q (w 0x10a0d8c35f0085 0xbf402141c1862e 0x836134804283bb 0x10a040c0810085) (w 0x1f4021407f80fe 0x1de03b804280fb 0x10a107c2130085 0xd54021421386ba)) (q (w 0x8a613680428433 0x10a11dc23b0085 0x8fc02142418482 0x8461088042847f) (w 0x10a10bc2170085 0x8f4021426384c6 0x9961b18042847b 0x10a134c2770085)))))) (q (q (q (q (q (w 0x9f4021426d84ea 0x10e13c804284eb 0x922125c2510495 0x944126424984a2) (w 0x8861288220849b 0xdb210fc251043d 0x9442e1427784a2 0x9f612885c084f3)) (q (w 0xd9a141c25106d5 0x18ec00d425184a2 0xa361a385768037 0x247214dc1690aed) (w 0x6741a8401b8036 0x94003825e8543 0x13aa003c3390302 0x36434e81771d6e))) (q (q (w 0x60406e81910312 0x11d408f40258672 0x6c4005411f93d2 0x50c03e80c684bf) (w 0x70408242a3811a 0xa960d8840a820b 0x7a441a83ab11f5 0x14dc18f42a983be)) (q (w 0x177c213857a8577 0xb1431f8346858b 0x16ac15385b10b16 0xd1a153c4271a06) (w 0x15dc2d785e7095a 0x117406489710ae6 0xb2e15384270b16 0xd844b885df0045)))) (q (q (q (w 0x11642c582a70596 0x5a431c42a788ba 0x12b2165c1650d1a 0x332c54742cf8d16) (w 0x116401142f58fd2 0x153a17dc48708ba 0x2bac2b1841107b6 0x15e4114820d0422)) (q (w 0x340c446845d08b2 0xbec2438481084e 0x17fc244420d859e 0x44a114c4270992) (w 0xa8447141138866 0x161c0858119044a 0x256c21985f309ce 0x25e454084e28543))) (q (q (w 0x12242ad85570542 0x44c42a89a90bfe 0x185c4ad8433111a 0x15e2167ca010976) (w 0x1cfc16785eb0422 0x1fa44ad843305ea 0x177c16542cf9996 0xd1c2bc42cb898e)) (q (w 0x109c244820d05f7 0x120416782fa841b 0xa9c22e820d1bb2 0x340c49984f91022) (w 0x8361658971084e 0x26a461882a112f1 0x1cfc500811310aa 0x1fa466582f50976))))) (q (q (q (q (w 0x44e4ad8433111a 0x1dc00d80f309b5 0x56c11480c700fa 0x179c0dc85eb0226) (w 0xb2c4b8820d08fe 0x109c6818933054e 0x932089c4f91022 0x2b940e1851d0146)) (q (w 0x100429688551ba2 0x192c044855912f2 0x238c44682f90bf6 0x256c27c881118f2) (w 0xa44bb8643041b 0x31e4471888d07ae 0x24cc4ad84f91022 0x7e42bb42299a06))) (q (q (w 0xbd43a486f901a6 0x25c413e82290fd2 0x10cc15385df0bd6 0x256c27c88110226) (w 0x8a62138d031266 0x15ec37c81f901a5 0x185c17a827d0e92 0xd4c04d424d8fd2)) (q (w 0xce2bc8033043e 0x1224019809904d5 0x1fa41268971098e 0x31e44718433054e) (w 0x256c27c88110226 0x8a42138d031266 0x1b3c10689708067 0x2541eb8579043e)))) (q (q (q (w 0xcc264808f0912 0x44c63c88e30452 0x109c6818933111a 0xce4ad84f91022) (w 0x1224047c09302c5 0x13e401988fb084e 0x9c08d40958992 0x308c5448261045e)) (q (w 0x1c421987610de6 0xf54710409985fe 0x26204dc97112b6 0x1e7404d40998eba) (w 0x177c4b882f10132 0xa9c2b480950b9e 0x238c01988fb1236 0x256c27c881118f2))) (q (q (w 0x7442138d031266 0xcc47d84f91022 0x177c0b48022812b 0x26e04a845d08b2) (w 0x20440f1808f0fd1 0x23e01988fb09f2 0x1222089cdd903a1 0xcc47d8113011e)) (q (w 0x117421384f91022 0x1464085869e811f 0x30944be877111c6 0x2f2208dc433111a) (w 0x1fa4321802b03ba 0x25dc0b1810103c6 0x44c04785e70372 0x13e4408888d08ba))))))) (q (q (q (q (q (q (w 0xcc04d809511f6 0x8c2ff828c8057 0x12b2019c45902f6 0x30a020c8110082) (w 0x102022c0c7008a 0x109c681893309f2 0x109c01940418056 0x7f42a5403388ba)) (q (w 0x89c4ed84570a32 0xdc4613871d0386 0x25e40238a8b0c5e 0x2dd44d482e1160a) (w 0x215402280a31862 0x7144c586f50fd2 0x1b4401f88fb03ae 0x6c0b188350d9a))) (q (q (w 0x35c07985551c52 0x1c448d888d12ca 0x136c08388110232 0x24cc23685e70372) (w 0xcc22e80c912e2 0x238c24582a709f2 0x340c01580410c9e 0x473f403f884e)) (q (w 0x2b3415f8c270df6 0xa5c4bc871d0172 0x30c44c586bb0e8e 0x215437886f707b2) (w 0x12ec0e580d311f6 0x24c3f481e305e6 0x22344b2856908da 0x117406489711236)))) (q (q (q (w 0x122c153803300e2 0x10432788e30232 0x340c49984f91022 0x21c015857903f2) (w 0x6213803f0912 0x18ba012c1930049 0x102436882e10dea 0x35c195832d1c52)) (q (w 0x71442a89a909b6 0x40b1883511f6 0xa9c0198933111a 0x238c24584f91022) (w 0x7e40208d030c9e 0x109c015803f0af2 0x20d42b680d08003 0x1fa40f181d711f6))) (q (q (w 0x1040008dd90902 0x627c845d1022 0x328a015c5550651 0x4cc00d403381da) (w 0xca01fcd4702ce 0x11c06240338252 0x21e00188128083 0x6a047c0790511)) (q (w 0x49c00d409581da 0x85c531409b825a 0x4440f740b982f6 0xa7c0e140c387a6) (w 0x23a068c4f10193 0x2fb401f408f86ca 0x5cc718891c807f 0x34e0df81c302e2))))) (q (q (q (q (w 0xf5431084b30f21 0xe8a089c5f30b3a 0x4a64a1812789be 0x2d2096c19b04e9) (w 0x1dc5e740b5811a 0x5941b28a068267 0xe940d8832e82cf 0x5400c801a8337)) (q (w 0x31e4472400f801e 0x3834007401592ba 0x4627980108033 0x13cc55681ff0031) (w 0x2440a182bc8033 0x8442ba41bf8422 0x1fc1c041cb8bd2 0xb9c22b407980f2))) (q (q (w 0x74614e85ca80ff 0x1fea0f7cca9001d 0x166a0fec1e7005e 0x29c28841ff84ca) (w 0x11602280c50126 0x3a053c22515b5 0x4c00d420d8156 0x6fa006c017001a)) (q (w 0x56c20440138bd2 0xaf423f84ce802f 0x6fe04880c70752 0x31e0488143018d) (w 0x90403b81411801 0x120c2f74211887a 0x8be2f38c388453 0xa5c12d81f90dd9)))) (q (q (q (w 0x198a126c22505a6 0x17a4526425b8cfa 0xba10dc3b10436 0x20c403426b858e) (w 0x1ec0f7427591e2 0x1f41bb4137826e 0x5a4021407780ee 0x18fc1ca407d868e)) (q (w 0x416049810483df 0x59a144c0f91789 0x83406241678d12 0x2040e0820d9952) (w 0x341b28272853b 0xa9e262800e8543 0x8360e08ca9041a 0x52215ec3650811))) (q (q (w 0x34a163c5f705ca 0x34045809107d2 0x12e414e87e88597 0x3234067429d8956) (w 0xb3e38a8e3a819f 0x321a067c0cf0069 0x5ec2ba42e78412 0xbf62a383e285f7)) (q (w 0x7b2030c0611275 0xecc0094301878a 0x6c01b81be8027 0x694099817100ee) (w 0x50c1d982871b26 0x3a0d2c00d0122 0x2fba181c4c30992 0x1a1c00c43078bc6)))))) (q (q (q (q (q (w 0x19dc58082028613 0x20440f187e90202 0x3a101c0cf1286 0x21604286811a02) (w 0xb9e0a684df05cd 0x80a082c0810209 0x2ab4007420385ce 0x2f634380bd0456)) (q (w 0xaea115c20302c5 0xaee27b80bd060e 0x14c429b82cf1a05 0xb8415787e8859f) (w 0x1cb43cd83f91936 0xf14180829f0be6 0x238c278895b06c2 0x392409a8d070c9a))) (q (q (w 0x13dc1c480cb0ca2 0x20d415d82cf12e2 0x250c11582030197 0x33e5a084ad019e) (w 0x257a09ac1dd1b1d 0x31940354203845a 0x204406788fb1286 0x102460289a88457)) (q (w 0x7d45a280a3046e 0x21540f287e90562 0x23ec1d58971039e 0xa0c71d800d019e) (w 0x8440889430ca2 0x250c03580cf0456 0x6745c3422b9022 0xf84207419d82b2)))) (q (q (q (w 0xa7e0e788548507 0xeac71381590506 0xa0e067800d11f6 0xabe0788c630035) (w 0x179c4d48b2d01a5 0x240a08667180a 0x341d58a65055e 0xa0c01088fb053e)) (q (w 0x2671d8943019e 0x1ca141c0211361 0x12b4408822b0012 0x8ae2528ea08013) (w 0xa7e028802911c5 0xaee298853705a9 0x23ec167c29f0959 0x2600480cf05ab))) (q (q (w 0x42401c808f0129 0x240a684df0412 0xa0c71d408f91f6 0x33e10384ac812b) (w 0x1f02084c3f30505 0x79c47d420796fa 0xb9e0f487e88507 0x3411b80bb0315)) (q (w 0x62e00682968177 0x28ca11bc00d1351 0x341cf4297801a 0xc1e00685d08603) (w 0xfb2189c00d09a5 0x345774315801a 0xc7e00685ec862f 0x2ad2190c00d0ca5))))) (q (q (q (q (w 0x3465f4323801a 0xcae00686ae8653 0x1b12196c00d0d6d 0x341eb4331801a) (w 0xd2600683e6867b 0x389a1a5c00d0d9d 0x346d4434d801a 0xd56006869e86a3)) (q (w 0x364a1acc00d0769 0x34727435d801a 0xd8e006836886bf 0x9721b2c00d07d1) (w 0x340da425d801a 0xd9e0068396836b 0x1bf209cc00d0271 0x341874369801a))) (q (q (w 0x53e006814e861f 0x1baa139c00d04e5 0x3428e436b801a 0x3f600680fc86db) (w 0xbb2140c00d0501 0x3463442ed801a 0x34e00680d286df 0x2f2006c00d0499)) (q (w 0x52205ec4f30576 0x16bc2f9822d143e 0x13c417e84d48293 0x13bc064424d8262) (w 0x17cc0cf83bb049a 0x16bc098864d12b6 0x240a6820912e2 0x2c1c4a18dd309be)))) (q (q (q (w 0x395c16340c99c76 0x3245a04131932e 0x250a047c835011e 0x23e047883503c2) (w 0x32600480cf11f5 0x23c32180cb12ed 0x23c0648b410012 0x36a047c4ad012a)) (q (w 0x5841368317006e 0x2040fb83690826 0xd4047403782ca 0x192406589788193) (w 0x250c04784ad0012 0x8dc206408f8192 0x1bc17981488193 0x24646808e8197))) (q (q (w 0x12f4605891c8013 0xc04222818a811f 0x5140df40cf826a 0x4d406783010286) (w 0x6cc15b40db8116 0xb2c06383a9099e 0x322063cd110286 0xb8a064c2970276)) (q (w 0x2e6a09dc269049e 0xb3c4a1419f853e 0x2804053830a8367 0x250a053c4330be6) (w 0x39414f895b1c16 0x145a0dfc0091266 0x7de29085070a16 0x25c44bb81bf11f5)))))))) (q (q (q (q (q (q (q (w 0x46c0b141bf92f2 0x2ebc3c382990eca 0x24cc4b28999091a 0x32d2104c8110012) (w 0x3744078842b042e 0x3c63958077027e 0x4e078801306a9 0x1fc3df82090fd1)) (q (w 0x21540df85f313a2 0x100429587070a5a 0x3944ad89711022 0x25e4004893312ee) (w 0x58a03fc91b12ca 0x1f0c3ae82f50026 0x238c28c843300fe 0x21540df836104ce))) (q (q (w 0x25c440884010a5a 0x24cc4bb80e512b6 0x1bc2009c9790012 0xa6429e83551502) (w 0x1e7408983d502c6 0xbc471280990fd2 0x1464219891b00e2 0xd8413388e30a56)) (q (w 0x2044200852d10aa 0x24cc4bb80e512b6 0x25c40df80130012 0x8d2009c94f12f2) (w 0x28043a3879b1af2 0x4c2c084b30f0e 0x256c1b084330be6 0x25c44bc897701ca)))) (q (q (q (w 0x4e32280091266 0x256c00985290801 0x25e44b8897701ca 0xd0a009c0091266) (w 0xb9408c83d1044e 0x4e321801280ff 0x25dc4d5829f00e5 0x190c40888fb0026)) (q (w 0x26600083f680e7 0x39640881e700e5 0xd341178a491c81 0x240ec805f106a) (w 0x19f4442836518ce 0x204425681cd10aa 0x250c009807311c6 0x4e009864b01ca))) (q (q (w 0x1ce22c84c11ca9 0x25625680950025 0x386a072c2d51285 0x1edc318863918e6) (w 0xe746f1828081e3 0x4fe02c820c8227 0x2540dfc1e71285 0x17c47142099022)) (q (w 0x89e0b18094842f 0x2f1c6ee8a250f81 0x89c080868700e6 0x82404a801312ee) (w 0x292404240138c86 0x56418b840c80e7 0x21633f89e507ca 0x192c4718a5d1881))))) (q (q (q (q (w 0xdda04ac0091266 0x8ec120818b02f2 0x5ec05c858914aa 0x375c131816082f3) (w 0x5ec05c81790b12 0x25e404288548413 0x5e2113c5210a46 0x330c0fc87651c5e)) (q (w 0x38ec4e7870d064a 0x25c44bc8e0b12b6 0x5e60048933085e 0x136c41a82a91cb5) (w 0xc6c04081930fd2 0x375c0e5877502c2 0x4c0bd80b9139e 0x24cc705895b12ee))) (q (q (w 0x8be71d80d70012 0x25e44bb822702f2 0x5e64b880091266 0x15dc13d841f18ad) (w 0x19140fc894f02f6 0xd04112822f064a 0x1d8c39086b30e8a 0x12dc0bc84e90ece)) (q (w 0x382c4ad8977044e 0x25c4004893312f2 0x238c11f8aca82f3 0x382c4ad801302f2) (w 0x25c4004893312f2 0x89e3ee816082f3 0x3e41d5808101ea 0x74c47188350fd2)))) (q (q (q (w 0x5e442a886d0392 0x24cc4bb801312f2 0x2141c341798012 0x90400d422f9356) (w 0x5ec104858901da 0x13fc0b742098172 0x1b5c35186a9031a 0x5e20b7c2850e06)) (q (w 0x28ba0bcc977045e 0x5e20c6c49d0942 0x5e600988fb000a 0x282462e8053021d) (w 0x5ba087c98b133e 0x330c3af86ab079a 0x80408787750636 0x43e098852103f6))) (q (q (w 0x43c19289cf0e19 0xc920b7c521086a 0x1c8435980e1021e 0x14840b784e90ece) (w 0x375c1228b78821f 0xeac07a81f506ba 0xc6c3f48193106a 0x1cfc3ba879b0356)) (q (w 0x5be06b85af0de2 0x256c009842f1d56 0x25dc0d4810f14ba 0x246c4b280091266) (w 0x375c158883483f7 0xc6c0c687e90326 0x1dd40b783bb0356 0x1aac37c87450f3e)))))) (q (q (q (q (q (w 0x13a43b387631316 0x256c2d7801303f6 0x43c290866b14ba 0x24cc4bb85510352) (w 0x38ec48d89650012 0x29744ad8d8312e2 0x5e4004893311f6 0x27e705809e821f)) (q (w 0x238c325816f92f2 0x25c40048933021e 0x256c4368e18821f 0x20d44d589791c16) (w 0x23ec08788550392 0x25c400489771266 0x21540b38c7e821f 0x5e600988fb0542))) (q (q (w 0x16d4318860306b1 0x38ec0d4c25d0bba 0x24499898f12b6 0x7ee0e987e88393) (w 0x4c0e4835f11c5 0x72600489330a42 0x5e40e4809512f1 0x23ec4bb810f0042)) (q (w 0xe9c4c340958c86 0x5c453284db0342 0x7261fd8a96821f 0x21442a8121150d) (w 0x56418b408592ee 0x8a117c40d0822 0x18340e181bb0a06 0x8e18b865f05ba)))) (q (q (q (w 0xb4425384a30385 0x82411780230812 0x5ec0e58237031a 0x6ee0ad84148047) (w 0x20405884b102c1 0x21540118e3a8397 0x25e4705895b0242 0x25dc499808512e2)) (q (w 0x2400985510216 0x8be03c81608413 0x382c4ad82091c31 0x24cc042897912e2) (w 0xdc0fd40858012 0x84150816710aa 0x42c47d8977010a 0xde0098005012a))) (q (q (w 0x58403c8081021d 0x4c287883501f2 0xde3218036810b 0x179c0c5837d0f81) (w 0x162413c8667180a 0x3a8c12483170882 0x6344bb80b1141e 0x100c20386648163)) (q (w 0x25dc1ad85510162 0x24cc4bc8e0b12b6 0xffc19440b192e2 0x77c3f480b107c2) (w 0x215401b810b106a 0x2541ad88e30242 0x24cc4bb801311f6 0x3a443d640b18012))))) (q (q (q (q (w 0x1a5c33387370b9e 0x17a404e401d803a 0x74087c6670bce 0x246c3f48645129e) (w 0x69c01b8123023a 0x4c499809501f2 0x25dc00488fb0756 0x636507835c82cf)) (q (w 0x1be40bb86e504c1 0xc6c3bf87770e42 0x1fa40b3806f05e6 0x48c08e89651236) (w 0x68c0b580370b5e 0x2541ad88e301f2 0x23ec1d580131266 0x283a0b5c9770012))) (q (q (w 0x5ac05d835d07c2 0x42c2a880b101f2 0xd6c471812110aa 0x4c47d8933012a) (w 0x25e44b8800912ee 0x57c0ae84d68163 0x138a058c0130162 0x38ec33f885f0e5e)) (q (w 0x215408580b102d7 0x2541ad88e30242 0x24cc4bb801311f6 0x283c18b40b18012) (w 0x8da0bbc319173a 0x1920bbc17703d6 0x162c2198ced083e 0x6a4078895b09b2)))) (q (q (q (w 0x57c0ae803b0bba 0x1fa418c817700b6 0x4c4bc852103be 0x123c41a85511266) (w 0xd62032c00912ee 0x1941ce8de31866 0x215408580b10042 0x23ec1ad88e30242)) (q (w 0x24cc4bb80950026 0x8da032c6430012 0x1bd421240b18392 0xc943868713133e) (w 0x9bc034820101c6 0x148428685090e9e 0x10c450a866e81c7 0x299404740f18bea))) (q (q (w 0x42c1d580f902ce 0x48442a897700ca 0x23ec0048933012a 0x3c4071415d8026) (w 0x57441a85210b5e 0x24cc04a89651236 0x223a071c0370012 0x35c33981610676)) (q (w 0x267c029802d064a 0x1dd439086f90d66 0x4c407186c10efe 0x19408589650a42) (w 0x25408e80370b5e 0xde00980091266 0x215401b816b12f1 0x42c47d89330242))))))) (q (q (q (w 0x244bb8971012a 0x25c40b78932806f 0x192c078c00901c7 0xde321803711c6) (w 0x21540aec2730959 0x57e00489330242 0x190c47d832312ed 0xdc0af88e302cf)) (q (w 0xde47d809500ca 0x1e7c1e681d10725 0x19627287630d56 0x148401b8965032e) (w 0x1409885af096e 0x23ec1ad88e312e2 0x25e400489330026 0x2449982b50636))) (w 0x4ac97912e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1031448024290271352),(1,16979533911),(2,833250051756654632),(3,49183545350829789199283866218092707848),(4,14429388853),(5,76170222711481077169332276),(6,49185310210178036726575789556455833641),(7,14631420108),(8,140752589611167),(9,10201530421),(10,76170812957718852141391897),(11,7121298999747529547816),(12,140753663434967),(13,9798992004),(14,344396994879730952509075886537533588381702),(15,1033125766064871907334),(16,1157564208629350464),(17,190088477602653440393351794007139961324113747218726952),(18,314319406581570298937352156050340425437263245955211270),(20,139103321989303),(21,869295894159401012),(22,51509734987502575441508606129801043986),(23,12281454644),(24,76470424844374500784930881),(25,972883634666283155),(26,85769960824897),(27,540485285893865525),(28,1769605),(29,9335079406134445023319),(31,972878686863958152),(32,7674638251220450525319),(33,8560081975006121230376),(34,594277112988789783760586473607),(37,15385039450175134900229),(38,1139528365683712054),(39,138548733771828),(40,139103321989175),(41,1720444882952609847),(42,9372085527150213128245),(43,999917878961823879),(44,657605269384003624),(46,500914421684389411279827512961182669799440),(47,1139536065151549495),(48,1139537160098857056),(49,1657456611449176161),(50,95044010363630346573317873657671009777487678917541910),(53,85769960824857),(54,1148535560240545856),(57,9408924968812025208989),(59,1080944184649654312),(60,689131016530862120),(62,72846230033291969760231464),(63,38387564128768541961035801),(64,84122371432488),(65,12953264180),(66,32071357755388439164375331350700793896),(67,684615321202122776),(68,125906430500916),(71,3732357079460383908115780153254008),(74,5152326306463775760406718599045142),(75,1927609367239819324),(76,1031448023484498040),(77,87421443301508),(79,6752080354108653707351),(80,140204712665140),(82,115457101804704690242060335),(83,1022594089789506730268472172631),(86,68009715093584563504480391),(88,58337718285895367503544465),(89,262472305979671135590703185948),(90,7121222422059109458053),(91,139104059891764),(92,127008962027560),(93,7121240437007643230353),(94,1139543212245655767),(96,1139528363938881564),(97,572017629506822169),(99,104913571637688780947311013964560801939054823047444078239171387432),(100,77378373745326614755123240),(101,38387564200849226280017937),(102,83570937569309),(103,5131875529157981062006343208075304),(104,69521425955105634350522518),(105,549702807765536656959577555064),(106,13909417050858997686327),(109,42041703699648039075608941899547713576),(111,105563586232345),(112,1396163716931985415),(113,9372026971015047217249),(114,65977140641845),(115,869298640253255708),(116,999886538988003475),(117,7181353014),(119,1153045214162247825),(120,9372026953968388939829),(121,10000425012),(122,846763051877277829),(123,138546787024920),(125,77077212070959999209316404),(126,62871669760841433184608308),(127,10268876852),(128,86871620124737),(129,21103644608692608973194863281422131204),(130,8892253967773546455080),(131,10000310324),(132,1139543212245393528),(134,1396149973036507155),(135,9335083928975458803844),(137,9408979020799418802296),(138,572010482681241625),(139,15237582609869884022809),(141,6937009983882979716213103311642649),(143,3657491011390510614090507466335347077437161480),(146,129757741097012),(147,123153423269975),(148,15033172055),(149,1013396238090027144),(150,72846303856302561189494824),(152,4685981954810124296233),(153,6493970066010503438376),(154,6457076577863084343336),(155,42374030966153729232641629577207128116),(156,67102504229048926839382158),(157,574473698252265859756737200168),(158,1148550411231813822),(159,596752991259494050646614540328),(161,97318390079528),(162,95118829854760),(163,95118829191208),(164,314470925933356861686376898568),(165,38387564205356125113475113),(167,8892344059559383654452),(168,10201571352),(170,139104396026049),(171,139104395993241),(172,106114751782952),(173,106114751537192),(174,8892199939421827432501),(177,85772108496961),(178,132504104607784),(179,8892159406472807579701),(180,132506789388328),(182,139647976980504),(188,76473449961754109197852712),(189,128108608659496),(191,1139528366354800704),(192,1491011),(193,1031427681042202664),(194,981886983952621719),(197,12483674284),(198,2832539043191437916803300585785696460108603528),(202,138552894521446),(204,9372022455321329352886),(205,1139516819603095592),(206,9445602263833748299816),(207,123708011118693),(210,626470203692499852028565135400),(213,911223011752752159998190362641),(214,9371981935014545596510),(215,7047503000308706107540),(216,106115287646248),(217,106110925930549),(218,132503634845841),(220,138554573168781),(221,7121240415563139055645),(223,123153355907097),(224,132503030603816),(229,326708294360382072595574144560967227211816),(232,13577312602188096708653),(238,97318524297256),(245,139104395731117),(246,1860056472676524094),(247,16912424984),(248,5829743150421431033881),(249,1400689310483095607),(250,6936691930376937980017),(251,95044101707485402346195476700676889720374774366306345),(253,79172891058207),(254,684600474036781108),(255,8449572640197643239464),(257,9371981886631671308327),(258,15302574166),(259,596752992919786592820219969656),(261,1139534415145738326),(262,72845824128356207287140392),(263,90718635196456),(264,8523364123394603802664),(265,101717107744808),(266,257522660963008507887502041096),(267,9335079445721494503544),(268,101717106917416),(269,76473007492139706985095220),(270,125905155432500),(271,774709854475821097),(272,1026915284114505769),(273,38387859393784905019613209),(275,55617339899736035708403832),(276,1135039063399112893),(277,1004416528169443464),(279,55616233081580814923636776),(280,1085494519158644788),(281,10847144907794660253702),(282,12101573075742046683204),(283,106115691282591),(284,13577348635934931648609),(285,127005338427432),(286,100616522227752),(289,972883081621405748),(291,1134992876326625305),(293,1035927981531652137),(296,864792845494951977),(297,819740898450915353),(298,4685981958109129007126),(300,12101573063096387575833),(301,1148557008301170740),(302,1139543212245393585),(303,76170222711448091618607144),(306,101715093651496),(307,4685936913316963606553),(308,8560118009300832780328),(309,96720817640513391863250985),(310,6789194543930004275240),(311,14647106643980540108804),(312,12987079838376689066064),(314,1026875694917255192),(315,864792845495762985),(318,131957033582633),(319,8892312543159427145848),(321,105561170124825),(324,923341288241307793),(325,123709487816756),(326,1044961020785098792),(328,38387859353261304466300969),(329,8191210155471250104462),(330,12101609091893540757529),(333,1085493417432350760),(334,4888600504397775294408518267445288),(335,139103321989240),(337,936843839980740648),(338,77378373754336014173110312),(339,1085487370991141009),(342,62871669594184056575164548),(343,1080989815187587206),(345,131955824771184),(346,1589840493960421398),(348,1031432078418485396),(349,125909182701783),(350,7121298999746992742440),(352,572008833883758614),(353,1080932088410931287),(354,1085495068914720932),(356,1026906483658858521),(357,631416521285304315171988152440),(358,103365100068916),(363,1860056472676524119),(365,1139543212379906212),(367,15034138720),(369,8560118009300698333224),(371,79172891058241),(372,8892267487368790024334),(374,631422265490737414931649462324),(380,106115288719412),(381,1062976521021718568),(383,12101528030948404568089),(385,123709689569425),(386,123708212748441),(387,103915527053364),(388,139104395993303),(390,17114595424),(391,9408924951217557684383),(393,65591494578022825948487814),(394,106115557081140),(397,12987079847173117673559),(398,1661888742619406423),(399,139100905914420),(400,101166747983924),(403,103916265316404),(405,77077913128300693647663156),(406,109411407282228),(407,103366442385460),(408,9408979020803646677044),(409,101166076821556),(410,103365100077108),(411,846777896022474804),(414,106115691372716),(419,125905154768936),(420,105015642783903),(421,1085491218207924276),(423,855785096552194183),(424,9334836222200867168404),(425,106115154288692),(427,101717107744820),(428,139104395731118),(430,9334836215053907296401),(432,15435964521),(433,1031430430359216180),(434,140200551743647),(435,8892199935573537038484),(437,77075441183528923159470132),(438,8449478081103512387636),(439,9445881516149313994911),(443,131951194325124),(449,1720444884026351671),(454,544992185599582233),(461,103916399468596),(462,140204713058509),(464,123155906756673),(466,139101174472756),(468,932341889620869256),(470,103915459944500),(472,139100905775156),(475,76169410960151399978074165),(479,10920936392636995239961),(480,71939646448099337735315495),(485,144295676237479092629783422816950273032236),(494,1139537163924217958),(504,711638568166678583),(510,309519165997544756919495245870),(512,572019281996005463),(514,118757524578437),(523,14429659188),(524,4685981958108659130390),(530,63476640706440619343634452076992585736),(534,125358017388676),(540,12618536782715201241110),(545,1085491219751608513),(551,138552894521398),(552,1139536064412590180),(559,38387564200831634093973529),(564,15301812311),(569,138549069291550),(573,129661279064764051601522700),(578,125356943319092),(583,139104395731101),(584,1134989028707237940),(585,314470926191660845255535288400),(598,16912416821),(606,6789117975588439728263),(607,8449347462419258081413),(624,42207877481547381159018756632776679560),(630,1135033558257049705),(638,1022615248536987143355796742169),(659,138553968279676),(665,1026874044844417049),(681,38387564029692099474825238),(682,10537312308),(686,262473514794756239832709087236),(694,106115556941876),(705,4685968447862754230310),(706,140204644991062),(716,9298122889585092427897),(717,8449572657244570042420),(719,963856088674517057),(720,131956697137257),(721,125351909728297),(742,125908578181253),(747,89464975227449398050234376),(748,101166680801332),(749,13429788191944442740780),(752,1085495068914458676),(759,1135039063399170237),(766,14496800820),(770,968361341596360756),(772,72241841050086835198615702),(777,131957436235919),(785,1139516820879081524),(787,1148557009375043636),(791,10920940892388331913241),(793,13154623540),(812,81922609283100),(817,140754468184116),(827,123709488234655),(834,869281050081263668),(844,11437553313091718209561),(845,140754468479028),(848,15100747828),(849,1823994134176776196),(854,31435871731111196889497625),(856,1751958533056086060),(862,1769972931565568044),(873,123159731503158),(874,3547417),(876,9408979013652458971188),(878,139100570230836),(879,1139538264442904628),(881,127558717841460),(883,103366442246196),(884,86871888560193),(887,3350823),(890,3481897),(892,3547433),(896,14362320982),(897,1819512527466643500),(910,1540300897656692758),(912,3547447),(917,100615985537171),(921,3547457),(930,3481929),(931,3514697),(935,14610298737421724516418),(942,3449161),(944,3449175),(946,3514711),(957,3514721),(975,3481969),(981,3449209),(982,508966136084504593),(992,119860593524856),(1010,1860056472676524126),(1058,140202833830042),(1073,12101951383609444933640),(1078,69824827285535),(1080,9335133490564545355924),(1082,4685909891719199383574),(1088,15100747924),(1091,140752589619407),(1157,138553766936697),(1159,16913301625),(1166,80273342496888),(1170,1212485),(1195,7010605008561659625614),(1221,3383639),(1224,3383607),(1225,154485544902678),(1231,3383679),(1244,1157494381789249600),(1255,227055460081686),(1258,1153060609002873020),(1268,12101573076292473487368),(1280,3383655),(1285,125354527137816),(1286,1396185707835744294),(1289,12618586375094706823190),(1291,572008834085085222),(1293,9298240004618901356740),(1296,3837346153530684653636),(1300,628940642424331266672783704206),(1301,2810167),(1316,140202430685341),(1319,67404108413587084887031944),(1320,5645361291824506896504),(1323,257506036793989630105254789128),(1324,864776896872185881),(1325,105563586043929),(1330,103364764606611),(1332,125908578107525),(1335,716158662482231443),(1339,72543814246061062355009672),(1341,986391683158745236),(1342,7010478906672111837326),(1349,10920981424784978264089),(1352,7674638264415529607304),(1363,108203546837467972772487209),(1368,12101532530699741241369),(1375,855787295844065437),(1382,12101573076290526978065),(1394,8191183131675536384150),(1408,120410952949917),(1417,139653278580857),(1418,125356540370998),(1420,118210385412150),(1422,118207969411100),(1427,125358687854678),(1428,14429388902),(1430,1004420928095117432),(1436,125358754791478),(1438,118210385723456),(1440,14429438072),(1441,1153027620096835647),(1442,968361341193584760),(1443,15301845112),(1452,140204713058533),(1454,72846488539946319787450513),(1459,12101532530699875459097),(1466,7674561686727914750087),(1476,176480139853886),(1477,8053768246),(1478,10921224649951181832200),(1481,227053312335894),(1482,8456699990),(1486,9445818439365111021713),(1488,4685909874125201203225),(1496,1080987069898653895),(1499,4685981958661636341798),(1505,139653278580861),(1506,923341288241266833),(1515,1396151622303997977),(1517,1477290084553752584),(1520,936845489248256133),(1521,981899631557910648),(1524,11806425149670295044137),(1528,125354929758238),(1535,972878684850651271),(1536,59847953106111429574983815),(1541,6789108968389319204997),(1546,15101255828),(1554,1540278906014588953),(1555,4685981958660562739208),(1561,9445881516150320652447),(1562,9445881505701805940886),(1567,25233924209),(1568,17113743462),(1570,15100780697),(1571,1153054010859307153),(1573,10330568524683177787400),(1577,2576128490155799620174094440783916),(1593,14497226957),(1594,1139543212447015076),(1596,463918594066292761),(1600,14093884482798926438455),(1610,139104396026081),(1614,111225344864159681416273961),(1616,1720444884026400823),(1620,8892253978219175354504),(1622,17046683749),(1627,131956831363177),(1636,1013411081496985736),(1637,79172890468361),(1638,16913301628),(1647,119688342123810798424244268),(1654,227056064118871),(1655,125359358943328),(1657,1540300897387995167),(1658,15302656096),(1665,15101255876),(1666,500916249433740747871160036878566971506754),(1667,999917878961578119),(1673,170437120548886),(1678,262470492037476332790507159556),(1679,15302066200),(1681,4464607518978239553577),(1693,13577312605488242360365),(1697,14647106646730057334788),(1698,1157564208629153856),(1717,111225344855152482161532969),(1721,9298240007364928577684),(1727,38387195238940657437827113),(1729,15503179896),(1747,9298172442926566744188),(1752,15237582615368918556697),(1763,1157557610485874752),(1768,824246153117728888),(1771,716156463525953656),(1772,1013429776952729720),(1774,1013432525396369528),(1777,1148540514217484408),(1779,752181411314696312),(1782,628940642424331268322051145870),(1786,117657945931873),(1787,1139514613868953628),(1789,1477295590098141252),(1791,1148541615004549240),(1797,572019281996030039),(1799,986375740105851020),(1808,12281954424),(1810,38387564200843729392771080),(1812,10330568524684251570196),(1823,8892267488468435869832),(1829,111225861422538290866479152),(1833,131956697145456),(1834,9445746390018349588600),(1840,1153045214363582623),(1850,14496800915),(1859,936828446616649777),(1861,9445818439365111021743),(1863,25233924137),(1869,103364630290565),(1870,8191286718314182787217),(1871,8301967182756440096913),(1876,85769960562713),(1877,1860056471602651158),(1883,15495837029652341907482)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742549 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2520afc65b03ed 0x743f440958c86 0x4c322891b01ea 0x253a00ec03706fe) (w 0x69c07ac645021e 0x48c4bb801d01f2 0x65c41a8095023a 0xdc1bf800512e2)) (q (w 0x4c47d835b11c6 0x632087c0091266 0x43c05d80b100ea 0x3e4532801d06ee) (w 0xdc1bf8197106a 0x25c42a8886d10aa 0x474085800512f2 0xd6c47180950246))) (q (q (w 0x24499801311f6 0x1a421240bb92ee 0x744381802d0d46 0x1be44cf879f00a6) (w 0x1dfc3ba87790e42 0x16bc25b85210636 0xb6091811d0262 0x196c0af85f50925)) (q (w 0xb405d8385071e 0x25c425b85af012a 0x25e401b89651236 0x238c00280091266) (w 0x1600988fb06b6 0x7ac1ac82371d15 0x215401b837f0042 0x25e41ad88e310da)))) (q (q (q (w 0x4c47d80091266 0x8dc0694005800a 0x1600284ac80d3 0x8ba04ac0b910e1) (w 0x4c07c8a651bae 0xb642318a768173 0x5841bd818b030a 0x2040ad80170122)) (q (w 0x25405c885503f6 0x20d407c81a70346 0xdfc47d8013032e 0x256c0028551006e) (w 0x2449989711c16 0x3aac499401792f2 0x9bc66f40bb8012 0x1fa41dd804b0cea))) (q (q (w 0x20d40dd81cb0812 0x14c1bf89651236 0x16840e8894f0a42 0x1ddc05d810b0046) (w 0x262c4cf8cf310aa 0x382c4ad80050eea 0x12dc009855111f6 0xc6c3bc879f006e)) (q (w 0x24cc4bc8971002e 0x25405c40238012 0x33cc42a802301f2 0x5c18d87751316) (w 0x1401b837f0026 0x24cc4b88e0b12b6 0x5e25689790012 0xa7413881af0109))))) (q (q (q (q (w 0xe4441a80f914f6 0xeec33987c70ef6 0x23ec0b280130812 0x1484002803706fe) (w 0x25e400b817912ee 0x4b2011c0091266 0x1fa4112895b0102 0x4840e983450872)) (q (w 0x1c843b0802310aa 0xeec33987c90f86 0x4c00b81650812 0x148401b837f11f6) (w 0x14004893312f2 0x840ce8358802f 0x89a010c8fb12ee 0x3e43f48081016a))) (q (q (w 0xf7c19e885503a6 0x841c88835057a 0x5c47180e302ca 0xdc1bf88fb0026) (w 0x19200bc0050012 0x4c42d784b70a42 0xdc00b8965032e 0x864bc80091266)) (q (w 0x48c047801d01e9 0x69c010810b023a 0x65c41a80f914ca 0x2154002803706fe) (w 0x24cc00b801310da 0x764bb89790012 0x7418d802d0569 0x24cc01b89651236)))) (q (q (q (w 0x190c00b89790012 0x21b442a815d12e2 0x24499897911f6 0x3c44714017800a) (w 0x5c4718167002e 0x26e43324005800a 0x25dc01b837f0cd6 0x2afc1874005800a)) (q (w 0x190c002401787ca 0x30040748376800b 0x31453b8495092e 0x20406d81dd0476) (w 0x23a00ec35d0152 0x3e400e825114de 0x42c3f481e1106a 0x21d40f4895b10aa))) (q (q (w 0xce40098e0b03aa 0x24499897712f2 0x154400283f312e2 0xc9400f844a803b) (w 0x10cc676870d0e7e 0x1e2c2d98a20803f 0x10bc50b82330dde 0x7e400f895b0b12)) (q (w 0x10b42b481690086 0x22c25584db083e 0x4d471f819905a6 0x2040c6828f057e) (w 0x1fa40e0835d020a 0xce4290814d03d2 0x474085801d0c2e 0x25dc07c88750246)))))) (q (q (q (q (q (w 0x21b442a81e1106a 0xfcc00489330aa2 0x7e0098979000a 0x29ec03c820d05cd) (w 0x7400f837f14ca 0x21540f0883501f2 0x14004893310da 0xb6a00fc01312f2)) (q (w 0x302c01d8287043e 0xb9c07c816106ba 0x7c6bf825112b6 0x42c42a81e1106a) (w 0xfcc009887510da 0x25e400283391266 0x190c00e800912ee 0x7e5c4826a803b))) (q (q (w 0x2400e80e311c5 0x8e0f080048043 0x81a016c07b14a1 0x383c1db83111952) (w 0x138201bc01301f2 0xfcc01b403b87d6 0x28c4ab4037800a 0x24448e83490316)) (q (w 0xec1ae80370116 0x4bc07c872b005a 0x7540f488550fd2 0x2400e88e30026) (w 0x20d400280210aa2 0x10a4267401d8046 0x2340a283a9007a 0x33a010c1430546)))) (q (q (q (w 0xc40d280f90596 0x4d40c5403b8102 0x70c6eb80210116 0x8607c80810526) (w 0x19e401086470c25 0x8601d83f30d2a 0x4cc05f81b7018d 0xf61b280910286)) (q (w 0x3e46f18093019d 0xee040803b034a 0x21540f480210fd1 0x74011883503aa) (w 0xf40098551000a 0x1fa401d808107e6 0x20d40ea885503d2 0x1544002801d0046))) (q (q (w 0xaac52740218026 0x3e414481a1076e 0xec0108de30126 0x21540f487e90102) (w 0x741f9801303aa 0x8c41a8551000a 0xfbc0548a7c8043 0x1fa4018835d011e)) (q (w 0x9440ea885503d2 0x14010801d07e6 0x4c011883501f2 0x86256801d0c96) (w 0x4c52480810419 0x840118835003a 0x75442a81e90fd2 0x3a4047403b800a))))) (q (q (q (q (w 0x22c01b403d81f2 0x7a43f4801300f6 0x140ea88550226 0x7401188350042) (w 0x378c04981a08043 0x375c48e803d02e2 0x4c07c84bd0042 0x1fa40118835003a)) (q (w 0x9440ea885503d2 0x1600283f30076 0x16002864b0039 0x3764268401d81ca) (w 0x39842b3888718e6 0x20d4010c1c710aa 0x4c002894309f2 0x187423b8d048047))) (q (q (w 0x1e6c2af84ab046a 0x1464294852b0e7e 0x6b41b085f305ae 0x17c02a856912b6) (w 0x13e401186910cae 0xfcc49989711236 0x144a180130012 0x238c00e802392f2)) (q (w 0x250c27c8020806f 0x12b2010c013000a 0x86010803b8cfa 0x250c01b801d106a) (w 0x221c5f14037800a 0x4aa01ece610ace 0x39d42e680791bae 0x2401e869100be)))) (q (q (q (w 0x13e400e83f311c6 0x144a18037060a 0x24cc4bc83f10026 0x37fa00ec00911c6) (w 0xec2b0856708fa 0xdc27c8305003a 0x7600980051286 0x7401bc1570959)) (q (w 0x7600980051286 0x7427c8213007d 0x7600980051286 0x7403c80ed09ad) (w 0x4c002894309f2 0xee00281b2803b 0x8a01fc4330429 0x144a18013188a))) (q (q (w 0x8e01d88fb11c6 0x8c01d802111f5 0x20d2010c0051286 0x250c0098021188a) (w 0xdc0094021800a 0x84011c0051286 0xde2ce803e8043 0x157c255831d1939)) (q (w 0x256c0d685f30a32 0x742d7893300aa 0x4c002894309f2 0x25e401d88fb0012) (w 0xf426a403f92e2 0x250c27c803f0d22 0x215401d8013000a 0xee01d88fb038e))))))) (q (q (q (q (q (q (w 0x33245ff84051239 0x3e427c835b0066 0x389402a895a8067 0xf401686910fd2) (w 0x13e44b889330e56 0xcc47d830512f2 0x4c00289430042 0x25da01ec05b0012)) (q (w 0x14b40d6801f00aa 0x84002801d0792 0x26004893312f2 0x2154097803d0255) (w 0x20d401988fb0012 0x144a180130076 0x8432589710042 0xa7c47d40058046))) (q (q (w 0x21b4472400992ee 0x9c4f4401390ae 0xf744ae401d80ce 0x860608836803f) (w 0x8e21884af0529 0x1a2c01480ef0fad 0x107c566403389e6 0x23d2019cd030066)) (q (w 0x25b44b48ca100a2 0x23b201dc5c901d6 0x267c052403d8416 0xf449a403f8f4e) (w 0x14401488e6807b 0x1d3c6a1844c8087 0x12ac743404b8aba 0x2382029c61d0c3e)))) (q (q (q (w 0x24da02ac0510052 0x1924473406580da 0x16144bd406791aa 0x23fc32488ec80db) (w 0x249c324894680f3 0x206001894480f7 0x2542026c04d11c9 0x20ba014c9390052)) (q (w 0x249a030c95d00c2 0x10c4a3403d807a 0x10e036803d0c92 0x2164a986491251) (w 0x3a72045c2b31261 0x774548408d8a8e 0xee01d893c8127 0x1e204ac0030079))) (q (q (w 0x192441440438086 0x18fc00240a59072 0x1ce2a08072800b 0x2a653d8bc5001d) (w 0x2d61a3816918e9 0x1420b40b9800a 0xd1c13283328177 0x348a05fc00501fe)) (q (w 0x16c414840c78be6 0xb6c1938666819f 0x177402680cf003e 0x20c0bf859b06ae) (w 0x2ec027800303fe 0x2d6449b40d3800a 0x2ec027800301a6 0x1405b40d3800a))))) (q (q (q (q (w 0x35ac2e7859f016f 0x12dc32a87af0f3e 0x5fc00189310b62 0x36c35082de81b7) (w 0x20c00181ff01a6 0x34e00280bb009e 0x2de2ee80b70069 0x20c34986630069)) (q (w 0x1405b866b0aa2 0x2dc5ac8978816f 0xc46f182ca81c7 0x3fc1d88bc5034e) (w 0x1bc3f48035000a 0x215425b82f1006e 0x38c4b880bf03aa 0x2dc4bc864b11c6))) (q (q (w 0x24cc05b89791882 0xc444082de8063 0x34c47d800501fe 0x14041804f0176) (w 0xc40f388128063 0xe34323801e809f 0x34e32684ec816f 0x24d414581d9106d)) (q (w 0x13c4a280311026 0xe6c010404f800a 0x35c0ec818b066a 0x111c2c48c4b0476) (w 0x1d942f88c25085e 0xcfc32a871f03e6 0x7c11881170f4e 0xd1c26f8169071a)))) (q (q (q (w 0x13c08c83c51326 0x7e00280311026 0x13c00f822312e5 0x2da00fc0311026) (w 0xc4409804f09be 0x1e9a00fc01f12f6 0x54747864709fa 0xce40188813009e)) (q (w 0xbc026401f803e 0x13c26f801f016f 0x1244199401f800a 0x59413482e30092) (w 0x140d8834702d2 0x13e25586768093 0x12cc2ed40e39a76 0x75c17b805d1c96))) (q (q (w 0x1af4358870b0f1a 0x76c4a2803f01c6 0x17cc061838310ae 0x1b44b488130ad2) (w 0x1e9c4cf80d3106e 0xac61f87af0f3e 0x25cc49a83470362 0xc400f88fd0092)) (q (w 0x19344ae844f000a 0x155419a4049926a 0x76c41b80e701a7 0x1be41df81f911fa) (w 0x38e0028e8f0f66 0x38c4a28dc70021 0x1c84116869910ae 0x204c0ca8e8f0f66)))))) (q (q (q (q (q (w 0xc40368935003e 0x16b406340118092 0x440ca8973018f 0x113c024893500da) (w 0xd9c2074011926a 0x1faa024c0050ada 0x12401081d7188e 0x251428c80d71b8e)) (q (w 0x36c44e78e29046e 0x1e9c4bd86d50026 0x3a3c11886470f66 0x239408c825f002a) (w 0x23f426f800b05f2 0xc44098011003e 0x76c08f4049800a 0x8c03885ad0636))) (q (q (w 0x3a7c09c804081c7 0x2c46d3853f0156 0x15b453d80a903ea 0x940104041800a) (w 0x1c7407189450082 0x1ea44b4891f0026 0x1ebc3cf877b0f56 0x1c843d3898b01c2)) (q (w 0x35c3d887470046 0x19543d986d51c52 0x239408c825f0b5a 0x1426f800b05f2) (w 0x540d587eb0a4e 0x1ebc37c87470f3e 0x16b432a87b30f62 0x2c17c804912e6)))) (q (q (q (w 0x204c00884df04be 0x1400f88fd0062 0x35432688088017 0x200c32488150ffa) (w 0x66c4078c3f0006 0xc400583470172 0x19443fd4011800a 0xc440180110027)) (q (w 0x2a008c00b0006 0x20aa00ac005016a 0x7e00286930cc6 0x20cc32680d5105d) (w 0x7640f3801f0516 0x141f986490caa 0x8e3268cb68043 0x251c14581d90149))) (q (q (w 0x1924001802103ce 0x4400580b90046 0x198c52d4041800a 0x66c00285510d26) (w 0x1260028649068e 0x141a3819b11dd 0x210c027805c8163 0x2b340618383007e)) (q (w 0x2cf447c841f0be6 0xec05880511a06 0x267c32480030092 0x1e7c3d887470f4e) (w 0x2e401186550f5e 0x8e02080110016 0x104011819b00f1 0x141a3800b0006))))) (q (q (q (q (w 0xee00281fc8047 0xec46b828b04a5 0x66c467403b800a 0xc401186510076) (w 0x1400883470016 0xfe00285fc8047 0x156c0ee80af0189 0x29940fa803f00ee)) (q (w 0x15541d8866306ba 0x7640f180c10fbe 0x249c00280031262 0x1c845eb884903ce) (w 0xc4988c3f0f66 0x1b740ed88288083 0x1040bf80950362 0x440058003002a))) (q (q (w 0x5fa008c0050046 0x440268623005e 0x1400583470046 0x5600280d28023) (w 0x60420c81030fc9 0x50404640238672 0x155430282af0152 0x140174041800a)) (q (w 0x13e1d289d48093 0x33c3fe805d8d12 0x192440a864d1012 0x2a9c4044079800a) (w 0x1e9c5008649102a 0x16c403c880f0caa 0x4400580130c9a 0x1b7452c40138062)))) (q (q (q (w 0x174002833904ee 0x4a02ec00503ce 0x17458c407983ce 0x4c018815500f2) (w 0x8a02ec00b0022 0x27a400e823908ee 0x7e400a88330be6 0x1be43d38071077e)) (q (w 0x79c6fb87b10e8e 0x1e7c03181db0f66 0x142d886550f5e 0x27a420f8632802b) (w 0x19340028959105e 0x1d1c03881db002a 0x562d886550f62 0x5400ec6510075))) (q (q (w 0x18cc43188e08047 0x2c7201dc00506a6 0x8c58c803b03b6 0x1ec43a38071002a) (w 0x29200ac5b10caa 0x27a420f863303b6 0xc402e80150116 0x1d1c038800b0006)) (q (w 0x16c400986550f62 0x20aa00ac0050022 0xfcc0ec82770dba 0x13a011c0050672) (w 0x1401188ef1a8a 0xbe41b1840a8077 0x3514027c25d074a 0xec46b804911de)))))))) (q (q (q (q (q (q (q (w 0x4c00a8031017a 0xee002800b0022 0x193441981ed00c1 0xf140ec80230516) (w 0x142d886550f4e 0x43430c80068047 0x4441e980c302a6 0x9643f080411096)) (q (w 0x25041ff841f0356 0xec43318633003e 0x19240c3828b0dba 0x1be436a872100e2) (w 0x1e7c3d887470f66 0x142d886550f5e 0x2ac430d8052800f 0x17cc2eb88430146))) (q (q (w 0xaec1218d07083e 0x340c59e81c50fb2 0x23bc41181ab09e6 0x1ecc37c807111f2) (w 0x1ebc3cf87b10e8e 0x1400385b10caa 0x31c326893a800f 0x8c00380511282)) (q (w 0x44009800b0062 0x2c62003c03b002a 0xcc02a401d803a 0xc4003801d0da6) (w 0x195400a87b10e8e 0x2c00885b10026 0x80c03340078076 0xbc4328864d1516)))) (q (q (q (w 0xec003808b0086 0x19543d986f9002a 0xc32485b10026 0x1b72003c0110016) (w 0x76c414848f04ee 0x1400188030672 0x5fc344804e8027 0x44009804d03ce)) (q (w 0x1c00580031006 0x1372009c0050062 0x76c20f88290aaa 0x154427d807113d2) (w 0x16b432a87b10e8e 0x200c00880131262 0xc40058003000e 0x79c0bf4013800a))) (q (q (w 0x20a200ac0031006 0xce413b86dd03b2 0xf410580311006 0x2c0018013124e) (w 0x2dc0028011000e 0xc0038013007a 0x66a003c0050016 0x1c4bb400b800a)) (q (w 0x1c01888108023 0x760838a688027 0x7e00382830025 0x141a380110336) (w 0xa2c02880de8047 0x4c47180231286 0x1400880070ca2 0x250c14581628027))))) (q (q (q (q (w 0x1c01888fb003e 0x8dc0204023800a 0x1fa441a88550436 0x32c0ed81cf05c2) (w 0x1c41d2895b0292 0x238c4b8829f1286 0xc440881090ca2 0x1c00880230026)) (q (w 0x1c5a0864d000a 0xc7c6e88ae48023 0x215410c81830112 0x99c28c852d11c6) (w 0x32544b8895b0802 0x1dc0564013800a 0xc4c0d180a906a2 0x141d8803f14ca))) (q (q (w 0x21543f481630aaa 0xa3436f886d03c6 0x4c327817b11c6 0x20440f38943192a) (w 0x25dc00889330062 0x3aa2009c005000e 0x25e400f894304b6 0x25dc01888110026)) (q (w 0x4e002800711f6 0x58a00fcc791881 0x25dc02482770dba 0x1c47d80130062) (w 0xfc0354013800a 0xa7c27d829f1286 0xc440889770026 0x62003c011000e)))) (q (q (q (w 0x2fc0a840118d1a 0x18ec47d4013800e 0x8e04181508033 0x1c02018c63b000d) (w 0x9fa019c0070176 0x37b40ba8e3f1952 0x2afa01dc1bd1452 0xb840da8589001a)) (q (w 0x2a4304822b0876 0x3600285b50462 0x38fc20f8dfb0b11 0xc1c2bb8603048a) (w 0x28c01d800d064e 0x3fc537802d011e 0x12fa006c0050b6a 0x283201dc005043a))) (q (q (w 0x2a4304843b0782 0x12ac5ed403d8672 0x38fc12b841f0b12 0xfe42bb8603048a) (w 0xf41bf8327060e 0x19ac19c85b5001a 0xec00d808f078a 0x1407f8a6f005a)) (q (w 0x2fa432d8d6a801b 0x25c42d784b70636 0x7844ad8835001a 0x1d743cf877b1afe) (w 0x42c39987210df2 0x1f143e388550fd2 0x7a416087c90f86 0x14841e28c810c76)))))) (q (q (q (q (q (w 0x1c00c800710da 0x6600286a0801b 0x4c019800d0252 0x2a2006c00702a2) (w 0x32009c0050ada 0x3600280070046 0x5ec17d82290aed 0x141a380070cae)) (q (w 0x9b40ac83148047 0x146838057065e 0xbb465482a6805b 0x26c537801b00ea) (w 0x292407f832b026e 0x19244994033800a 0x137c0ea82de807b 0x1404188fb0032))) (q (q (w 0x1bc1778036807f 0xcc01a40418972 0x23ec4bc80410fd2 0x1b8a019c0050106) (w 0xcc6204043800a 0xfc42a89790067 0x3002027c4df05be 0x92c5ba8bc51762)) (q (w 0x1461a82cb060e 0x109c193857680a7 0x6c0298de30512 0xec6eb8a6f02c2) (w 0xdc13e87e900b6 0x3fc19c857d0082 0x78441a86570d2a 0x1c26f82df096e)))) (q (q (q (w 0x20c47d897105e2 0x25e40278c41000a 0xf400c803f10aa 0x3405f803112f2) (w 0xdac03b8092801b 0x142a0855501f6 0x1c0068150806f 0xee0798332801b)) (q (w 0xae00281b10055 0x13cc278832d0665 0x1400e403f800a 0xbec0118d72803b) (w 0x15541a380070cae 0x79c0064041800a 0x1f2027c0311286 0x1402d8ccb0382))) (q (q (w 0x23ec015806a80a7 0xd1c0068943009e 0x32027c0050062 0x4447d80559d52) (w 0x24cc4b8804f0516 0x15202bc0050062 0x24cc02780050516 0xb401f40558062)) (q (w 0x42c08888550a76 0xb600281b109e6 0x215429d8b4501a1 0x95401fc3bb07a6) (w 0x256c3248979005a 0x15c02a88fb0c9a 0x24cc02784f3003a 0x140188347001a))))) (q (q (q (q (w 0xee002803a805b 0x1b8c1718de704d1 0x6c401d816902ca 0x62a02ac005068e) (w 0x1f04422817d0bc2 0x1a046ff813d1866 0xf141e1897910aa 0x4fa02bc0050776)) (q (w 0x142aa82cd14f6 0xcfc515811a80b7 0x4040b1805b075a 0x4640f187e9029a) (w 0x15c006802d000a 0x13c0b48347058a 0x112a02ec0050062 0x1ee439f865d0166))) (q (q (w 0x14c2c4842f1726 0x18941bf83070476 0x7643f48c4700b6 0x14a442a81e302c6) (w 0xb0443685190a56 0xa6c2e78979083e 0x1744ad82fb0c8e 0x1c0b482c500ae)) (q (w 0xd1c0a683390302 0xc4016811912ca 0x140278551001a 0x29246ec803680a7) (w 0x1044ad826712f2 0x78c08081630fd2 0xc4016814d00a6 0xcba01bc04f001a)))) (q (q (q (w 0x141a381b10046 0x56c02c826c8047 0x75c35687e9044a 0x8c1b0895b0866) (w 0x15401d883512e2 0xdc47d81b10056 0x341a38031005a 0x18340c54023800a)) (q (w 0x5cc21d80910952 0x69c29f84c30156 0x15b4009868503ea 0x6fa016c0050aaa) (w 0x1400680310516 0x2f845a28068806f 0x2cb405584c505d2 0x1fa418c8bc50026))) (q (q (w 0x15545d0885503ca 0x20d42b6828b1286 0x2ca45a08005045a 0x20d4011803711f6) (w 0x2d02009c031001a 0x8c0068b2908be 0xde018801312e2 0x1a3c1708b430b05)) (q (w 0x195c33581490be6 0x8b42b685af00e2 0x8c0038b41000a 0x25c4006828b1286) (w 0x20d401b88fb0026 0xc459480050062 0x4c0ed800c8027 0x25c201bc0311266))))))) (q (q (q (q (q (q (w 0x23ec01f8011176e 0x8b42be84f303b2 0x8c0068b410b3a 0x250c279801d0026) (w 0x2ca40188933006e 0x37d2008c0311266 0x340a6801109be 0x2d72009c0050aaa)) (q (w 0xccc26d83210ae2 0x133400285b50aaa 0xfcc13b81e30fd2 0x4c4a1814d0672) (w 0x340088c7912b6 0x3a00ec0310046 0x311c31b85030c02 0x69c04e8319099a))) (q (q (w 0x23ec346856d0d0a 0x8c42da8043003a 0x340088c7912b6 0x4c4a180990046) (w 0x7600285550062 0x154c6ec837f14f5 0x1a440f18e550fd2 0x155408c86570cd6)) (q (w 0x25c40e6885507e6 0x31e44ad8d83000a 0xcfc38e8c52806f 0x1cfc2ea87211316) (w 0x107c55887ad0e92 0x27425d82990572 0x309c42a802d0fd2 0x259419c818110da)))) (q (q (q (w 0x25c42d7811900e2 0x15b40d381b9024a 0x155404c803711f6 0x195c00e80131286) (w 0x4463c895b000e 0x140188023001a 0x4463c895b1b06 0x4e0188023001a)) (q (w 0x1fa426680fd1739 0x76c4a1868d03ae 0x8c44368855046e 0x4c41a81d911f6) (w 0x8c0088c7912b6 0x760028031001a 0x23ec00e80010885 0x20d40ed894303b2))) (q (q (w 0x360c018800d0026 0x340088c7912b6 0xcfa00ec0310046 0xb619c81810796) (w 0x1754259847b012d 0x38438e8d1c806f 0xce40c089911316 0x18bc30d8ab0807f)) (q (w 0x1ee4378873f0cba 0x64c0c88037007e 0x46406c80dd031e 0xde2d78071184e) (w 0x1c7455884b30059 0x26444c589cf0e8a 0x295c36686d105d6 0x1fc08c80371c52))))) (q (q (q (q (w 0xb62d78071184e 0x7e42ba85ef0669 0x195c50d841f005a 0x76c4a1809912ca) (w 0x20d400e8971000e 0x3401180110026 0xcd2016c0050062 0x12ac07e802d0ade)) (q (w 0x76447d81c510aa 0x16bc3cf81ab0fd2 0x26436886f50e8a 0x744b881db1286) (w 0x340118013106a 0xb626d80050062 0x1e8c070802502a5 0x1d1c3ae87210daa))) (q (q (w 0x309c08c87490e82 0x962012c5af00e2 0x1d8475b4037924a 0x6240c9804b0e3a) (w 0x38a201fc0d901ba 0xdc259803f005a 0xce40c08569004a 0x1c42d78c2712ca)) (q (w 0x20d4011801d12e2 0xc400881190026 0x13245094025801a 0x19b427240018002) (w 0xcfc1e683fd0c3a 0x309c03f83390302 0x46438e85af00e2 0x11c68981c2805b)))) (q (q (q (w 0x377401684ab055a 0x6ac3f480a30002 0x262c37a87450f3e 0x247436686d11322) (w 0x35c07981071c52 0x21540ed8943004a 0x744b885af038a 0x4c41a8023000e)) (q (w 0xc400680110232 0x7c0114001800a 0x44bc800d0022 0x56413640018062) (w 0xd1c1b18315069e 0x1e002823d0306 0x20c006c02f11f5 0xc4408800111c6))) (q (q (w 0x1c0064011800a 0x86401d8089123a 0xc400088e3068e 0xc45c54007800a) (w 0xbc471400d8002 0x4e00280310002 0xdb200ec0050695 0x11bc2ae8027171a)) (q (w 0x215417f8b671ba2 0x14a429686f10e7e 0x25c42008c27014e 0x15a40ed8943003a) (w 0x1674038891b12ca 0x342198011000e 0xd4c41a864f12b6 0x4c47d82f90112)))))) (q (q (q (q (q (w 0x14000803111c6 0xc400088e31c42 0x1e00283328003 0xcda006c00505f1) (w 0x142aa4011800a 0x7600283a48027 0x176200fc0050761 0x143024023800a)) (q (w 0x9e0028626804b 0x282016c0050909 0x14073402f800a 0xde00285328063) (w 0x198a01dc0050d35 0x14198403f800a 0x10e00286d88083 0x3da023c0050dcd))) (q (q (w 0x1432c404b800a 0x14e00286dc809f 0x53a02ac0050ad9 0x140414057800a) (w 0x16e002826480b3 0x83a02ec0050361 0x140a34061800a 0x19e002825e80c7)) (q (w 0x9d2034c0050549 0x31e44994005800a 0x1c60518dec80df 0x11203ac12900f5) (w 0x3a6c00d814100e2 0x1dc580801f0606 0x238a012c53b004a 0x23ea022c8d90c7a)))) (q (q (q (w 0x347a038c8f10c7a 0x410280010176 0x1e631d8b4680ef 0x45458a407d8002) (w 0x243a03fcbf10002 0x459340838002 0x2360008b468113 0x403881e700ed)) (q (w 0x400f802c80e3 0x40388cf4803f 0x15411b840880e3 0x5943448068811f) (w 0x18c11b4069803a 0x42005c00b00d2 0x12008c01b00c2 0x41f9801b8c7a))) (q (q (w 0x4328807e80c3 0x1a3c0b2808e80d3 0x20dc01580c900c6 0x4ea015c03100ba) (w 0x16f41f0823700c6 0x1f340ad82110812 0x18e000805d03ca 0x2c031804f0021)) (q (w 0xc4023802b00a6 0x19ac0ed865100ba 0x18ec038806100d2 0xb2005c00119de) (w 0x6a008c00100aa 0x2c03883f3006e 0x2c9c0008cef0002 0x44038400b8002))))) (q (q (q (q (w 0x250c02c80cc8023 0x2c008883500e2 0x46320804a8017 0x11a2015c00303dd) (w 0x4485402d8002 0x11e14180318006 0x2c001801f0069 0x2c025800311f6)) (q (w 0x13e0008ccc803f 0x18647d800311f9 0x1f40058047003d 0x8e0118220803f) (w 0x25da023c0871021 0x134471406380ce 0xc247806a80cf 0x1a602c8047009e))) (q (q (w 0x25da038c2c312e1 0x1a4038407f8b32 0x403c800b003e 0x253c228895080d3) (w 0x18ec4a740718002 0xc029806a810f 0x2c26f804700c6 0x17600f805d00b2)) (q (w 0x38a441a80d710e1 0xc6d886cd03b6 0x1a430b804f003a 0x7c02c804700ba) (w 0x27a00ec0010016 0x19c006807f0006 0x1a400584df003a 0x760008079003e)))) (q (q (q (w 0x7400580811285 0x400e89390c82 0x1a1c01f82c88017 0x4005805111e2) (w 0x24a44a680bb100e 0x459c401d8002 0x44a88929003a 0x7426f8070803b)) (q (w 0x76000894f0c76 0x190400e401f8c7a 0x2c1848976809f 0x190400f8933003e) (w 0x7c4b8405d803a 0x25da02ec05d00c7 0x3402b404f809e 0x204400c800a801b))) (q (q (w 0x402f4057803e 0x137c005804f00d3 0x13e02e801f11c6 0x1a035c1f111f5) (w 0x1aa003c0010046 0x17400e800b033e 0x23ea00ec057003e 0x2c00e800d0092)) (q (w 0x2042006c01f009e 0x18a00ec8fb00b2 0x7e0a5800d801a 0x347c00580bb00d1) (w 0x12c00080450002 0x11632b890e8047 0x222011c07d0045 0x194449980230ca2))))))))) (q (q (q (q (q (w 0x16ac01040238046 0x3430b88d912a2 0x86011863d0002 0x73442a80251d51) (w 0x185c33581e30fd2 0x34005897707e6 0x2ca2011c0210046 0x238c01185a3003e)) (q (w 0x36000800d0042 0x1944006808d0c76 0x2362006c001040a 0x2544478802900a2) (w 0x2200fc0010aa2 0x34005801f0c7a 0x34046863b001b 0x7e31e8070801b))) (q (q (w 0x8631d80310019 0x2042011c001129e 0x137c10b40258032 0x40058021001a) (w 0x25dc3208022801b 0x2d1a006c021001a 0x12400640238042 0x8c00580210012)) (q (w 0x11a4042400b8002 0x360058001129e 0x3431e800b1729 0x24dc0b68c148043) (w 0xa631e800c8047 0x64029803500e9 0x1dc023800300b6 0x10200cc00b0096)))) (q (q (q (w 0x9c1b7800f0a8a 0x6fa007c39d0cf6 0x25dc01084df00be 0x400c802911c6) (w 0x7a006c00d0c82 0x388431d800d0ca2 0x212006c00b001a 0x66000800b0c7a)) (q (w 0x7e000800b1785 0x40058b1312f1 0x26e401d89768043 0x1904005800d11f6) (w 0x360008029129e 0x5a013c12700f5 0x401b401780aa 0xbc4bb403b801a))) (q (q (w 0x25c40008e52805f 0x4433d803e8083 0x463748001129e 0x1d447180331265) (w 0x282c005800d0c92 0xa4008800f0096 0x8432580010042 0xce0a683a08023)) (q (w 0x4c01c80070019 0xcc0078082800f 0x4e01d8942801f 0x3427d8277000d) (w 0x840078012800f 0x400d400f8022 0x1a008c00f003a 0x91a003c649002e))))) (q (q (q (q (w 0x73c23980070c76 0x1941868003029a 0x3102003c00b0c92 0x4a00bc8e300de) (w 0x3c0108011000e 0x1e02080210c96 0x9401580190079 0x72007c0070042)) (q (w 0x2152002c0050c7a 0x1cc7544011839a 0x8400780290022 0x192c0104007800e) (w 0x238c037895a8023 0x1940168647001a 0x3c010800b0c92 0x22a003c011000e))) (q (q (w 0x2c003897108d2 0x5448740078002 0x41f9814d0c92 0x1ea007c00b004e) (w 0x2c0068001006e 0x2c00080848023 0x3432480da8027 0x185c02583f3007a)) (q (w 0xd40008042802b 0x8400a8003008e 0x2c025800700ea 0x2c01d89468007) (w 0x3c01b8942800f 0xc000800d000e 0x8a001c00100f2 0x17c03340078016)))) (q (q (q (w 0x1924003400f8002 0x1e025800f09be 0x560058cad0025 0x1a009c6410025) (w 0x19040008003010e 0x1b2003c003000e 0x4324804d00be 0x5600a803d0016)) (q (w 0x5426f800f1999 0x4e009800f8002 0x137c00f863b002d 0xc003800f0026) (w 0x14001c049001a 0xc400840058002 0xbc4bc4007800a 0xc0088061000e))) (q (w 0x114002c00b000a 0x40028b470002 0xc5a38008800b 0x8029000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h64 h106 h110 h123 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2742549 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3927,(R u1 Z3 1),(R u1 Z3 1)⟩,Z897,Z1641,Z2838⟩,⟨⟨Z184,Z4006,Z184,Z184⟩,(R u21 Z1044 21),(R u101 Z1935 101),Z3298⟩,⟨⟨Z502,Z4083,Z502,Z502⟩,Z1216,(R (R Z2299 u41 41) u61 61),Z3522⟩,⟨(R Z666 u69 69),Z1501,(R (R Z2615 u49 49) u59 59),Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,(R u36 Z1724 36),(R Z2884 u64 64)⟩,⟨⟨(R Z326 u5 5),Z4024,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1083 21),(R u101 Z1997 101),Z3323⟩,⟨⟨Z531,Z4100,Z531,Z531⟩,Z1288,Z2388,Z3579⟩,⟨(R (R Z719 u80 80) u110 110),Z1537,(R u36 Z2659 36),Z3830⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,Z972,(R Z1813 u100 100),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z401 u80 80),Z4043,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u21 Z1130 21),Z2045,Z3412⟩,⟨⟨Z556,Z4137,Z556,Z556⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2418,Z3653⟩,⟨(R Z774 u80 80),Z1558,(R (R Z2698 u100 100) u124 124),Z3881⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3984,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z473,Z4061,Z473,Z473⟩,Z1182,Z2188,Z3471⟩,⟨⟨(R Z612 u80 80),Z4154,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1432,(R (R Z2484 u80 80) u110 110),Z3719⟩,⟨(R u16 Z793 16),Z1587,Z2792,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,(R Z1653 u80 80),Z2849⟩,⟨⟨Z258,Z4010,Z258,Z258⟩,(R u85 Z1062 85),(R Z1957 u110 110),Z3305⟩,⟨⟨Z506,Z4087,Z506,Z506⟩,Z1220,Z2333,Z3545⟩,⟨(R u16 Z672 16),Z1512,(R Z2643 u113 113),Z3792⟩⟩,⟨⟨⟨Z61,Z3951,Z61,Z61⟩,Z943,(R u106 Z1756 106),Z2901⟩,⟨⟨Z334,Z4029,Z334,Z334⟩,(R u85 Z1103 85),Z2009,Z3330⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,Z1326,Z2394,Z3612⟩,⟨Z724,Z1541,(R u36 Z2663 36),Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3971,(R u65 Z117 65),(R u65 Z117 65)⟩,Z983,(R (R u36 Z1839 36) u44 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u1 Z408 1),(R Z4047 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1144 21),Z2052,Z3427⟩,⟨⟨Z562,Z4141,Z562,Z562⟩,Z1373,Z2427,Z3660⟩,⟨(R u16 Z781 16),Z1563,(R u37 (R u21 Z2716 21) 37),Z3886⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3988,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1028,(R u101 Z1901 101),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,Z1193,(R (R Z2195 u44 44) u59 59),Z3500⟩,⟨⟨(R Z617 u80 80),Z4158,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1443 u124 124),Z2541,Z3737⟩,⟨(R u16 Z797 16),Z1595,Z2797,(R Z3915 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,(R Z1657 u80 80),Z2853⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,(R u85 Z1068 85),(R u37 Z1972 37),(R Z3312 u124 124)⟩,⟨⟨Z518,Z4092,Z518,Z518⟩,Z1224,(R Z2350 u42 42),Z3566⟩,⟨(R u16 Z683 16),Z1519,(R u36 Z2650 36),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u36 Z1770 36),Z2907⟩,⟨⟨Z344,Z4033,Z344,Z344⟩,(R u85 Z1107 85),(R u36 Z2022 36),Z3338⟩,⟨⟨Z545,Z4129,Z545,Z545⟩,(R (R Z1337 u89 89) u122 122),Z2409,Z3616⟩,⟨Z764,Z1545,(R u36 Z2667 36),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,(R (R u36 Z1844 36) u44 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u65 Z437 65),Z4051,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1159 85),(R Z2060 u100 100),Z3436⟩,⟨⟨(R u16 Z576 16),Z4146,(R u16 Z576 16),(R u16 Z576 16)⟩,(R Z1388 u89 89),Z2435,Z3666⟩,⟨(R u16 Z785 16),Z1571,Z2765,Z3899⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3997,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1034,(R u37 Z1907 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4071,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1200,(R Z2218 u105 105),Z3508⟩,⟨⟨Z645,(R Z4162 u124 124),Z645,Z645⟩,Z1447,Z2586,Z3752⟩,⟨(R u21 (R u1 Z836 1) 21),Z1601,Z2806,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3941,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,(R u37 (R u1 Z1672 1) 37),Z2869⟩,⟨⟨Z293,Z4018,Z293,Z293⟩,Z1076,(R u101 Z1987 101),Z3318⟩,⟨⟨Z522,Z4096,Z522,Z522⟩,Z1228,Z2382,Z3572⟩,⟨Z696,Z1530,(R u36 Z2655 36),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,Z968,Z1809,Z2911⟩,⟨⟨Z376,Z4037,Z376,Z376⟩,(R u85 Z1111 85),(R u36 Z2029 36),Z3384⟩,⟨⟨Z550,Z4133,Z550,Z550⟩,Z1341,Z2414,Z3633⟩,⟨Z768,Z1550,Z2680,Z3873⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u58 Z3176 58)⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,(R u85 Z1169 85),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3447⟩,⟨⟨Z600,Z4150,Z600,Z600⟩,Z1425,Z2467,Z3680⟩,⟨(R u16 Z789 16),Z1582,Z2769,Z3903⟩⟩,⟨⟨⟨Z175,Z4001,Z175,Z175⟩,Z1038,(R u37 Z1913 37),(R Z3261 u125 125)⟩,⟨⟨(R u106 Z498 106),Z4075,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1206,(R u106 Z2262 106),Z3515⟩,⟨⟨Z656,(R Z4166 u124 124),Z656,Z656⟩,(R u85 Z1481 85),(R (R Z2592 u113 113) u122 122),Z3761⟩,⟨Z883,(R (R Z1628 u28 28) u64 64),Z2829,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3930,(R u1 Z5 1),(R u1 Z5 1)⟩,Z898,Z1643,Z2839⟩,⟨⟨(R Z190 u100 100),Z4007,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1046 21),(R u101 Z1937 101),Z3299⟩,⟨⟨(R u106 Z503 106),Z4084,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1217,(R u101 Z2317 101),Z3524⟩,⟨(R Z669 u69 69),Z1503,(R (R Z2616 u49 49) u59 59),Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,Z934,(R u36 Z1728 36),(R Z2885 u64 64)⟩,⟨⟨Z331,Z4025,Z331,Z331⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z3325⟩,⟨⟨Z532,Z4101,Z532,Z532⟩,Z1305,Z2389,Z3591⟩,⟨(R (R Z720 u80 80) u110 110),Z1538,Z2660,Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3966,(R u1 Z104 1),(R u1 Z104 1)⟩,Z979,(R Z1814 u100 100),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R Z403 u80 80),Z4044,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1131 21),Z2046,Z3417⟩,⟨⟨Z557,(R Z4138 u124 124),Z557,Z557⟩,(R (R Z1366 u28 28) u59 59),Z2421,Z3654⟩,⟨(R Z775 u80 80),Z1559,(R (R Z2699 u100 100) u124 124),Z3883⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3985,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1018,(R u101 Z1895 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z476,(R Z4062 u124 124),Z476,Z476⟩,Z1187,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3475⟩,⟨⟨(R Z613 u80 80),Z4155,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1434,(R (R Z2485 u80 80) u110 110),Z3721⟩,⟨(R u16 Z794 16),Z1588,Z2793,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3934,(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,Z1654,Z2850⟩,⟨⟨Z284,(R Z4011 u124 124),Z284,Z284⟩,(R u85 Z1064 85),(R u37 Z1959 37),Z3306⟩,⟨⟨Z512,Z4088,Z512,Z512⟩,Z1221,Z2343,Z3546⟩,⟨(R u16 Z674 16),Z1513,Z2647,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,(R u106 Z1758 106),Z2902⟩,⟨⟨Z335,Z4030,Z335,Z335⟩,(R u85 Z1104 85),Z2011,Z3333⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,Z1328,Z2399,Z3613⟩,⟨(R u16 Z730 16),Z1542,(R u36 Z2664 36),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3972,(R u65 Z118 65),(R u65 Z118 65)⟩,Z984,(R (R u36 Z1840 36) u44 44),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u1 Z417 1),Z4048,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1156 85),Z2053,Z3430⟩,⟨⟨Z564,Z4143,Z564,Z564⟩,(R u123 Z1377 123),Z2428,Z3661⟩,⟨(R u16 Z782 16),Z1565,(R u101 (R u85 Z2736 85) 101),Z3895⟩⟩,⟨⟨⟨Z158,Z3990,Z158,Z158⟩,Z1029,(R u101 (R Z1904 u69 69) 101),Z3211⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,Z1195,(R u123 Z2204 123),Z3501⟩,⟨⟨Z618,Z4159,Z618,Z618⟩,(R Z1444 u124 124),Z2560,Z3742⟩,⟨(R u16 Z798 16),Z1596,Z2798,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z923,(R Z1658 u80 80),Z2855⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,(R u85 Z1069 85),Z1983,(R Z3315 u124 124)⟩,⟨⟨Z519,Z4093,Z519,Z519⟩,Z1225,(R Z2351 u42 42),Z3568⟩,⟨(R u16 Z684 16),Z1524,Z2652,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3957,(R u65 Z67 65),(R u65 Z67 65)⟩,Z959,(R u36 Z1773 36),Z2908⟩,⟨⟨Z346,Z4034,Z346,Z346⟩,(R u85 Z1108 85),(R u36 Z2023 36),Z3339⟩,⟨⟨Z546,(R Z4130 u124 124),Z546,Z546⟩,(R (R Z1338 u89 89) u122 122),Z2411,Z3619⟩,⟨Z765,Z1546,Z2669,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z995,(R u37 Z1875 37),(R (R u123 Z3050 123) u124 124)⟩,⟨⟨(R u65 Z443 65),Z4052,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R u106 Z2158 106),Z3437⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4147,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1421,(R u16 Z2444 16),Z3668⟩,⟨(R u16 Z786 16),Z1572,Z2766,Z3900⟩⟩,⟨⟨⟨Z162,Z3998,Z162,Z162⟩,Z1035,(R u37 Z1908 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u106 Z495 106),Z4072,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1201,(R u106 Z2250 106),Z3510⟩,⟨⟨Z647,Z4163,Z647,Z647⟩,(R u21 Z1449 21),(R (R Z2588 u113 113) u122 122),Z3756⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,Z2811,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3942,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z927,(R u101 (R u65 Z1692 65) 101),Z2875⟩,⟨⟨(R Z294 u69 69),Z4019,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3319⟩,⟨⟨Z525,(R Z4097 u124 124),Z525,Z525⟩,Z1229,Z2383,Z3575⟩,⟨Z702,Z1532,Z2656,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,Z969,Z1810,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z382,Z4040,Z382,Z382⟩,(R u85 Z1112 85),(R u36 Z2030 36),Z3397⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,Z1358,Z2415,Z3635⟩,⟨(R Z771 u80 80),Z1553,Z2686,Z3875⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,(R Z1011 u28 28),(R u101 Z1890 101),Z3178⟩,⟨⟨Z462,Z4058,Z462,Z462⟩,(R u85 Z1170 85),(R (R (R u106 (R Z2168 u105 105) 106) u110 110) u122 122),Z3458⟩,⟨⟨Z601,(R Z4151 u124 124),Z601,Z601⟩,Z1426,Z2478,Z3690⟩,⟨(R u16 Z790 16),Z1583,Z2778,Z3904⟩⟩,⟨⟨⟨Z178,Z4002,Z178,Z178⟩,Z1039,Z1931,Z3292⟩,⟨⟨Z499,(R Z4076 u124 124),Z499,Z499⟩,Z1213,(R (R Z2274 u100 100) u124 124),Z3517⟩,⟨⟨Z657,Z4167,Z657,Z657⟩,(R u85 Z1487 85),(R Z2593 u122 122),Z3762⟩,⟨Z894,Z1633,Z2830,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3931,(R u1 Z7 1),(R u1 Z7 1)⟩,Z899,Z1647,Z2840⟩,⟨⟨(R Z191 u100 100),Z4008,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z3300⟩,⟨⟨(R u106 Z504 106),Z4085,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1218,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3525⟩,⟨(R Z670 u69 69),Z1507,(R (R Z2618 u49 49) u59 59),Z3789⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R Z1737 u42 42),Z2887⟩,⟨⟨Z332,Z4026,Z332,Z332⟩,(R u21 Z1086 21),(R u101 Z1999 101),Z3327⟩,⟨⟨Z533,Z4102,Z533,Z533⟩,(R (R Z1309 u25 25) u28 28),Z2390,Z3593⟩,⟨(R (R Z721 u80 80) u110 110),Z1539,(R u36 Z2661 36),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3967,(R u65 Z115 65),(R u65 Z115 65)⟩,Z981,(R u36 Z1825 36),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R Z404 u80 80),Z4045,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u21 Z1133 21),Z2047,Z3422⟩,⟨⟨Z558,Z4139,Z558,Z558⟩,(R (R Z1367 u25 25) u59 59),Z2424,Z3656⟩,⟨(R u16 Z778 16),Z1560,Z2700,Z3884⟩⟩,⟨⟨⟨Z155,Z3986,Z155,Z155⟩,Z1020,(R u101 Z1896 101),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z481 u42 42),Z4063,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1189,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3488⟩,⟨⟨(R Z614 u80 80),(R Z4156 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1437,(R Z2486 u80 80),Z3722⟩,⟨(R u16 Z795 16),Z1589,Z2794,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3935,(R u65 Z22 65),(R u65 Z22 65)⟩,Z920,(R Z1655 u80 80),Z2851⟩,⟨⟨Z285,(R Z4012 u124 124),Z285,Z285⟩,(R u85 Z1065 85),(R u37 Z1961 37),Z3310⟩,⟨⟨Z515,Z4089,Z515,Z515⟩,Z1222,Z2344,Z3563⟩,⟨(R u16 Z675 16),Z1514,Z2648,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3953,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R Z1761 u100 100),Z2903⟩,⟨⟨Z336,(R Z4031 u124 124),Z336,Z336⟩,(R u85 Z1105 85),(R u36 Z2016 36),Z3335⟩,⟨⟨Z543,Z4127,Z543,Z543⟩,Z1331,Z2401,Z3614⟩,⟨Z761,Z1543,Z2665,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3973,(R u65 Z125 65),(R u65 Z125 65)⟩,Z985,(R (R u36 Z1842 36) u44 44),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4049,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u85 Z1157 85),Z2057,Z3432⟩,⟨⟨Z565,Z4144,Z565,Z565⟩,(R u123 Z1385 123),Z2429,Z3663⟩,⟨(R u16 Z783 16),Z1566,(R u101 (R u85 Z2742 85) 101),Z3896⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3991,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1030,Z1905,Z3231⟩,⟨⟨(R u106 Z489 106),Z4069,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1197,(R u123 Z2206 123),Z3505⟩,⟨⟨(R Z639 u5 5),Z4160,(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1445 u124 124),Z2579,Z3746⟩,⟨(R u16 Z799 16),Z1598,Z2802,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3939,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,Z1659,Z2856⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,(R u85 Z1073 85),(R u101 Z1985 101),(R Z3316 u124 124)⟩,⟨⟨Z520,Z4094,Z520,Z520⟩,Z1226,(R Z2354 u42 42),Z3569⟩,⟨(R u16 Z685 16),Z1527,(R u36 Z2653 36),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3958 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,Z962,(R u36 Z1774 36),Z2909⟩,⟨⟨(R Z352 u69 69),Z4035,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),Z2025,Z3341⟩,⟨⟨Z547,Z4131,Z547,Z547⟩,(R (R Z1339 u89 89) u122 122),Z2412,Z3620⟩,⟨Z766,Z1547,Z2674,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3978 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,(R u37 Z1879 37),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4055,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1167 85),(R (R (R u106 (R Z2164 u105 105) 106) u110 110) u122 122),Z3439⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,Z1422,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R u16 Z787 16),Z1579,Z2767,Z3901⟩⟩,⟨⟨⟨Z172,Z3999,Z172,Z172⟩,Z1036,(R u37 Z1910 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z496,Z4073,Z496,Z496⟩,Z1202,(R u106 Z2253 106),Z3512⟩,⟨⟨Z648,Z4164,Z648,Z648⟩,(R (R Z1470 u25 25) u61 61),(R (R Z2589 u113 113) u122 122),Z3758⟩,⟨(R u85 (R u65 Z862 65) 85),(R u16 Z1614 16),Z2814,Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z929,(R u101 (R u65 Z1698 65) 101),(R Z2880 u64 64)⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3321⟩,⟨⟨Z528,(R Z4098 u124 124),Z528,Z528⟩,Z1230,Z2385,Z3577⟩,⟨Z705,Z1533,(R u36 Z2657 36),Z3828⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,Z970,Z1811,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z395,Z4041,Z395,Z395⟩,Z1128,Z2031,Z3403⟩,⟨⟨Z554,Z4135,Z554,Z554⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2416,Z3641⟩,⟨(R Z772 u80 80),Z1554,(R (R Z2694 u100 100) u124 124),Z3878⟩⟩,⟨⟨⟨Z149,Z3982,Z149,Z149⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,(R u85 Z1171 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3469⟩,⟨⟨Z605,Z4152,Z605,Z605⟩,Z1428,(R Z2482 u110 110),Z3716⟩,⟨(R u16 Z791 16),Z1584,Z2790,Z3905⟩⟩,⟨⟨⟨Z179,Z4003,Z179,Z179⟩,Z1040,(R u101 Z1932 101),Z3293⟩,⟨⟨(R u106 Z500 106),Z4077,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1214,Z2276,Z3519⟩,⟨Z660,(R (R Z1496 u89 89) u125 125),Z2594,Z3763⟩,⟨Z895,Z1634,Z2832,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1650,Z2841⟩,⟨⟨Z247,Z4009,Z247,Z247⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z3304⟩,⟨⟨(R u106 Z505 106),Z4086,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1219,Z2332,Z3528⟩,⟨Z671,Z1511,(R Z2619 u59 59),Z3791⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,Z941,(R u106 Z1755 106),Z2888⟩,⟨⟨Z333,Z4027,Z333,Z333⟩,Z1102,(R u101 Z2000 101),Z3328⟩,⟨⟨Z539,Z4124,Z539,Z539⟩,Z1325,Z2392,Z3602⟩,⟨(R (R Z723 u80 80) u110 110),Z1540,Z2662,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3968,(R u65 Z116 65),(R u65 Z116 65)⟩,Z982,(R u36 Z1828 36),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R Z405 u80 80),Z4046,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u21 Z1142 21),Z2051,Z3424⟩,⟨⟨Z559,Z4140,Z559,Z559⟩,Z1372,Z2426,Z3658⟩,⟨(R u16 Z780 16),Z1562,(R u37 (R u21 Z2710 21) 37),Z3885⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3987,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1021,(R u101 Z1898 101),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z484 u42 42),Z4064,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1191,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3491⟩,⟨⟨(R Z616 u80 80),(R Z4157 u124 124),(R Z616 u80 80),(R Z616 u80 80)⟩,(R Z1442 u124 124),(R (R Z2487 u80 80) u110 110),Z3724⟩,⟨(R u16 Z796 16),Z1591,Z2796,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,Z921,(R Z1656 u80 80),Z2852⟩,⟨⟨Z286,Z4013,Z286,Z286⟩,(R u85 Z1066 85),(R u37 Z1971 37),(R Z3311 u124 124)⟩,⟨⟨Z516,Z4090,Z516,Z516⟩,Z1223,Z2345,Z3564⟩,⟨(R u16 Z682 16),Z1518,Z2649,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,Z1765,Z2906⟩,⟨⟨Z343,Z4032,Z343,Z343⟩,(R u85 Z1106 85),(R u36 Z2017 36),Z3337⟩,⟨⟨Z544,Z4128,Z544,Z544⟩,(R (R Z1336 u89 89) u122 122),Z2406,Z3615⟩,⟨Z762,Z1544,(R u36 Z2666 36),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3974,(R u65 Z126 65),(R u65 Z126 65)⟩,Z988,(R (R u36 Z1843 36) u44 44),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u65 Z434 65),Z4050,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1158 85),(R Z2058 u100 100),Z3433⟩,⟨⟨(R u16 Z570 16),(R Z4145 u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,(R u123 Z1387 123),Z2434,Z3665⟩,⟨(R u16 Z784 16),Z1569,Z2753,Z3897⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3992,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1033,(R u37 Z1906 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,Z1199,(R u123 Z2213 123),Z3506⟩,⟨⟨(R Z642 u5 5),Z4161,(R Z642 u5 5),(R Z642 u5 5)⟩,(R Z1446 u124 124),Z2583,Z3747⟩,⟨Z830,Z1599,Z2803,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3940,(R u65 Z31 65),(R u65 Z31 65)⟩,Z925,(R u37 (R u1 Z1666 1) 37),Z2859⟩,⟨⟨Z290,Z4017,Z290,Z290⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1986 101),Z3317⟩,⟨⟨Z521,Z4095,Z521,Z521⟩,Z1227,(R Z2355 u42 42),Z3570⟩,⟨(R u16 Z687 16),Z1529,Z2654,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z967,Z1785,Z2910⟩,⟨⟨Z353,Z4036,Z353,Z353⟩,(R u85 Z1110 85),(R u36 Z2028 36),Z3352⟩,⟨⟨Z548,Z4132,Z548,Z548⟩,(R Z1340 u122 122),Z2413,Z3632⟩,⟨Z767,Z1548,Z2677,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1008,(R u37 (R Z1888 u5 5) 37),Z3158⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,(R u85 Z1168 85),(R (R (R u106 (R Z2166 u105 105) 106) u110 110) u122 122),Z3446⟩,⟨⟨Z594,Z4149,Z594,Z594⟩,Z1423,Z2466,Z3677⟩,⟨(R u16 Z788 16),Z1580,Z2768,Z3902⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,Z1037,(R u37 Z1911 37),Z3247⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1203,Z2256,Z3514⟩,⟨⟨Z650,(R Z4165 u124 124),Z650,Z650⟩,(R u85 Z1475 85),(R (R Z2591 u113 113) u122 122),Z3759⟩,⟨(R u85 (R u65 Z868 65) 85),(R u16 Z1620 16),Z2815,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,Z930,Z1712,(R Z2881 u64 64)⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1996 101),Z3322⟩,⟨⟨Z530,Z4099,Z530,Z530⟩,Z1232,Z2387,Z3578⟩,⟨(R Z718 u80 80),Z1536,Z2658,Z3829⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z971,(R Z1812 u100 100),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z400 u80 80),Z4042,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1129,Z2035,Z3408⟩,⟨⟨Z555,Z4136,Z555,Z555⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2417,Z3652⟩,⟨(R Z773 u80 80),Z1557,(R (R Z2697 u100 100) u124 124),Z3880⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3983,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1014 u28 28),(R u101 Z1892 101),Z3199⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,Z1180,Z2170,Z3470⟩,⟨⟨Z611,Z4153,Z611,Z611⟩,Z1431,(R (R Z2483 u80 80) u110 110),Z3718⟩,⟨(R u16 Z792 16),Z1585,Z2791,Z3908⟩⟩,⟨⟨⟨Z181,Z4004,Z181,Z181⟩,Z1041,(R u101 Z1934 101),Z3294⟩,⟨⟨(R u106 Z501 106),Z4078,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1215,(R u37 Z2285 37),Z3521⟩,⟨(R Z665 u69 69),Z1500,Z2613,Z3764⟩,⟨Z896,Z1639,Z2837,Z3926⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
