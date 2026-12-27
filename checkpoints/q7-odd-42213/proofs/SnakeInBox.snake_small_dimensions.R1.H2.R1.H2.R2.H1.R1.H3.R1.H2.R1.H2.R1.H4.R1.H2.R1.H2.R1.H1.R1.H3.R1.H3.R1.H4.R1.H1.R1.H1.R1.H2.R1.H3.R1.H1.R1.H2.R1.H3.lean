import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (lf 99517413499013) (lf 12819292319) (lf 909419)) (node (node (lf 11342585993) (lf 11274616856) (lf 11342585993) (lf 11342585993)) (lf 7315234853) (lf 114362498449544) (lf 679987)) (node (node (lf 810733704834072708) (lf 15436374118) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187603) (lf 132506252353681) (lf 17249050865)) (node (node (lf 86441664234464075638292494) (lf 1597547) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 8254890043) (lf 14967070879) (lf 3375401))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 106115557171361) (lf 132507057627309)) (node (node (lf 43432789794823) (lf 10940022812) (lf 43432789794823) (lf 43432789794823)) (lf 7449600047) (lf 5436448837) (lf 8121147479)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 93091568025196665124454420) (lf 14094467220) (lf 141303956250817)) (node (node (lf 35736342749209) (lf 15033262176) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 140752589553824) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 1859779) (lf 16040911023)) (node (node (lf 7674638256168252850316) (lf 10940039198) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695672361) (lf 5302181903) (lf 8255135803)) (node (node (lf 10330320810210796666888) (lf 15772057652) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512784544503480342) (lf 8120967193) (lf 3522821)) (node (node (lf 123705863954589) (lf 136355548954736) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 13355901063) (lf 98965710602256) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 15503843527) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 11275624488) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 12396644407632502292496) (lf 140754468946156)) (node (node (lf 981886983818403986) (lf 13087801408) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297269) (lf 53332690034719) (lf 3424537)) (node (lf 1368227) (lf 35738356146207) (lf 7584161833) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 35738356162593) (lf 1925347)) (node (node (lf 24740957921293) (lf 548888) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 647245) (lf 2056371)) (node (node (lf 17044108140551) (lf 1925283) (lf 17044108140551) (lf 17044108140551)) (lf 12282405043) (lf 5839151123) (lf 17249018081)) (node (node (lf 122606352326807) (lf 16643981379) (lf 122606352326807) (lf 122606352326807)) (lf 12819325083) (lf 14966972575) (lf 3522857))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 100617059360903) (lf 9445602264933595545760) (lf 1957999)) (node (node (lf 113810124972175) (lf 105563585773596) (lf 113810124972175) (lf 113810124972175)) (lf 16040468655) (lf 100344827939109294114897932) (lf 7986667575)) (node (node (lf 118209782210711) (lf 15771959336) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 5839052823) (lf 3162371)) (node (node (lf 18143888220177) (lf 138553498501216) (lf 18143888220177) (lf 18143888220177)) (lf 68723570810925) (lf 13134604257418583752772) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 128104447402149) (lf 1679557) (lf 62129856946225)) (node (node (lf 1543675923) (lf 105563719991326) (lf 1543675923) (lf 1543675923)) (lf 35737416572945) (lf 14027448463) (lf 2056411)) (node (node (lf 50029859676187) (lf 105565330604086) (lf 50029859676187) (lf 50029859676187)) (lf 101717107957911) (lf 16846151899) (lf 3178761)) (node (lf 106113677893777) (lf 103915996946589) (lf 1071984270166999206) (lf 3227973))) (node (node (node (lf 22541666164743) (lf 13087408144) (lf 22541666164743) (lf 22541666164743)) (lf 1532077) (lf 15503777927) (lf 9445818464106941382832)) (node (node (lf 15944596496389) (lf 12215148598) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 132506252353743) (lf 140754468831420)) (node (node (lf 85837127663781805736280084) (lf 12885778496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 12913148743045081579550) (lf 3293467)) (node (lf 29140078370853) (lf 106115691405495) (lf 16175145191) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 11806208975238779502624) (lf 7584194637)) (node (node (lf 86321394720901) (lf 15435874328) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 1794253) (lf 137454121795762)) (node (node (lf 47832447000599) (lf 16644333688) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 1728659) (lf 17248821441)) (node (node (lf 8191210140627843104918) (lf 123159664394326) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 6510321697) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3539315) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 1597507) (lf 13503516619794991923246)) (node (node (lf 82209907429028706310520840) (lf 123155772080156) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 16040583343) (lf 15906480325) (lf 17181909224)) (node (node (lf 963870386419851410) (lf 100067638165556) (lf 963870386419851410) (lf 963870386419851410)) (lf 828761849185206420) (lf 122060220809414) (lf 3252619)) (node (node (lf 53328528777233) (lf 136354877866086) (lf 53328528777233) (lf 53328528777233)) (lf 106115557187765) (lf 13134604257418583506980) (lf 3506487))) (node (node (node (lf 79187223900077411688054791) (lf 3539325) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 128105521160357) (lf 1630279) (lf 13577312605488510992432)) (node (node (lf 12013707411) (lf 123155906297886) (lf 12013707411) (lf 12013707411)) (lf 91882494649641645491191848) (lf 16040714383) (lf 68727732019261)) (node (node (lf 87421711769747) (lf 123157516910646) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 1126021967331868826) (lf 3244301)) (node (lf 864779649745649808) (lf 7084401006900703232156) (lf 1908841) (lf 3342663))) (node (node (node (lf 9739988966106397196292) (lf 15771762704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925295) (lf 8486466157489704943750) (lf 958515)) (node (node (lf 10182728842672787832836) (lf 1597475) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607889) (lf 16174948557) (lf 17248805055)) (node (node (lf 88521223348365) (lf 138551351017536) (lf 88521223348365) (lf 88521223348365)) (lf 864792845495992488) (lf 123710025162959) (lf 3490079)) (node (lf 2751766533) (lf 12953575607) (lf 15638257833) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 106115691421857) (lf 8389501005)) (node (node (lf 112711552835717) (lf 16643981336) (lf 112711552835717) (lf 112711552835717)) (lf 3288719399) (lf 1794243) (lf 1024117)) (node (node (lf 30238650327047) (lf 100066832859176) (lf 30238650327047) (lf 30238650327047)) (lf 11363464594523139899412) (lf 14161584277) (lf 141304224686305)) (node (node (lf 18144022470681) (lf 131955757547606) (lf 18144022470681) (lf 18144022470681)) (lf 68723570860085) (lf 123709957996704) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 811075) (lf 16175194319)) (node (node (lf 114910844559501) (lf 131951865233436) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 1695823) (lf 140754200363192)) (node (node (lf 18143619751945) (lf 117659824472116) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579116744491030) (lf 999917328870719638) (lf 3416479)) (node (node (lf 53330676293657) (lf 16643981419) (lf 53330676293657) (lf 53330676293657)) (lf 139100906021045) (lf 108203214755541699262988326) (lf 3375425))) (node (node (node (lf 13355786375) (lf 86871082516496) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 56630687883271) (lf 132507192107241)) (node (node (lf 14161207443) (lf 131951999451166) (lf 14161207443) (lf 14161207443)) (lf 132503030849705) (lf 62127843434513) (lf 14020088513050675216444)) (node (node (lf 120407060603027) (lf 131953610063926) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 68725987057693) (lf 3490067)) (node (lf 319523) (lf 35738356244535) (lf 66528037642343) (lf 3293515))) (node (node (node (lf 11342520455) (lf 10469212184) (lf 11342520455) (lf 11342520455)) (lf 1417261) (lf 15638077639) (lf 1007715)) (node (node (lf 99516339626117) (lf 14362632278) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320592) (lf 132505178579089) (lf 140754267390142)) (node (node (lf 846764701413228692) (lf 15033983072) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116998273120764072) (lf 123710025097375) (lf 3309861)) (node (lf 88253503491431971867082756) (lf 12819325111) (lf 16712016041) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 774711505958748292) (lf 12819226783) (lf 1007723)) (node (node (lf 756683911430455428) (lf 12080021528) (lf 756683911430455428) (lf 756683911430455428)) (lf 90673421238059478307602444) (lf 127556637982856) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 876579) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 8855446076609906966672) (lf 17249050849)) (node (node (lf 86441664369572614550798358) (lf 1925315) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8254906427) (lf 14967038159) (lf 3408169))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 106115557105825) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 92369446043676) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 6241787981) (lf 8121147447)) (node (node (lf 118209782145171) (lf 123156577386536) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764670996) (lf 1605780) (lf 141303956119745)) (node (node (lf 53328528793625) (lf 15772418144) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 1859683) (lf 3424565))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 10920940888539839889416) (lf 1613893) (lf 16040714415)) (node (node (lf 7674638256168252850312) (lf 92369580261406) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 14027448519) (lf 2072827)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 93696104730988573316399126) (lf 1794139) (lf 3547567)) (node (node (lf 106113677910161) (lf 138554572243056) (lf 106113677910161) (lf 106113677910161)) (lf 106115557073053) (lf 127008828350631) (lf 3547567))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 13893165191) (lf 9445818464107210014896)) (node (node (lf 15944596496403) (lf 12080021539) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 15101206735) (lf 1153060609606910140)) (node (node (lf 981886983952621714) (lf 117660629778496) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115288719529) (lf 53332689936415) (lf 3473689)) (node (lf 1466531) (lf 34638576148511) (lf 8121032745) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 11806208975238779502624) (lf 2056427)) (node (node (lf 42333143965709) (lf 1597464) (lf 42333143965709) (lf 42333143965709)) (lf 12684992677) (lf 12175328519692063703106) (lf 1859795)) (node (node (lf 30238650343447) (lf 16107044899) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 6107586579) (lf 17249018049)) (node (node (lf 122606218076311) (lf 16644595832) (lf 122606218076311) (lf 122606218076311)) (lf 12550824091) (lf 8265145767599913156766) (lf 3162411))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 127005875364007) (lf 9445602264933595480224) (lf 62129856897103)) (node (node (lf 927837191354318991) (lf 10469531676) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226791) (lf 14027432133) (lf 2039929)) (node (node (lf 118209782145159) (lf 131952670539816) (lf 118209782145159) (lf 118209782145159)) (lf 103915996881045) (lf 103367511432038389123694614) (lf 3187075)) (node (node (lf 35736342732825) (lf 15435915366) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 13134604257418583752740) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 13758931077) (lf 62129856716849)) (node (node (lf 82814444134824463330082835) (lf 10603749406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446953) (lf 14966972615) (lf 2056379)) (node (node (lf 50029859659795) (lf 12214362166) (lf 50029859659795) (lf 50029859659795)) (lf 105015777091751) (lf 14967070875) (lf 3227913)) (node (lf 123705863938193) (lf 139100905971885) (lf 1044962122311188646) (lf 3293509))) (node (node (node (lf 13745036271621) (lf 117657408552976) (lf 13745036271621) (lf 13745036271621)) (lf 1925293) (lf 127008023109831) (lf 9445818463007429755056)) (node (node (lf 29139004497941) (lf 12885426211) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833297) (lf 123709085573265) (lf 17249034479)) (node (node (lf 85837127663781805736280076) (lf 15772155968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136902151184565) (lf 123710025195735) (lf 3440925)) (node (lf 3020234789) (lf 12953575611) (lf 132506789404841) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3506535) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 1441187619047604256) (lf 7584194605)) (node (node (lf 95118293082253) (lf 876568) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 1925325) (lf 8389599349)) (node (node (lf 30238650327059) (lf 16912449571) (lf 30238650327059) (lf 30238650327059)) (lf 6863008549520194945170) (lf 14698602707) (lf 141304224751857)) (node (node (lf 8191210140627843104910) (lf 126458199326806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738222026805) (lf 12986944728738600452128) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 565315) (lf 16175194343)) (node (node (lf 82209907429036952849072136) (lf 126454307012636) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16040452239) (lf 13758931085) (lf 140754200363192)) (node (node (lf 963870386419851398) (lf 105565196386356) (lf 963870386419851398) (lf 963870386419851398)) (lf 846776247694688404) (lf 122060220809366) (lf 3293443)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 1892455) (lf 3522871))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 101716705222793) (lf 56630687948871) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 126454441230366) (lf 14161191059) (lf 14161191059)) (lf 91882494649641645491191824) (lf 8781650092566125265038) (lf 68726792364093)) (node (node (lf 102815008792731) (lf 126456051843126) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530086) (lf 68725987057755) (lf 3457297)) (node (lf 1008911880453062800) (lf 9298023808194401632412) (lf 7584161895) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 131951059927056) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532067) (lf 14027382981) (lf 1007735)) (node (node (lf 99516339626131) (lf 1335363) (lf 99516339626131) (lf 99516339626131)) (lf 7084346957107568115856) (lf 14027432081) (lf 16040845503)) (node (node (lf 103914654638229) (lf 14362001475) (lf 103914654638229) (lf 103914654638229)) (lf 1116998273120780468) (lf 15101321431) (lf 3522847)) (node (lf 3557138469) (lf 12953575599) (lf 16712081641) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 106115691389105) (lf 8389500973)) (node (node (lf 112711552966797) (lf 16912449560) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 1925339) (lf 8389566517)) (node (node (lf 47832447049751) (lf 105564391079976) (lf 47832447049751) (lf 47832447049751)) (lf 11363716799950764785700) (lf 1720516) (lf 141304224686273)) (node (node (lf 35736342749213) (lf 136353804124246) (lf 35736342749213) (lf 35736342749213)) (lf 68723570860061) (lf 140752589668512) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 1614019) (lf 16175194287)) (node (node (lf 6493974569610265067656) (lf 136349911810076) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 5436465223) (lf 2056315)) (node (node (lf 2214797333) (lf 123157382692916) (lf 2214797333) (lf 2214797333)) (lf 11437512784544503578662) (lf 8120967255) (lf 3449251)) (node (node (lf 53330676293649) (lf 16644923512) (lf 53330676293649) (lf 53330676293649)) (lf 139100906021021) (lf 108203214782563847118569510) (lf 3408193))) (node (node (node (lf 10134610055) (lf 9663963152) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 12027664488512300269574) (lf 141303419363537)) (node (node (lf 12013756563) (lf 136350046027806) (lf 12013756563) (lf 12013756563)) (lf 106114751783057) (lf 62128917192781) (lf 14020088513050138345532)) (node (node (lf 120409073885339) (lf 136351656640566) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 68725718491165) (lf 3178773)) (node (lf 417827) (lf 35738356244511) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 92918464454789) (lf 10603446296) (lf 92918464454789) (lf 92918464454789)) (lf 3288703013) (lf 15637995657) (lf 1007699)) (node (node (lf 10537312389) (lf 15033172003) (lf 10537312389) (lf 10537312389)) (lf 1466419) (lf 16175079633) (lf 140753462083774)) (node (node (lf 846764701413228684) (lf 15435874371) (lf 846764701413228684) (lf 846764701413228684)) (lf 1531963) (lf 15101321375) (lf 3211559)) (node (lf 99517413531813) (lf 12819325087) (lf 1117024664621465768) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3424613) (lf 286727) (lf 286727)) (lf 810742502000967812) (lf 7084410014100092207262) (lf 1941739)) (node (node (lf 1155085) (lf 12214255640) (lf 1155085) (lf 1155085)) (lf 11879686309) (lf 127557309087880) (lf 2056419)) (node (node (lf 17044108140563) (lf 1925155) (lf 17044108140563) (lf 17044108140563)) (lf 3691405331) (lf 1728595) (lf 17249050817)) (node (node (lf 88521357615255) (lf 16107044931) (lf 88521357615255) (lf 88521357615255)) (lf 12819341499) (lf 122609976598687) (lf 3424553))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 141300197695649) (lf 1080994218401956012)) (node (node (lf 96216999387271) (lf 98966515908636) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 6241755205) (lf 7986798679)) (node (node (lf 100615985488007) (lf 126455112319016) (lf 100615985488007) (lf 100615985488007)) (lf 101716973740181) (lf 1761367) (lf 141303419248833)) (node (node (lf 35736342749201) (lf 131956428636256) (lf 35736342749201) (lf 35736342749201)) (lf 68723839311901) (lf 843875) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929608) (lf 5167947781) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 98966650126366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 14966989007) (lf 16980599003)) (node (node (lf 17044376608787) (lf 136351522422836) (lf 17044376608787) (lf 17044376608787)) (lf 105015777091763) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 123705863954577) (lf 138555109113976) (lf 123705863954577) (lf 123705863954577)) (lf 139101174472877) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 15503909063) (lf 8892402629997261095088)) (node (node (lf 29138736029715) (lf 12080930868) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 16174948559) (lf 140754468946108)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 136902151184567) (lf 52232909938719) (lf 3490073)) (node (lf 1859747) (lf 34638307647519) (lf 66528037642281) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 1441187619047702576) (lf 1941613)) (node (node (lf 9887797121270329483268) (lf 14362001432) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 1695949) (lf 1859763)) (node (node (lf 47830836387863) (lf 16107462768) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 1761491) (lf 17248952545)) (node (node (lf 7010483411371519295630) (lf 16912449603) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16845856923) (lf 1843297) (lf 3195179))) (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005338427527) (lf 9445602264933327044768) (lf 62129856897071)) (node (node (lf 927837191354310790) (lf 13087506460) (lf 927837191354310790) (lf 927837191354310790)) (lf 11745419407) (lf 15906513101) (lf 1693419988264583272)) (node (node (lf 819742003734659206) (lf 136350717116456) (lf 819742003734659206) (lf 819742003734659206)) (lf 846777897163571364) (lf 122609976631447) (lf 3195139)) (node (node (lf 53328528777241) (lf 15772467302) (lf 53328528777241) (lf 53328528777241)) (lf 68723570745373) (lf 13134604255219157598244) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (lf 101716168335497) (lf 1613957) (lf 62129722695729)) (node (node (lf 10134659219) (lf 13087522846) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 16040714439) (lf 16846119099)) (node (node (lf 10404369013426501156891) (lf 13087719478) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015777091735) (lf 14698569883) (lf 3293449)) (node (lf 123708011454621) (lf 139100905971869) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 22541666164741) (lf 123154966773776) (lf 22541666164741) (lf 22541666164741)) (lf 1433763) (lf 127007486173319) (lf 974965)) (node (node (lf 29138736029701) (lf 12886237248) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607913) (lf 132505178595473) (lf 17249034463)) (node (node (lf 85837127663781805736230924) (lf 131954281152576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136901614280873) (lf 15101321435) (lf 3490077)) (node (lf 29139809902597) (lf 106115691372719) (lf 16712016103) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3539303) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 1441187618913386528) (lf 68727060930637)) (node (node (lf 112710479126669) (lf 1925144) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 1794255) (lf 991349)) (node (node (lf 47830836371475) (lf 16912769148) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 14430134419) (lf 141304224751841)) (node (node (lf 8191210140627843072142) (lf 14362173526) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723839311931) (lf 123710025113761) (lf 3326251))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 581699) (lf 132507192058063)) (node (node (lf 82209907429036952849055752) (lf 10469859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8781505959783715618958) (lf 15906480269) (lf 17181909176)) (node (node (lf 1677910037) (lf 12080144436) (lf 1677910037) (lf 1677910037)) (lf 846777897163456660) (lf 118211594469526) (lf 3326211)) (node (node (lf 35736342700049) (lf 16107044971) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472891) (lf 108203214782563847118798918) (lf 3178813))) (node (node (node (lf 10134560903) (lf 9663873040) (lf 10134560903) (lf 10134560903)) (lf 128105521225897) (lf 47834057990151) (lf 13577312605488242360368)) (node (node (lf 10403111059) (lf 10604077086) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 1712209) (lf 14020088513050675347548)) (node (node (lf 120407194837147) (lf 12214689846) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530070) (lf 68725718605853) (lf 3522833)) (node (lf 1335331) (lf 9298023808193998979228) (lf 8121032807) (lf 3195211))) (node (node (node (lf 92918464454791) (lf 136349106503696) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 15637995717) (lf 974947)) (node (node (lf 10537312403) (lf 1597603) (lf 10537312403) (lf 10537312403)) (lf 8855301943827497320616) (lf 132506252353741) (lf 140754267521246)) (node (node (lf 6936696433977169445004) (lf 14362894422) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1116994424628740264) (lf 123710025162911) (lf 3178789)) (node (lf 3020201989) (lf 12953575583) (lf 136905372803241) (lf 3342687)))) (node (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 106115691389089) (lf 139104396091597)) (node (node (lf 918828891648401540) (lf 86871887822876) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 1053962173398220994) (lf 958517)) (node (node (lf 47832446984199) (lf 11274838056) (lf 47832446984199) (lf 47832446984199)) (lf 11363716799950764785684) (lf 1720468) (lf 141304224555201)) (node (node (lf 53328528793629) (lf 138552827412566) (lf 53328528793629) (lf 53328528793629)) (lf 35738221977645) (lf 1153045214564843680) (lf 3309873))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 1630403) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 138548935098396) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446959) (lf 7449747535) (lf 8389615707)) (node (node (lf 1677893641) (lf 126455917625396) (lf 1677893641) (lf 1677893641)) (lf 11437512784544503578646) (lf 6510272537) (lf 3482023)) (node (node (lf 88521357631633) (lf 16912449643) (lf 88521357631633) (lf 88521357631633)) (lf 106115557138605) (lf 128108608643271) (lf 3440961))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 8560118005452542083208) (lf 12027736546106338197510) (lf 141303419347121)) (node (node (lf 14161240211) (lf 138549069316126) (lf 14161240211) (lf 14161240211)) (lf 132504104607919) (lf 62127843418129) (lf 114852565098911132447113276)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719541) (lf 12839366271999406604316) (lf 3375385)) (node (lf 811043) (lf 35738356211759) (lf 66527500754985) (lf 3440973))) (node (node (node (lf 9731907717) (lf 286744) (lf 9731907717) (lf 9731907717)) (lf 4094042157) (lf 15638077637) (lf 1007667)) (node (node (lf 12147990677) (lf 15033720928) (lf 12147990677) (lf 12147990677)) (lf 3691421747) (lf 15101206673) (lf 137454927200446)) (node (node (lf 846764701413179532) (lf 15436636262) (lf 846764701413179532) (lf 846764701413179532)) (lf 4228358203) (lf 14967070935) (lf 3227943)) (node (lf 95119098552453) (lf 105015642808479) (lf 1925227) (lf 3514795))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 1581121) (lf 1958123)) (node (node (lf 15944059559941) (lf 12885426200) (lf 15944059559941) (lf 15944059559941)) (lf 12685025453) (lf 127557309071496) (lf 2056403)) (node (node (lf 30238247673875) (lf 1335403) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 6107619411) (lf 17249018097)) (node (node (lf 105014166282395) (lf 16107724912) (lf 105014166282395) (lf 105014166282395)) (lf 12685107355) (lf 14967038111) (lf 3457321))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 9445602264933595545776) (lf 1135037413930401964)) (node (node (lf 96217938927759) (lf 100066027552796) (lf 96217938927759) (lf 96217938927759)) (lf 11879702671) (lf 7315497029) (lf 7986798647)) (node (node (lf 118208171532423) (lf 11275165736) (lf 118208171532423) (lf 118208171532423)) (lf 103916265447573) (lf 6376054855) (lf 9482761497348356702400)) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 33538661785629) (lf 1053968771877191842) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331913224) (lf 1459208065340948484) (lf 1974385)) (node (node (lf 1204243) (lf 100066161770526) (lf 1204243) (lf 1204243)) (lf 62125695672337) (lf 16040730831) (lf 16980598971)) (node (node (lf 32437673631771) (lf 138550545711156) (lf 32437673631771) (lf 32437673631771)) (lf 101717107957927) (lf 14967070931) (lf 3490055)) (node (lf 123708011454623) (lf 139101174472861) (lf 1071984270166999238) (lf 3195205))) (node (node (node (lf 1122313) (lf 9664225296) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 14430036103) (lf 9445818464107209818288)) (node (node (lf 29139004465171) (lf 12214255651) (lf 29139004465171) (lf 29139004465171)) (lf 106114751766673) (lf 14027448465) (lf 139105000063164)) (node (node (lf 85835946946058649289785356) (lf 126456722931776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 136901614297257) (lf 52232641437727) (lf 3522841)) (node (lf 1351717) (lf 11732412989545260630046) (lf 136905372803303) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 1441187619047702560) (lf 8389533805)) (node (node (lf 9887797121271134789636) (lf 15033171992) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218149) (lf 1679555) (lf 1728691)) (node (node (lf 30238247673863) (lf 16643981347) (lf 30238247673863) (lf 30238247673863)) (lf 12550856883) (lf 1794259) (lf 17248952513)) (node (node (lf 8191075032088930599054) (lf 16913031292) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9224227824150620029082) (lf 6510321745) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 9445602263833815416992) (lf 13503521126143666798638)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14027432077) (lf 141303956185273)) (node (node (lf 963857191810515078) (lf 138549740404776) (lf 963857191810515078) (lf 963857191810515078)) (lf 846777897163571348) (lf 122609976533143) (lf 3227907)) (node (node (lf 35736342732817) (lf 131956831289446) (lf 35736342732817) (lf 35736342732817)) (lf 95507501207548606221221916) (lf 13134604257418180853796) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (lf 97318121808009) (lf 13758931077) (lf 13577312605488510992464)) (node (node (lf 10403094675) (lf 117658348077086) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 16040845519) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 117659958689846) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107859607) (lf 16846119067) (lf 3178765)) (node (lf 123708011454609) (lf 139100905906333) (lf 1071983720075411622) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 126453501706256) (lf 22541666230281) (lf 22541666230281)) (lf 1532079) (lf 127008023044231) (lf 1007733)) (node (node (lf 29139004465157) (lf 548899) (lf 29139004465157) (lf 29139004465157)) (lf 132503030800529) (lf 15101206733) (lf 17248936159)) (node (node (lf 103914386186389) (lf 136352327729216) (lf 103914386186389) (lf 103914386186389)) (lf 136902151184553) (lf 123710025195679) (lf 3522845)) (node (lf 3557105701) (lf 106115691372703) (lf 136904835915945) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 106115691421881) (lf 68727060930605)) (node (node (lf 112710479093893) (lf 16107044888) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 1925327) (lf 8121131061)) (node (node (lf 47832446984211) (lf 98967321215016) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 14698569875) (lf 141304224751809)) (node (node (lf 1318945) (lf 15772336214) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 140752589668560) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 680003) (lf 132507192058031)) (node (node (lf 114910844559503) (lf 15771861020) (lf 114910844559503) (lf 114910844559503)) (lf 1450033) (lf 1062963875027648652) (lf 16712007864)) (node (node (lf 1677910025) (lf 13087703092) (lf 1677910025) (lf 1677910025)) (lf 1499191) (lf 122060220711062) (lf 3350935)) (node (node (lf 53328528744465) (lf 16108052592) (lf 53328528744465) (lf 53328528744465)) (lf 103916399665309) (lf 108203214782563847118798886) (lf 3277119))) (node (node (node (lf 11208302727) (lf 85771570872336) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 56630151012359) (lf 13577312604388730732592)) (node (node (lf 12013723795) (lf 15771877406) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 62128917192783) (lf 14020088513050675347516)) (node (node (lf 102814874558611) (lf 15772074038) (lf 102814874558611) (lf 102814874558611)) (lf 828762948696850582) (lf 68725987057741) (lf 3358995)) (node (lf 303139) (lf 1564735) (lf 7047274537) (lf 3244363))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (lf 1053944579064430754) (lf 13356277897) (lf 974899)) (node (node (lf 12147925139) (lf 14362001443) (lf 12147925139) (lf 12147925139)) (lf 8855234388183685070992) (lf 123709085556881) (lf 140754267521214)) (node (node (lf 720662262378037388) (lf 15033172035) (lf 720662262378037388) (lf 720662262378037388)) (lf 1116998273120780456) (lf 15101321423) (lf 3227941)) (node (lf 3557072901) (lf 105015911309471) (lf 16175145129) (lf 3408225)))) (node (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (lf 96218610196615) (lf 141300197744817) (lf 139104396091565)) (node (node (lf 918828892453707908) (lf 10469269532) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 1679437) (lf 8121147495)) (node (node (lf 100615985488019) (lf 13087604776) (lf 100615985488019) (lf 100615985488019)) (lf 11363716796102272647188) (lf 14094467220) (lf 141303956250849)) (node (node (lf 18144022437905) (lf 126458870415456) (lf 18144022437905) (lf 18144022437905)) (lf 35738221977629) (lf 1153045214564843680) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 1728707) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 10603487262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416605737) (lf 7449731143) (lf 8389615675)) (node (node (lf 2214797321) (lf 12080472116) (lf 2214797321) (lf 2214797321)) (lf 11437512780695877238806) (lf 8120885273) (lf 3514795)) (node (node (lf 106113677910173) (lf 16913358972) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 131407277777095) (lf 3473729))) (node (node (node (lf 11208417415) (lf 92368640737296) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 14430101703) (lf 141303419314353)) (node (node (lf 7748434236364146507923) (lf 11274616867) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849681) (lf 62128917192721) (lf 14020088509751603462204)) (node (node (lf 981871590655615122) (lf 12885450816) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 1826911) (lf 3408153)) (node (lf 1351843) (lf 35738356211743) (lf 8121098345) (lf 3211601))) (node (node (node (lf 11342520453) (lf 1335320) (lf 11342520453) (lf 11342520453)) (lf 7315267629) (lf 127557309087940) (lf 811059)) (node (node (lf 12147925125) (lf 15435874339) (lf 12147925125) (lf 12147925125)) (lf 3959857203) (lf 16174948497) (lf 17249050873)) (node (node (lf 1302559) (lf 1925187) (lf 1302559) (lf 1302559)) (lf 4094124059) (lf 122610245099679) (lf 3309863)) (node (lf 99517145063557) (lf 12819292335) (lf 893035) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271e0cd83df081d 0x151c1ad852d0b15 0xf2419a45478d1e 0xd524e4c0f90402) (w 0x7fc19a49cb8612 0xa340ba49cd81f2 0xfcc13b49cf8516 0x1c442d049d187d6)) (q (w 0x200e424880293a7 0x12cc04e49d5903e 0x275e2c18530813b 0xcfa3f1c8530fc5) (w 0x1eaa4ecc5b90cfe 0x212442349db90a6 0x277e34386f493bb 0x5dc0be838702c5))) (q (q (w 0xfc07a801a93c3 0x14724f1c51b0a3a 0x279e37089e58d0e 0x46c4f4c2fd0679) (w 0x27b636186e093d7 0x27be0a880f302e9 0x27c62b8845f0a6d 0x3fc4f9c44d0a3d)) (q (w 0x207a4fbc68713eb 0x3ac18e49f993ba 0x27f637f89ec93f7 0x25924ffc945128e) (w 0x25c2500c7170e2a 0x280650089a90e46 0x1b92501c5a50b69 0x25ba502c6c30e0a)))) (q (q (q (w 0x281e4d388db038e 0x1dae3d1883b0ed5 0x25c2504c8490f75 0x165a505c70b0dfe) (w 0x1b0c3724a0d89f6 0x28461e08a04941f 0x20ac3414a139136 0x17b435b482b8e8a)) (q (w 0x1b0c1e586e4942b 0x100c13b4a178e06 0x286e37f86b09433 0x26a44d38a1d8bda) (w 0x20ec3d14a1f933e 0x14342c385329443 0x289649c88c51447 0x1bda513c9db0f3d))) (q (q (w 0x17e435c4a298c66 0x28b620083549457 0x5b60b6876b0641 0x1fea190c2250b95) (w 0x28243d047fb8ffa 0x28c618c840b145f 0xc7a519ca231335 0x14d251ac7390f42)) (q (w 0xdbc44c4a3788ca 0x146a51cc881110e 0x1b0c3714a3b8892 0x28fe2338536947b) (w 0xdb45154a418b0e 0x29163818a0e9487 0xc8a523c9db0f71 0x102c33887bd1442))))) (q (q (q (q (w 0xb8413b4a319462 0x292e22485229493 0x1682526c7ab0675 0xbf418f4a4f89f6) (w 0xc8c338831894a3 0xc8e2fc86b68633 0x1f62529c73f0ed9 0x98c24587930fe6)) (q (w 0x295e111835694ab 0x296607b830d065d 0x6a52dc0f70035 0x7ec19a4a5d88ce) (w 0x29861e086e494bf 0x1e52531c3910dc9 0x20da3cac2630e6e 0x1472532c7a11092))) (q (q (w 0x19fc2d64a678a1a 0x29ae1e686e494d3 0x1212536c6c704ed 0x9da537c4830956) (w 0x21243d04a71850a 0x24444c5801a94e7 0x29d63fe87a69317 0x148a53bc4670a69)) (q (w 0x225a53cc44901ea 0x8942e64a7b8bbe 0x29fe10e835894fb 0x1052540c3f904ed) (w 0x10f452e4a83945e 0x2a1630686e894bb 0x1ef4543c83b1071 0x104c545c6ad1513)))) (q (q (q (w 0x2a3e2b58a3e951b 0x2004548c8531015 0x2a5636285509527 0x97a3c9c79304c5) (w 0x20f254bc5f1044e 0x1cf641186ad0e7a 0xcba54cc4b10cc1 0x5642a84a9b81fa)) (q (w 0x233400d41598a2e 0x291c20748cd9182 0x2886510884a953b 0x296a54fc83b1095) (w 0x2a0c18c4a5b81fe 0x1b7a541c1ef0596 0x26642ac8aa18c1e 0x212c37f8707133a))) (q (q (w 0xbf418e87a30e76 0x1cee34e8225129e 0x2664541870b12c5 0x1cee39d89210e0e) (w 0xe7c4ce871712c5 0xf429147a38756 0x3ac3d1873a9547 0x1cee0d686b11272)) (q (w 0x14742878a4b0939 0x78439d87a394b6 0x3ec291473b932e 0x127400d8449154b) (w 0x2a9e4f1850f0a22 0x11944cb873b115e 0x18c0f0843d08c2 0x28bc18e473b8b82)))))) (q (q (q (q (q (w 0x119439d888c9553 0x2aae0cb84148e77 0x2212556c50d0a65 0x211a557c88306c2) (w 0x2ac62078a099412 0x2ace3d088490f05 0xb2c2f0831b0482 0x20ec3de4ab583de)) (q (w 0x1d0c3f54ab78f0a 0x1e2a55cc7b30a56 0x164436f4abb9082 0x1d143dc8845081e) (w 0x10522c8c33b0f56 0xb3c0dd80e11552 0x13cc42a8523157b 0x160424e8449090e))) (q (q (w 0x183c2c883df10f6 0x226c37e83a10d36 0x81c21e86ff0d96 0x1aa429e88950d62) (w 0x1c1c44b459185fa 0x93411082770b22 0x17140f0888506e2 0x22542e086b10d6e)) (q (w 0x101c39d853d08c2 0x2ad444b4591862a 0x12c455245c58e0e 0x1444373849d0036) (w 0x21e436389e30a1e 0xe441d0839f1136 0x6cc5414abf912a 0x148c07080fb10f2)))) (q (q (q (w 0x2b062248713112e 0x2341318abb0e9d 0x5ac15c82c9057e 0x1cfc3dd876d082a) (w 0x211c42781430e72 0x6cc1ea86d9071e 0xdec20381650ab2 0x2345528878811b)) (q (w 0x6c00e8ac11136 0x224c43e86870a22 0x76224849f062a 0x1ac400e86cb0d21) (w 0x1a4200ecabf0d3a 0x7424e850f0d9a 0x1a7455f85c50cfa 0x8ac1a3888104ee))) (q (q (w 0x78421e859106ce 0x1ac42e18063040e 0x118444a85c10d6e 0x1a4200ec73b0a7a) (w 0x5ae287808d8d92 0x1c1c0d98a83112d 0x148c07080fb10f2 0x112428d85110036)) (q (w 0x8c41a3816b093a 0x1adc35881e1046e 0x225a0b5c265112a 0x13c442a8523157a) (w 0xd1e224848709e6 0x1a4418980d10a39 0xd1c24e850f0d92 0x89444282fd0d3a))))) (q (q (q (q (w 0x7840b58881049a 0x9a418a88950d6e 0x1b9c311849c82d7 0x21e44f186870a1e) (w 0xe441d0839f1136 0x78421e801d02d6 0x22542e185c100c6 0x7639d853d08c2)) (q (w 0x5ae1d086ff1135 0x127443c850f13c5 0x5ac20783470366 0x1eac3a287b90d3a) (w 0x1aa417e833b049a 0xf5c1a5888506e2 0x78421e8315003a 0x1ac435b8063040e))) (q (q (w 0x14f423088950b82 0x220a00ec4070e76 0x78421e801d0f46 0x14f4230889500c6) (w 0x1c2c443401d8e76 0x1cec29e86b1003a 0x7843d1401d8b82 0xfc066801a82d7)) (q (w 0x152428d851d0a66 0x69c43d43478a1a 0xf5636186f48697 0x1c3c788330e5d) (w 0x16461e582768a93 0x20842e1c83b0f09 0xee61dc85908b8b 0x1b5a2c8c2fd0635)))) (q (q (q (w 0x19e42d546cd908e 0x1cfe18483308e77 0xcea3a7c1550aa1 0x25405e476d85fa) (w 0xeec1e782768f0b 0x1e8e0f785ac8777 0x1fa239ac7370e69 0x1f424347378ffa)) (q (w 0x1fa60f782408f57 0xc3c13b49e38bc2 0x220c55789ca954b 0x2ac436c4aaf910a) (w 0x2aee517840e9563 0x188424e4abd863a 0x10f433486630986 0x19a41448660957f))) (q (q (w 0x27ae35489ea9583 0x2b0e3308ac10c4d 0x1b5a562c6cb04ed 0x1a6c20a8ac79412) (w 0x185c36b4ac98742 0x1b3639c86cc9597 0x2b223b3c7430ecd 0x1a566c2cb0c1e)) (q (w 0x2932397c7310e5e 0x12b431347318e8a 0x6423a2c6630cd2 0x1e5440d4a4d82a6) (w 0x2b461d18395159f 0x7841158aa506a9 0x2b56184832c95a7 0x1eca3c4c7430f11))))))) (q (q (q (q (q (q (w 0x88413b47b38e86 0x1ea63a187a895af 0x1cfa2a4c54904c5 0x1e3c131473f86c2) (w 0x2b6633f833a8f1f 0x16a256dc3d70df9 0x1f5c2454add8cf2 0xec61d882768faf)) (q (w 0xede1e483b704ed 0x208a56fca090dbd 0x1fe63fc8823904a 0x2b8637f87071385) (w 0x2b8e36485810e9d 0x1e0a572c2cb13c5 0x1d0c4144ae79006 0xcba3a1c7c10cae))) (q (q (w 0xa2c1974ae9807a 0x36e06d831295d7 0x272a576c36115a9 0x1ca40034aef86c2) (w 0x1e0c12047298e56 0x2bc641287868e57 0x21aa562c60b1589 0x20ec3b04af380de)) (q (w 0x1aa41ef83408ec3 0x2bde36186f695eb 0xce61a086770671 0xd064b18365129d) (w 0x147257cc2fd067d 0x11840b54afb81c2 0x1ada0b5c063087a 0x2bfe2e08afd86da)))) (q (q (q (w 0x1bf2580c2cb1591 0x10f45534b038802 0x302553c06303c2 0x19f436c4b058126) (w 0x1ce43d08847063a 0x1d9453a831c8e73 0x144418886908f43 0x29d61fd86fc908f)) (q (w 0x63a583c8530f01 0x2aec18d418f819e 0x2c2630786d49577 0x2c2e1c6838b0d21) (w 0x2c3630b83a90dad 0x105253ac6cb14e9 0x20944264b0f8592 0x2b9433e87870dae))) (q (q (w 0x183c1d0869b156a 0xec61de83b08f0f 0xc72145c28b07a5 0x291c19c4b11944e) (w 0x17043584b138826 0x2c5e2ba8598962b 0x90258cc4430a45 0x2a9c4584b1b8f12)) (q (w 0x2a9e00e89a301d6 0x1adc1b087871275 0x1c1c4d285c1040e 0x1c2c4b286ff1352) (w 0x2c7600e8b150e12 0xc5458fc3710d6d 0x2c543858b1d0b82 0x143428f45c1846e))))) (q (q (q (q (w 0xe940d58414963b 0x17040b5893a9643 0x2c54384801d1346 0x2a9c588833e82d7) (w 0x81c34d83a105fa 0x1c2c4b286ff1352 0x5ac491822512a2 0x170658a8709003a)) (q (w 0x4442e08aff1275 0x248c11289510d52 0x2c54384801d02d6 0x1c2400e8461111e) (w 0x2c543848991162a 0x16a20b5c465003a 0x19fc2d545c18cea 0x198a57fc31f154f))) (q (q (w 0x4ba58ac669095a 0xec2591c0170026 0x2c96216842905b6 0x10a421782e713a1) (w 0x2ca627e8480964f 0x120424184fb0bf5 0x2cb639186b49657 0x2cbe0058009025d)) (q (w 0x9da598c09302f9 0xa1c17b4b338c82 0x2cd621684290552 0x2bb259bca9f1009) (w 0x14d2574c30915d2 0x2cee0918b398a2a 0x262a59ec50d0a69 0x1be259fc05f0246)))) (q (q (q (w 0x5825a0c3f10ae6 0xf0c13b4b438a1e 0x15ec37c4b458766 0x1f1e42187c6968f) (w 0x2d26030806306ad 0x208252dc43d14b5 0x16dc40786511076 0x2d2e340852a901f)) (q (w 0x10b25a6c9d50ca1 0xfb45a24b4f85ba 0x16825a8c42d085e 0x20ec4024b5389de) (w 0x1b7459b85aa900b 0x1b7634c861b03d6 0x1b8a41dc5f3136d 0x20944084b558c1a))) (q (q (w 0x2d5e2ba859e9023 0x166a36ec3ad0db9 0x2c1c4054b598ad6 0x2c1e30786d69017) (w 0x201a5adc6290de9 0x179c35c4807904a 0xcbc1c2828a96bb 0xa8c216428b8662)) (q (w 0xad605382b496bf 0x20e25b0c22b06a5 0xfa413b4839953e 0x54e0a9838e953f) (w 0x16b25b1c3f106a5 0x1c445a04b658886 0xd4402f82309683 0xa945384b678556)))))) (q (q (q (q (q (w 0x2da602c85ca94e3 0x27e636a89f90cad 0x2dae2e786850ded 0x27a5b6c4ad0b41) (w 0x1cd40034b6f896a 0xfb45af83528e6b 0x2dc627e80c296bf 0x30a5b9c0a70329)) (q (w 0xffc5404b758146 0x2dde13783d29503 0xd4a5bcc6290ded 0x1b0c1ff86f7055e) (w 0x272c155835696f7 0x16942db42ab8612 0x2dfe234848496fb 0x14ca575caeb0661))) (q (q (w 0xb244394b818ae6 0x1f0c3e04b838596 0x2e1654089ca8f83 0x16e25c3c03902f9) (w 0xb3444b4b898b4a 0xfc44e54b8b90aa 0x2e3e05484d2971b 0x2e461848b7b0771)) (q (w 0xcc25c9cac50ded 0x2a4c2d64b958406 0x13ec2f48484972f 0x15c02e80ba9733) (w 0x4cc00881309737 0x4ce02f83528263 0x9da5cec2a91589 0x2ca25cfc3c5076a)))) (q (q (q (w 0x21414a4ba188a2 0x10425d1c60d03ce 0x25b25d2c60f15be 0x2ea64328ba7859a) (w 0x2e623b9c7c30ee5 0xe944534bab88d2 0x18ec5624bad92ba 0x104a5d7c6fb0df2)) (q (w 0x28645d74bb18f82 0x10ba50cc63314ea 0x1be25d9c3bd05d2 0x2ed6562827707f6) (w 0x2ede01c828d0405 0x2d9a04ec03b0139 0x77c5db4b6783c2 0xc4e0f18312976f))) (q (q (w 0x1912238c43d08e1 0x11042d346458c0e 0x8c60f082308b4f 0x8ca11ac1e10469) (w 0x1814312423383c2 0x189e30286268c4b 0x812101c1df0405 0xe2c06d420583be)) (q (w 0xe2e1ae8b8c81b7 0x85a538c1df14e1 0x76410d421783b2 0x8660ec82188437) (w 0x117222dc43508b5 0x75c0fc445d886a 0x18be300862e83f3 0x18c2223c433088d))))) (q (q (q (q (w 0x1a5c52846318c02 0x29060938a4094a3 0x2ba254bc079152d 0xdac5964ae986c2) (w 0x2ee61b38322971b 0x2afa57ac11b15e9 0x12641a34abf84d6 0x2e9634c8ba4868f)) (q (w 0x1a399c733000d 0x1d0401640078e5a 0x1463a38050805b 0x32a396c7570195) (w 0x1e2c13140cb8eb2 0x1d1e3c682628e83 0xa0a131c79104c5 0x1e6414147578f2e))) (q (q (w 0x1d663e9848a8507 0x122a3c5c7d50915 0x1f6c245478d8fb2 0x12a63ee84a88917) (w 0x15123c8c7ed0a89 0x20b434145458fde 0x1e6641886828f2f 0x1cb2341c82f0d05)) (q (w 0x21243ab472d90a6 0x1e4642487908eaf 0x1d4a3cbc8490f2d 0x1ff43b24753904a) (w 0x1dc63fe87708ecb 0x32a028c7fd00a1 0x1ff42a240cb8ffa 0x1dbe3e1876e8a8b)))) (q (q (q (w 0xb23aac7c30ea9 0x1f0c141402d8f86 0x1d0642087408507 0x1a3acc8410eb1) (w 0x210c3a340079086 0x1e2e421878a8e8f 0x1dda3a5c8330e95 0x20cc3be47779066)) (q (w 0x1f0e41987c88efb 0x1d32131c81904c5 0x1fcc3b4474d8fe6 0x1f263f987ca8ed3) (w 0x1cca3e5c7f30fc1 0x1fcc3c647338fe6 0x1f4e4c1801a8f1b 0x6a21fc43f0035))) (q (q (w 0x23c400d443b8876 0x1f664c0801a8fab 0x6a218c4310035 0x110400d443d887a) (w 0x123e247801a8883 0x6a24cc4990035 0x258400d47db923e 0x1f864c7801a8fbb)) (q (w 0x6a3f6c9870035 0x253400d47ef92ea 0x1ff64be801a8fe7 0x6a40cc88b0035) (w 0x24dc00d482592f2 0x20be434801a905b 0x127200dc8ad0035 0x23d424e40198032)))))))) (q (q (q (q (q (q (q (w 0x3e007849c9063 0x20c200ac0150939 0x24243e9449d9212 0x169e0f285a68fa7) (w 0x1f5206dc1e301b5 0x241c3ec47d583aa 0x10c647984308fb3 0x1f6a220c1e50881)) (q (w 0x23b43ee47db91c2 0x1f8648a87e08fbb 0x1fba3f6c90d0fd9 0x23a43f947ef91f2) (w 0x1ff648087fc8fe7 0x209240cc87f1031 0x2394416482591fa 0x20be42e882e905b))) (q (q (w 0xd6200dc8a10035 0x1a7455a483195a6 0x21060f78afe9067 0x210e00a800f087d) (w 0x212628889df0c72 0x16c2429ca8b0829 0x29a418d485d83de 0x15dc421486983de)) (q (w 0x143c302861d1092 0x210e28e89e70a22 0x148c288844d087d 0xe8445e48498a3a) (w 0xbfc2a4488b873e 0xcc10148ad8602 0x21a2474c33115d6 0x21a634e8a731006)))) (q (q (q (w 0x3c00a80191315 0x200c2d548f19376 0x105433c87bb11eb 0x1a740f7860f159a) (w 0x2a9c18d49078bc2 0x214442587a9100a 0x7bc2f0860f0dae 0x46c19e491f8d36)) (q (w 0x1a64583493787be 0x25863d9833c929b 0x25d62b685770029 0x18944bcc2910dc9) (w 0x148c258868712fb 0xcba4c0c9e70a3a 0x1a243658aeb07a6 0x1ab4532831c9307))) (q (q (w 0x2a041aa498785fa 0x279e221851e931f 0x29963568a89081d 0x29a627d85f70909) (w 0x2a262f586330cc5 0x2a9e2b385650f19 0x271a546c2cf1519 0x7fc1984a8b9516)) (q (w 0x17542ef89ae956b 0xe841d288a4959b 0x25f64be86e095a7 0x2bfe2bb84e90b2d) (w 0x2c1e28d84b112f9 0x1cb25ddc9ed0d86 0x2c444f5472d828a 0x17225dec3df05fa))))) (q (q (q (q (w 0x2f063198bbf844a 0x91c2e2c5c50cad 0x2e725e1c06f09be 0xb345e14b9d850e) (w 0x1e9440385aa9787 0x178448f831b0cf2 0x2f1630781ef0d3a 0x10a416d82e7153d)) (q (w 0xfb42164a9f885e 0x2a7c5cf82db178f 0x2f2e34486e49793 0x1eec434850d13cd) (w 0x2f36541841501c2 0x241e16583a1120d 0x19f45e24bcf8372 0x2e6c1ab491f923e))) (q (q (w 0x2f460668534978b 0xcb25e9c3910829 0x1f142234bd5807a 0x16a43ac81f117af) (w 0x1af42ab84d70b56 0x253436f86570cf2 0x1efc40189dd1046 0x1a642f084150f76)) (q (w 0x5f23acc2cb0c1e 0x1b525ecc335176e 0x200c4ee85ab0cf2 0xa3c3124bdb8d32) (w 0x2f7e0dc875897bb 0x1ba4372828914d9 0x82c10885488513 0x2f8636186f894db)))) (q (q (q (w 0xcbc01e828f0405 0x1ba43728689065a 0x2f96083872e97c7 0x2f9e26b84db0915) (w 0x1a425f4c20f16f9 0xc2c0a9452d8a5a 0x2fae165841482a7 0x2fb62ff86010ca1)) (q (w 0x2fbe0ec81d70481 0xc3428a812101bd 0x262a5f8c0f302a2 0x1a439a4bf380ee) (w 0x41c19e4bf580da 0x8243ca87350606 0x9140f881eb041a 0xc1419e4bf7848e))) (q (q (w 0x2fda083c10717f3 0x23c2083c10717ea 0x79c1994bf58afa 0x2fee36386e497ef) (w 0x1c142c383f517c1 0x2ffe259809e97fb 0x14ca600c0ff0fb9 0x83c2dc4c038252)) (q (w 0x10c2603c5a5180b 0x1472604c0f701fe 0x117c4eb4c0b81fa 0x33c07f8a5c981b) (w 0x15f42a8851d0a62 0x24446068a3b11e2 0x1cca607c6c30a1a 0x16142984c1181c6)))))) (q (q (q (q (q (w 0x27d421e4c1388be 0x14c429984670242 0x643ee4c159222 0xcfa60bc00f002a) (w 0x1f40624c19841a 0x1dc5ba4c1b8122 0x30761fa842a96eb 0x307e0eb81dd0b55)) (q (w 0x1a42087c10f17c9 0x49c51f4be5861a 0x30562868c14947f 0x266a610c7730305) (w 0x16a2607c541181e 0x10e44c68c238c1e 0x1ed41d74c258866 0x1ed62868c0a875f))) (q (q (w 0x309e2868c0b1151 0x1b6253bc12714ed 0x121a614c39b0d7e 0x2dd44c54c2b889a) (w 0x1ed445d4b759836 0x15044cd81ad185b 0x30c62ac8c2c985f 0x119c2d38be51315)) (q (w 0x164c2af853108ca 0x1aec35e879517ce 0x26e448786d51852 0x1a6430789891376) (w 0x2904090898a97cb 0x279c2d44a339466 0x26c44c585a501ee 0x14344fa846508ce)))) (q (q (q (w 0x14342af853093cf 0x19c0a04c339336 0x112428f848101c2 0x14d42be810311e2) (w 0x30d626a8c0d0a62 0x20144f38c330b26 0x2f94428884b0ece 0xb046168c2f0d32)) (q (w 0x27d42f0860f0576 0x143460789c51862 0x146a5f2c5411336 0x19e42d48c2d8886) (w 0x1fdc40189dd0daa 0x17842868c3117ca 0x271434c860f1336 0x266a5f2cc0f0a82))) (q (q (w 0x82c4074a339466 0x30de33c86730c5a 0x1fec4f38c330b25 0x195c40f88271006) (w 0x3dc5f948279336 0x23c4224851f0902 0x26c423285310afa 0x2f9c43a8795186e)) (q (w 0x26e448784d509be 0x143460689f51312 0x1ed445d83ad104e 0x1b7c36a86bd0702) (w 0xe0634c860f1336 0x208c4f38c350cad 0x212c4268767100a 0x1434617838110a2))))) (q (q (q (q (w 0x1a64307899b0bc2 0x2f946078541138a 0x15044cd89c51862 0x18a43334381981e) (w 0xccc1848376904f 0x6b461349e7866a 0x1c3c60e4be58372 0xb4c3a0879a97e7)) (q (w 0x1e6e232853085a7 0x303e22387350f99 0xad260ec4330052 0x10045f042b587fa) (w 0x109c1de8bae985f 0x30c6387835d07e2 0x90a619c29b0675 0x2fca61ac1d903ae))) (q (q (w 0x2b7436a41c38386 0x16e25f9c6190942 0xa645be404d809a 0x201c41e4c37853a) (w 0x12e025804c9873 0xcea026c4a1088d 0x18cc3344c3b87ae 0x30fe2d285a8987b)) (q (w 0x31061ae83c115a9 0xcca621c7c7088d 0x11942e34bcb9796 0x2e2634f8b88988b) (w 0x311e30d827d0dad 0x10ea624cadd0dad 0x1ed444e4c4b8082 0xe541ed840e989b)))) (q (q (q (w 0x186c39d8c46989f 0x31460138242988f 0x1be437e86330e4d 0x7c4036824698a7) (w 0x315e34f8b7c98ab 0x1f8262cc7b5114d 0x2bc41224c5b81fe 0x18cc2e64c5d8ec6)) (q (w 0x312e0ef8c4a98bf 0xcfa60bc96b182d 0x18e41ea4c618216 0xf2c30f8a3c98c7) (w 0x2a427680c098cb 0x319e03b848089db 0x10f2634c20706b5 0x13542424c6b8032))) (q (q (w 0x1bf45b3853898db 0xae415f879298df 0x18dc11585c898e3 0x30c41748bae98e7) (w 0x1fba618c70f07e2 0x265c00c800f002a 0x31de0de8b7498eb 0x171a1f3c7b707cd)) (q (w 0x119431985390d16 0x2adc12247b78bd2 0x8241ee8c798826 0x2d9c34286fc98f7) (w 0x18cc62f87b70b8e 0x2bac5ca47b788ca 0x2e564fa830d01ee 0x14d263ec4670a61))))))) (q (q (q (q (q (q (w 0x147263fc4670256 0x31fc4c58c8181ee 0x1202641c50d13ea 0x15447884f10892) (w 0x303429885350afa 0x262c642c4670a1a 0x27d46418377172a 0x266c48882370a1a)) (q (w 0x320e2a083811382 0x2eba643c6a717d1 0x912644c70f13a2 0x27445c94c8b9016) (w 0xb7638782e905ba 0x256a5c9c6870a35 0x32362af89111862 0xb4a3dbc5e90f6d))) (q (q (w 0x209a169c3e307ca 0x20442d58be90c1a 0xce43d687af1006 0x1a9c2d2823f05a6) (w 0x127c47842d3841e 0x1be452a86390d92 0xf5c1f183e50df6 0x209e4c489b9121e)) (q (w 0xa4c196841d0189 0x1bd437d86670d12 0x9045f481e70c52 0x323e3d78af11022) (w 0x158c16988270672 0x70c46d810b0ac2 0x19c037887509fe 0x9e420389b9121e)))) (q (q (q (w 0x271434c82e9077a 0x26ec2af8c8918ca 0x1a9c4e0870f1222 0x26451941c3841e) (w 0x1e2412181e7052a 0x2fa447888150c42 0x1be431486390d92 0xef438783f50df6)) (q (w 0x24444dd8c8905d2 0x1edc4d8820f0d4e 0x266c64682370abe 0x11444ef85308133) (w 0x28ce5f485b90c52 0x209c19c87af1022 0x236c08585610ac6 0x9e438781c30132))) (q (q (w 0x169448889bb1912 0x1edc4d8820f0d4e 0x270464682370abe 0x1edc4d885d71336) (w 0x157c4e0899b046e 0x70e59b85a88133 0x1a6430c84a10daa 0x2cde60a88da904f)) (q (w 0x320c1c085410131 0x120401888e88133 0x2cfc478844b09e2 0x2d8c2be85830a5e) (w 0xc241ae8c310716 0x12fc2dc452f9222 0x1a9c2d285d717d2 0xf942a44b3f841e))))) (q (q (q (q (w 0x318419c8303060a 0xb4c6478c158216 0x1a4037887509fe 0x26e4487806700da) (w 0xef413c84071312 0x83c35385d705d2 0x322463289c50d32 0x270438789111376)) (q (w 0x3845fb42d38216 0x31840a0824305f6 0x42c3d987670f12 0xba440a8a3285d3) (w 0x32241de870f05a6 0x16942eb89111376 0x1edc4d8820f0d4e 0xb4e59b82371382))) (q (q (w 0xba62f486331629 0x7ac120827f0b55 0x200c6308c150ce2 0x205440687b30f12) (w 0x1a642a286829467 0x142c35e85530296 0x1c3c589c5060a 0x116c33387cf0c3a)) (q (w 0x2fa42dc8b3f0c52 0x26244dc890f1466 0x83c35385a5093e 0xba44d880078bae) (w 0x1a4037887505e2 0x52e278870f00da 0x1c3c31982dd05d1 0x28422b805085d3)))) (q (q (q (w 0x90c15b81f1000e 0x20544098789048a 0x1e107810b167e 0xf9431781eb159d) (w 0xce45f482430606 0x276c5488af118c2 0x1a9c085875d0ec6 0x112428f4051841e)) (q (w 0x504070850d0143 0x175c003805088af 0x52c17489b108ae 0x236c478810b09e2) (w 0xb4c2be85870b06 0x8dc387852f12b6 0x26ec4dc890f1222 0xe042a089c11336))) (q (q (w 0x1e6a003c0991906 0x1f4422d40518a1a 0xbc427f8b748133 0x25bc46d887517e2) (w 0x6e40d181b71176 0x27040038197035a 0x1e1c085411336 0xd8456a8ae90405)) (q (w 0x6de31b85cc8297 0xb4e37a86850b8d 0x2eba174c7b31029 0xe9455843818806) (w 0x2b1c20744578ab2 0x1a0e15c8c7a8a5f 0x18d43c5c4610b99 0x1cc639887809467)))))) (q (q (q (q (q (w 0x77461a8ae70b59 0x3845334ab183ae 0x2b9e38386b0958f 0x16e259bc5871195) (w 0x1694353820f1916 0x1d940a04b758bae 0x28f637f8a3c975f 0x1bd25f8cc4b0a3d)) (q (w 0x77c1964bf78c16 0x181c5fb4c1583c6 0x312e344833097ef 0x6a63dc7210d69) (w 0x2272641c0fd01fe 0x322e07e8c83024e 0x31ae22f846718d5 0x1694646c6a71809))) (q (q (w 0xe945ef4c8f901a 0x324437f88dc9923 0x2354626870711b2 0x5d246ac8c91196) (w 0x1a649c333176e 0x543f64c958e0e 0x18c264bc9b70032 0x83c10484d7159e)) (q (w 0x208c19c86570ca2 0x104c3dc87bf13b6 0xb2c30783950746 0x227c45c8bdf0bc2) (w 0xf7c3da88b51156 0x1ed445e48b58216 0x1bfc62c8c27116a 0x135c5688630959f)))) (q (q (q (w 0x194410782090eb2 0x309460f8bed0cae 0x276c40188230672 0x104c3dc87bb0f7e) (w 0x1a642f082cb0c1e 0xd8464a8ace95a3 0xcf264ac00711aa 0x326e3dc8c9993b6)) (q (w 0x115c207867d0ce6 0x324264ec3a50d32 0x25744ac894b12aa 0x32745704c9f9292) (w 0x328637785cc993b 0x3242651c46500a2 0x328c4d9897b1356 0x276c19c8207041e))) (q (q (w 0x327416584130f72 0x329608586ff07be 0xc3400c83470d21 0x169c030843d093e) (w 0x144556853114aa 0x27d42af85610ac6 0x3dc21e43478a1a 0x121c23f851f00ee)) (q (w 0x2f9c2a18c170892 0x25a44af89f509aa 0x19cc630454391da 0x2f6c36a82390cfa) (w 0x1ffc3fb87b313ba 0x1e541a385430b26 0x257c475850d0582 0x17844b588ed12d2))))) (q (q (q (q (w 0xf941f1860f0d32 0x11445ed8c8e8ac3 0x14429881eb12ce 0x23ac286855f068e) (w 0x25ac476896912be 0x259a1a3c3e507c6 0x1ffe103820f1946 0x1fe632b87f90b25)) (q (w 0x1e540f58bdb0e55 0x15841a387f90a86 0x23ac28683e307ca 0xd1e30785e112d2) (w 0x300423380770905 0x16a4221851f01ee 0x200c4ee86d50cf2 0x1ffc1a383390f5a))) (q (q (w 0x17842ac86990c1e 0x3294432897112da 0x1bfc6068c9f0216 0xd8428687070d5e) (w 0xd1e0038c9511aa 0x121a2a1c50d13e9 0xcca2b0c4f30896 0x78c0ef83911916)) (q (w 0x10f43f687591922 0x10c43ec87dd0fc2 0x2ab42a185310242 0x1b52395c17f0a1a) (w 0x2b7c20a47ff8d7a 0x2b7e1d1861711ab 0x183c2ac83a511a9 0x1bfc39548d58d32)))) (q (q (q (w 0x322e38385871482 0x12121a3c347000e 0x139c2424c8f80ee 0x171c1578230992b) (w 0x1f42b04ca78b96 0x1dc27f84848ac3 0x1bfc64f8ace9953 0x20a655c0070e0e)) (q (w 0x32ac4634cad80aa 0x32ae0038361118f 0x2b3e3838acf1899 0x32be2428a6f0a05) (w 0xb246528b7511a5 0x3296232845100de 0x259c5bac2cd16e9 0x11442328ca512da))) (q (q (w 0x32ba652c70700de 0x2b3c6528535195a 0x8dc2c68707181a 0x32962a1850d015e) (w 0x3292656c6090b4d 0x11fa652c6af06c2 0x32aa658c485006a 0xd1e1a38007194a)) (q (w 0xd1a5d3c2c9174d 0x1a421a3c0071916 0x2cec29884410dda 0x10c43ec8c908ddb) (w 0x316c6008ca58fda 0x11d428f80f71906 0x14341848c7f0dda 0x17cc37f88c70a86))))))))) (q (q (q (q (q (q (q (q (w 0x322c00383470d6e 0xf7c64e46ed800e 0x83c58948c791b2 0x23744d983df1803) (w 0x231c16588d518b7 0x319c24748c78dfe 0x305c5ca84f30892 0x40c46388ed10ca)) (q (w 0x8dc29885350afa 0x150c35b85ed0be6 0x1f825cac50d181a 0x147c07b87dd194a) (w 0x2b3c5ca846708ea 0x143435b85f30dfe 0x2e5619b8c8b0a86 0x1fe2633c0f70a3d))) (q (q (w 0x183c2ac8c8389be 0x40c463897112da 0x2e9c29885350abe 0x23543f648c78dfe) (w 0x147c07b87dd0fc2 0x2b3c463846708ea 0x14342f685d10dfe 0x2e9c19b8c8b0a86)) (q (w 0x1adc3768b950be6 0xcba1a3c007068e 0x28ec4be46ed97aa 0x31645dd8c9e918f) (w 0xdfc3a34acf8a1a 0x18bc2af88170306 0x114415c82bf0a62 0x2fa42dc8413081e)))) (q (q (q (w 0x20443b887b9167e 0xce43d787b113b6 0xf7c353820f0b4a 0x242c46c89af0216) (w 0x22d4626437f936a 0x316a45ac2cb11aa 0x2eea46ac8dd0216 0x23525cac6b10be6)) (q (w 0x17441bf82cb116a 0xdfe28685ed0be6 0x1cae2c38a410e55 0x120407b80770fb9) (w 0x305c22484f30a3e 0x30342a185310afa 0x319c21e48b58a1a 0x150c286846708ea))) (q (q (w 0x21945d38c8291ab 0x235429888b50abe 0x25b4613860f0ab2 0x17441bf88ed12e2) (w 0x2e542f9872b0a1a 0x1ad41b0850d159e 0x19121bfc6b10be6 0x154240472b8562)) (q (w 0x1c1a3837e916b 0x42c1ef8ad0868f 0x23b61c88b5486ff 0x16ac5be82390ca1) (w 0x4ac29b4acf9046 0x145421f4ad188ce 0x2e5638586b496ab 0x1c1a38ba786d6))))) (q (q (q (q (w 0xd1c5d38be4868f 0x18e45614347800e 0x2f5604a817c974f 0x52a5f2c61d13d9) (w 0x2d820a5c3611722 0xedc1974c1787fa 0xe4454d4c2781fa 0x2a6e6488759115e)) (q (w 0x52c371828f15d9 0xd8437f86c31722 0x26544b98a9a8297 0x52c4ce4a9b8372) (w 0x1adc2f989991536 0x8dc4a7830906c2 0x258c47c8997000e 0x6e41bf4a9b868e))) (q (q (w 0x2edc347833286ff 0x313607e817d0a3a 0x143c22484b918e9 0x154c28e85230916) (w 0x31664ca89730aae 0x1a626c1bd1899 0xf745d84c5b95ce 0x316432b87951052)) (q (w 0x163e4ca88f70b1e 0x8dc0378c4d10d5 0x1d641c88c91115e 0x233c4b989950372) (w 0x258c54d899d06fe 0x83c3184bb1868e 0x1e2441182450ca2 0x1b5426b8851109a)))) (q (q (q (w 0x111c2d449f993f2 0x12243c4880318aa 0x195c2b48829103e 0x19e435e8be70ff2) (w 0x1f343fa881b13f2 0xdfc5d886830f2a 0x3f42c7869911ee 0xe541d18c91115e)) (q (w 0x183c4b989950eb2 0x2a6c4ce85e10596 0xdfe1a389630372 0xdfc4cc85f318b5) (w 0x12121bfc347000e 0x286c003456988a2 0x2f4c51e458f86fe 0x203c40a860d0f82))) (q (q (w 0x1694165868397d2 0x2623fac20f0d4e 0x2a442e185b9020e 0x1ee43de806913b6) (w 0x2bdc1eb841318f2 0x1bfc3fa86290c56 0x83c35385a50596 0x17cc2f689991326)) (q (w 0x2a6c1bf858f0ba2 0x23dc00389630372 0x2661a3899512e6 0x1ad2083c10b119d) (w 0x1c2c04c437f8e2e 0x2641b586b5000e 0x30dc209458f800e 0x42c1ef833c8feb)))))) (q (q (q (q (q (w 0x27e6027845a8ff3 0x115c3dc867d1931 0x2a6e08583df138e 0x1a9c1ee82130675) (w 0x2f4e10a833e9763 0x1e4c3c78733021e 0x12f425d85b4989b 0xb0e161841498b3)) (q (w 0x317a62dc21d06a5 0x319e2fb8465044a 0x2f0263cc57d0a61 0xf7c19c4bc18bd6) (w 0x1a9c6264c838216 0x171c0b585c8989b 0x322e1d086d682d7 0x167a648c0d502c5))) (q (q (w 0x32762bc8c9989c6 0x1ad264fc6450ded 0x27744a64ca58e2a 0x32ce38486b49957) (w 0x1b8265ac4cb08e1 0x18cc16e4cb78e32 0x2da602b8b6885bb 0xe8430781c30dbd)) (q (w 0x177c49541c38d3a 0x32ee3828af69973 0x32f626685bf0c89 0x32fe5d989d10851) (w 0x80a660c0410405 0x1722661c33115d6 0x2ea00ec5c7003a 0x148a662c0a70546)))) (q (q (q (w 0x3dc3ed4cc19982 0x4cc5774cc781fe 0xf1c50241338612 0x169434c8c229993) (w 0x332e286851a9847 0xcc2666c70b0df1 0xa8c1194ccf9982 0x334e27d866a99a3)) (q (w 0x2cf25e4c1cf1791 0x174c2d54cd58256 0x14345f84cd78b4a 0x62c0bb4bf18246) (w 0x76c19d418b8312 0x276c41a433b83b2 0x336e226851a99b3 0x166a66ec3a1123d))) (q (q (w 0x33c2184cdf8e46 0x15362a68cdb0a3a 0x3ec670c44d0a45 0x33962a0897699c7) (w 0x16a2673c5411111 0x1c645064ce99872 0x33a667486ac99d7 0x10e421986950bbe)) (q (w 0x33be27e859899db 0x14042ce4cf18396 0x33b63078cec99e7 0x171a67ac70d0b2d) (w 0x33e631f8cf788c2 0x1faa67dc6330de9 0x25c4f04c219842 0x10d4610852a812f))))) (q (q (q (q (w 0x15dc37d4c21886e 0x10c231cc63919fb 0x1ab267fc019001e 0xf1c3744d01906e) (w 0x341631f85ce9a07 0x301621c84351809 0x1472683c3c70dc9 0x3ec2184d0981ba)) (q (w 0x1b0c5354d0b819e 0x25864b087ea94d7 0x3422686c53f12e5 0x143466d4d09819e) (w 0x10c429f89731a1f 0xc72688cd091112 0x304c0af4d138f52 0x147c51d80fb001e))) (q (q (w 0x14f44b9844d0a1a 0x212268ac43112fe 0x1b941c381611a16 0x23cc38a8cdb0d0e) (w 0x34544444d178862 0x25ea68acd1712ee 0x10cc3d14d178bda 0x2c6c40447a38872)) (q (w 0x26242a68d149637 0x13ac2cf4d159a22 0x346e3d488089a33 0x347e2d78d1d863e) (w 0x14d2690c53d12e5 0x14f44b98d2388be 0x349e2f98ae69a4b 0x5a618e876b02d1)))) (q (q (q (w 0x2f823b5c53d1111 0x17b43584d298dfe 0x34b63c182469a57 0x3452697c53d12ed) (w 0x3ac0b44d099a12 0x5a617e869b0756 0x24d46048a671a41 0x25dc2ac81ad02d2)) (q (w 0x22240a1898d1156 0x10c468589f282d3 0x34564a58d0902d2 0x222468a850d1a41) (w 0x34944444d1592ee 0x28400c80dd01aa 0x5a46858d1501ba 0x34242a6894b12fe))) (q (q (w 0x326c207416992ee 0x326e16484128a9b 0x342e23285ed14dd 0x1be268ac6290b69) (w 0x1ac2690c38d0712 0x1aa455c4d258e12 0x25cc1ef811b13d6 0x10d42bd85731196)) (q (w 0x1ac255cc55f086e 0x1f044044d318bce 0x34d64008c249a67 0x1ac269bc1110a55) (w 0x10d469b4d398e46 0x1c7c3584d37886e 0x262469281689a77 0x2a4c6024d3d9a22))))))) (q (q (q (q (q (q (w 0x25ec48e8d3f984a 0x17cc2f685f9130a 0x2d6a6a0c5d10d52 0x2a4441585b50d76) (w 0x2d6e21c8437086a 0x15cc2e886a71a6a 0x263434d8d4112e6 0x252c384893505fa)) (q (w 0x35466d84309a6b 0x25ea6a1c50d1702 0x34726a2c9851a6a 0x351268ec7a303de) (w 0x347448e85ef0bea 0x17446a08973158e 0x24d417e869b1a7a 0x5a4684898d1296))) (q (q (w 0x26122facd111312 0x20344018c250be6 0x30962e8898d0d32 0x301448e836d1965) (w 0x1aa461285ed12f6 0x1ac42e88d4312e6 0x34240b485f50e12 0x5a64a58d111312)) (q (w 0x14c22fac1c50b3d 0x2c2c0b14c258a1a 0x442f68a770b4e 0x25fc2868c7d0a96) (w 0x12c431245a782d2 0x34262868c7c9617 0xf7c0c187710f61 0x42c64181a11a23)))) (q (q (q (w 0x347453b88ca9a3b 0x157c107850d1112 0x42c68887f894ef 0x2ae44bb81b9166e) (w 0x24d23fcc55f05fa 0x247444487f915fa 0x1fe6684814314ee 0x16a253bc70b0d61)) (q (w 0x29dc4af4b378da2 0x169c0b4894b0ff2 0x131428980148ff3 0x121453785350a6e) (w 0x3282688c05700be 0x1ac429a8c7d00be 0x2cf2650c68b08de 0x11bc65085cb00be))) (q (q (w 0x169c3fc897b1943 0x17c29a45a782d2 0x25ec2f68ca08ff3 0x5a44a585a70d4e) (w 0x32860e0859a8b4f 0x1c24690801102c2 0x1be40c3859a82c3 0x58638481610a9e)) (q (w 0x166c32081cd0809 0x5742a786f50df2 0x44690816102c6 0x257a0b0c70902d2) (w 0x65c0e68c2107be 0x60a610c11b0d52 0xbda68ec3df034a 0x257c214842b06de))))) (q (q (q (q (w 0x168427b88671a3a 0x1fac31987731842 0xe341c4852b0dee 0x46c134826f070e) (w 0x25d4465816302be 0x10d42af854b0af6 0x440a1843712fe 0x252c0b087090d52)) (q (w 0x5862d3897302d2 0x9a62d3876b12e5 0x5aa0b0c16112ee 0x13d400a43878d0a) (w 0x166c2d0854b098a 0xe341c48c9e886b 0x152c262816304de 0x442cd85a1086a))) (q (q (w 0x152c610815e82c7 0x50e46581430abe 0x57e37a872b0df1 0x138c27d80150a9e) (w 0x58c0a1859709de 0x25cc4bb801112fe 0x1ad20a1c9770e12 0x32740af416386d6)) (q (w 0x34a435881870be6 0x34fa0c3c57b0d86 0x17e44c2891d0d32 0xe364c685d10be6) (w 0x50c38481870d62 0x25cc354816912ee 0x5844bd894b0b4e 0x1a6c18e414384d2)))) (q (q (q (w 0x384291416185fa 0x9a62868a3a830f 0x94619782510665 0x10d60a18ce71311) (w 0x166a2a5c53f1111 0x152c4c445a7838e 0x34244b941438286 0x1dae3438c7c8e57)) (q (w 0x15cc0b481430e55 0x50c4b9843512ee 0x5a60d5840e8287 0xc7221ac575147d) (w 0x13bc2cc457585fa 0xf7c0d0840e8fd7 0x2a4441a86ac9843 0x32764bd891d180a))) (q (q (w 0x2a3e4f88a8f0029 0x2e6453485d11939 0x119c5478055090a 0x147428d8c090892) (w 0x14fc4b984fb0a1a 0x252c351897f1112 0x144428e4a698d2a 0x32762868a36951f)) (q (w 0x327e4bf801519fd 0x3432673c54b12e5 0x15e42cc4cff9996 0x14742868ce69a1b) (w 0x34762b58a9499cf 0x263468e8c0d0029 0x146429f8ced12e6 0x30244448cff0892)))))) (q (q (q (q (q (w 0x1a8c0a1897f19ce 0x146653489851296 0x1542534c71d14c1 0xc72604c56d0d92) (w 0x1e5c3d64ce794e6 0x34762718c9e99ff 0x336c066872b0861 0x25cc28689f10a3a)) (q (w 0x10c62bb88890a7e 0x25cc2b58269193d 0x1b82395c4310a96 0x12ac256851b0d0e) (w 0x327c2878a949a43 0x25ca69ecd21152b 0x222424c853f0ed6 0xc741d588ab01ea))) (q (q (w 0x336c41580e10f3e 0x143c2a886bb0a3a 0x1a5c21c843711e6 0x261427a8cf4886f) (w 0x10dc64f86a319da 0x24d417e84310e56 0x50c4a586a30a32 0x12661348972886f)) (q (w 0x10dc4c68a950a96 0x10c60a184310e56 0x17c421bc4650b99 0x34dc08889608a33) (w 0x1cae55c894a8a97 0x257c65984211489 0x1c242cb85a10e56 0x1ac23b5c4311312)))) (q (q (q (w 0x1c242b989731a82 0x1a6c4a584311312 0x1c243b58597131a 0x152a3b5c4311312) (w 0x25cc46586a907be 0x58c4af85730af6 0x25ea2a5c8890abe 0x1ac469585d1180a)) (q (w 0x1f9c4088a43123a 0x19dc24c88891a6e 0x1266384855f0a96 0x16622a5c3a31595) (w 0x1c244c447e78382 0x24d424c85970862 0x10c44c4894b0ed6 0x1dae3538c048933))) (q (q (w 0x10c44c4894b1a2e 0x2d6a415c5d11522 0xbf434e872b0d4e 0x17bc49a895f12f6) (w 0x20ac48e836d06de 0x10c44c4894b0d6a 0x10c44c486b10ba2 0x10c435889888e57)) (q (w 0x17d62bd85f49057 0x1bc64188671196 0xb2c40a82450f66 0x24744af820f180a) (w 0x1a9c1b6836b1112 0x22ae361897c90cf 0x252c65988671a6a 0x17443c086470932))))) (q (q (q (q (w 0x10c44c4872b1056 0x10c44c4882b1a2e 0x1cae2f986b08933 0x10c44c48499130a) (w 0x126621889890e12 0x1e6a1c6c38d1a2d 0x1aa44bd89730a26 0xe34692479b8d4e)) (q (w 0x10c44c4894b0f36 0xe3624c8d1d0d9e 0x50c68e84951a79 0xe344c687150932) (w 0x327a0a1c4311312 0x12640a184c50ada 0xe362f786b68287 0x50e24c84ef0285))) (q (q (w 0x163a218c69d0f45 0x25dc44484998a7a 0x200c21889350286 0x24744bd876b101a) (w 0x17444a585f90bda 0x22240a18d2e8863 0x1e6e16586548ed7 0xc6a218c4310d61)) (q (w 0xd1c48e47a38742 0x329c68885ca868f 0x10c2415c5ed08ca 0x2b1c68948678dfe) (w 0x183c2e985a91012 0x25cc21c84330742 0x1a6c4a582fd0ed6 0x257a21cc867131a)))) (q (q (q (w 0x10e621884390e16 0x327a465c70b0861 0x328c2be824d1a16 0x247c48e8051181a) (w 0x285435783a10a1a 0x10e44bd88cb12be 0x25cc2188867131a 0x17e457e44318ed6)) (q (w 0x25dc44483470873 0x24d43b589730286 0x349c4c243478862 0x50c6724347868e) (w 0x12120a1c3471312 0x6cc207434788c2 0x50e0a188888863 0xd6a3b5c50d1819))) (q (q (w 0x144c299486787ae 0x247627d84869197 0x1ada4a5c6ff0d69 0x14345c0495f8be6) (w 0x25ee38189ec92c3 0x318a4c2c3a510a5 0x10041ad4a958aee 0x2b2e1af832e9573)) (q (w 0x120257ec3a1081d 0x13a45d34b5b80fa 0x54a5d3c70d091a 0x2b141db815387f6) (w 0x301617582df04ee 0x14dc299846f16a9 0x318e04a817696ab 0x11c2524c2d51491)))))))) (q (q (q (q (q (q (q (w 0x11fc24384cd00b2 0x2e3e2738b8e993f 0x20621a5c1b90695 0x225400780150032) (w 0x63e066818e99cb 0x33b63438703168d 0x344627184ef0029 0x9da689ca8115ed)) (q (w 0x1b943708291070a 0x26dc0078c969a2f 0x3441928312992f 0xe40178256864b) (w 0xe60188256805f 0x22b418e4d1d807a 0x31e62898c78915b 0x1ec0fe82e304b5))) (q (q (w 0x34be3458a3a80f7 0x191269ac2810dbd 0xc6a69bc2b309a2 0x277453983a91a6a) (w 0x2d7e3448b5e9a6b 0x34aa69ec4bb08b9 0x23fc47d8d3f8e12 0xdac35486a70132)) (q (w 0x237c1b088e710fa 0x126447d4d4186da 0xdb446f887d0e12 0x23dc2c386fa9a87) (w 0x22fc1eb81110c52 0x320c19d833f16fa 0x2fbc3c089db1522 0x17b448588ff0596)))) (q (q (q (w 0x76c0ec85d10be6 0x35046a186b11a8b 0x239c43e836b11d6 0x35061b688df06c2) (w 0x1a6c0eb81db0f45 0x104c55b8bee8f47 0x3343ea4ab78596 0x2ba46a3c32f1a87)) (q (w 0x4cc1a9821d0772 0xc2448281d515de 0x7ec0a54d4986c2 0xffc1dc832d1502) (w 0xd8418481d5120a 0x352e07f87d48297 0x1c5447d849910f9 0x1ad40a58d4911be))) (q (q (w 0x1c2447d414b86c2 0x1ad46a6c53d1a93 0x352c09588f706c2 0x4ac5f84d4b819a) (w 0x2fc46a688f697e3 0x2f7c4854bf18d6a 0x23bc2fc85f311be 0x2fc439f48ef9206)) (q (w 0x1ad2481c3611a96 0x23ac35b88ef1a92 0x24140ea83910762 0xd84155814b1226) (w 0x2adc485414b9206 0x2e6a477c5d10be6 0x9dc53887d5051a 0x227c42d83f701e6))))) (q (q (q (q (w 0x6840d581b5117e 0x29c648281d5032e 0x1adc12488ef11bd 0xcb41ab83d714e2) (w 0xc240a5832f15d2 0x240c57783610556 0x52c1c588ea8297 0xd8435a414b9206)) (q (w 0x23be30785aa8493 0x1f520a5c14b10f9 0x23542a18b3b19aa 0x2ad246ac53f11ee) (w 0x4ac52b490381fe 0x29c629f887c94af 0x4ac55bc53f11ed 0xe940cd8a6497bf))) (q (q (w 0x33563768d4697e3 0x21f26a3c54110f9 0x52c48781d511aa 0x200c3068c1e91ab) (w 0x353648187d49a97 0xc241ab822301ee 0xc412e4d4f86be 0x2f7c3ea4d5183fe)) (q (w 0x52c48783511aa2 0x33443e835f11aa 0xd4c02f8d4c97bf 0xc246a780cd17be) (w 0x29c44874bdf86be 0x243a6a9c14b1a9f 0x3540974d558a7e 0x7fc12c4d578446)))) (q (q (q (w 0xd4c09182a50faa 0x295c46a821d0556 0x35326acc30906be 0xc241af8a570246) (w 0x240a6a6cd5311ee 0x9da481c35f0612 0x145406f838915d6 0x35344e589030faa)) (q (w 0x354c47b8a571ab2 0xd7c184890503aa 0x29c447b40df97be 0x295e0cd840e8713) (w 0x4ac09185430fa9 0x52c487853f11ee 0x52c2f1890e97bf 0x23ea6a6c0df11be))) (q (q (w 0x15ac6354d539a8e 0x11945c488fe9ab3 0x2e5c6adc1d908a2 0x75c24384850886) (w 0x354a5cbc69503ba 0x52c4878b9709fa 0x30d26aecd4d11aa 0x1f5459d8d5b1016)) (q (w 0x3574033807700fa 0x37c46f814b121e 0x31fc0414c359a9a 0x357606f85430a1a) (w 0x150c5568d590905 0x2ac447d844309de 0x21f42a08bdf00de 0x30d442d8d5d172e)))))) (q (q (q (q (q (w 0x243c48281d50d2a 0x37c46f88d50296 0x52c48783891a9a 0x52e1658bee81bf) (w 0xcec1eb857317c1 0x1a3c198433b8d46 0x216e66c86ac8713 0x3c00a80190fa9)) (q (w 0xcfc08888f691ab 0x1a8c0ed81d90676 0x1f5403c8baa8677 0x3dc46f88ff1216) (w 0x14742f185d50bbe 0x2adc3eac50d0a86 0x1a545b24ab790fa 0x14fc47b850d0a36))) (q (q (w 0xcec3d68803156e 0x21f438181dd03ae 0x1ac219dc0df11ce 0xcec4878ab78e06) (w 0x1a9c6a288ea972f 0x1c0c2f688ff02c6 0x21f45cb833b121e 0xcfa5efc0df11ce)) (q (w 0x17e446f4c358222 0xcec4878b9717be 0x2e5e29e887c8677 0x336619d8bdf91f6) (w 0x1ad41b5809910f9 0x23ec52188df19b2 0x18cc57b40998676 0x243c19d8d529487)))) (q (q (q (w 0x351c48740998132 0x351c37f890e99b3 0x26604c833b11f6 0x14ca19dc36d0719) (w 0x161446a4d458d0e 0x23aa2bfc9050afe 0x1e240a58585972a 0x1a6430785ab1012)) (q (w 0x17cc46f890b1a82 0x244c0ee81d70bf2 0x1e0a0a5c5d10132 0x76461a48d591ea) (w 0x350435b48f583b6 0xdac63d414b8296 0x35060a58d4e98f7 0x22fc6a08a2311ed))) (q (q (w 0x1a8c19f81031906 0x243c3d981db03b2 0x20fc06f88e70296 0x1f5447d4a2390fa) (w 0x21f451186ad0a82 0x26448986930d46 0x37c473814b121e 0x6da3eacd4111ee)) (q (w 0x335464e41b78442 0xec431985c70d1a 0x7541768a97036e 0x23ac1b48465120a) (w 0x307a110c5f10faa 0x177c30786ad1872 0x1a4c06f88e70d46 0x52c48780991226))))) (q (q (q (q (w 0x88611087d59216 0x2e6422180671561 0x178c47d84fb08fe 0x237c3ea85e9000e) (w 0x149443e84650442 0x244c0a5890f0d26 0x52c6aa40078132 0x1c6a088f68443)) (q (w 0x1f563078c1e800f 0x12fc22d8c430f9d 0x16b42db85b90c32 0x20d44018a91183e) (w 0xc0ec86ad106e 0x1a8c0ee81d7000a 0x88404c89130d26 0x23fc2ea80df11ce))) (q (q (w 0xe0a5890f000e 0x2ecc1d889d1169d 0xc43e4005997e 0xc3d188e28007) (w 0x238c34d87d4800f 0x37e2ef80998006 0x147a0a5c3651aa9 0x1a6c0ee81d716ca)) (q (w 0x1ac2110c00311c6 0x243c2f0890b0e42 0x1f3e2e8845b8bc6 0x237c6aa836f0d6d) (w 0x38411085d10f9e 0x21f400388eb063e 0x75c0ed87970a0a 0xc471869b03ba)))) (q (q (q (w 0x16ba110c80314e6 0x23fc544860d1632 0x1c3c0ee81d70baa 0xc471869b05da) (w 0x1e5c2ef890a8f2f 0x172a3cbc00711d6 0xc7a3e7c22708d2 0x75c0ed879701c2)) (q (w 0x1e5e00188e30d36 0x1adc1b7800711d5 0x1e5e2e88797121e 0x237c003845b11d5) (w 0x307a22dc5d10f2e 0x75c0ed831b0da2 0x116c00188e30d36 0x8861108a731006))) (q (q (w 0x10540dc8d490d61 0x242a22dc5d10596 0x116e2e8845b15ce 0x2fbc1658d271215) (w 0x1e0c22dc7bb08b6 0x88429f890f0742 0xd9c46f800311c6 0x52c475853f121e)) (q (w 0x52c61a88e68297 0x8843d681db03b2 0x8862f286ac8297 0x257c0a5c14b10f9) (w 0x1ada368ca71121e 0x1e5e538890f0296 0x17e446f87870b09 0x764368890b0f2e))))))) (q (q (q (q (q (q (w 0x243c0a5800311c6 0xd9c35b414b94e2 0x1b461c88a848b0b 0x2f7c0a58ab71225) (w 0x1f5634385208f2f 0x1e0a4afc0e11631 0x260457280e1146a 0x75c0ed81d91216)) (q (w 0x17cc00188e30d3a 0x244c5cb88fb0e2a 0x1e5a511c7970296 0x1b4418d4a358bf2) (w 0xd941bf4a718b56 0x237c51188eb150b 0x288e0a58913146a 0x1eb4539880314e1))) (q (q (w 0x76c34e887d11ea 0xc47181dd03ae 0x244c51188e70dfe 0x52e3cb85d10296) (w 0x16ba3cbc63b173d 0x168247ac4430c1a 0x177c60f4a23898a 0x28d600188e30d2e)) (q (w 0x2e520a5c14b1a9d 0x1aa44738a7186ca 0x2a260a586a1121e 0x28f254bc70716b9) (w 0xe4448987831a96 0x237c419878715ca 0x76c0ec85d10bde 0x23ac336800311c6)))) (q (q (q (w 0x243c54b890b1512 0x52c35288ff0d42 0x52c350890f0d6e 0x29cc578845a8f0f) (w 0x238c1d087a30f4a 0xd9c46f887d0006 0x243c35488e70f0e 0x2a24475814b0d42)) (q (w 0x76c0ec883288b7 0xd9c46f800311c6 0x23ac35488e70f0e 0x52c350890f1512) (w 0x244c36186ff14c6 0x52c350890f08b6 0x1e1e2f38ae688b7 0x1a9447f845b1216))) (q (q (w 0x52e0a586a1121e 0x23da22dc7210e55 0xc7a419c14b158e 0x75c0ed88330d3a) (w 0x2fa2419c00311c6 0x1a7466b86a70c92 0xd942f688e711fe 0x75c38b837f0d62)) (q (w 0xb2c475800311c6 0x244a1bfcd271216 0x242c5f7837f0132 0x2bc43cf8a911a4e) (w 0x178441987a5100e 0x350a1bfcd271216 0x120c29a803100aa 0x143428f814b11ee))))) (q (q (q (q (w 0x104a419c14b11ee 0x200c3dc85af0c9a 0x320c0d087ad13b6 0x11242bf88bf07be) (w 0x119402888330886 0x76434e85d311fe 0xc47181dd03ae 0x16144738d271216)) (q (w 0x174435b836f11d6 0xdfc46f814b11ee 0x1e94403809883b3 0x23ac37f89130f46) (w 0x238c35886b706de 0x237c693890b0006 0x237c2fc81d906fe 0xd6204cc87d06fe))) (q (q (w 0x11940db41d987da 0x178c48588ff11be 0x20dc35685df0baa 0xe441dd831b14e6) (w 0x75c48281d503b6 0x243c34b814b11ee 0x6de00188e30132 0x146c07084431a3d)) (q (w 0x1ba4306850d0a3a 0x7740eb81db036e 0x243c34b814b11ee 0x6de00188e30132) (w 0x75c0ed8a630635 0x238c04c890f0d2e 0x18cc689437f8006 0x183451a890b0c3e)))) (q (q (q (w 0x264487890503aa 0x23fc35188e70dc2 0xdfc3d288070d3e 0x6dc04c890f0d86) (w 0x31ac5e88100836f 0x75466d851d1476 0x6dc0a588f7120a 0x75636286870006)) (q (w 0x143428d88f50dc1 0x201c0a588f703ba 0x243c34b831f0f4a 0x7540eb81db0132) (w 0x238c0db889f01d6 0x146a0dbc87d0006 0x1e94403850d16ca 0x7740eb81db063e))) (q (q (w 0x243c34b814b11ee 0x174400188e30132 0x52c47b8ac7036e 0x26466c40039226) (w 0x7562b98596836f 0x23ec27d814b11ee 0x117c29841d7836e 0x7762b9853083b7)) (q (w 0x177c4008a911ab6 0x242c0a588f701be 0x264487800303ae 0x76a001c1b711f6) (w 0x143400141b78ae2 0x37a001c14b11ee 0x23ac00387a5100e 0x1c3438889131216)))))) (q (q (q (q (q (w 0x243c2a088fb0e06 0xe43e80030132 0x290a003c3610265 0x1c3457f40998e02) (w 0x4ce2ea8b8881bf 0x318a0a5c5d518ad 0x1aa449b41d78396 0xdfe34e885c83b7)) (q (w 0x2e9a2bfc6c31305 0x1c34421464d892e 0x20ce35189868f47 0x115a421c7031775) (w 0x128c41344578366 0x163878004904f 0x2a2a42ec71d1791 0x1a74420487d8d46))) (q (q (w 0x227e34c8c489083 0x311a45fc69917e5 0xb1456f48df84f6 0x239e5758cce91c7) (w 0x283a475c5d7190d 0x1a5c41948f58dfe 0x22fe25188be9067 0x21d246fc69911bd)) (q (w 0x2ce247bc92d0102 0x12cc0bd48fb819a 0x23fe0fd8c408967 0x16940f7869d0b59) (w 0xc0748c10920b 0x324025854881d3 0xc7c18d829b06fa 0x1ea43b6833f0482)))) (q (q (q (w 0x1a9c17e87b30f12 0xc6a1bec003041e 0x1ea41be824104fa 0x9f610782fd0f12) (w 0x30dc15087310481 0x23ac10786a70bae 0x12c064873286fb 0xc7c2d6833f0052)) (q (w 0x1e04539880313b6 0x50c17e869d0f06 0x7bc35385a5066e 0xa6001820f0bae) (w 0x1ea413e8021063d 0x12e19b814305fa 0x16ac01284a7088d 0x90c02588090b5a))) (q (q (w 0x1a743c987c90052 0xdf42d2820f0bae 0x23ac30081ef05fa 0x142c3cc40298006) (w 0x1f0c22340c98d82 0xdf6253827d8fae 0xa41be80c9181d 0x16b42d584a704fe)) (q (w 0x50c34e804b1012 0x23ac3008b3f066e 0x16e412180470482 0x1694353820f0bae) (w 0x1c0c1ea40478006 0x3263868cf28097 0x1ba21bec3670d65 0x1c4c395450b8962))))) (q (w 0x1b0627e85a08a93 0xa7414d8ad90b6d 0x1a8435289b0853b 0x1e6602282168e63) (w 0x1c9427d81cd0b41 0xfaf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,72846414577303799146496160),(3,1121500773102297223),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(14,9187550532977523703905),(20,108202661146027513818218537),(22,130868728892618215167950853),(23,6789194545579405975685),(28,55617081717386495296446597),(35,7261835529742424192538936334385156),(37,139104194666718),(38,178126320082948),(40,15503966423),(61,8560068465856640852101),(70,124259512500402),(75,539803820480350808250998997125),(76,139104396042430),(78,108313439240333),(80,14094540948),(100,1085491220153893009),(101,129660319644891343849947155),(109,100067639189659),(111,16175079631),(116,14942159953224739758086),(131,7895918079571503816727),(135,119988322814686348131360772),(152,117659959279767),(153,1612355193964904486),(161,1491011),(165,1612355194434936870),(169,9224218816401206665373),(172,1126021967331434643),(175,9445858997602965242062),(176,11363757332347545362452),(177,140754200043701),(180,11806208975238779346969),(181,1121527164670107874),(182,19275672069133640936976286897315938316),(195,1605653),(197,8227964015537009361036),(199,8191075032088595030158),(219,123709488251087),(225,309519165813113352676134363189),(234,140752589611216),(235,8301958157414907936913),(236,7121271975400382447766),(237,11437373174605322534943),(238,123709488251078),(252,10773132750418941878276),(257,94569275629700),(258,98967590576260),(267,10846928735012546469894),(268,10847144907794660253702),(269,10847144912193109417990),(272,13872496543863466237993),(280,819750800968704134),(281,1035923583082487942),(282,1035927981531652230),(292,140754199961781),(296,8597029514596345782420),(305,14794766160564486242338),(308,1761485),(318,32039854985043497856811012),(321,130870204740245898366582796),(324,77380587561783242991714466),(325,623979815286658158755778363540),(334,7261870196598804012843447135625254),(341,828762948898250902),(346,71937838568131166416920721),(353,11806208974138261110801),(361,9445804950009457393862),(366,8892384612847355044002),(372,2941239),(393,837769598330101906),(396,1387141674136010772),(400,8560329705973257527465),(401,16711614633),(402,837771247731761301),(412,1396149973036613654),(413,136904701288617),(416,9187442420738211446838),(419,1044962121103302792),(421,86867928686625),(446,1153058409375260841),(447,13134568226420125245481),(448,77380144785875131272806559),(451,1130540411641463015),(452,950360688592978068),(453,106115154485398),(454,136904701313193),(471,117268165960611931365933084),(472,8633945525140149616802),(475,8633927506343123763357),(476,9335106447525834768546),(477,9335106447525364908189),(490,140754468847838),(499,14757679017633627095070),(536,11806353092076257116189),(538,123709487833223),(539,1071984270166909094),(540,16711590057),(541,887298196832829572),(542,896305396087570564),(543,950348591616016516),(544,124804368744580),(547,178125984538628),(555,37783433390982034291671069),(557,16712081601),(558,1468229558850871302),(568,1035945575865442438),(581,15053020595190753755202),(583,923326993851793540),(588,99512312209433),(590,119860593524899),(596,126941195970631135958433804),(601,7564052382712339865754),(630,72845418376549429549342860),(645,1153060606586691772),(652,1071983719336976550),(662,9224389972980537901207),(663,309521886338974364513270726688),(673,14429888645),(674,129661795582611912733114394),(675,554664542999747723825853546654),(676,16980582641),(677,114852565098911132782436397),(678,292173496603584993957834391574),(688,127557107327109),(692,127557308579911),(698,11363716799950899027988),(703,9261130317297867784340),(706,136904768413865),(711,815204864639705113),(712,11363716799950899028004),(723,1153045214564720799),(736,13134617772615780859972),(737,3449129),(738,10957874945921974403120),(762,1153045213624918161),(786,131957301805228),(787,138554371571884),(791,1648379043718479918),(792,1648378493358686254),(796,1153054010859184318),(802,1080995317645164718),(806,1135039612819611855),(833,189339822028424595211246660558680607642243351187865632),(864,140752589160593),(870,15385147574505182167100),(872,140754467790909),(878,309521885896207485590233751581),(886,846777897163571333),(916,14351864145614343290884),(917,17181909233),(918,1022563257273840241868556894227),(919,14647012050793696116740),(920,136354877857879),(921,14942159955973048942596),(922,15089733908562725355524),(923,3514711),(924,126035128903311657187844116),(925,13134635787014290341924),(926,1661894790872989800),(927,1121496924677243028),(928,14352044302795457003554),(929,11843318661460032880688),(930,633901471333153051284107296940),(931,14499618255385133416482),(933,3252489),(934,3318025),(935,9224371956382669463709),(937,3481873),(938,3547409),(939,126034501461787381667758092),(940,2535581006945450484346819956776992),(944,3449113),(946,3514649),(947,3547417),(948,3318043),(949,1761487),(950,11437512784544503603238),(951,3547421),(952,3514655),(953,3547423),(955,3252517),(958,3252519),(962,62871706505693199774892168),(963,16712081639),(964,3547433),(965,1071984270166843558),(966,14942340130748496445506),(967,14610298719827390726178),(968,126035018123768025208995866),(969,14905446625006743552034),(970,15089914065743839068194),(971,76473450497757790059602082),(972,10846928735012546469897),(973,111225344864159681416273961),(976,10367592619970448998420),(977,1139543211976704148),(980,3547445),(981,1044949475913769093),(985,3547447),(986,14429888669),(987,1085494518689226920),(992,3547457),(993,3252549),(995,3219781),(996,3318085),(997,3318097),(999,1044962122310951047),(1001,129202415255684),(1002,16845930644),(1003,132506252222621),(1004,80273342496875),(1005,756685010740740136),(1006,864771401797632064),(1008,1134987379439861884),(1009,3383639),(1011,1013431975908991133),(1012,10920940895137580785702),(1013,123709957972128),(1014,1080944183911415920),(1015,963850593599782998),(1017,819735405523927094),(1018,7261894955399589720454443548663840),(1020,968389381894496391),(1021,3514721),(1022,1035908187637710950),(1023,14020088509751603462235),(1025,3416421),(1026,3449189),(1027,3481957),(1029,2941225),(1031,2393604140929220610521119093817382),(1032,3481959),(1036,80273342496792),(1041,3481969),(1042,1008886589873487968),(1043,4612235514763109081165),(1045,75264266387692935362035880),(1046,810728206269186100),(1047,657604719426961424),(1048,70730683699002957085638806),(1049,4464580473187998277652),(1052,3121529),(1053,136904970150000),(1056,107605761626497339550408724),(1057,139104328884434),(1059,137454121574547),(1060,10872848518),(1065,299617157098853693286259228704),(1069,1400686012485501032),(1070,626468390340754003970409906321),(1075,824256599484973119),(1076,15385052969222434889769),(1086,299616552193046385068060434461),(1093,1134992872366907445),(1103,114861087508179586826928188),(1109,140754468864204),(1110,3434472669205577010996348624683278762053255172),(1114,936857587298787463),(1119,14021128846213059846221),(1123,1153060609606942930),(1125,122060489285782),(1126,711649014467035166),(1130,10957888456720856662052),(1135,14021128846213059584045),(1137,37783212016539602115731488),(1139,828761849185239188),(1140,6789217068525479428233),(1141,1612349146650828841),(1142,1153060609605869629),(1143,107599010154200110098825252),(1144,1117012568181407864),(1146,16980582588),(1147,1116968032187777040),(1149,118210788761747),(1151,9334921796642577686697),(1153,100617462030469),(1154,13134550211471859949609),(1155,4612194960922965778464),(1166,1085495068646211720),(1167,563012079855247401),(1189,16980582584),(1190,1711436586065731644),(1199,565269),(1200,15101255830),(1210,1053966022829768839),(1212,1153060609606918317),(1213,16980476129),(1214,1153060609606942924),(1216,140754468864148),(1218,2535600817613557656686691864543261),(1221,1116972980930379896),(1223,70728949673531531723030678),(1251,11806208974138932191261),(1252,828761848849604741),(1253,855785096552554646),(1254,6936804533563372576901),(1255,6383316631413488566420),(1256,1053948428495978658),(1257,123709018349728),(1258,3023205),(1259,118211594543302),(1260,7261870196598804012851693875413014),(1261,3383607),(1262,3416445),(1263,140753462083795),(1264,65892360838755939798630540),(1265,10920981427534227120166),(1266,2056340),(1267,74960485212607560323203220),(1268,11437512784544503603222),(1269,11437373172956055117855),(1270,17181941996),(1271,56826191963905616159858828),(1272,123709488226454),(1273,14094073989),(1274,14094344325),(1275,16845807749),(1276,1468220762757849127),(1277,93091568025196665124397081),(1278,16980582636),(1279,1062948476428419124),(1280,1157562001754161216),(1281,13208400242012188368966),(1282,16980123836),(1283,9150310206077084893214),(1284,3121473),(1285,141303955292224),(1286,140753663434974),(1288,16980123829),(1289,106115019800600),(1290,16711999672),(1291,139103321890989),(1292,633898146528863162223455125663),(1293,16980582632),(1294,16980582631),(1295,1008874494305812576),(1296,3121461),(1297,1153045214631944352),(1298,810730402070560798),(1299,2548021),(1300,1153058959735447742),(1301,140754199969961),(1302,828762948696793238),(1303,2629941),(1304,160950945671151468505186172948),(1305,1085495069048955046),(1307,127008023134358),(1308,833231906056503320),(1309,1720525),(1311,122060220391559),(1312,14429708423),(1314,16980385980),(1315,2629943),(1316,8633945523490613698722),(1317,1679508),(1318,67102393593621030745907350),(1319,140753663434912),(1320,11363739315200122454036),(1321,3514653),(1322,2150158270771006118241827568320546),(1323,11806208975238779363357),(1324,103366442524819),(1325,896315842521899142),(1326,968383332164452484),(1327,6936804533563641110676),(1328,1153060609606557877),(1330,299617157098853693286393544736),(1331,1761428),(1332,1139548159779283125),(1333,140754468380829),(1334,17614360195764927671581866039235985412),(1335,127557107761288),(1336,16711688375),(1337,3416373),(1338,130856783405215),(1339,16712007873),(1340,13758603411),(1341,131949516365848),(1342,8781695141206178586793),(1343,7010591510958125162646),(1344,1053947328447479970),(1345,34154552751087973879250964),(1346,139104932602039),(1347,3449209),(1350,2454463750954141672437497559515153),(1351,1212563),(1352,3383655),(1353,2941285),(1354,1153060609002840271),(1356,77380144857964063808397509),(1357,170160791926406753279286193563377827291161),(1358,1400655222401368096),(1359,5192876272810820787439669213397137),(1360,14020088509751939006524),(1361,13154689157),(1362,8633900483645847994530),(1363,122407650373614628820762655),(1364,11843332145867213127700),(1365,1441240395807162416),(1366,14899929238),(1367,9187334315103553486872),(1369,2531625),(1370,6789217068525546537093),(1371,139104932921569),(1372,824256599485046934),(1373,287221736446443471758726299680),(1374,287221736446443471758726266900),(1375,633898146676441616215547707565),(1376,9445818464106941382829),(1377,633901471333153051284107559116),(1378,138000387637410),(1379,1761301),(1380,37783433354935644281241632),(1381,6936800029964349284500),(1382,131956831363177),(1383,4739395698190227625454252254087538278384025641),(1384,122060220588167),(1385,810733703222796349),(1386,846777897297813668),(1387,70730683680981960566825122),(1389,137454927200319),(1390,13134635787014290341956),(1392,141303955292272),(1393,120410617405597),(1394,10920981434131632431142),(1395,16712081640),(1396,1121499673590669445),(1397,828761849185280148),(1398,1121499673590669476),(1399,1121500773102297238),(1400,3481897),(1401,7895855029175781105673),(1402,11437373174605322436639),(1403,140754468847806),(1404,11437512780696078565398),(1405,1720341),(1406,11806479192865823432736),(1408,309521886228293900070409281568),(1409,1126030763625996447),(1410,62870636653085369849487502),(1411,9445872513900076703954),(1412,14020088513050675388508),(1413,131957301747884),(1414,114852565098911132782338093),(1415,11806208974137992675345),(1416,11474397264393022095380),(1417,19647332212727234408218646),(1418,9445818464106941358256),(1419,1013428127618302111),(1420,1212485),(1421,13171443669380897226788),(1422,14430011540),(1423,9187523489386238214312),(1424,11806479192864883712025),(1425,117658684211351),(1426,5192876272810894574414864539975825),(1427,633896029395852146902847193233),(1428,1013418780964036744),(1429,74961887331799696189751432),(1430,136904298733752),(1431,117658348609669),(1432,6936754982421794029713),(1433,8818597636552047034530),(1434,5192891141994123632034088530215056),(1435,881451091441475229760392560701),(1437,118210789040275),(1438,14430027926),(1439,1612345296749518889),(1440,1126023616330735799),(1441,950361786426810514),(1442,8633945525139679756445),(1443,1153058958661370015),(1444,896317493198864519),(1445,103367511432038388318232598),(1446,13171484235866900856880),(1448,5192876272810673208979631618916509),(1449,140752589529248),(1450,8523395679379461947524),(1451,9445746393866908729503),(1452,1153045214363574432),(1453,936857587298738309),(1455,77380513590157164810723488),(1456,8523251547150365376687),(1457,869295895434641574),(1458,13134969053386447274020),(1459,105014636109975),(1460,1044962122310688903),(1461,9445804949457486725286),(1462,1153051811835912352),(1463,1067447680156934276),(1464,8301827554674377605256),(1465,67102393539577835217404049),(1466,34155954748674671590383624),(1467,9298023808193663434908),(1468,140754267127919),(1469,9445872477612367298735),(1470,13208400242012188368934),(1471,1044962121102721159),(1472,123709488251030),(1473,1080943079768596521),(1474,70728949673533180990472342),(1475,6936718953624775065733),(1477,1080943078694789144),(1478,136904298733749),(1479,8781650092015765151889),(1480,633901773306132834036647108770),(1481,2056388),(1482,16711688376),(1485,6494006103054195196039),(1486,1130534910794539170),(1487,9335106449725394895010),(1488,1013417678029783111),(1489,6936768500364279586829),(1490,309519165370242859626190471200),(1492,8855301925678172479529),(1493,1085494518889906311),(1494,9297978754048064987190),(1495,15827450544176243048456),(1496,11437445232199360462895),(1498,77379886531457549583270047),(1499,11275640973),(1500,16711606441),(1502,287228385649131817761157406740),(1503,8781695141208057634985),(1504,1085494518957400233),(1505,279807093712985176152765308945),(1506,3732416506929978754610264835981447),(1507,77378373727311667630825632),(1509,9445872479811256221844),(1510,4360997870668457294045844934565920),(1511,37783101264002721608179737),(1513,93696104915636158038458375),(1514,7564011834922329342097),(1515,213310356627460),(1516,56826302738950598595682452),(1517,15385147566807795335204),(1518,131957301805221),(1520,140754468716734),(1521,9445872479811457687720),(1522,140754468872397),(1523,123314603042287727034376258),(1525,11806425149670160670752),(1526,1657386792460812336),(1528,2535600817613557656686692804059165),(1530,9150589481488167305336),(1531,17181794526),(1532,11437512784544503349267),(1533,140754468438203),(1534,139102650900639),(1535,887303695062114436),(1536,255035295425001063863829135382),(1537,999917328870596767),(1538,596757827774519329196113895569),(1539,108203214755541697383817257),(1540,123709756686490),(1541,14094344349),(1542,14430126287),(1545,118211594543263),(1546,103366442524835),(1547,8523224525002509770911),(1548,93696104699460626541625351),(1549,7674638256169058181253),(1550,2804215866271247515654),(1552,11806208974138932191257),(1553,13134644792564009197636),(1554,14899929286),(1555,70728949664524332602507421),(1556,14020088509750529450013),(1557,127557308579973),(1558,1720389),(1559,1153060607727427743),(1560,8892330548760434614434),(1561,93696104699460627078701094),(1563,13208400238713585934383),(1565,11437841578103627202598),(1566,9445818460808339390640),(1567,13134604257418583793732),(1568,1139516820879220900),(1570,1071984270166999255),(1573,1130504673687797908),(1574,28317776302989068642130713059196548773031746617348),(1575,11806479192865621934111),(1576,89464347758918367367462917),(1577,623997346814183088106639982782),(1578,10920940892388331823109),(1580,108203214755541699263078479),(1581,7010591510958326538409),(1582,10367538570177045381128),(1583,1085495069048881318),(1584,93696104699460626340372505),(1586,1153060609002479789),(1587,1085494518219202729),(1588,855784546460942375),(1589,70730204196258027511496836),(1590,127556637491281),(1591,619041958920279965994392551591),(1592,122105418783587037975224354),(1593,8892375605650314944687),(1594,981902380337037398),(1595,614081130122138649675026276472),(1596,14698602694),(1597,136905372475573),(1598,122060220809351),(1599,118211594346631),(1600,14094344339),(1601,11437274089914821238809),(1602,1117025213168541816),(1604,8892384607899552678050),(1605,114852565098911132446892085),(1606,108202698242201285109932073),(1607,1044949476047986823),(1608,981886983952621719),(1609,465520165232438128281692356756),(1610,1044948926292172936),(1611,1080983771162443888),(1612,1153045214564835488),(1613,11806208975237504303121),(1614,15503909014),(1615,8818588628804915822788),(1616,1153045214564442269),(1617,1157552663086948518),(1618,139104932864184),(1619,70126220951332925597876358),(1620,1085495066833854599),(1621,1878069772278439996),(1622,1884387),(1623,72544109475047531231707272),(1624,127557309087877),(1625,16711950520),(1626,1035950524204638342),(1627,1139548160853377249),(1628,1080956277666684968),(1629,139104194404542),(1630,1080995317846433966),(1632,94569275629716),(1633,6789217068525479428228),(1634,52896666541324006669254792),(1635,815243901531111464),(1636,16980123805),(1637,1761476),(1638,1126036810940031166),(1640,1035925232349929606),(1641,9445818463007429894320),(1643,13134604260167631298596),(1645,1720453),(1646,563012080190791721),(1647,1121520017173127328),(1648,1212549),(1649,1286277),(1650,119860593524760),(1651,15385107008019447037972),(1652,36574359997420865372045380),(1653,139104395993310),(1654,1139534414944387231),(1655,123709957603473),(1656,123709957578897),(1658,132506252460240),(1659,1071984270166999247),(1660,127558852821199),(1661,1153058959735447774),(1662,1153052361591742654),(1663,93998484012079937745469490),(1664,1873563973359403112),(1665,1153060608667033757),(1666,1040455772629680294),(1667,1153060609606557853),(1668,14899929223),(1669,1121523315238346888),(1670,1013424279260496031),(1671,1761413),(1672,1053966022494265479),(1673,77380587579822930671272098),(1674,108207678930658481849253958),(1675,77380587633866126736605346),(1676,9445746397715132317841),(1677,2924853),(1678,6789194545579406041221),(1680,140754468610253),(1681,118211594543254),(1682,16712007905),(1683,2040049),(1684,139104932839614),(1685,17181909223),(1686,15348159470078624301064),(1687,1859789),(1688,140754200436967),(1689,2924865),(1690,126035128903311656718057517),(1691,131957436235919),(1692,136904768757953),(1693,136905372795105),(1694,1468229559052197894),(1695,16711999713),(1698,138003609215126),(1704,70124486754712069675851909),(1707,64684283618913795393675415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e2485ca5b0a39 0xc1419f45398a26 0x19042e6490f822e 0x24de37586909227) (w 0x260e35086a3129d 0x260c4ad86a91335 0x283e39d894c930f 0x28d62e786071665)) (q (w 0x1672511ca230b35 0xfd45a34a3d89ea 0x298e40188409487 0xb0a544c3091595) (w 0x11345ad42c3836a 0x13dc275800e9517 0x2ac63818c2e952f 0x1ca2536c00314d9))) (q (q (w 0xc39a47298006 0x1cbe001872e8e6b 0x1e4a399c0030e65 0xc3ca47938006) (w 0x1e3e001878e8f2b 0x1d1a3a0c0030e81 0xc13147478006 0x29560018a5484c7)) (q (w 0x3072565c00318e1 0xc0874ad98006 0x2b7e0018c4c821f 0x1f6a001c0031159) (w 0x22b666d8c7f019a 0x120a57fc53d1241 0x1dfc10c4b33889a 0x1ccc3c9477f8e66)))) (q (q (q (w 0x2d3e2f785849673 0x173228cc2250a31 0x2d6e64e8465069e 0x28525aec1ef1241) (w 0x19925adc5ed16b6 0x1d22332c28f050a 0x1ccc3bc47498e52 0x1e3c3be82168ef3)) (q (w 0x3c00a8824842f 0x16da5c4c9a30032 0x2e5e548833f0cfe 0x48c2994b998f66) (w 0x7bc18f4ba78a2a 0x1e5e3cb8cba9767 0x2eee12f803304b1 0x5f25e4c6890dc1))) (q (q (w 0x2b5a5e8c2930522 0x3745a14ad783c2 0x2f7e18b85b09687 0x9be132826f07a1) (w 0x172a5f4c35f15a9 0x2a925f7c22708de 0x2a961ac898f043a 0x271a5f9ca810df9)) (q (w 0x291e1ef833d148e 0x113429180310901 0x1aa4088833c981f 0x106c35a4c1185fa) (w 0x182c371441b883e 0x18c2e34c1d8c0a 0x307e30486070b92 0x125c5fb83f50b15))))) (q (q (q (q (w 0x216c19e4c2f8936 0x83c3b6485b85fa 0x83c0858338986b 0x310e2b98bf69873) (w 0x150429f89a318ea 0x125c24d8ce5083e 0x106c4dd441f8926 0x150444a441f883e)) (q (w 0x312629f8ce4988f 0x313624d84970926 0x311c5c44c57932e 0x31c638586f698c7) (w 0x182c303841f0ded 0x321c3888c62990f 0x181c3058c711376 0x107c24d84970926))) (q (q (w 0x318e1078244883f 0x3072643c0e515b1 0x2c6c2d54c1d8e2e 0x182c28686909637) (w 0x1f4a65fc3090c12 0x8c427e81231516 0x17c42f4805f05ee 0x32742328c450b9e)) (q (w 0x14fc2a08c751346 0x124c138860704d6 0x124e304849b092e 0x91224dc1cf0b41) (w 0x163c4a04a8b80de 0x335637389be999f 0x124e4dd84931129 0x17bc2e4824b0d6d)))) (q (q (q (w 0x92e24986090c0e 0x268c38f85010cc1 0xbcc17a85e7003a 0x181c13584930496) (w 0x107c304860504e2 0x104c0d388d68497 0xfc067843c8927 0x18243038bbe8bcf)) (q (w 0x182c1d08cd4977f 0x1bf266ac3910c0a 0x15cc37e4cd98b0e 0xd4a679c6070c16) (w 0x336446b4d1f8612 0x181c30583d707be 0x350620f896b19b3 0x22540da808110e1))) (q (q (w 0x1f4c186832c9a87 0x214c03c807f0722 0xadc129824f1a86 0x26b434f841f12d6) (w 0x119c52d424f8496 0x1434241851f04a7 0x2fa466c89569a87 0xadc42984130722)) (q (w 0x20fc3e0841f12d6 0x92c4d6869f0d5a 0x6ac3da88b697d3 0x110c2d681e717d2) (w 0x1ab441b88031a86 0x25ac484853f132e 0x93c2d2869f083e 0x1a5412589ad0baa)))))) (q (q (q (q (q (w 0x15cc601424f912a 0x15040d089a311ae 0x10346a0889512ae 0x1ab4429883f0f82) (w 0xadc2868cd50baa 0x1a5c12589ad0d3e 0x107c4b5824f1282 0x1bfc370424f98ae)) (q (w 0x101245bc6050c16 0x1bd435c857b06ce 0x181c30587090dee 0xcf2484c27504e2) (w 0x1ee455e89db026a 0xe844cb841519b2 0x14f40dc82fd0d36 0xdb444a89571282))) (q (q (w 0x107c4b582b706ce 0x107c48489a30d6e 0x93c4dd88b7137e 0x1a9c2c28956826b) (w 0x26ec12589ad026a 0x14f444a4135849e 0x161629d8996849f 0x242620981b91129)) (q (w 0xadc1eb84010925 0x1982249c41f12d6 0x181430385010e1a 0xadc66c89088cc3) (w 0x1c2484c41f12d6 0x24242c240718e92 0x198462389a28e93 0x9ac09a82f305ea)))) (q (q (q (w 0x26ea179c41f04e2 0x4d417a82f315ce 0x4d620f827104d6 0x1bdc249874912ad) (w 0x1a54356883f0f82 0x191c41d89bb0d3e 0x182c135823705ea 0x26b420f82710c0e)) (q (w 0xbce09a85d10496 0x182c37a85870b09 0x9d424984050c0e 0x1ab441f87c104e2) (w 0x92c4d6869f0ba2 0x1bdc20f81350d2a 0x26ea249c6070c16 0x24a412a84930d6a))) (q (q (w 0x1ab2179c13505e6 0x15044dd44938d2a 0x9c417a85f90b0b 0x4d4179865f04d6) (w 0x1e3a179c895083e 0x132330c1f90eee 0x316427087df0f8e 0x16a432b802b0942)) (q (w 0x200c54888230b56 0xadc41b8835107a 0x183c12589ad0b4a 0x26b434f85d10d5a) (w 0x26fc34980af0496 0x1d262bd86fc8497 0x26ec4db824b05f1 0x9ac384865f0e06))))) (q (q (q (q (w 0x268c09a841f04e2 0x10045a3424b85e6 0x92c6218c5685f3 0x1ad2179c2f31346) (w 0x191c41d425584aa 0xbcc4dd825505ea 0x107c138826b0496 0x4fc2094135826a)) (q (w 0x276c57887b918c6 0x83c125c3390f5e 0x9ae62689ba84ab 0x1fe2179ca6d0481) (w 0xf5c208441f80c6 0x197e3ca881a8823 0x2df23bbc62d14a9 0x8c23e3c7e91016))) (q (q (w 0xa2118c5c9183e 0x1f7e0f78cd71526 0x182413886070461 0xea41cc87de8463) (w 0x1f7e34d860f123e 0x25044948231135a 0x8c64ab836b06de 0x1bd23f4ca9d1821)) (q (w 0x1fe6303860b0af6 0x1c844db83650461 0x1adc3588717137e 0xdb424c89288463) (w 0x225438489a30d6e 0x2ec456f47218d62 0x7dc0f980e513b6 0x2aec55e86bf0f72)))) (q (q (q (w 0x265c66c852f081e 0xd9c4ab82fd0a7a 0x25041d08bcf1252 0x17f434c860f0e42) (w 0x1adc50d89bf12fe 0x1824303816b135a 0x268c0dc8707136e 0x8c44b586b10e12)) (q (w 0x20145674231912a 0x2114425884d1522 0x17e449445fd8b4a 0x202e41d82308e43) (w 0x333a390c7210461 0x252c4df481b979e 0x2e544b587211036 0x93e44a824f1016))) (q (q (w 0x1c86309861114a9 0x268a3fcc7090ff1 0x14d2127c24f1966 0xc9406b851f08ea) (w 0x30bc28686910626 0xd941b5860904ea 0x8c412786af0dee 0xdfa189c6070c16)) (q (w 0x7bc307831f12be 0x1eb44018a730d36 0xc4c62189971822 0x255c60e82fd137e) (w 0x105c4a08929112a 0x17441b5836f06ca 0x93c35786f707ae 0x202c303860b0462))))))) (q (q (q (q (q (q (w 0x14f42c389968627 0x9d41388367080a 0x93c35786f717ee 0xc4c303860b0462) (w 0x26fc29e881a882f 0x202c20b8929116e 0x24a220bc31312d6 0xd841b38941120e)) (q (w 0x1fe446b84050342 0x22dc4df84171346 0x1abc37b827504e2 0x181c3058231049e) (w 0x8c6189896b1016 0x93e0f7869d0635 0x23ba118c2311129 0x9d634d85a503de))) (q (q (w 0x268a189c2310b09 0x1016333831309f6 0xc6a20bc0e515bd 0x32fc4ab447585fe) (w 0x7ac15f82468b0b 0xc4c38689a28d5f 0x181c2028895136e 0x22544db81350c0a)) (q (w 0x1e3c106872e8627 0x1fe6165840c880b 0x1d22302c60512f5 0x16144a047498802) (w 0x26b41658cdd04aa 0x14408183d712d6 0x143429986fd0e22 0x14fc4cb8c430ae6)))) (q (q (q (w 0x24a42f286070c16 0xc4c30289bf112a 0x9564d182311376 0x161635f83990dad) (w 0x8c44dd854104a9 0x8c41354255912a 0x17645df89ac84d7 0xc4c11889bb0ba2)) (q (w 0xf5c679480b84aa 0x26fc30289a29037 0x20ee1af89ca8c0b 0x1d26303860b0e91) (w 0x9ac4cb881b1345 0x11e405f88709037 0x2eec03f869f151a 0x1f4c4d681a1005e))) (q (q (w 0x235c0568351069a 0x14c45d3805112d6 0x33cc5a087491702 0x206c2868c7f0ae6) (w 0x125c138860b1016 0x268c12a8895026a 0x26ec18986050d26 0xbe13589970462)) (q (w 0x40c19e82fb0d21 0x1824305850d155a 0x4d611889bb0d46 0x9561d182c50819) (w 0x26b209ac5730269 0x181c2e885d9188a 0x9c611889bb0c12 0x1ab441f87b30269))))) (q (q (q (q (w 0x255c351881b04e2 0x1a4c1358997005e 0x8c44dd89a30c0a 0x8c44dd85410626) (w 0x6e457e402f912a 0x8c61b1842c826b 0x185436a84a30c9d 0x20f4411883713ba)) (q (w 0x8c61f7823084d7 0x1cba138c71d1a05 0x1d6c0784313823a 0xa842db40f18e52) (w 0xbec6344497853e 0x1e340f587928c0b 0x18262bd8ab08c0f 0x65402e82ad0465))) (q (q (w 0x70455c84010c17 0x229c55c889c8e93 0x4cc25f862e8eb7 0x1d262bd87488fa7) (w 0x1bea405c57b0191 0x86a40dc4010e1a 0x86e12182470532 0x2f8a14cc06f048d)) (q (w 0x1b5a438c3c10e3a 0xe7c18c48958d7e 0x7cc18c48b783de 0x1c0c53548d7873a) (w 0x220c44788791136 0x2214304887a91df 0x17a427d847e920f 0x24a62778c969213)))) (q (q (q (w 0x22524a0c3030f25 0xb2c5f64957872a 0x25fe509888292d7 0x9da4cbc22f0b95) (w 0xd5c1f483ed03c2 0x31424d1c02f06aa 0x9c12349ad8042 0x12fc32740218042)) (q (w 0xaec3c744bb8976 0xe4c17949b78582 0xe6423a42f3873a 0xf6c1f0878e88eb) (w 0x1b5633e86d49377 0x25924dfc05d0465 0x16da509c7190e36 0x7841a94a6d94da))) (q (q (w 0x19c1224a8d83c6 0x2ac608b80ca953b 0x16ea567c3f10df1 0x45406545bb841e) (w 0x45c5fc40cb828a 0x274601789d0822b 0x20c213bc02f04ed 0xbc3a24831805e)) (q (w 0xeee01783ba8e8b 0xec21dbc02f076d 0xbc5a243b1805e 0x2b0e0178ac295cf) (w 0x286257ec02f16a1 0xbc5404a19805e 0x2d160178b9e9503 0x2ed21dcc02f0771)))))) (q (q (q (q (q (w 0xbc5c84b51805e 0x2e160178b8496fb 0x263a592c02f1649 0xbc007498f805e) (w 0x2a7e0178a9e801f 0xa22593c02f164d 0xbc00a4289805e 0x660178018802b)) (q (w 0x32224bac02f12e9 0xbc6134b91805e 0x160178004973f 0x31aa16ec02f05b9) (w 0xbc42e4bb5805e 0x2efe0178d1690bb 0x344a415c02f1055 0xbc5244bcf805e))) (q (q (w 0x2f8e0178c049493 0x2a5a5f4c02f1a21 0xbc5f94a97805e 0x2b5e0178ad697db) (w 0x2a923cbc02f0f2d 0xd74442402f805e 0x223c0e3887a954b 0x2fde007882c97e7)) (q (w 0x1e4a5fcc2cb0cad 0x1d041d74c0387ba 0x13ec2778624875f 0x1b0c50b85970dc2) (w 0x643f94c058e06 0x643f04c1d801e 0x138c5f4800f183f 0x543fe4c2789de)))) (q (q (q (w 0x1202617c00f0032 0x1c3c4d24c438102 0x17ac62f4c458e22 0x31361de89d0988f) (w 0x2fde00c801517ed 0x10a421782e113a1 0x315e411865098a3 0x1f6a62fc3b51491)) (q (w 0x10b2634c00f0032 0x2922635c9d11492 0x3226217842907d2 0xed45a28a49178d) (w 0x16942d54bc79912 0x333e2018276997f 0xe3c1a981851aad 0xbe0178277061e))) (q (q (w 0xc6a0c2c3a10dbd 0x5460f4cd58cfa 0xe743c94c1f801e 0xe944514cd98726) (w 0x2f843208bbe99e7 0x1b0c43f8d118096 0x6d442b4d138e06 0x78c0ef83309a2f)) (q (w 0x350e2d285ac9a83 0x12726a3c4030df5 0x220a6a4c4e309de 0x27ae1ef8c2113d6) (w 0xd5a6a5ca8118b5 0x297a6a6c1e11646 0x297e1ff8a81076e 0x31aa6a7c1a510a9))))) (q (q (q (q (w 0x1c4462883b30786 0xb64172827698a3 0x241e483889a98d7 0xfde1fe83f704ed) (w 0x221a118cc5f0461 0xb84017497f92fe 0xbe1f8842705aa 0x11540c081490915)) (q (w 0x133437a40498092 0x1b920c0c4710996 0x3e440c44558772 0x1e42265c87901e6) (w 0x17dc33444cd8d7a 0x7cc18d479189f6 0xb94331439d873a 0x31a262fc5eb0c66))) (q (q (w 0x5460e4c69802a 0xfa61f48276983b 0x31060ef8c411229 0x1c740e382311911) (w 0xfa61f683e88463 0xfb608f81251049 0x9da6a9c4e90b39 0x962526c3f7149a)) (q (w 0x33925ddcbbb040a 0xb545734d558ade 0x2efa644cc8915fa 0x112c2404d5787fe) (w 0x1144190444b89de 0x356e69b81929ab3 0x54a359c5ef0d65 0x23c20a9c277158a)))) (q (q (q (w 0x12b42ce4d5d8af2 0x1c0c2bd897d0dc2 0x2b74584459d8d86 0x357e031823495bb) (w 0x16da6b0c7c11051 0x33326b1c62d0426 0x12f43284d6587ea 0x190c37e4d678cae)) (q (w 0xe061c08b509ad3 0x23c25a8c1cd1911 0x1bf2644c56d0aee 0x10f26b5c1951a6e) (w 0xa8c11a4d6d9692 0x47c09287e0846b 0x195615b86549adf 0x19aa1fec3fd06b5))) (q (q (w 0xd8c5a84d7189e2 0x169e2bd85a696a3 0x35ce35286a912a5 0x31426bac57b1941) (w 0x85459c4c51839a 0x300e1ec8c029673 0xba1ddc3bb1489 0xbe1b18bc70d86)) (q (w 0x35de43d83911779 0xa226bcca91008d 0x1e246bc4d7b854a 0x7bc2d588091002) (w 0x1892400c2fd0b4a 0x133c5f04d7996a6 0x26da267c6c30dee 0x86e10d82470efa)))))))) (q (q (q (q (q (q (q (w 0x35f61b583651261 0x1b4618c86d11081 0x109a420c2af0c89 0x178c4914d7f85aa) (w 0x360e2f188e09b03 0x32ea65cc5e31971 0x177c4d24d858c82 0x362632085c89b0f)) (q (w 0x2d141e289d11b09 0x362e03384809b0b 0xfa2118c3630461 0xfbc5464d8d91fe) (w 0xd8c10e8bba87df 0x317e30f8c5e9777 0x2b5e13b8ad71b11 0x1ba46c4c61f04ed))) (q (q (w 0x1b9434286c718e6 0x187c14386629b1f 0x18d631a8cf68cc7 0x32fa67bc63b179d) (w 0xfec6674cbf8bae 0x333e40f865087f7 0x2bda6c8c641179d 0x2db44be4d938c8a)) (q (w 0x2d3466b4b6d8dc2 0x138c2bc8596969b 0x2f415382f49b2b 0x12b44be42a7818a) (w 0x365e0e580c2895b 0xf426c9c4cf1b25 0x12b43704d99870a 0xff611583fc895b)))) (q (q (q (w 0x1dda6cdc9d517f1 0x16fc24047778c56 0x15b447884ef090e 0x1c0c5f084cf15ee) (w 0x7a60f4831a8b7f 0x2a0a179c31705e5 0xec5ff43178356 0x14e62be85388077)) (q (w 0x2a52519c5e91465 0x175c4824a958e06 0x290e3888a42920b 0x202a487c6a9121d) (w 0x1aa408a480b838a 0x25ae2f2896a822b 0x15d258bc1c1162d 0x17a431a45758d2e))) (q (q (w 0x88634982208c6b 0x30d25f0c5dd18c5 0x22240384bff8d4e 0x16ee35385ba80e3) (w 0x2ac2586c69b1619 0x174c13a4ab1860a 0x32e28480ca84eb 0x35321cec69d0739)) (q (w 0xedc0a94c3583c6 0x318e34d8c8a82a7 0x2c220c2c69b0309 0x1a9c6b14b098d32) (w 0x2f1e1b18bc69917 0x297a69ac69b1a69 0x17fc3904a5f86be 0x353638885a68e43))))) (q (q (q (q (w 0xa723bbc6010eed 0x175c3e3429d8426 0x20062eb88008f8f 0x2d32017c705005d) (w 0x7bc0234b4d8ba6 0x17f62ed85fc808f 0x1472010c02105e5 0x142455842f38d1e)) (q (w 0xa76353829c9563 0x34aa400c69d1001 0x1de40fc4d638e2a 0x1ba43638d888ef3) (w 0x18f43344d898dca 0x2d4c6aa463d89ca 0x32860e08ca11446 0x11a513ca2717fd))) (q (q (w 0x32925ffca9115e2 0x1ee42054d5586ca 0xce429485b89b3b 0x14a635287ad101a) (w 0x35726cfc68906b5 0x2dcc5264d5d8ade 0x176c12043f787ee 0x18c632f863096e7)) (q (w 0xc7a32fc1550321 0x6e443c41ed83da 0x18a44754da18366 0x16242018d689b47) (w 0x362e2288d8a9ad3 0x2492389c7131a61 0x22426d2c5e30baa 0x22026d3c8810bba)))) (q (q (q (w 0x17744954da98bc6 0x198c3714dab8bb2 0x2643198a810c3e 0x166a30fc6c30e02) (w 0x138c68646638ade 0x26462f8a808dc7 0x7945e040998e02 0x17544cf40998132)) (q (w 0x34362ea889098bf 0x2fee1dc8bfb04ed 0x11026d6c0191199 0x36be00a8019001e) (w 0x2b5e346830f15ad 0x1b426d8c5df1219 0x1b460f78a731006 0x235c18c81f70005))) (q (q (w 0x29cc53140038d3a 0x298e2f08ccf11af 0xbd2667c3911489 0x12dc60b8c770c46) (w 0x28ec04a868f0a22 0x236c45d8d5d0892 0x65c0d081ab0b32 0x25f2311c4fd080e)) (q (w 0x244430f4c178d8a 0x187e2f4871312b6 0x188e0da862310e9 0x269c3118ccf1505) (w 0x101c50e83791382 0x256a30fc53d0c3e 0x248a30fc61f143a 0x24ea311c92d1ac6)))))) (q (q (q (q (q (w 0x188c30f89451ac6 0x287444c461f8a7a 0x166230fc61f0c47 0x3d45474c7789d6) (w 0x36d61b286b49b67 0x24c44998d551275 0x36e65008d2a9b6f 0x36ee30f86cf0a7a)) (q (w 0x221a502cd851409 0x36ec4428a85950a 0x18dc3344dbb8c3e 0x36ec29e88989b7b) (w 0x2d142118dbc9b7f 0x13ec52785e91b1e 0x166a6c7c9110e3a 0x281c46d8b531aba))) (q (q (w 0x37064b789a70e3a 0x21d46e1c1cf0d81 0x3704086814100de 0x25bc4d3871d125a) (w 0x371e2f086d09b8b 0xa2621582db0511 0x27046e28dc70ebd 0x1c7449689451b1e)) (q (w 0x21d26c7c96f134e 0x37042d0819f09fa 0x65c4b789a70e3a 0x22644ad8dbf1b1e) (w 0x27b230fc61f1b76 0xd5a4bcc6c312f2 0x187a6c7c1e303c2 0x3ec0be4dbb8a76)))) (q (q (q (w 0x2a40ca4dbf8122 0x3706080851c8153 0x1b14287884719b6 0x10a46bd842e9b8f) (w 0x372629f861e9af7 0xc626e5cda90d59 0x2204522839103de 0x37246dd888f1106)) (q (w 0x1a5c3508dca9b77 0x1ea46dd4dcb9106 0x187c6e48dcb107e 0xdf62f7837c8c3f) (w 0x9da131c26307cd 0x2d3c4d342a5854a 0x25421f3c61f0a7a 0xdf21f3c3e70a7a))) (q (q (w 0x28ec478437d8e2a 0x4026ddc6870d8a 0x260442385bf0062 0xeec4788d2f0892) (w 0x133c37c86410ada 0x1b0c4bc8a81179e 0x1c0c1be89110132 0x16fe2f78ab686fb)) (q (w 0x187c1f3837d12b6 0xf9e29e89a686fb 0x1aca6e4c9111409 0xc826e5c36f0e2e) (w 0x3642190c441087a 0xeee38183bb12f2 0x1a243478b071791 0x2c1e66c80028883))))) (q (q (q (q (w 0xe5e1cb83a70f25 0xba1d3c3ef1869 0xe9e1b183a71b0a 0x187451d8687196d) (w 0x1c0c2bd8d1087df 0x14fc1be461d8d86 0xeec0cd887886fb 0x21fc44286cf120e)) (q (w 0xc0248b4a9793 0x1ea43f18795063a 0x20d416282bd0ee6 0x29ec3568853107e) (w 0xf44672837b093e 0x15dc2b6839110f2 0xeec4bc88970abe 0x2643818d13148a))) (q (q (w 0x187c3678bc9120e 0x224c43f88851112 0x221c44186970d42 0xc3c1ad400386fa) (w 0xeec4bc83d11502 0xc0818703148a 0x187c442822510fe 0xbfc18e400386fa)) (q (w 0x26629d888e8093 0xe9a001c37d0006 0xdf444280030a4a 0x2d3c44c40038c3e) (w 0x187c1be88850006 0xbfe27e84868007 0x236a187c0f51315 0x16fc1bdc9110c3a)))) (q (q (q (w 0xe9e1b786b286fb 0xeee1ef81a10fd1 0x25bc4d3837d199e 0xdf629e853f0006) (w 0xdf61be85ef1435 0x14fc1be8dcb1b91 0x16fe29e893a86fb 0xdf44a285ef156e)) (q (w 0x1a745d9437d8a7e 0xbf40ed837a8c3f 0x1eb4539861e86f7 0xf9c49682fd06f6) (w 0xcdc1b88a1512de 0xdee1be853f0006 0x1ace1bd853f1b91 0x1acc3b9c7171a55))) (q (q (w 0xdc450a437b86f6 0xdec29f8945066e 0x25143b9800306fa 0x29521bdc53f06f6) (w 0x35dc522437d893e 0x14ec447887f0c3a 0xc44c88870d2e 0x2812001c37b1106)) (q (w 0x2874001837b10fe 0xdee29f88ba8007 0xa22359c1cd1af5 0x5f45e8809d07d2) (w 0x9c437287d5078e 0x2761e3871d039a 0x1aca138c50f0e9d 0x2602144c3c70e3a))))))) (q (q (q (q (q (q (w 0x127421e46b38e2a 0x113422485110a1e 0x121c28e846108d2 0x10fa3b9c5ed090a) (w 0x14442e58b6903c2 0x148c01a84770d16 0xd62f687730a3a 0x260223bc7031301)) (q (w 0x269c3b9c7030f46 0x38429f853d1222 0x12442c549078006 0x1acc50f458b891a) (w 0x241c355853d0e26 0xc07085b30d9e 0x3c644480f08e27 0x188a3b9c87f0ee5))) (q (q (w 0x1c4c3b9888f0a76 0x2fe2001c00301c2 0x1b842d0860d09aa 0x1c4e05180bc8c47) (w 0x12ae25584c70029 0x146a3b9c11d1831 0x257c18c49078876 0xfa4418495f90d2)) (q (w 0x39c07787329063 0x93c30289e29697 0xe5e5a583968c0b 0x20024f1c50f0a39) (w 0x2a4c66b4b4b8c1a 0xc0456c4a9391d6 0x143c28d4ad98632 0x187c07780469767)))) (q (q (q (w 0x1ebc5398af11022 0x1d7a5e4c2fd0f5a 0xda42134bd18da2 0x7ec1964c1985da) (w 0x27443cb4c3586d2 0x143c3484797878a 0x32de0f181e5093a 0x333e08d811110f5)) (q (w 0x221434e81ef1525 0x2efa549c8971102 0x187a201c6c30806 0x20243c487a9135a) (w 0x175c0f78801197e 0x200610782fd0d3a 0xbf440088ed049d 0x26b600c810091db))) (q (q (w 0x26b266cc44306fd 0x14fc44049ad801e 0x344e68d83189a23 0x33ea6bbc56d1419) (w 0x14fc4474cfb8ada 0x2a546bb8ce49af7 0x33dc5fd4d7797ca 0x1b0c6328a95196e)) (q (w 0x1a3c4734cf797ca 0x29405f48e78a3a 0x36226c2c2df00ee 0xfcc67e4d89968a) (w 0x15d607585749b23 0x99417685f71775 0x372629f88849777 0x1e8c2b681731359))))) (q (q (q (q (w 0x20623d1cbe5148a 0x14fc44349ad8a7e 0x22443148a929b97 0x28145a28b7b1976) (w 0x25fc43f84210832 0x101c29f8b530882 0x25ec3068a450d9e 0x3642220c6c312fa)) (q (w 0xabc68e4a938c86 0x14442108cbb0202 0x29244c0884313a6 0x25e443f89d1168a) (w 0x12b452283b51992 0x2dee29f86c31422 0x1bea65dc4e30b2d 0x34761378d990c8a))) (q (q (w 0x26026c8c0cd0201 0x373e5a98dcd82e6 0xf0461a86250dd1 0x165a61ac97d0d12) (w 0x2c446084dd189de 0x21c61ae88709623 0x3672515c36f1455 0x1682608c9db0722)) (q (w 0x367637284ad0842 0x2e4a6e9c49d087d 0x2d4c2d0897d08fa 0xb340378d2c9bab) (w 0x375e6328bfa9a5b 0x52a513ca2711d9 0x8e634a8cbf0472 0x9da6bdc53b1af5)))) (q (q (q (w 0x6ac44742df85be 0x21e40d888549bb3 0x2e4e5c986e48363 0x351a6edcc1511c9) (w 0xa841314d478c86 0x37666ec88b09bbb 0x105420782c51805 0x93c56c88689bbf)) (q (w 0x114c501486983de 0x45c18944538c56 0xc4e103825a822f 0xee21a3c4e7068d) (w 0xc241af83cb1a96 0x363438d8c1895b3 0x176444b471b8782 0xb646de4c199122))) (q (q (w 0x3c21f4d4b9bae 0xc54367897e9b7b 0x1c646bb497f8a7e 0x37866bd853f1aef) (w 0x291431183911555 0x21ea311c2cb0d86 0xf5c0cd86fb0af6 0x194420684150c52)) (q (w 0x25ec522860d0722 0x20fc3e08a6b10f2 0x2aae165883d1046 0x100e381840319d9) (w 0x2b8a676c67f092d 0x11044434ae38a1e 0x110438e88868883 0x1f0441186228883)))))) (q (q (q (q (q (w 0x1a54356883f107a 0x11046d588970d42 0x11066f08d111af6 0x110622087031af5) (w 0x166243805908fd 0x32ea220c53f0881 0x36ae67286238aee 0x22426f1c12506b5)) (q (w 0x316a220c4410a7e 0x316e3478b450832 0x2834508863d0f45 0x362417685f7149e) (w 0x14ec509887f110e 0x193a31ec0990882 0x316c5c947a389ba 0xfe5e3803f19b6))) (q (q (w 0x18f4443871d16f5 0x18f629f84410132 0x2f4a509c39f14ad 0x300c3c78733022e) (w 0x123468e4a5787b2 0x16742bd897d0382 0x1b0c3818a4512f2 0xc5417e81db10f6)) (q (w 0x37444be448d880e 0x1b0c381859d8af6 0x1de25bdc3df10f6 0x30fc206827b0056) (w 0x2914306839119ae 0x3fc40c477992f6 0x210c4c080430a22 0x220c08a87030ef2)))) (q (q (q (w 0x35dc44b848d16f6 0x20dc3e087b31006 0x1a8434a86ad107e 0x222431e8441046e) (w 0x35dc04c448d8132 0x2b646e7826e8ef3 0x25e4540897d1b26 0x22143618703148a)) (q (w 0x18f4203844110fe 0x34343bc848d0132 0x1394278800e8883 0x224429f8440891b) (w 0xb3414c44418a7e 0x1de600184408c7b 0x1f3e34585f10f9d 0x2b663738bdd0665))) (q (q (w 0x220444b87031555 0x22ae5a988aa9557 0xee24bfc97f0ef1 0x2f2c6398635093a) (w 0x3304345850f06ee 0x17a41f7851d11ce 0x378a31ac71918ca 0x2aac35648e7845e)) (q (w 0x1a846f0853f0d2a 0x25fe4bf8d7b0ef2 0x17c438c84fb1a95 0x8941af8d1e9557) (w 0x1f3c226881896f7 0x2f2e28e85230a22 0x206455587cf1085 0x2f2c07b80ff10fe))))) (q (q (q (q (w 0x1de44bf8aab8a7e 0x296a4bfcd7b0882 0x19a415185cd08d2 0x375c50886370c6a) (w 0x360c65c871909f6 0x1de455585d10d56 0x11062208d7b12fe 0xe5e30f8397049d)) (q (w 0x18d62eb8d9b19ad 0x93a2dfc5bf1105 0x6cc1cf8415145e 0x1b9c2588ad8849f) (w 0x302c29186870d1e 0x18921e6c0fd079a 0xe4c18d44b18a16 0x1dfc3bd81f70e8e))) (q (q (w 0x4741ce869d0432 0x1ea43b68115067a 0x172a08ac2fd0f66 0x26d210cc4650be2) (w 0x1bfc38389bd1602 0x142312c6030bfe 0x15044d086378ae6 0x1bbc695476d9126)) (q (w 0x1db44dc805116b6 0x1db64ca89551356 0xb2c34e81ef1699 0x24fc312872b136a) (w 0x25a449381b90b1e 0x15044dc8a711772 0x255444986010bfe 0x20e435646258eda)))) (q (q (q (w 0x2b4466d87d88edb 0x26842b98ba70a1a 0x18964aa89950c4a 0x25a23bccb7d11e9) (w 0x2cb23bdc93f18c6 0x158c2c9477f86ca 0x101610484048ac7 0x1f664d4871f1385)) (q (w 0x93a41cc77714d9 0x7cc3bb49278596 0x183c2f0865092ff 0x16c62f085b09357) (w 0x28be36284fb0959 0x35843294a5b8b2e 0x78c0f286908ca7 0x6d40d0885894db))) (q (q (w 0x23240cf886490b3 0x18c1ad48c990b2 0x2b662b58a5a9557 0x81412b4b018e3a) (w 0x81403c812e840b 0x29fc1a98b2f0622 0x10642118b45043a 0x29843728205878a)) (q (w 0x50417d87a08847 0x20c4115810306a6 0x20c66568dc68f43 0x3ac34b806f0f42) (w 0x21ac446899b1242 0x65c5308939115e 0x71c2118d55039e 0x10641e283911602))))))))) (q (q (q (q (q (q (q (q (w 0x1b1438e86e5168a 0x108c00188308847 0x108e38e86c514c2 0x23e23d0c56d159d) (w 0x355421189110882 0x108437244239602 0x108e38e86c50846 0x108c38e8a2f0b41)) (q (w 0x108e38e86c51a0e 0x20c66db84411289 0x1b8452783c51af1 0x36ea1e2c71d0dca) (w 0xf142208d551446 0x355448843c58e3a 0x2eec6c446e18882 0x210a517c71d0e36))) (q (q (w 0x260401f81010a22 0xfe38e8363145e 0x24b46e285d717a1 0x20c44d880eb007e) (w 0x22ec19b871d0006 0x22642c68407039a 0x110437083c5032e 0x2924213403f9aaa)) (q (w 0x21c41e08d8d0d8e 0x1c7401f8a6906ba 0x3274119403f8dc2 0x48c4d1835704ca) (w 0x36221e2c3110022 0x40c4cc820703b2 0x1e0c0a0863d0486 0x3ac0d486d10ebe)))) (q (q (q (w 0x266c45781d98bc6 0x2d746aa806f0512 0x24e4446892110d6 0x21c401f871d078a) (w 0x343c6e043c590ba 0x1bc0ec46e18a1a 0x21ac4cd88af16ba 0x1b8449c888d1242)) (q (w 0x21741e28d550512 0x766438803f0e3a 0x7342858a230939 0x23e466586e1078e) (w 0x10ea144c71d002e 0x9a463f8bb51676 0x108c2868ccb1a1e 0x3ac04e88ae878b))) (q (q (w 0x28144c9409d81c2 0x1b4441b86ad0d3e 0x266c34e85e3013a 0xf1449c888d1242) (w 0xa240ec83650e3a 0x276211803f10e2 0xfc04e88f9005d 0x2f1c1188363040a)) (q (w 0xfc04e88f90e3a 0x36346bf8bfa805f 0x23e401783c111fe 0x2741b1803f0e3a) (w 0x1c6c2858c34805f 0x1c743678c410782 0x1064285801883b3 0x48c5d383550ae2))))) (q (q (q (q (w 0x2d445e386e10622 0xbc66581d90512 0xd8c01f84230e3a 0x200c61f402f813a) (w 0x2762de8cac807f 0x2b445d38cb1087d 0x15c4271845f036e 0x8162b88c9883b3)) (q (w 0x8c649085e31335 0x4b2144c43b1995 0x19c436a43c5838e 0x1b6c33786de8833) (w 0x18fc23585c68847 0x4ac091843a8b7b 0x15d61d585748dab 0x7a236dc1cf0185))) (q (q (w 0x1a3c05041e98752 0x1b862a9848a8dbf 0x1c6e21e843f0a61 0x2a1c40285c10d59) (w 0x19cc68045c18d2a 0x1a5444f86d71006 0x10a22e0c5c11096 0x4ba418c1cd15ce)) (q (w 0x6d4587485d819a 0x23fe17e8b1090e3 0x268e0f081e50b95 0x2fda517c8f908ca) (w 0x24e2524c5830afa 0xe842064a618882 0x1b0c2868a6c94d3 0x2c063648cb694ff)))) (q (q (q (w 0x15dc2b68b530939 0x376a587c7110b36 0xf4a588c8e50782 0x2d466ed833101fa) (w 0x2c025adc3ab123d 0x1fba580c4950922 0x5c43f853d1996 0x12725ddc013001a)) (q (w 0x11242868c0d1602 0x21fc29e8bc78fde 0x4c00680171776 0x2f2e53f87ee9777) (w 0x27e62db89f90b69 0x1e543e6c7cd088d 0x154c3ff4bd18aae 0xc541b58b108aa7))) (q (q (w 0x2c4638b8a2a8fff 0x1e925e9cab30485 0x2f7617e879f17fe 0xc7c0758d031141) (w 0xc5174bff85fa 0x2f745ff4a2f8bda 0x1f6c5a5869d03de 0x20b451787fd1622)) (q (w 0x3400b87ff0e2e 0xdbc47047ff8026 0x1c8c2e885e10d72 0x28aa517cbbb11fa) (w 0x34e447e4b118e46 0x1b45e94b4b9776 0x245430687ff17fe 0x1ff43ef8801041e)))))) (q (q (q (q (q (w 0x7bc34e8b4b0bda 0xdac1b2882d0fe6 0x1f6c517887f0e46 0x2c4400b8013001a) (w 0x1fca3ffcbbb11fa 0x7840f1880116c6 0x24543078b110fb6 0x1ae42f687fd194a)) (q (w 0x2eec47e87230ffe 0x1ffe009800d002e 0x23f43ff8b8d11c9 0x71c5ab47ff9776) (w 0x2eec69288fc945f 0x142c0b985a09697 0x2d2e2f68b4a8a17 0x22825abc5711849))) (q (q (w 0xf7c1d288c10382 0x22860cb8413082a 0x77c0f1826716a1 0x320a5a8c8e504e6) (w 0x15ec3dc88cd13b6 0x1f742d085971142 0x21fc009800d002e 0x83c3848b011a92)) (q (w 0xd843ed87f30596 0x2eec47e8b5106da 0x1ffc3ee8b4b0ffa 0x2454009800d002e) (w 0x17e435847db862a 0x23f4580c7091143 0x1f7466e88e11776 0x5c009800d0ffe)))) (q (q (q (w 0x5c48a87db105a 0x5023edc013001a 0x12c45c94b4b8206 0x5cc45544b18dd2) (w 0x2604258832707a2 0x1ffc13982670c8e 0x23f43ed8715194a 0x11045e543d19776)) (q (w 0x5c00683d11316 0xd745b144b18026 0x78c00b86a30fe6 0x78e0f08013001a) (w 0x78c35d876d1299 0x191c6d889150d26 0x5c00683d11316 0xe442868a6d0026))) (q (q (w 0x99c13984b107a6 0xf444d6898a83c7 0x99e0098017001a 0x14345c083c5161d) (w 0x2eec47e8c1506ba 0x3413387ef03c6 0x17020f1c013002e 0xf1622182738c1e)) (q (w 0x341e8898b0a36 0x36c42868013002e 0x12c448a83a50c8e 0x78c3ee83d11316) (w 0x4c00d82670fde 0x105200dc00d002e 0xeba0f1c2cf036a 0x238214ec2c1053a))))) (q (q (q (q (w 0x17642f289010432 0xf444c581e503c2 0xb060098017001a 0x23e200dc7b50035) (w 0x262c43f801b0a7e 0x4c00b800d07a2 0x129435e897e8037 0x16142e085ab0b6a)) (q (w 0x2774548818518c6 0x20d430785a51006 0x1ff434f86ad106e 0x23cc3ee83a100a2) (w 0xb0400d882d0d2e 0x23f42b98c2508a2 0x1fbc53f89151776 0x341e8898b04ce))) (q (q (w 0x1bea00dc013002e 0x71c322812d07e2 0x5c5878051036e 0x2ab4286826d0026) (w 0x1fbc32387110ae6 0x4c00b800d04ce 0x6e5dd88fd0036 0xa22133c12907ed)) (q (w 0x17e450d426d8036 0xbf41d0854c8513 0x6c21f89068583 0xf462c3871a875f) (w 0xc8a1e9c4fd1885 0x2e74214432386de 0x329a1fbc6fb085a 0xb3432b44b18bda)))) (q (q (q (w 0x7cc66a458589be 0x1ba634e8b0d0752 0x31f23b6c57118f9 0x88c12b47db8ad6) (w 0x1c0c52d47dd86be 0x1c94280849a8fe7 0xe2c02f8b628937 0x102a3fec30906ba)) (q (w 0x1f042d28497186e 0x1ffe41a8a91107e 0x125e2d284970fe9 0xeba3fac7091ae9) (w 0x64455cc97001e 0x15b4479c4ef17d2 0x1c242cd8a230b42 0x1c4e03b8712920f))) (q (q (w 0x25fe3dd89dd0845 0x28262118a0917d5 0x2c6a536c3a50356 0x2b8253fc20f0b4a) (w 0x83c57c4b0d97d6 0x1060208aa295f3 0x2dca551c2db15cd 0xe8455d4b0f8596)) (q (w 0xb2c5344b518d36 0xc6c33e894c96e7 0x202440387a9109a 0x2e3634d860f19ae) (w 0x5d606680d502e9 0x2e4e07583ab0631 0x185e1d686170845 0x1f143a083070e51))))))) (q (q (q (q (q (q (w 0x6bc20a4307888e 0x15ac4654729874a 0xda417682588f8b 0x2cde33c8b3684b3) (w 0x10f25cec5111901 0x2af201ec03d01a2 0x2eee17e81ab01d6 0x2f2e4a58cb31351)) (q (w 0x30f25e9c1a51935 0x2b4c5044bdd8e1a 0x77423c859697ff 0x30562b987090d0e) (w 0x305437c834d1559 0x34942b987091966 0x30d63108d70982b 0x40261bc53f1105))) (q (q (w 0x148c288803702e2 0x24e20b8c4b70a36 0x117c0074c418a7a 0x9346514bb5976a) (w 0x2fda621c6b70d62 0x310c24284c518f2 0x11242e9893d08ca 0x24f2621c5d11996)) (q (w 0x245a62dc0510ba6 0x310e62d8c430bc2 0x316e523867d0a5d 0x2b204bc491012d) (w 0x25fc3944c738566 0x2cd659a86f692ff 0x33fa640c63f0b99 0x3266182890f0a12)))) (q (q (q (w 0x101c19b88a106e1 0x251c4a589470dfe 0x329e695893c9937 0x1bfc35a828906e1) (w 0x27429a4289928e 0x2761a2834d0d22 0x274144897913a1 0x1ad435886c311ca)) (q (w 0x27628689470dfe 0x133c2be826917ed 0x251c37f809d1a52 0x146c32c8b0a813b) (w 0x1bfc35589ff12f2 0x16fa1a2c9471436 0x252c36186ff1b3a 0x4942a345bf928e))) (q (q (w 0x24c46ea882d06b6 0x9bc64d817301f6 0x191415785bf1266 0x34a404e89390bda) (w 0x144434786c30dca 0x27fc32c8981068a 0x133c50d8af70d56 0x220a04ec9470dfe)) (q (w 0x274414443458a7a 0x239404e89791502 0x220a04ec9470dfe 0x48438d42899882) (w 0x402093cb55024e 0x107466f44cf8012 0x1c8c2b986fb0d6a 0xfd461c88c48a8f))))) (q (q (q (q (w 0x1bc5ba45bf87ae 0x11e415486db10c2 0x774322845108f6 0x16fc6668687036e) (w 0x24f447588150f66 0x349c69589431a6e 0x1c8c58889171a4a 0x305449885731106)) (q (w 0x30fa0eec5470c52 0x9e44e844798ba6 0x11ee31487770dee 0x151e4288b991089) (w 0x315232cc3030809 0x241a36dc1f111aa 0x191c29e893b039a 0x1c6e4a288831272))) (q (q (w 0x1c6c46ac45b1285 0x2de4475471b928a 0x27fe4ed8a910b7e 0x245a5aac45b1289) (w 0x28ec5244b758646 0x1bdc37d86871733 0x326e4a2871b0e16 0x1a1c3588cbd0a61)) (q (w 0x34ac3224cb18df2 0x326c1548cb10b06 0x251438d8b550e16 0x195a20dc9450836) (w 0x208c05a863d1746 0x1bc166875315e2 0x1d4e2df8ca6816b 0x1ac42e880b50f5e)))) (q (q (q (w 0x2d544a1870b09be 0x77449d81a30836 0xf0c44189450e36 0x50205ac8e513a2) (w 0x8fc58e83c381c2 0x335c58ec6570886 0x1ebc4018823187e 0x30e434c860f0f5a)) (q (w 0x2742e885ed127a 0x1c2c358810b0346 0x77449d8b551286 0x2e8e4a2871b1106) (w 0x20b405685151819 0x3140608c1b00ee 0x5fc20d8ba309aa 0x7241f983d70e36))) (q (q (w 0x274405a88610126 0x276c3a940b591ca 0x251438580b50eba 0xa744a640b59106) (w 0x27fc1f186570d76 0x174449e8c390c1e 0x2a4441186b11a56 0x1d743b189dd13b6)) (q (w 0x1c2c203893f0ebe 0x250c441809d02ca 0x16aa14ec94516aa 0x202441485a9163a) (w 0x16a651d8bf687e7 0xcfc17d86910d92 0x1a6430783f30f66 0x32b42d2820f0d4e)))))) (q (q (q (q (q (w 0x34ac60685d1127a 0xa7404e850d0d62 0x68c5aa89430e16 0x251438d81dd1276) (w 0x299a0d1c8830216 0x1b5c35d8691064a 0x1a4183429d8a1a 0x30fc1228c5503d6)) (q (w 0x20143258c61197e 0x212c2a387b30f12 0x1a64307829d10a2 0x24f4656820f0d4e) (w 0x24fc49a8c431a56 0xa5c0858337013a 0x10b41c88ae70766 0x137c43081c90856))) (q (q (w 0x239405a81a309b6 0x24ec5aa89430e16 0x220c4a2871b03ba 0x35f45ca40b58836) (w 0x299a05ac945016a 0x2b9c159819302de 0x161c0df86fb0856 0x239405a88c507ea)) (q (w 0x106c4a2871b0e16 0x164a05ac94516ea 0xaec3fd8a5509ae 0x17f440788130c2e) (w 0x1af435f847b11d6 0x83c2d2860f0ab2 0x2e544a2416f8d4e 0x40c0858a248327)))) (q (q (q (w 0x127c0b78b088347 0x27fc2af8a49108a 0x239449f893502be 0x191c0d685590e16) (w 0x1a6449e81dd1276 0x1b4183416f813a 0xcfc0a08c3f00d2 0x1ecc3b388050c5a)) (q (w 0x214442585fd093e 0x1b2458486dd17ee 0x83c353816f0d76 0x24f434c860f0b4a) (w 0x299c0708c0d1a56 0x143435885d10346 0x1494385893f126a 0x245c6be809d0ab2))) (q (q (w 0x64c44181ad06de 0x77449d80b5114a 0x1a64a288d5128a 0x241a05acd271289) (w 0xb34545416f839e 0x1e040b788610327 0x2d44a185e113fe 0x1c2c695893d041e)) (q (w 0xdbc48b8d7d1106 0x368c37d41a3928a 0x167c3c0841d1522 0x1bc2bb84e3048a) (w 0x28ec4308bf7059a 0x2d44a185e102de 0x1c2c695893d041e 0xdbc48b8d7d1106))))) (q (q (q (q (w 0x68c3648687128a 0xd144a28b951276 0x2a7a034c0691272 0x2fda0b7cafd1546) (w 0x150444141a38892 0x31ca0e4c93b037f 0x2b4c43e41dd89a2 0x356c37e42978d26)) (q (w 0x130c4ef89d6853b 0x1cf432b42bb898e 0x24ec27e8861059e 0x176434f8693037e) (w 0x3492183c60f09aa 0xa22192cbb308fa 0x24ec28d847318f2 0x143c1838945064a))) (q (q (w 0x2ecc2398c78860f 0x251c04e894514c2 0x13f42fa4307860e 0x24ec2868842864b) (w 0x2744a28a610a82 0xd1632388830d9e 0x99a1d9c70117c9 0x11bc29a4267837a)) (q (w 0xfe01f881e87e7 0x342455680cd0879 0x44267441b984a 0x146c2f38550883b) (w 0x11be364815e8857 0x11ce1fa83f10259 0xf5223dc50d1731 0x1b0c37c8bbf0562)))) (q (q (q (w 0x336c20d8a668563 0x1c0415843d58a1a 0x239423d83d48837 0x11f647283d488f7) (w 0x130e40189dd113d 0xfe2e9803f0ca1 0x131e37e868906a5 0x1ab441b89dd1541)) (q (w 0xeac35186930bb2 0xe1414382a4899f 0x152c33e81e8854b 0x277441f87a90d36) (w 0x13cc3894385906e 0x223407588ae89a3 0x154a2a5c9390a8f 0x9422345538d32))) (q (q (w 0x414084872e8b27 0xf841ed8740820b 0x179e0e586c08213 0x1fb22fec469132d) (w 0x6c486464b875e 0x1b7627b8d968d83 0x226a389c6cb1469 0x259238dc99d0a7e)) (q (w 0x227239ec8870a7a 0x2bac4c747538342 0x3e432547ed8612 0x2e0c5d447fb81e6) (w 0x212e347851a905b 0x11b6117846d1a09 0x1ca244fc7090491 0x17a424148a58592)))))))) (q (q (q (q (q (q (q (w 0x235621e843b0c96 0x263e22484f1090d 0x15042398b8111f9 0x4c00b850d10fe) (w 0x11cc4d688f888e7 0x274400b800d0026 0x265e27d8cf488e7 0x23f43f789ad8ae6)) (q (w 0x3400b85410a7e 0x21fc00d890d0026 0x3260e580c88037 0x1aec33c8d150df9) (w 0x275e3888a92921b 0xf23f9c56d0fe5 0x1b243d0403d83be 0x1e8628987da83bf))) (q (q (w 0x33da15dc5830575 0x1aa43b947018e02 0x114e35284528ee7 0x7a23bcc6ff0ef1) (w 0x2c04b41e98d36 0x25e3378b368017 0x11a337c6850e25 0x1aa464c404785fa)) (q (w 0x1f6e6a087ec8e27 0x25fa3f6c5d714fd 0x29cc434497f874a 0x456354811490d3) (w 0x2f724ffc6a514ad 0x17fc3bd4a2589f6 0x1c343648cfa8ef7 0x6e00d8a80946b)))) (q (q (q (w 0x2f7252bca991585 0xa8c2e44a6185ba 0x2dda53fc685158a 0x188425b4a8b84ca) (w 0x16aa549c09b096f 0x183c2d7427b84f6 0xd741f483528b5f 0x2a66619824087d3)) (q (w 0x27ee34d83ab13f5 0x31f2268c09509a1 0x1fcc6174a9f8ae6 0x11044d887151446) (w 0x138c6174aa19326 0x3484550859514b6 0x264c22089b10e2a 0x16840b98a4494b7))) (q (q (w 0x11044d8871514b6 0x15243594a5b9326 0x264c22089b114b6 0x30bc690850a94b7) (w 0x332c1ea8a670ae2 0x1c0c52d8ad91202 0x15c612684848a17 0x1e9a480c5f31a75)) (q (w 0x24541ea4a5b975e 0xbf455e49158ae6 0x2a8e580892e9543 0xd428e850f184d) (w 0x37443648c1e806b 0x23742bd8d95168e 0x307a561c3d707be 0x12042bb856d0892))))) (q (q (q (q (w 0x114443b84fd0b2e 0x9142dc806700de 0xce43d78af11022 0x26cc2d2820f1586) (w 0x1c246928d2b0ba2 0x4443548aa30596 0x1f643954ac39136 0x163456187d99386)) (q (w 0x245648a899c9587 0x3b40234ac39586 0x2bc43d68a730c3e 0x272023c7af1022) (w 0x11c19f4ad982c6 0x226c56c82fd15cf 0x16345618a0112e2 0x2b66551820f0d4e))) (q (q (w 0x23743e28c27145d 0x40c088810b133a 0x28044b8889b15b2 0x36e2517c58d1586) (w 0x28bc4d9858d1586 0x25c45008db4945f 0x2b0e1b087da9403 0x1f6217cc70905f1)) (q (w 0x1c2419247d98b1a 0xd6c6718d6e95b3 0x2fac209888b07ae 0x28bc4ae8a010596) (w 0x2bf655187d90b1a 0x184c308810917ad 0x1a740f7890519ae 0x42468d88b68213)))) (q (q (q (w 0x26cc45e888b1462 0x23743848d2b0bce 0x81c43b813f15fa 0x2b9431e8c55048e) (w 0x226c4de87bb0f06 0x280416581ef0bc2 0x1f642c68a2f12ba 0x5c44ba46139546)) (q (w 0x309c38489070b2e 0x338c6d98bb30fc2 0x19fc45e85ad0886 0x235c30f88b70c1a) (w 0x191c3098a731006 0x7bc3ec85e1062a 0x2574500869d1546 0x28c20b8c58d145e))) (q (q (w 0x26cc44581a10212 0xbe469585e711ba 0x18f462a88770e12 0xc7c3d28af1100e) (w 0xb2c0b882fb0d12 0x17840f7869d1402 0x226c551858d137a 0x4263ec8a2f12ba)) (q (w 0x2574084889f0139 0x338c45e409d945e 0x27444d894701d6 0x424020873e8213) (w 0x2740708a2f12ba 0xd841848cc28213 0x21dc58685e682e3 0x1f043c4863d0042)))))) (q (q (q (q (q (w 0x110c0f789051012 0x280429182cb0342 0x251c07280eb117a 0x4246b788dd02e2) (w 0x8dc2c6898d137a 0x384517895d1136 0x1f6455185db013a 0x181409c84108213)) (q (w 0x1e243d482470042 0x7bc48288090f82 0x280429182cb0886 0x26344de894701ca) (w 0x28bc4ae889b0b1a 0x2a8c2ed809d01c2 0x25740848ac30fb2 0x8604e80e1145e))) (q (q (w 0xd604e80e10069 0x8601a80211365 0xd6184835f1569 0x20d43d98a9113b1) (w 0x1a9c3e3409d907e 0xacc05f4109841e 0x5c65d889fe8273 0x55636481550539)) (q (w 0xa1c59a8b5f05ed 0xa1e1f8842d0852 0xa7636485810df1 0x30f217bc733160d) (w 0xc241ab42f98e1e 0x10a623184848823 0x1a542ea85a519d1 0x250c2a080b48c0b)))) (q (q (q (w 0xa4c25a8626816b 0x184e61b8938896b 0x2512394c2cf0e51 0xd144a347c79a4a) (w 0x1f6631b81c8868b 0x1af415086070b55 0x22544a6840d0cf2 0x12f441f87c10d32)) (q (w 0x2fe445f82cb1356 0x2774307883d1046 0x12f62f088371006 0x181e49e87d90c25) (w 0x184e4a285ed0f8d 0x24ea144c47b0511 0x181c49e82890c26 0x181e2348c8e88f7))) (q (q (w 0x26aa309c53f1271 0x13211cc60f0472 0xe54026c7930f92 0x15ec46247c7882a) (w 0x1f660cb81a10b36 0x27743f0c9570099 0x16da3e3c7c70f76 0x50243bc62d0416)) (q (w 0x16e20c3c883030e 0x1bc11d88611742 0x1e3c082818700ce 0x1054209839504c6) (w 0x18d441487c10ece 0x24d449f87c70cae 0xd14441860f0d32 0x24e435288770596))))) (q (q (q (q (w 0x8ee2f0847b0b4a 0xe8c2d58d3317d5 0x30543ec823b03d6 0x1b6c19b82891276) (w 0x1aac03489330596 0x183c23d85a51106 0x8ee2f083450d32 0x26ac0f5862d0fc1)) (q (w 0x277440e8cd717f2 0x17844068a911006 0x18d6165860f0d32 0x18d411b823b06e1) (w 0x169444182cb0db6 0x11ec2f086990c1e 0x1a4499893f068a 0xa2449d423b8d56))) (q (q (w 0x8ee11d87090513 0x18d6307855317cd 0x1aec037882709c1 0x98c37b8105030e) (w 0x1c243ec841307ae 0x1e3c3e586351276 0x24d449f87930f2a 0x11ec2d286db066e)) (q (w 0x220c2f086990c1e 0x1a449982cb068a 0x65c15341058d56 0x2fac042886100ce) (w 0xe8c14182c30d5e 0x255c082827903d6 0x207c4268bf909aa 0x18b43e087670f12)))) (q (q (q (w 0x200c40386290c56 0x8ec61f803f1012 0x183c34c85e10c8e 0x8dc1b8888308f6) (w 0x1a449982cb068a 0xe8c3bb40858d56 0x6e42a984db0eb2 0x41634c860f12ae)) (q (w 0x1bec36485770345 0x1f6420983d70dee 0x2fe4082893b0e12 0x18a43e0881f109a) (w 0xfc4048803100e 0xb2c0428443187e 0x24fc35580691266 0x183c34c85e1126a))) (q (q (w 0xfe441847b068a 0x1bec34385770b51 0xfc438881df0dee 0x8e431481c9010b) (w 0x20f44018a911046 0x1a7c1108837106a 0xfc4a2837906ea 0xfe23d8345046e)) (q (w 0x15cc49885bf0df5 0x24ec3098711010a 0x208c11c8629037e 0x20f43d988031522) (w 0x88441f8837106a 0x220c23d80690d3e 0x1345fc4085868a 0x12f441183950746))))))) (q (q (q (q (q (q (w 0x1a7c1108605107a 0x136316860f0bc2 0x24fc0268cb31289 0xb2c36d803f126a) (w 0x183c23d85a51106 0x21449985e10d32 0xfc659404d868a 0x251434f8220807f)) (q (w 0x26ac4108a87007e 0xb2c1a2847b009a 0xfe14480851266 0x1361ca83030a99) (w 0x245a042c44f0a45 0xbac16f4105807e 0x250c5808104830f 0xc1c49e41059202))) (q (q (w 0x30ac35580691266 0x17e44728465176a 0x14c2034c07f04d2 0x6fe34581a39492) (w 0x17e403f80691665 0x9b428a81a280d3 0x17e423281bf17de 0x232c06b808c8347)) (q (w 0x119c5da826d0a26 0x68c6568a49184a 0x1a6472826900d2 0x1a44a187071141) (w 0x220c01f80b480d3 0x1a448b81051276 0x220c082893b1882 0x1c940e38a4e807f)))) (q (q (q (w 0x23638881de80d3 0x14fc49c857308f9 0xa2401f89451106 0x2d61b18232807f) (w 0xa1a06bc0950181 0x4163888c5102de 0x1f9a0b7c29316dd 0x125423741a38af6)) (q (w 0x72624e8bb4837f 0x8243d987891531 0x8ee2bb8d528473 0xf5c1fa8c39119d) (w 0xbc45798be084db 0xec401f4287856e 0x13ec2f48a608513 0xa9e04487568527))) (q (q (w 0x31d2161c3c1007d 0x26a216fc56d0aee 0x52178c0210a7a 0x26a2181c7a10eda) (w 0x2672183c89b0a82 0x1b2437c43458a7e 0xec6319881a86eb 0x9c089811901e1)) (q (w 0x2d4455e80f18a9a 0x2fd2089c3df05fa 0xfcc32541198b06 0xfce2bf803e8783) (w 0x2662182c3050cb1 0x163c49543f58a7a 0x10e61fa85250872 0x10e4227cb2d1349))))) (q (q (q (q (w 0x10e61b58c7b112e 0x83c573446f807e 0x11f608882fd08f7 0x11f425ecd2b135d) (w 0x36d44ac447d912e 0x11f6354847c89b7 0x24ac391846f09b6 0x15ac49444e19622)) (q (w 0x2664102859b0b42 0x6fa102c72309c2 0x35146b244e18afa 0xcfc46c81030b0e) (w 0x1a9c107804718c2 0x24ac26d851385fa 0x225c1fa8a2b097a 0x3ec4f944bd934a))) (q (q (w 0x81438584bc81f7 0x502102c45b08de 0x14f41a0419f833e 0x116c29e889688df) (w 0x2692227c45b089e 0x11f449544bd8a7a 0x256422784250646 0x81421c803f14e2)) (q (w 0x1a9c23d444f88b6 0x1094695447b85fa 0x26ba212c5ed0d6e 0x113c4cc84250a26) (w 0x29c44ac83231256 0x116c44b8439007e 0x15bc3a74205840a 0x10960908aac8647)))) (q (q (q (w 0x28fc21280fb0c95 0x303464b40fb8a1a 0x15cc28684e11ba2 0x15044cc89a5188a) (w 0x56452e44258a7e 0x27020acc6c90afa 0x2702212c205084a 0x166a21cc2050a82)) (q (w 0x14fc4cc444f839a 0x270421c89a50c6e 0x148a212c425040a 0x2ce221cc6d319b2) (w 0x1a8c4f4833f053e 0x15f4465429f85fa 0x1096212889688fb 0xfa26dc903007d))) (q (q (w 0x15c240435d86ba 0x14fc4e0406380c6 0x145609189608a27 0x15be09581230c95) (w 0x3a2bfc3ab10f1 0x1c94506856b04d2 0x16a422f8b568b53 0x1a8434f899288bf)) (q (w 0xc42f4891c8b53 0x13ec607852308e2 0x2422018c44d0012 0x32d450645bf88c2) (w 0xc42df80090e4a 0x117c27d8c0f089a 0x18e46244031884a 0x117e39283f103be)))))) (q (q (q (q (w 0x18e22dfc72503bd 0x117c2df8c7507e2 0x11fa22fc4250e4a 0x4ac09186d5087a) (w 0x6421d847e8b7f 0x16fc3e28bb5002a 0x1f145da41d983b2 0x522dfc1231676)) (q (w 0x184e09587a113e2 0x10f45958dc30105 0x16fc21d85f70bd2 0x184c27d872503b2) (w 0x12742b58a0c8107 0x117c041850d036e 0xc42128725040a 0x36443fe812e8107))) (q (q (w 0x1f5c5258069019a 0x10f6618803e83b3 0xe2c08085111475 0x9a40ec87d71496) (w 0xc621280310106 0x2642041c2810631 0x150444641d98a7e 0x11044c942819322)) (q (w 0x117e22089908633 0x105224ec4a7190d 0x160432f44a78ca6 0x1eec33e8ce68ad7) (w 0x19f463145bf9592 0x18d601089a88c27 0x318a1bac56d06e9 0x1c2c1d346539442)))) (q (w 0x31e46858c1c874f 0x11942868c0d049a 0x17bc358838d1946 0x196429e894e8cb3) (w 0x19665a78951110a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139103724535895),(2,8892199939423304171680),(3,1121500773102297223),(5,7563885733033251340421),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,105015642783865),(14,9187550532977523703905),(16,138555177050236),(20,108202661146027513818218537),(22,130868728892618215167950853),(23,139103321989303),(24,1013416031312355440),(26,824258248953725061),(28,55617081717386495296446597),(29,108313439338637),(30,896314743211597958),(31,1474612),(32,1351813),(35,93997782752043722420330521),(36,11363716799951167463444),(37,139104194666718),(38,309520675531379685483857838102),(40,15503966423),(44,127557309071495),(49,114362363994247),(52,132506252222623),(56,885524789128048197636),(61,8560068465856640852101),(65,11363685274753373151252),(66,13758529669),(70,123709756547255),(75,13134644798061567049789),(76,123153423196184),(78,933442456770242035414397665302),(80,14094540948),(84,67103020796430335752716433),(90,69520355904320177488322694),(100,1085491220153868433),(101,129660504112334830194294803),(107,62871706577752443885592718),(109,100067639189659),(111,16175079631),(116,14942159953224739758086),(120,1315832450431440257448942230054333931317297173),(125,1080985970789310621),(130,594279228055607830242166833309),(131,7895918079571503816727),(132,4058747597217847443497),(135,14647012062339038109700),(137,170160791926327523605430178259561464692760),(138,589386673847030769942861214550203983839272),(139,14647106643980540108804),(140,1117015317564457080),(147,8523395679379462021252),(152,117659959279767),(153,1612355193964904486),(154,96718677692073663508422681),(156,72240992360238507778736264),(161,1491011),(165,1612355194434936870),(169,6678505075586893078685),(170,594280740282951134638903648413),(172,8080642287616948150404),(175,9445858997602965242062),(176,11363757332347545362452),(177,140754200043701),(180,11806208975238779346969),(181,1121527164670107874),(182,19275672069133640936976286897315938316),(183,130302598029444),(184,3456759802611396243640586916833859183545827332),(186,6936696433976968110220),(192,9445858992104333172870),(194,14020088505352482988085),(195,1085469776657268881),(197,8227964015537009361036),(199,8191075032088595030158),(201,89464680084040121072164881),(207,84625951183758698876117000),(209,123709018071197),(216,702640713216827416),(219,123709488251087),(223,1153053461439037659),(225,309519165813113352676134363189),(228,981902930092851399),(234,140752589611216),(235,8301958157414907936913),(236,1008923972396122137),(237,11437373174605322534943),(238,131402243891334),(239,1153045214363394231),(241,11806425149670160539665),(244,11363757328498919055401),(246,93091567993669817861308421),(252,10773132750418941878276),(257,94569275629700),(258,16711688304),(267,262460819745340580137078677510),(268,1040455773166313638),(269,402913099930024543022337191212044221743110),(272,13872514559911377379369),(280,1117010366607204438),(281,1035923583082487942),(282,1035927981732978822),(284,1072091741169988442425332670500),(285,1153054010859184288),(292,140754199961781),(293,17282053194344027956464664272324206614),(295,29318849441102610991226909),(296,8597029514596345782420),(297,968383333439651989),(298,11806479219254303899693),(300,72846340790325854235574436),(305,32038858770779428822024222),(307,549710363957796167558068674705),(308,1761485),(309,933444573054567718107344601165),(310,6288076873806549890741363762602009),(311,864795044384989340),(312,1126021967331451037),(313,4612231016111686582332),(314,13134644792563941679145),(315,102266259734690),(317,107598678076773038102552621),(318,32039854985043497856811012),(320,123159664599126),(321,130870204740245898366582796),(323,402934369768677714867360483828950347620377),(324,869298643609600052),(325,623979815286658158755778363540),(329,1085494518890373282),(331,3651220003732954158389372244975645),(332,89464347790445215033270289),(334,140752186753183),(335,3456780220052196516919280683034774613589639172),(338,105016045478050),(339,1032474635974962230622274428945),(341,828762948898250902),(344,140754468716706),(346,71937838568131166416920721),(349,140751918473423),(352,309520675531379683284700364822),(353,139101174472756),(361,9445804950009457393862),(366,1085494516742758562),(367,1013432526067826774),(372,2941239),(376,1135044003617234969),(377,1466516),(379,51177427936564980369662492632598757380),(380,8892375605649107067056),(383,1044958821762605192),(385,1013428127752880263),(386,262463237633895815541051154436),(387,138553498501241),(391,9150292207624044707960),(393,8560081976655388672039),(395,279794096136912682018622611476),(396,1139537163924217958),(400,574474000446768720772995268740),(401,9224385467181551575197),(402,140752589152401),(412,1396149973036613654),(413,136904701288617),(416,9187442420738211446838),(418,1135024762164027417),(419,1044962121035686024),(421,86867928686625),(430,106115288719412),(442,140752589643966),(445,1116978475333550105),(446,507587455961990950708201242668),(447,13134568226420125245481),(448,9445818455306821451935),(450,113945870693639722681868329),(451,1130540411641463015),(452,950360688592978068),(453,106115154485398),(454,136904701313193),(459,6247244621162274594912499493216262),(462,1387144422915194925),(467,136904701386921),(471,80273342496881),(472,8892371098751884255391),(473,16980517069),(475,851279847053607069),(476,1139514621721690274),(477,26296534923593984560586777),(480,72544072541029182968316036),(481,10330847735215691055112),(482,7268580181523022282812),(486,139104328523933),(488,7932829622255714615428),(489,1013418780964233361),(490,14899929250),(499,1117015860943970329),(500,58337423119986236008480930),(502,8264965591174996852832),(503,139104395993293),(505,9261130317296189997108),(506,1080981565830078489),(507,633901168400519186650141835424),(509,105014904504479),(510,8523220018653901873302),(513,1139534414944157855),(514,2150098843603716459575852614696964),(520,828762948898177174),(523,28317776302989068642130713966038496449290116964356),(524,1711436585126035507),(525,139104395968674),(526,98966516703367),(527,118211594215559),(529,1711436585126035516),(530,16107708528),(532,1044949476651892871),(533,619037123106298518987569537158),(536,11806353092076257116189),(538,123709487833223),(539,1071984270166909094),(540,881458042838670940927659778089),(541,887298196832829572),(542,8892330548760434458676),(543,950348591616016516),(544,16979533911),(547,178125984538628),(549,1013422629388877957),(551,1153045214564720797),(553,13208377720715449393231),(554,9445872513896116764834),(555,37783433390982034291671069),(557,16712081601),(558,1468229558850871302),(559,1139533865389334624),(566,1040455772629557383),(567,75263528310693475486449689),(568,1035945575865442438),(569,106115691282553),(570,11363757363134139375652),(571,139104328884372),(572,13134604260167631298628),(573,3800277006303482814486),(574,14698602646),(581,15053020595190753755202),(582,132505782591621),(583,923326993851793540),(585,206716307161192),(587,886461786547801479547661443104),(588,99512312209433),(589,132506252222609),(590,4021700985581706846214),(595,279807698323392388059114111008),(596,126941195970631135958433804),(597,1076480171736342663),(598,1153060609606942929),(600,75264155684695099590377606),(601,7564052382712339865754),(602,16913375373),(603,8892267504963593543820),(605,13577312604388730724423),(606,1080987063388135449),(609,15385147566807795138620),(611,8781650082668976988326),(613,815233455163146264),(614,126035128804232467466305562),(615,309521583996816493258520043549),(616,7563885733583007129735),(621,100616656429108),(624,1153053461439013079),(630,72845418376549429549342860),(645,1139537164662710374),(649,1117024656500121625),(650,123709488029843),(652,1071983719337091241),(660,1029997548557217048855180664870),(662,9224389972980537901207),(663,309521886338974364513270726688),(668,120410953269398),(673,14429888645),(674,129661795582611912733114394),(675,963856087936049173),(676,16980582641),(677,963869286773473301),(678,292173496603584993957834391574),(681,1711436585126076507),(688,127557107327109),(689,106389051208812818512216095),(692,127557308579911),(693,8080529676185585819798),(695,1080982120351064196),(696,8560226107787792687271),(698,93091900341310668878880793),(703,702630265440608280),(706,111225344855152483302187025),(709,1008928926440464542),(711,815204864639705113),(712,11363716799950899028004),(713,178125984538633),(718,9445872513900076605599),(723,140752589430943),(724,126458199482487),(727,107599010154200109695926308),(728,107598678099293233249329188),(733,108202919607636518030991401),(734,1044962122311327951),(735,53337808919304938368753045164637028372),(736,4612231013362907512892),(737,3449129),(738,10957874945921974403120),(755,140752589136017),(762,1153045213624918161),(766,1044962122311065735),(770,545000433346469956),(771,1044962121102794887),(772,139103321907359),(773,569519520464782982939780833430),(777,14020088505350670950451),(779,14020088508101261893661),(782,1139537714418565279),(783,1387137825644027924),(785,17181712591),(786,7181353014),(787,138554371571884),(791,1648379043718479918),(792,33551602663459632861003820),(794,138555176222816),(795,15503990999),(796,1153054010859184318),(798,89464680084040120937947153),(802,1080995317645164718),(805,131951194325124),(806,1135039612819611855),(809,11400650854583381794869),(810,13577600837514064363600),(812,1121523315842031670),(816,262460819671553603842240454660),(817,1153045214363123871),(818,8892402627796626940069),(823,9261305965379312730274),(833,189339822028424595211246660558680607642243351187865632),(857,1139547611030364308),(864,1966243),(870,15385147574505182167100),(872,126039962567258714640031764),(877,287234733948701965250413666309),(878,68009641311112967805321352),(879,13758783636),(880,1010196854899879905402200621122),(881,123708950970527),(884,14020912673431549812781),(886,846777897163571333),(896,1139543211976876213),(905,36876517584271886373928979),(909,138552827412601),(912,34156176199688194714189870),(916,11806479219254303629329),(917,17181909233),(918,1022563257273840241868556894227),(919,1787965337157812228),(920,136354877857879),(921,1823994134176776196),(922,1842008532686258180),(923,3514711),(924,126035128903311657187844116),(925,13134635787014290341924),(926,123158187925568),(927,1121496924677243028),(928,1751958533056086060),(929,11843318661460032880688),(930,77380550699847784445903020),(931,1769972931565568044),(932,569520426900938313425690534038),(933,3252489),(934,3318025),(937,5829873724570430832665),(938,3547409),(940,2535581006945450484346819956776992),(941,53803323994527478711566364),(944,3449113),(946,3514649),(947,3547417),(948,3318043),(949,1761487),(951,3547421),(952,3514655),(953,11437373169107428777991),(955,279808000370424893023302664236),(956,9335173998771600531618),(957,14020390286112150470763),(958,3252519),(959,136904298733751),(962,62871706505693199774892168),(963,16712081639),(964,3547433),(965,1071984270166843558),(966,14942340130748496445506),(967,1783483730447679532),(968,9445818464106471358633),(969,1819512527466643500),(970,1842030525603495980),(971,1139543209829441698),(972,10846928735012546469897),(973,111225344864159681416273961),(977,111225344864161882050240529),(980,3547445),(981,1044949475913769093),(985,3547447),(986,14429888669),(987,1085494518689226920),(992,3547457),(993,3252549),(994,123709756727446),(996,3318085),(998,224305472905220),(999,127007754363015),(1001,906280312082370400563080052774),(1002,16845930644),(1003,132506252222621),(1005,828762948898046100),(1006,55315034761450421757214855),(1007,4612194981813821022249),(1009,3383639),(1012,215421214167891416914290016281),(1013,123709957972128),(1014,35062833729445168740114468),(1015,963850593599782998),(1017,16980386011),(1018,136904298455197),(1020,11806425149670295044137),(1021,1080963426908545158),(1022,106115154485383),(1023,933442456770242032665954213920),(1024,486445388296265769),(1025,3416421),(1026,3449189),(1027,3481957),(1029,132506251944081),(1031,2393604140929220610521119093817382),(1032,3481959),(1036,80273342496792),(1041,3481969),(1042,1008886589873487968),(1045,9187519004480523124904),(1046,1080969473349263401),(1047,657604719426961424),(1048,633893309312767021187264168093),(1049,4464580473187998277652),(1052,2194621922925911223719463556997246591612496477750804234244),(1053,855784546662424726),(1056,1080995317645164711),(1057,139104328884434),(1059,137454121574547),(1060,10872848518),(1061,1605811),(1065,299617157098853693286259228704),(1068,711647910324084761),(1069,299617157098853691636656283670),(1070,963857191810539654),(1075,824256599484973119),(1076,126034353959898983635951622),(1080,11806208974137992618001),(1086,299616552193046385068060434461),(1093,1134992872366907445),(1098,14020088509751603200059),(1103,136904298651829),(1104,17181909161),(1106,11806479192864413949969),(1109,8855419053362740609158),(1110,64987511261048377072328744),(1114,936857587298787463),(1115,11363487112520672714772),(1123,1153060609606942930),(1124,864777999537676313),(1126,711649014467035166),(1130,8523125425466923597956),(1131,15385071003411683811348),(1135,14021128846213059584045),(1137,37783212016539602115731488),(1139,8523251546600273862791),(1140,6789217068525479428233),(1141,1612349146650828841),(1142,762648444787428043437457711145),(1143,558499133841965080),(1144,1117012568181407864),(1145,1080987620258488526),(1146,16980582588),(1147,1116968032187777040),(1149,118210788761747),(1151,287228385538451353318900047892),(1152,16712081633),(1154,1603338096756564009),(1155,136905305628832),(1157,945865335302799494),(1158,886432170521637644388931526726),(1159,1396163716931960851),(1161,1044962120431952038),(1162,138553565610070),(1166,1085495068646211720),(1167,563012079855247401),(1171,34155733365226690031460381),(1179,1157556511042060466),(1184,14905446623357811671084),(1189,16980582584),(1190,1711436586065731644),(1195,14020088509751603241019),(1199,126041880357581846699384868),(1200,15101255830),(1205,13577348635934729969705),(1210,123710025072775),(1212,17181941933),(1213,16980476129),(1214,1153060609606942924),(1215,37782916774043986040168465),(1216,140754468864148),(1217,117659958976631),(1218,2535600817613557656686691864543261),(1219,136353804632183),(1221,1116972980930379896),(1223,132506722082952),(1227,16175079646),(1233,127558852591779),(1237,13577366650333440639017),(1238,16175079639),(1243,14610330271413866733609),(1245,14610298723676822274079),(1247,1035923583082487951),(1251,11806208974138932191261),(1252,828761848849604741),(1253,855785096552554646),(1254,6936804533563372576901),(1255,6383316631413488566420),(1256,106115691282594),(1257,123709018349728),(1258,3023205),(1259,123708951240879),(1261,3383607),(1262,3416445),(1263,140753462083795),(1264,65892360838755939798630540),(1265,1794196),(1266,2056340),(1267,74960485212607560323203220),(1268,11437512784544503603222),(1269,792375323534883225137653932063),(1270,17181941996),(1271,56826191963905616159858828),(1272,123709488226454),(1274,14094344325),(1275,16845807749),(1276,7261909810680282510471119617310798),(1277,11363757328498918924313),(1278,16980582636),(1281,13208400242012188368966),(1282,139103724642466),(1283,9150310206077084893214),(1284,309519165960660268824102510624),(1285,141303955292224),(1286,140753663434974),(1287,7708197100478817968404084491255844),(1288,16980123829),(1289,11806208975238309601309),(1290,16711999672),(1291,139103321890989),(1292,77380144826433366442393759),(1293,16980582632),(1294,16980582631),(1295,1008874494305812576),(1296,3121461),(1297,140752589545632),(1298,1085495069049102512),(1299,633901773896041267748598620201),(1300,1153058959735447742),(1302,828762948696793238),(1305,132506654990502),(1306,132506655138011),(1307,127008023134358),(1308,833231906056503320),(1309,1720525),(1310,9445818456959444689056),(1312,14429708423),(1313,137454054547615),(1314,16980385980),(1315,292173496529775496914805170198),(1317,1679508),(1318,4503148070659668846165739286274198),(1319,140753663434912),(1320,11363739315200122454036),(1321,3514653),(1322,262470492037476332793191841836),(1323,77380550699847784446165189),(1324,103366442524819),(1325,11400231966485950660616),(1326,968383332164452484),(1327,57732960210173972947640468),(1329,34156213174227390322515988),(1330,299617157098853693286393544736),(1331,1761428),(1332,11806479192865823432752),(1333,140754468380829),(1334,309519165960660268822827343897),(1335,127557107761288),(1336,16711688375),(1337,3416373),(1338,130856783405215),(1339,16712007873),(1340,13758603411),(1341,131949516365848),(1342,8781695141206178586793),(1343,75868876875959185482023074),(1344,105015642783906),(1345,34154552751087973879250964),(1346,1139547607203840024),(1347,3449209),(1348,846777347407683732),(1349,1135012671898640540),(1350,104465954168995),(1351,1212563),(1352,3383655),(1353,8892267504963593543837),(1354,139104395993295),(1355,1013429776952729733),(1357,170160791926406753279286193563377827291161),(1358,10921089541962830520358),(1359,123709488251015),(1360,287221736446443472858439221268),(1362,869296445055221784),(1363,122407650373614628820762655),(1364,11843332145867213127700),(1365,7342659925882862485639),(1366,14899929238),(1367,9187334315103553486872),(1368,15827698258648691277843),(1369,2531625),(1371,139104932921569),(1372,824256599485046934),(1373,287221736446443471758726299680),(1374,287221736446443471758726266900),(1375,633898146676441616215547707565),(1376,9445818464106941382829),(1378,138000387637410),(1379,1761301),(1380,37783433354935644281241632),(1381,14905446628855839596585),(1382,131956831363177),(1383,1153058958460068023),(1384,122060220588167),(1385,810733703222796349),(1386,846777897297813668),(1387,70126220757667695589400738),(1388,136904298455185),(1389,137454927200319),(1390,7708197100478817968404084491518020),(1391,3456759802610970293228846808983953707041439748),(1392,141303955292272),(1393,14698143901),(1394,10920981434131632431142),(1396,1121499673590669445),(1397,828761849185280148),(1398,1121499673590669476),(1399,1121500773102297238),(1400,3481897),(1402,11437373174605322436639),(1403,140754468847806),(1404,93696104915636158239940630),(1405,1720341),(1407,963862685743906841),(1408,16711950505),(1409,1126030763625996447),(1410,62870636653085369849487502),(1412,1711436586065731676),(1413,131957301747884),(1415,89464680079549715785760804),(1417,19647332212727234408218646),(1418,9445818464106941358256),(1419,1013428127618293917),(1420,1212485),(1421,287234733948701965250413772836),(1423,9187523489386238214312),(1424,11806479192864883712025),(1425,117658684211351),(1426,633883637795502616463772221585),(1427,77378373745326614956474513),(1428,1013418780964036744),(1431,117658348609669),(1432,6936754982421794029713),(1433,127556637491333),(1438,14430027926),(1439,1612345296749518889),(1440,1126023616330735799),(1441,116010960257179),(1442,1139516821281816738),(1443,1153058958661370015),(1444,896317493198864519),(1445,10330856742414945779720),(1446,35063018228440243976405028),(1448,37781330218939061262123040),(1449,140752589529248),(1452,1153045214363574432),(1453,563012079385387037),(1454,963862685005815845),(1456,8523251547150365376687),(1457,869295895434641574),(1458,13134969053386447274020),(1459,105014636109975),(1460,1044962122310688903),(1461,9445804949457486725286),(1462,9445872513900076605600),(1464,8301827554674377605256),(1465,96718677764131257546350633),(1468,140754267127919),(1469,1040435979809628329),(1470,77380587359119061139497122),(1471,1044962121102721159),(1473,1080943079768596521),(1474,6789226077374270161046),(1475,6936718953624775065733),(1476,1008926177124515936),(1477,1080943078694789144),(1478,4612194981814156566564),(1479,8781650092015765151889),(1480,1085489568940392610),(1481,11363757328497979400217),(1482,16711688376),(1483,8377402724799867251619418779992086),(1485,6494006103054195196039),(1486,1482899),(1487,6789217068525882196125),(1490,309519165370242859626190471200),(1491,122060220588179),(1493,1085494518889906311),(1494,9297978754048064987190),(1496,11437445232199360462895),(1497,1794244),(1498,981902929958592674),(1499,11275640973),(1500,16711606441),(1501,287221736446443472858439196697),(1502,287228385649131817761157406740),(1504,1085494518957400233),(1505,279807093712985176152765308945),(1506,3732416506929978754610264835981447),(1507,7268751332054167224406),(1508,11474338714849087135773),(1509,136901546704992),(1510,4360997870668457294045844934565920),(1511,9445872507299181199522),(1512,2535563673064669834444415701450756),(1513,11806208975237504294929),(1514,7564011834922329342097),(1516,56826302738950598595682452),(1517,15385147566807795335204),(1519,881448370804924711644242026517),(1520,89464975227449398050234376),(1521,72844459150362295791755409),(1522,140754468872397),(1524,123709689569415),(1525,11806425149670160670752),(1526,9224444015624163000482),(1528,2535600817613557656686692804059165),(1529,869283245211238424),(1532,111225344855152482161532969),(1533,9445872475962495828130),(1534,139102650900639),(1535,3651220003732659028513435479777312),(1536,255035295425001063863829135382),(1537,14905446628856175190060),(1538,139103322226869),(1539,108203214755541697383817257),(1540,123709756686490),(1541,14094344349),(1542,14430126287),(1543,13960265861),(1544,11474726029915203174432),(1545,118211594543263),(1547,1153060608935682252),(1548,1080990362527146008),(1552,11806208974138932191257),(1553,13134644792564009197636),(1554,14899929286),(1556,14020088509750529450013),(1558,1720389),(1562,9445818460806594298029),(1564,93695551328666361425813529),(1565,11437841578103627202598),(1567,13134604257418583793732),(1570,141300197097568),(1571,1085494517078237350),(1573,1130504673687797908),(1574,869299744128016546),(1575,11806479192865621934111),(1577,623997346814183088106639982782),(1578,10920940892388331823109),(1579,15680241429891399876656),(1580,108203214755541699263078479),(1581,1393957207461347229370157313526685973935792150),(1582,10367538570177045381128),(1583,1035951067718557792),(1584,93696104699460626340372505),(1585,14020088513050138124341),(1586,1153060609002479789),(1587,1085494518219202729),(1588,981897982156013608),(1589,1085469776657326242),(1590,127556637491281),(1591,619041958920279965994392551591),(1592,1126036812013772990),(1595,1013431975841890449),(1596,14698602694),(1598,122060220809351),(1599,118211594346631),(1600,1044962121036120230),(1601,11437274089914821238809),(1602,1117025213168541816),(1604,1117016417612955768),(1605,108203030288100962167349295),(1606,108202698242201285109932073),(1608,981886983952621719),(1609,465520165232438128281692356756),(1610,1044948926292172936),(1614,15503909014),(1615,8818588628804915822788),(1616,1153045210336567320),(1617,1157552663086948518),(1618,139104932864184),(1620,1085495066833854599),(1621,1878069772278439996),(1622,1884387),(1623,72544109475047531231707272),(1625,16711950520),(1626,1035950524204638342),(1628,131952670613609),(1629,140752589668559),(1634,52896666541324006669254792),(1635,815243901531111464),(1636,16980123805),(1637,1761476),(1638,1126036810940031166),(1639,86867257516055),(1640,1035925232349929606),(1641,9445818463007429894320),(1643,13134604260167631298596),(1645,1720453),(1646,563012080190791721),(1648,1212549),(1649,1286277),(1650,119860593524760),(1653,139104395993310),(1654,108203214755541696914022447),(1655,123709957603473),(1656,123709957578897),(1657,6198808639032118452264),(1660,127558852821199),(1662,1153052361591742654),(1664,1873563973359403112),(1669,1121523315238346888),(1670,126451958226968),(1671,1761413),(1672,92367097618472),(1673,1607818055877165076),(1675,5756032705080064180249),(1676,9445746397715132317841),(1680,140754468610253),(1681,118211594543254),(1682,16712007905),(1683,2040049),(1684,139104932839614),(1685,17181909223),(1686,125732454672478996179132433),(1687,1859789),(1688,140754200436967),(1690,15385147558008279416877),(1691,131957436235919),(1694,1468229559052197894),(1695,16711999713),(1697,13134604255219493142564),(1698,138003609215126),(1699,1153043564290498719),(1702,15101075615),(1703,648554082684100632),(1704,70124486754712069675851909),(1707,9445872513896787927202),(1708,8560329705972250779719),(1710,9150598493085333971064),(1711,1035937327917416615),(1713,139104932913377),(1715,13577312604388730724400),(1716,137452846440607),(1717,619042563678369192688057835670),(1718,60150848751903525773131908),(1721,126456051982423),(1726,1121502422502916148),(1728,1008898683628757088),(1730,8892267488467496304775),(1731,1080987063992262752),(1733,114362363207689),(1735,101167352012950),(1736,810733704968315012),(1737,9445872508401847091374),(1740,7084410015749225414812),(1743,1130507972356915350),(1744,85768417058849),(1746,126455112474729),(1747,1035920281392979992),(1748,92367097765912),(1749,1153045214296375320),(1750,65894058146376852752597022),(1751,124809201172684),(1753,1286291),(1758,65894242622850079749456006),(1759,846764701413154949),(1760,945854888264482948),(1764,100063679012918),(1765,105561237151808),(1766,9445872508399095390365),(1768,140752589668557),(1769,65894242622850078675615876),(1771,9445872508948314439842),(1772,1008892084880941089),(1774,33551602487808252008824862),(1775,1000352269977598010409483690016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196632c85ef1a49 0x171616685c50c79 0x2f6c46b80e10871 0xeba21cc1ef1006) (w 0x187a1d7cce31b66 0x1cbc3d4830101ca 0x195c1bf89b71012 0x120c26a806d0886)) (q (w 0x11a403b86070436 0x1e0c40f83af0086 0xe6421c8863114e 0x7bc48f8bc30756) (w 0x17844aa81430b66 0x1b62f6860f1232 0x110c5fc89d50b61 0x1dc303848309aa))) (q (q (w 0x11a42f08bc310c6 0xbcc19981e7075e 0x1d641c88bad01fa 0xfc6be89490372) (w 0x24644aa814300da 0x256430786cf0cb2 0xdc2036c5ed0d32 0x34944a8421b8932)) (q (w 0x86a036c5ed00da 0x358c69589510e2e 0x1b44ae86591232 0x13dc2d0406d910a) (w 0x1b60368a148437 0x1e52179c365110d 0x194c18e44998746 0xe8434d86810cf6)))) (q (q (q (w 0x184e309831c8b63 0x22a2082c1cd0209 0x29cc4af461f99ba 0xffc5b0465383de) (w 0x336c2b783c08cbf 0x15bc51b43c19b66 0x17f233dc50d1a1e 0x19ec1fa46af8d16)) (q (w 0x34fc03689a5112e 0x1b5629e899c8da7 0x223466e80031135 0x2bfc440474f85e6) (w 0x14723b6c6590eaf 0x14f42a583af0d5e 0x152e1b080e10bda 0x18a4373860d14c5))) (q (q (w 0x11a42fe85cd0d0a 0xe7c45783af045e 0x3374541899d0722 0xb2c0dc854b0a7a) (w 0x1b41b0803f0da6 0x1d3c237876d0bda 0xd8401f86d30eda 0x14341e0446f80da)) (q (w 0x1b433d846e8783 0x163c01f446f942a 0x258c66e899c8a97 0x200c4ee8a0e8bfb) (w 0xc5a33dc60f0d32 0x2f3218bc39f01d6 0x1abe165803f0bc2 0x22c23a7c68b146d))))) (q (q (q (q (w 0x223c0d583c18782 0xc4c8836512ca 0x1abc4c8476d86c2 0xfc66e89a90006) (w 0x1abc1cf83c08d5f 0x26a400189910eda 0xd9401f896519ba 0x11bc4918a1506c2)) (q (w 0x19640368d3f0da6 0x209422687aa80db 0xedc0be43c18c0e 0x1c1c698806c88df) (w 0xb2c4d5406d80da 0x1abe47d851c8cb3 0xdc2369c2910c4d 0x249a3b6c52301fe))) (q (q (w 0x277456e47a185fa 0x1eae30786991006 0x3a1c3c3870df9 0x16241c34085810a) (w 0xe840b043878c7e 0x1361ec804c8f8f 0x4523e5c787112d 0xcdc0a18409057a)) (q (w 0x33941eb8386822b 0x4545718a4b14d2 0x17bc11b85b31b42 0x1f044f5887b1126) (w 0x38418a87b30f96 0xbf434d87a9063a 0x1b41d388870742 0x204189833e822b)))) (q (q (q (w 0xb3c3c78855022e 0x10541ee83d9056e 0x50c1ce8115081e 0x1f2c35485ef066e) (w 0x79c3d987c11126 0x1ea418e831b004e 0x221c1d082fd0d36 0x45629e806d074e)) (q (w 0x45e29e860f0f95 0xcec01f869b0225 0x1b4354887b0696 0x173425584848227) (w 0x1e411383138906 0x156443c83af08d2 0xe1e2f7853d0f96 0xe1c43c8ae30225))) (q (q (w 0x214408b81850ab2 0xcec01f83a1022a 0x2062089c3a7110e 0x2b1c55e41159b66) (w 0xe8434d82fd034e 0x49e2c38126822f 0x49c43d83df022d 0x2234286806d19b6)) (q (w 0x17bc50d889b10fe 0x1aac51c836d007e 0x286c44d8113046e 0x349444741138bde) (w 0x44e1c685ef0226 0x1eea08bca210309 0x18c2093cbeb0986 0xc1419c438787ba)))))) (q (q (q (q (q (w 0xe7619b8143067a 0x223a204c4eb19c9 0x18fc67e45ef9a7e 0x8e43b983968fb3) (w 0xcdc0a187b30f52 0x8e635481ef05fa 0xe5e5938c4d1649 0x221c3f0c70b1a55)) (q (w 0xccc0f38b1a8fcf 0x173434685a3040e 0x1a362308cf90c7e 0xedc3ac8d690695) (w 0x33e434686850722 0x3f452589e319ca 0x1784165889310fe 0x337401f860f0d32))) (q (q (w 0x1b419b85ef0286 0x17b408988810fce 0x36841d287588d1b 0x2204346889310f2) (w 0x50c2f787e70226 0x130a089c06d066e 0x1f2a2f7c60f1632 0x2da45bf41138226)) (q (w 0x1a6439d8c628d1b 0xcdc3a7882a8e77 0x1bfc158474f80da 0x1d6627984868563) (w 0x44e0898a1d1135 0x215a083c111020d 0x2fa46de47cb9642 0x18d23f3c4ef09c6)))) (q (q (q (w 0xfd44d2481b8daa 0x11a45b4848287eb 0x209e0078dd29043 0x20ae412853d0fdd) (w 0x2642430c53d0225 0x218e08181110e9e 0x328a43bccf3125d 0x192c2c78921083e)) (q (w 0x34ac19d81130f0e 0x2c4a441c9f50bda 0x4440a048bf95b6 0x1d3c3de89910ec2) (w 0x21b40338055114a 0x44c0368607090a 0x1d3e23489230bda 0x49a281c7070a05))) (q (q (w 0x32a44d285e10c1e 0x17b41d2874f0a06 0x22c450f84691246 0x110c21d80e101fa) (w 0x143c5d989f50a3a 0x16cc35584950922 0x259447e8b9d1a56 0xcec2f686b706d6)) (q (w 0x44c431806c824f 0x15402f83128a07 0x112431f80148627 0x172c2e6868b0a36) (w 0x22fa3a7c5ed024e 0xd1c2e38b830d0a 0x5425584e5098a 0x15c2428a6f0906))))) (q (q (q (q (w 0x2594036874f040e 0x248c2f686b706d6 0x49e093833b0a06 0x12c4412868b13e9) (w 0xcec0368337024e 0x11343b64127973a 0x12c64f180148957 0x3f452583c109ce)) (q (w 0x6ac0da88b110da 0x25944128469024e 0xdac2558b9d0226 0xcdc19d85ed0d6e) (w 0x21842c7412780da 0x143444143c18226 0xcec1e088611242 0xfc69f8127173a))) (q (q (w 0xcee1658b20824f 0x27d407f80410711 0xf0643b891a8083 0x12ae4b183a5115d) (w 0x140e00c80151155 0xfa10dc1cb0435 0x54413458f81fa 0x1d3e1cf8bba8b8f)) (q (w 0x25944688ad30775 0x44c03686351322 0x1d8650e8127062a 0x183c4fd8a210845) (w 0x26644b188af15a6 0x15423b6c315133a 0x1bac49b86ef01b6 0x49c18a833702d6)))) (q (q (q (w 0x278a28bc51700da 0x17b428b46eb81ea 0x336a28bc0191a56 0x11a4415800f0a1e) (w 0x209e089851708ca 0x89c1268b3311a9 0xdc441389a30b96 0x1b419b85170fc2)) (q (w 0x17b435b8127062a 0x4b228bc5ed19f2 0x125460983130d5e 0x28dc2f6806d066e) (w 0x31e46d7449588ca 0x12563458465092a 0x1bbc1b882270b99 0xc5403683370e16))) (q (q (w 0x17b435b8d2b024e 0x16bc4cc45cb88d2 0x14f42d789a48d5f 0xc7c3d288070d5e) (w 0x96c0f3851d01c2 0x12140328caf016e 0x1c2c1b8822700f2 0x1b417e83370f0e)) (q (w 0x17b435b85a30d16 0x11a434d84951a56 0x36bc0898bb30886 0x2de28b8127062a) (w 0x22c4307811713f5 0x1db429e89a512ca 0x4c41388dc0822f 0x4400485cb016e))))))) (q (q (q (q (q (q (w 0x1b40938315066e 0x36bc24a868b0d0a 0xbf408b40b78a2e 0x2874089806d024e) (w 0x1544067843a822f 0x160428d851d19b6 0x14f42ac88ae84e3 0x1bac3b081170b47)) (q (w 0x9c428d8cdb0876 0x2dc08987870e16 0x1a2c69584951b5e 0x2de28b868503ca) (w 0x29dc1b882271901 0xc540368337075e 0x11842f686b7024e 0x13942b84271816e))) (q (q (w 0xdc41fa84611466 0x44c0368337040a 0x17b435b8127062a 0x139605b8517092a) (w 0x74c0c785a30ec1 0x12141a384c50992 0x18fc08b85cd049a 0x1adc036833706e2)) (q (w 0x191c23084950bda 0x336c089851d0202 0x1a2c05b84e504e2 0x29dc09383150a2e) (w 0x145c24a881b0bda 0x1b5205bca1d0226 0x287431a811304d2 0x9346854117816e)))) (q (q (q (w 0x34449b418f8432 0x1fc41585110142 0x208400e8d2b0226 0x2dc50a818f0892) (w 0x183c25340d18bda 0x26640dc83a1059e 0x13cc29e896310d6 0x34424384d509e2)) (q (w 0x74314818f0892 0x2dc2f68113024e 0x7650a8117074e 0x743458a3b016d) (w 0x3460408758803b 0x29cc4ee86e914a9 0x129c3dd86bd09b2 0x183c16781e31592))) (q (q (w 0xcdc0a18787134a 0x49c1d089a100da 0x5aa0e9c113036a 0x1341ee81d30c52) (w 0x34443681b50a9a 0xbf44b284490742 0x2dc24f85ed024e 0x264408886a9022e)) (q (w 0xe9c0368113003a 0x740c7838c803b 0x7605b8d2f016e 0xcdc00e87e1163d) (w 0x17b40368127062a 0x128432b401d9a7e 0x214439d406d86fe 0xc6c3d287a9100e))))) (q (q (q (q (w 0x34b205bc3a10d36 0xf7c16040d191ae 0x1b5c51081608227 0x15b428141178d36) (w 0x49e10d859b1446 0xfa0b5c3d711fd 0x128c3bb418f86da 0x28320e9c6510cae)) (q (w 0x174c0e142198e3e 0x6ac68b41c38b4a 0x140c5f48428849b 0xc6e1078b0e84e3) (w 0xdb646181a11235 0xdfe362842b0a39 0xfa1c6c3bf007d 0x60460743a786d6))) (q (q (w 0xdac080841d0303 0x143406981cd0d6a 0x28ec5a98a4b0d0e 0x1c8c00e8c6909de) (w 0x1c8c2bb859686d7 0x124460b43bf89c6 0x742b681be8857 0x116c1df836b0923)) (q (w 0xba4630436b8e46 0xba635382131916 0x31a21dfc5d31845 0x1c2c60684e104d2) (w 0x2484286845b003a 0x22041b589230a7a 0x146c3cb8b0a86d7 0x143437289ed12f2)))) (q (q (q (w 0x1c1436184411242 0x116e1b5892d11c2 0x24b424ac5411101 0x1bb401f44a186d6) (w 0x2a62c480a88947 0x128449181cd13a5 0x13262778c68898b 0x1284491856d0aee)) (q (w 0x248c388844e89b3 0x131626284d90942 0x248a26cc53f1241 0x24b2270c4a113a6) (w 0xaec26444e59972 0x24b429f892116b2 0x128449184e10e22 0x32ea15dc88106d6))) (q (q (w 0x248c15d85950e22 0xfac0ae44c98942 0xfc3148b9d0df6 0x1ea441185750c9e) (w 0x183c249883f107a 0x143c2a889190d46 0x13bc63481df0d92 0x139422d892f0992)) (q (w 0x191c388836b125a 0x22040e384c51146 0x248c15d859509aa 0x754490415d8942) (w 0x1c441b5892d0a7e 0x57425089231102 0x13642b98a0c82bb 0x1c440ae892b1102)))))) (q (q (q (q (q (w 0xdac49684a11246 0x756688892082bb 0x10da0efc4951245 0x17a451242bb8bd2) (w 0x303451d8c6887d7 0xfa21bcc790a1a 0x183c62d445b8f6a 0x68408583df1256)) (q (w 0x1c2439586991236 0x228c00e89250d4e 0x32cc1b880fd0782 0x12560ae86cf066e) (w 0x14342b98c7d198d 0x14fc1608921007e 0x68424a892d0d46 0x57448d83df0216))) (q (q (w 0x94c01f42c19102 0x1eec5398161086e 0x246c07088e11842 0xe842c7425382ba) (w 0xf0648d86cf0782 0xb04491825315fd 0x576440815d0782 0x94e23e8d2318d1)) (q (w 0x1ce2160c5870701 0x9a457f43818d36 0x161c1ea43c19102 0x1434456449591c2) (w 0x1254461815d1232 0xf042868253125e 0xf06577803e84a7 0x299c440825315fd)))) (q (q (q (w 0xc36186803e84a7 0x295224ac2530ead 0x125c42682c512ae 0x1eec4068807082a) (w 0x174c30785ef187e 0x2ba401f44a18d32 0x3f607e846e898b 0x248429f872b1259)) (q (w 0x1326200829c88df 0xfa1e4c3c9007d 0x7ec01f42018402 0xcb6196803e83f7) (w 0xfa198c331007d 0x272c01f44d99392 0xcbe197803e89c3 0xfa1b0c361007d))) (q (q (w 0xccc01f43bd877a 0xcd619a803e8667 0xfa272c9ef007d 0xc5408044ef939a) (w 0x3e607c803e8203 0xfa079c0f3007d 0xc9c01f40f781ee 0x3fe07f803e864f)) (q (w 0xfa194c329007d 0x7fc01f436986d2 0xd7e1af803e83ff 0xfa184c309007d) (w 0x27dc01f430b8616 0xde618a837889e7 0xdca1b8c31506e1 0xcac01f4373862a))))) (q (q (q (q (w 0xf2e1e5803e8657 0xfa28bca17007d 0x2bb401f457195aa 0xede1db803e8b2b) (w 0x36a2d1c73f007d 0xe2c01f40db862a 0x16be575803e8717 0xfa145c28b007d)) (q (w 0x2df401f43b98772 0x17b65c2803e8b97 0xfa155c2ab007d 0x23a401f46af9816) (w 0x1b564f3803e8d8b 0xfa374ca11007d 0x1c01f46eb973e 0x1bb65ec803e800f))) (q (q (w 0xfa377cc93007d 0x354401f4005800a 0x150e2a1803e8e0b 0xfa38fcbe3007d) (w 0x242c01f472b98ca 0x1cee544803e8e73 0x9ba39fca6b007d 0x20ec01f426f862a)) (q (w 0x1d66552803e8eaf 0xfa3b0cc05007d 0x54c01f44cb8996 0x1db652f803e82a7) (w 0xfa380c701007d 0x2fec01f416382c6 0x1e5e18a8d988f0f 0xfa128c251007d)))) (q (q (q (w 0x375c01f47b596f6 0x1de63bc803e8fc3 0xfa22ac455007d 0xc5400142498492) (w 0x206e18a8d908007 0xfa1e6c3cd007d 0x96401f4821973a 0x1f763ee803e84b3)) (q (w 0xfa413ca59007d 0xc545ff47fd8ffa 0x20ee44f803e9057 0xfa3bdc3150ef5) (w 0x1fec01f47db8fb6 0x107618a841c8ff7 0xfa14bc315052d 0x104401f431587d2))) (q (q (w 0x1046625803e87d3 0xfa1c4c389007d 0xe5c01f4035806a 0x106020803e872f) (w 0xc8201fc0fd007d 0x8941888ad700f6 0x14443e7843e80f7 0x2d0c656869081fb)) (q (w 0xed4159818d01b6 0x23d421083c7168a 0x9b4467810315ee 0xd9447c8c61067e) (w 0x83c35383a705fa 0xdbc49084070682 0x1b0c38b801d1326 0xd041d382fd008e)))))))) (q (q (q (q (q (q (q (w 0x264c1b78921080e 0x9d410240db803a 0x1e9440380db133a 0x264c1b78921074e) (w 0x3b40f6418d803a 0x1e3c316810883db 0x25cc4ca810f136e 0x744c9820503d2)) (q (w 0x11d41b7892103da 0x63406d899d0d36 0x101c1a083a705fa 0xe9c00e899308f6) (w 0xdbc49084070682 0x36e1d3836f16ba 0x2d4c16f41098d6a 0x43e388844f039a))) (q (q (w 0x63604085f1068d 0x1a143458c6f0b99 0x160c2de863f14fa 0x3c6d641e988d6) (w 0x29ec13941ed802a 0xe945044273912e 0x12445258daa8567 0x23d2190c8990e12)) (q (w 0x264c1658c391822 0xd061ef801d1332 0x27121a3c6b30041 0x24b21a3c34708ee) (w 0x1eec39443b597d6 0x25bc45d83a50bde 0x11a454788d4878f 0x121c24289b1089a)))) (q (q (q (w 0x21d41e385d10ba6 0x3f607e851c88eb 0x1784243892d089a 0x219c50944778ba2) (w 0x11344c5873901aa 0x1ec364850f0aa2 0x121c2428607044a 0x6342f8895b11e2)) (q (w 0x17bc3dd83b51842 0xe945258c8908ee 0x23c203dc96f0356 0x11de525818d93c6) (w 0x156c2aa86730941 0x201c42684230dae 0xe94307869908f2 0x11dc25c8b190356))) (q (q (w 0x71446d807b1362 0xc84360859908ea 0x32244e089891372 0xd1c4b788bb1496) (w 0x17842f787ba80f7 0x2bc04088f7076a 0x19f44fd8820815f 0x1eec53989dd0dae)) (q (w 0x1fc03c898b0e52 0x21d41e385e1125a 0xe943078699015e 0x2be4b788bb0356) (w 0x2bc03d84e30319 0xd1c4e08a4b0642 0x11e407e89b080f7 0x78c49687bb1006))))) (q (q (q (q (w 0x338c3078699123e 0x2be4b785230886 0x11e42e8868d1361 0x183c34c88030bde) (w 0x3f43dd81e281fb 0xebc4f1868b0fce 0x110c05788210a3a 0x322467888750a46)) (q (w 0x26c2057c96f1496 0x3f6314863f169a 0x9c42e782510bf5 0x3f4269805300ba) (w 0x54199846303ce 0x278c347868b0fce 0xe84410851d075e 0x21d416780af0722))) (q (q (w 0x1b044b7807b19e2 0x1a645258c890642 0x1ee1a389c10c1e 0x32243888cbb08ed) (w 0x1a4203dc07b1496 0xaca057c6cb0616 0xe043dd40fd8c1e 0x188c281418d97d6)) (q (w 0x292c03d87090922 0xc8627188f284a3 0x54a068c1ef01a1 0x104a1a3c3b71662) (w 0x1db43da43c787be 0xb3c2df81e288eb 0x30a23bc3a1036a 0xedc0e582a3055a)))) (q (q (q (w 0xe4452289c48943 0xb2c0d583b51642 0x138e4b789c1125a 0x1ea24cc3950931) (w 0x2a7c4cb898b019a 0x1ee286857312c2 0x15461d481f31719 0xc3a2dec53d1335)) (q (w 0xf7c3a7430f99c6 0x29cc4ee86128b7f 0x34bc6ac46138d36 0x266c086852b0be2) (w 0x188e2af85731912 0x17c447b84fd0ad1 0x21d42b3810d0a56 0x15a4028899a8ad3))) (q (q (w 0x2fac1da8a550c46 0x1f942d881e3058a 0x1eec2078b210536 0x19cc0d580eb0c26) (w 0x156c35f86bd0c06 0x108c2ac89a71312 0xe7c4fd87a910a2 0x1a6c2df895b0cfa)) (q (w 0x27043868a28876b 0x1eec20783d7076a 0x1aec0d580eb0c26 0x21442118559134e) (w 0xe7c33e89fb0f52 0x14ac2248d8a876b 0x266c27a810d0282 0x1be42af85731912)))))) (q (q (q (q (q (w 0x15a633986bb0e1a 0x322465a844907a5 0x1ec23843d38ae6 0x99401d80370902) (w 0x1bf469b8645017e 0x13f447b841d07a6 0x21d452a84b904a2 0x138c0f182c517d6)) (q (w 0x5941da85691382 0x1f943af85b1080e 0x2c8414d82b707ae 0x3ac30987bb081e) (w 0x1af430186bb0356 0x269c4c4855b0d7e 0x1ea442884230ab2 0xde33e839f13f6))) (q (q (w 0x21d40e28cef134d 0x2d1c38689c103c6 0x184c3dd840f07ae 0x15ec35d81ab01d6) (w 0x15644d3803711b6 0x27ec3d488510846 0x266201bc39f0cfa 0x233c2bd89970bbe)) (q (w 0x18dc566403b8a7e 0x1ee2b986f90e1a 0x314c62f403b8076 0xec4c888d10b0e) (w 0xee29f86cf080e 0x361c6c08c6718bd 0x1ea1dac99112a2 0xfac4cc407b87ae)))) (q (q (q (w 0x1ec2ea85df1326 0xec2df83b50a7e 0x1a6c01b86ad0a7e 0x6ac20783d7106e) (w 0x184c3dd8b21056e 0x156433986bb01d6 0x27ec3d488510846 0x123a01bc39f0cfa)) (q (w 0x192a01dcce301ea 0x31fc687807b935a 0x206a1dac5150a1a 0x72429a43d399b6) (w 0x6dc181812d0f8a 0x9a41da850d036f 0x27c43e280188393 0x1ea247c269019a))) (q (q (w 0x40203dc4350a86 0x123c0e4807b19b6 0x13ec58b407b8a1a 0x3d418181b70c96) (w 0xed4286807b19c6 0x1ee286851d04d2 0x3d63568381106d 0x17d20dbc42512d9)) (q (w 0x70451e41c98e1a 0x9ee13f827a8607 0x1eac614802b0cc1 0x9fe30789dd17b6) (w 0x253a1c0c4411135 0x36c44643b580f6 0x266c21acb9501b7 0x8c63558230891f))))) (q (q (q (q (w 0x96421381fb08e5 0xbb438783690512 0x294424e8d4284b3 0x16942ea86950b56) (w 0x2c40d4808e893b 0x122462c84c10166 0x1d443e882d113f2 0x1ccc39787350f3a)) (q (w 0x1e443587ef018e 0x96c033807f0102 0x12740f381f303ee 0x84c10a85f704b2) (w 0x2a440a58a03040e 0x20d43d487551006 0x1694356883f106e 0x25cc47c86950baa))) (q (q (w 0x8dc446894f1306 0x18ec314896305da 0x23e4cc86331326 0x22342a087911321) (w 0x258c38782ed011e 0x6641e1408f9332 0x233c0838a4b00ce 0x11442bd82df0902)) (q (w 0x2a4413681330df6 0x20d422187b30ece 0x83c30288af107e 0x26444c9810f0926) (w 0x174430685410bd2 0x260c38786690cce 0x2c6490888d129e 0x22342a084fb1321)))) (q (q (q (w 0x2bc441e84928167 0xb741188993050e 0x24844a7898311f2 0x20d454888ea818f) (w 0x18a44c982310926 0x2cc4c880b10526 0x253c4c188f90a82 0x23c44680c71242)) (q (w 0xa02047c99912c6 0x123c04789630062 0x19f436b403192c6 0x83c08d8b12811f) (w 0x2ce04c888c8163 0x31e288850f0b8d 0x1a42083c0611555 0x2a0437b410f861a))) (q (q (w 0x83c62e81408463 0x1bc46ab42598222 0xd843bc426d8d86 0x28b41bc858e850f) (w 0x28634386890142 0x7520e2c1c50b31 0x1c3431c41d580f6 0x806100833285a3)) (q (w 0xb7638f809109d9 0xdfa0eac1d503bd 0x10dc2338bb50afa 0x77e2868a3b11c2) (w 0x77c129807b1245 0x75410c892c83bf 0x165c0df83208433 0x24b4384801d0432))))))) (q (q (q (q (q (q (w 0x77c57f41bf83aa 0x22040df89230433 0x86610c8880837f 0xc9c47a42539246) (w 0xdac65286b306e2 0x94c0ea892d0c8e 0x5cc1378d9284a7 0xc842d08a4504da)) (q (w 0x1c5435983610856 0x94c10c8923194a 0x24b41b5801d11c2 0x86632381bf03aa) (w 0x24b410c85491255 0x574525421983aa 0x15dc2b688c318d2 0x24bc0df89190af6))) (q (q (w 0x57610c84951246 0x94e44081df08dd 0x19c228844b0201 0x217c0a0852b0bce) (w 0x184c23b875f0fca 0x28ec07085050a22 0x94c495860f04a2 0x230c1b68c69021a)) (q (w 0x1a942bd85770ada 0x7449281df1242 0x220434c81bf0abe 0x248c0ae82490742) (w 0x24b41b5891b092a 0x1c2410c892f03aa 0x24b410c84951246 0x13c10b415d83aa)))) (q (q (q (w 0x6fe1c98048809f 0x75604880f902f9 0xc84522842113a5 0x81465986470fe6) (w 0x14440c0843e83bf 0x34845258a3b083a 0x2d143f989d711e2 0x291466486e9140a)) (q (w 0x77c361871d1222 0xc642ec88328303 0x1ba450283910a8e 0x23e40188a451992) (w 0x1ec0c08441080e 0x77e2bc8d188303 0x1b0c6c9826f0dc9 0x184439a87cc842f))) (q (q (w 0x962d685ab004a 0x866184876d06a5 0x572129c53b1131 0x19d4356426d8442) (w 0x1ef44018a870b56 0x65c01f426f8f76 0xb2c137841306d7 0x1b540ae81e7176e)) (q (w 0x21fc2c783b70e76 0x14ba137c6ab110e 0x66c1b6ca650ce6 0xdb21c9c693074a) (w 0xe4291436d8d26 0x79c4b0834d0ade 0x19dc35080b7111a 0x2154171834b111e))))) (q (q (q (q (w 0xf5c1d0836d034a 0xfc4443840110f6 0x157201cc87f1502 0x129405bc7950fe2) (w 0x6144ab82bd0d7a 0x1f044ee8a6918c6 0xe4356883f106e 0x110c112836d0696)) (q (w 0xe8448f827302ba 0xffc349889304de 0x191c43f8a8104f2 0x21ec307839310f2) (w 0xf5c1f888870802 0x12941a580b68073 0x61453282bd0d7a 0x9bc1d08a6918c6))) (q (q (w 0x59441f87c11126 0x20dc4ee860f12ae 0xefc44386930d5a 0x1a7c35688371006) (w 0xffc20083d70d26 0x224443f8a8104f2 0x21e205bc3f10072 0x224434f80b717e2)) (q (w 0x221c34983d70072 0x29ec200887b07e2 0x119405940398c8e 0x8946358c4707d6) (w 0xfe4686887f1b52 0x2fc205bc039112e 0x8ec056426f8d26 0x24c58280c500a6)))) (q (q (q (w 0x223c42a85010e1a 0x65c1a581a5056e 0x20fc3e08a65081a 0x9bc43c86930d5a) (w 0x132c0be40ad90f6 0x72c58280c500a6 0x14e43c80930a02 0x163c52589e31769)) (q (w 0x1bac446834d167a 0x2154029888f0a76 0xe4443d826f10f2 0x1a7c05683a10612) (w 0xe444b80b71122 0x10041ff887f1502 0x14e1f8888707ae 0xffc43f835f0dd5))) (q (q (w 0x14a062c30910f2 0x5745e98855030e 0x9bc05683a1018a 0x1a7c356883f0f82) (w 0x221c34983d71122 0x2a041fc83ff07e2 0x225c200887b10fe 0x1992029c0b70072)) (q (w 0x163c19985e909fe 0x1f040ae8bd310aa 0x20fc43c80c50722 0xf5c356826f015a) (w 0xffc1f888870d26 0x21fc540840110f6 0xe444b8633016e 0x2b02062c0530612)))))) (q (q (q (q (q (w 0x14e43788ce509e2 0x11943db81e916ce 0x2a042f485190576 0x1a84446863310fe) (w 0xe444b80c503d3 0x7a405640c580a6 0x2dc02980c50742 0xffc5408039112e)) (q (w 0x221c1eb887f0802 0x1c5c084405387e2 0xbc4a740ad911a 0x38454140b78302) (w 0x23d4062c9810722 0x4262a4899902ba 0x2b44b1888d0372 0x4244b141e98dfe))) (q (q (w 0xd82084c6ff015a 0x32920f4c94b03d2 0x4240f4899106c2 0x10ac10d85028213) (w 0x21ac45788cf03be 0x65c0da81ab0342 0x7a44c887150212 0x15240568963111a)) (q (w 0x233c0d083408213 0x223447c82b10af6 0x2b44b1815d0a92 0x2b920efc109129e) (w 0x22342a588ed1566 0x83c37f86c31332 0x5742a4801d1326 0x4244a780ad12c6)))) (q (q (q (w 0x1bfc45081df1322 0x42605b8280815b 0x77e1d982df132d 0xb741a387271a8d) (w 0x86e130815c83d3 0x1b3211dc30b071d 0x15343dd86710cfa 0x1a241974261881e)) (q (w 0x1c2c1fb8ccc8503 0x29cc57d81608577 0x2c0448f815c85bb 0xeac2ac84228617) (w 0x97612e815c865f 0x1434134837f1769 0x744c9434188ce 0xcdc353898706db))) (q (q (w 0xd4c10e83b686ff 0xe3e1af8309151a 0x54c04880331989 0x47c2d185af1032) (w 0x1c1e083530996 0xce200830906c2 0x87415186c50175 0x13640488153014e)) (q (w 0x49408f84cb1032 0x10041848a2d06a6 0x99405182328727 0x10042c38267032a) (w 0x1bdc27c87268147 0x29c15782a30182 0x1104050c0a1007e 0x339404a80a3111a))))) (q (q (q (q (w 0xc241ad856b0152 0x30644c840110fe 0x2b8c15a86430109 0x62c0f4808484cf) (w 0x2064048844115c6 0x49408f888d0996 0xe4c1af80c10252 0x21546d080331132)) (q (w 0x16340d981bb0696 0xce203887f032e 0x47c0928ce31031 0x198c54b85f4810b) (w 0x1c342f788968183 0x369435688370182 0x136c41d88990d26 0xe940d7885501fe))) (q (q (w 0x2064352808510f2 0x4a4092811f111a 0x182444d8891032e 0xd6a042c033111e) (w 0x100404287570c16 0x223c0cb83090af6 0x102425040858066 0x79c03386d50dba)) (q (w 0x225c1658241048a 0x2fb437d86c90e1a 0x81c0ae840710fe 0x35e27b80d68183) (w 0x3042b6857719ca 0x369c356883f0f12 0xabc156869f0d26 0x3344119889904ca)))) (q (q (q (w 0xc2419b835b155e 0xd841ab40c19122 0xffc02982331132 0x21e418484cb0182) (w 0xd841428bc48183 0xf2404988990b2a 0x6be1848a8100a6 0x25d40bd854f0df9)) (q (w 0x13ac27b8645002a 0x24c5cd80bd05d6 0x520bdc05d00ae 0x7a616885010f0a) (w 0x1b7406184eb0029 0x8ec0ad81e905ea 0xedc0bd8ac504ee 0xd6c02b805d0452))) (q (q (w 0x21fc18480c1035e 0x12c2060c879080e 0x30e36e80c309d6 0x994154854f17d9) (w 0xfc0bb89e112ea 0x163c00880b909ee 0x2fb436480148023 0x32417a82a909a6)) (q (w 0x2f4049809512ea 0x462c780c30022 0x2e602d806100aa 0x30443c840710fe) (w 0x66c47781a510aa 0xcc447808510f6 0xf2459840c3832e 0x1b242b68bec8193))))))))) (q (q (q (q (q (q (q (q (w 0xaa427584f719ca 0xbd20adc0bb017a 0x2ec05e815b0a02 0x116c59740bd90fe) (w 0x65c06080c3022a 0x21e401988ef111e 0x21ec0d288550336 0x35411d4033810a)) (q (w 0x13bc14082771032 0x13841c7821d0192 0x21e4265876d0432 0x7ec3ee40c186be) (w 0x1d41a98a8105c6 0xcc1af80c10446 0x21ec0cd81a510aa 0x21fc0cb8309010a))) (q (q (w 0x1d5c05389be8067 0x1d6c2bd8401032a 0xc2419b824d113a 0xcc0d581a1032e) (w 0x9140338b7080eb 0x236441f82cb0f12 0x237438686930d5a 0x7b2025c04b0df6)) (q (w 0x12c2b6857701ae 0xf0446d85dd0d3e 0x33441ff82ad055e 0x234c0ae82070466) (w 0xdaa025c3090e92 0x2304540809307fe 0x12c1ad88590342 0x1d43a48859032e)))) (q (q (q (w 0x12e01981a10612 0x2a041ff8093007d 0xc243a488c1007f 0x15c02e8010810b) (w 0x12c042835b020e 0xc243a488591182 0xcc0d08197080e 0x3cc466401180ea)) (q (w 0x17b43b6822309b2 0x1d5c5168d8f06ae 0xc2403a801106be 0x282008c0330342) (w 0x269c5c4845f012a 0xf0405487570146 0x23442008ab90ad6 0x4445888fd10da))) (q (q (w 0x6d40cb84070612 0xcc0d581a10372 0x29c03e80ba8023 0x2440928cd10466) (w 0x1c9c37d404b87da 0x3e4133871f0552 0x1004184835306c2 0x54c1db820080af)) (q (w 0x269c22f818b00ae 0xc24025835306c2 0x24407c840111fa 0x13ba025c12907da) (w 0x1004025835f071e 0x22c443688d107da 0x20bc405864a8097 0xc0c14e800e80af))))) (q (q (q (q (w 0x1762bd870d05a2 0x1740aa83210b31 0x15ec092811f00ae 0x6840d580110096) (w 0x65c01981b50372 0x31da02bc401080e 0x75c60481ed0aee 0x233442e80d501b2)) (q (w 0x17646080b9165e 0x163c375821d0431 0x101c184805d06be 0x15c42c845b1182) (w 0x6840d580110096 0x65c01981b50372 0x20ec1bd4057880e 0x15c44e8129115e))) (q (q (w 0x6840d580110096 0x101c01981b50372 0x13cc5814011832e 0x20f441186590c52) (w 0x22bc45c86a104da 0x192c0d588bb117a 0x15ec1d8830911ce 0x1ed40ae801d0c12)) (q (w 0x1962019c0110802 0x7ac20689571bba 0x19ec3e089dd1046 0xb2c41f8837107a) (w 0x1a84136860f074a 0x223444b88790d26 0x226453d88931136 0xec40bf83370066)))) (q (q (q (w 0x57400e86090af6 0xce00884010f6a 0x47c1d8864b19c6 0x15ec20088e70252) (w 0x233a025c0110612 0x740d088db0a7e 0x2fb202bc04b0022 0x19bc05e809512ea)) (q (w 0x18402d805f0192 0x19643148d4f00aa 0x9b42c7883d1046 0x225c477887b0d42) (w 0x4bc02b8899111a 0x4400e8197080e 0x5740b2804b0b1a 0x13d425b40578d82))) (q (q (w 0x32444ba84b30136 0x2a041fc86f50792 0x1842e78b6b0d0a 0x1c34591812f00be) (w 0x65c02b8633146a 0xd202bc04b0022 0x17ac0f28d6d0e0a 0xd7c1848bc1188e)) (q (w 0x1b043754035844a 0x15c1af865f006a 0xcd201ac0110612 0xffc54083b7139e) (w 0x2edc19a4057869a 0xc2432f83b702ea 0x16e00b80cd08ea 0x19bc23087eb0031)))))) (q (q (q (q (q (w 0x17600b86fd0d92 0x75c4648d4f10f5 0x1742b685770032 0x1bbc1e483b70c82) (w 0x11d402b805b069e 0xd400b80cd01aa 0x440cb84070612 0x66c43d40358096)) (q (w 0x1d4c43c40578356 0x12c01a805b80ae 0x197c1db86ec806b 0x140a02ec4750612) (w 0x1b24337870d08d6 0xedc32086fd0df6 0x17602e834f03aa 0x215400580530192))) (q (q (w 0x226440c88ef0996 0x65c0d081a510fe 0x15cc2c68011003a 0x16c02b812b0246) (w 0x17202bc04b006a 0x3e400580c91502 0x21ec46088cd10b2 0x48c095805b00ae)) (q (w 0x65c02580350ae6 0x684447400b8022 0x4a401ac34b11a2 0x6e40ec89a68097) (w 0x44005804b003a 0x15c059889880af 0x2c0258011003a 0x6cc0d3889c8017)))) (q (q (q (w 0x1766d08dd880af 0xcc06e80cf0a41 0xe94139844312c2 0x6440d588991136) (w 0xec40cb800b0802 0x16c02e86090af6 0x22ba019c011003a 0x4400e88bb0a7e)) (q (w 0x1744b0803310f2 0x80432540338016 0x29341db87fb02a2 0x15ec0f083b10322) (w 0x100447383fd1572 0x55c466405b8612 0x5f4049827703aa 0x8ac3fd83b702f2))) (q (q (w 0xd6a02fc8c1045e 0x2164184805f007e 0x65c005805b1182 0x179a01fc0110342) (w 0x16c42c803f0e1a 0xfe0cb80110016 0x8ac1db8dbf0229 0x14c42a835b045e)) (q (w 0x226443d88ef034a 0x163402d803f10fe 0x2c00e81970612 0xfe01981650022) (w 0x132c0dd834710a9 0xd40cb8165111e 0x209407c8bd480b7 0x2a40498b8909ca))))) (q (q (q (q (w 0x16c0da81b910da 0x15ac0f08153076e 0x100447383fd1572 0xc24019803f006a) (w 0x2e008800b032e 0x4642a81b910d9 0xce0da81bb111d 0xfe46d81a11131)) (q (w 0x16e45d81ab1131 0x57202fc441115d 0xd0429840619772 0x160c28140758a1a) (w 0x240448840858afa 0x21fc03d87ef0a7e 0x10ea048c64b0876 0x21fc21d4093978e))) (q (q (w 0x24441280930a7a 0x24e29e88248123 0xdfa04ac5f702b9 0x13ec190409b8d52) (w 0x28e2b982de8143 0x42053c7090921 0x174c22940118066 0x2a6301877a8067)) (q (w 0xc5205cc1bd09a1 0x1a7c30240bb8612 0x3063008630817b 0x272061c1a1078d) (w 0x10cc13e409d8d4e 0x33e0b282968193 0x49a06ac601070d 0xe8430940d78396)))) (q (q (q (w 0x376339890c81b3 0x942079c58102a9 0x184403641158d56 0x47e21c865280db) (w 0x572092c2e102b9 0x7f40ae412785ca 0x5460fd815c8253 0x5720a9c2d502b9)) (q (w 0x17e40ae415585da 0x56e2f5815c82af 0x5720bac5f102b9 0xdbc0ae417786ce) (w 0x5ee1b1815c82f3 0x5720bfc36902b9 0xb640ae418b85de 0x65616b815c8323))) (q (q (w 0x572040c08102b9 0x7fc0ae407980f2 0x6be1af815c8337 0x5720dac21d02b9) (w 0x89c0ae41bb843e 0x75e112815c83ab 0x57203fc07f02b9 0x63c0ae41d98446)) (q (w 0x78612b815c831f 0x5720f2c25f02b9 0x8dc119415d84b6 0x7b611b820283d3) (w 0x17ea0fdc23706ed 0x8dc1bc41fd846e 0x80611b837083ff 0x332a101c69904fd))))))) (q (q (q (q (q (q (w 0x24044c540918122 0x1fbc40c864b0a7e 0x1fbc40c80930122 0x63c35b40918122) (w 0x8660bf84268127 0x9da10ec01d1121 0x158a10fc1270322 0x183c0c2422389ae)) (q (w 0x8963e387a910a2 0x2d8a113caa91bbd 0x47a114c1d702f6 0xbc442411f8c1e) (w 0x394180831e8457 0x8ce66d8090845f 0x1fc41280cd0a45 0x2e22066c48300f2))) (q (q (w 0x334224876b18f2 0x178c62f8c9d08ca 0x150429f89910ba2 0x2e2401d8a4a819b) (w 0x1dac47e8ae31482 0x338c0ac8c788077 0x5641348b8882b3 0x23f429f89910ed6)) (q (w 0xe843298d00846f 0x88211dc5e30d2a 0x9062f1811f106e 0x299211bc237111d) (w 0xf7c550424d87be 0x96e0ab86b684af 0x3cc5c48bb51929 0x276c2b089e907ae)))) (q (q (q (w 0x484040879f07a2 0xd400881611482 0x40c47e81970276 0x5e44b2818f0742) (w 0x1a9c0ab8a1b1352 0x223c12d817712a2 0x8dc4d3801d133e 0xee01d88d081e7)) (q (w 0x3cc2a6825f87be 0x25941d081030e0e 0x55c50d89a902f2 0xbf400e899f0d4e) (w 0x96c0c7817712a2 0x55c3588237134e 0x1bf2079c237134e 0x29042c387fb0822))) (q (q (w 0x99e1eb83df11a2 0x176c107824b111d 0x2694165801d133e 0x8dc4d381031a4e) (w 0x58a125c25f01e6 0x92c4b2870b08f6 0x8dc4d3801d133e 0x58e0798103111e)) (q (w 0x26a42f98cdd1349 0x34a2125c94b0d72 0x269212fc6c30a5a 0x26a466e826d9a4e) (w 0x92c1a6834904be 0x259400e8249195a 0x33741b0425f94e2 0x79c33d87ba84fb))))) (q (q (q (q (w 0x1fec1c8833117d6 0x9f466e8309098a 0x1c1c4d489a50bb6 0x2594025825f0dfe) (w 0x48c095809114e2 0x267c079816312a2 0x12e11b89a7003a 0xaac3788ad103d1)) (q (w 0x7466e83e90782 0x26a438389a504b6 0x3ce53889651296 0x92435c824b02ad) (w 0x3ce538896501e6 0x234401a810b1801 0xe242994163911e 0x58c52085870ff6))) (q (q (w 0x203c0f3862904ce 0xb2c66e820f0fda 0x26942e9860f04b6 0x1a642d286b50e0e) (w 0x2544353894b1352 0x3ce00e899f01e6 0x3ce0798b9512c9 0x183c4688bfd0c69)) (q (w 0x83c023880118c2 0xe9c4a882fd0d4e 0x267c102817906ca 0x4f417b4047803a) (w 0x1e243d48247045e 0x2c6c40482110416 0x27b430686db19ae 0x7bc34e8cdd0c6a)))) (q (q (q (w 0x176c4d089770b4a 0x8dc4d3801d133e 0x33744d4413d8596 0x11c4b2813d0dfe) (w 0x269c447804b01e6 0x8dc4d3826d046e 0x58e6a28d6a827b 0x1e044ed8c830075)) (q (w 0xee00e899f041e 0x23442c381bd02c5 0x21b460083d707be 0x9140378137027e) (w 0xd844a8820f0076 0xb2c00e899f0bb6 0x259409e8d27134a 0x223c02580f3008e))) (q (q (w 0x14da01dc237134e 0x23f45da8b890b06 0x42c089413788fa 0x14cc2c388d1006a) (w 0x286c4d4888f0a1a 0x269c00e899f0d4e 0x55c0bb818f12a2 0x3cc02389650076)) (q (w 0x223c11b89a70096 0x298c3148230806b 0x183410082cb01c2 0x55c4b2873f1302) (w 0x332437f897913fa 0x18d45e58a1b0d86 0xee69389a511fa 0x20044b28a7112a1)))))) (q (q (q (q (q (w 0x183c00e899f19ba 0x1da40a68ab08097 0x300c3d381f715be 0x1eb41c186bd07ba) (w 0x45c47f87c7171a 0xe8406c83bb05fa 0x5dc4b289510aa2 0x12c0ab86b714ee)) (q (w 0x267c4d089770c1e 0x1a6c69389a5003a 0x594070858f01e7 0x2a742424113934e) (w 0x2fe44a884d5041e 0x267c0c783610596 0x300c4a8413d803a 0x4ec0bb840f0e66))) (q (q (w 0x15441d080e501da 0x118c09e80f30096 0x5944d089770086 0x20243c487c10ba6) (w 0x110c23c8803103e 0x1adc53b89650a46 0x744cf89e31712 0x1a6469389a50c1e)) (q (w 0x269c01d81131496 0x8dc01a8991111e 0x269c69389a5075e 0xebc4d240e5846e) (w 0x912076c9a71a4e 0x200c04b40f3827e 0x147c38987ad0886 0xbec3478733067e)))) (q (q (q (w 0xe441ca83330f26 0x3cc5f540978d32 0x25c2f787bb0f06 0x203c0f381eb0c5a) (w 0x44410787ed0db6 0xd844b289510596 0x1a944d08977074e 0x744cf85d30b4a)) (q (w 0x147204bc60f0d32 0xb2c3f681e70712 0x1baa079c6990c1e 0x2544184800707fe) (w 0x25c5ca896501e6 0x55c02580ed0086 0x269401d811301ca 0x264447e888f1a4e))) (q (q (w 0x269c00e899f006a 0x1a5c07a4035846e 0x19fc61d86fc8077 0x2a442dd8c8d0c52) (w 0x25e10786a713b6 0x39623481d50b99 0x124c07085ef106d 0x28ec5c440ed9066)) (q (w 0x3ce3b5850d18f2 0x23f407984670e71 0x11c5ca40f38a1a 0x4dc1e98a66808f) (w 0x3cc286803504d2 0x349c02589a481e7 0x59c2aa814e8097 0x4011801f02da))))) (q (q (q (q (w 0x504394821500e6 0x1d9452987bb067e 0x29cc3a6876913b6 0xf64113879f0f4e) (w 0x1fa408882fd0f8e 0x5dc0d589510776 0x55c53b86b712ca 0x26841d5869b0096)) (q (w 0x269400e899f0d4a 0x11ea000c0eb1a4e 0x259453889510222 0x26a450d8157062e) (w 0x744cf89910002 0x2602000cd27134a 0x252c37f88f5064e 0x7ac0e9401f9a4e))) (q (q (w 0x19ec53688950d7a 0x176c34c860f129a 0x208c3dd89dd0596 0xe940d58beb0f7e) (w 0x7c4d489770097 0x269401a88b10002 0x269c00e899f1a4e 0x223c07989910a7e)) (q (w 0x3d61d38b94803f 0x7c049c1570125 0x269c00080f512ca 0x22c407989910a7e) (w 0x972000c88f006a 0x86a00fc21b046a 0xe640244035824e 0x44e060826a8093)))) (q (q (q (w 0x1a6c30d81f30b55 0xa240da80ba826f 0x79c0f040bb877a 0xa5425786668277) (w 0x2b0453f413d8c42 0x5360e78396827f 0x53e3ec83750a05 0x2d04097841d0dbd)) (q (w 0xd6434483111486 0x5ec0eb8229020a 0x58e1f8814f0d82 0x26cc44885751165) (w 0x54007809082db 0x2c54274800f8032 0x28d40ad815505f2 0x188433340158c66))) (q (q (w 0x15b4007401989ea 0x5de5a9859b0aee 0x3c51d86870ded 0x63e16886fb0ada) (w 0x6bc0ec812b07d1 0x6f65f2800e8257 0x4120e9c22b1135 0x33b4131410582f6)) (q (w 0xd2024c049063a 0xa940f0403582a2 0x1a8c4a941e786a2 0x54c41841f38d3e) (w 0x2b7a102c1cd085a 0x18ec3a2420b826e 0xef4161870f0512 0x28c0938018842b)))))))) (q (q (q (q (q (q (w 0x172434286f50462 0x1c340ad863303ae 0x1c3454a81bc8033 0xb4c10f8abe824f) (w 0x18cc2bd8a751432 0x56e3868a3502b6 0x25a084c10912c5 0x14cc29b868708a2)) (q (w 0xcca04bcaf90206 0x1e3a07cc0f9170e 0x6f61ce83e307ca 0x1a7c00582cb1309) (w 0x221444d888710f2 0x219210dc5e51122 0x1cfa10fc82d0f96 0x28c2cf42278e06))) (q (q (w 0x1c0c3f98b530142 0x8ae25f879a8453 0x2faa117c67308ad 0x1f041c283a30016) (w 0x2c2094231907e 0x8ac22e423596e6 0x44c553422b9a7a 0x1f44115852b0ace)) (q (w 0x83c10684990f26 0x2bd433e86810412 0x20fc3d9811b03b6 0x20f441188350fc6) (w 0x17a409f4113872a 0x1c343198a2907d6 0xc9442a411b89f6 0x21403a413f90f6)))) (q (q (q (w 0x140a03ac6c104d2 0x33c458408584d2 0x340098090819f 0x15044a8400d802e) (w 0x4b453c85028027 0x5e006876b02b2 0x224443c8559099d 0x1b24656810e825b)) (q (w 0x2162a1808514ba 0x1ab41d082dd106d 0x306444d8885110e 0x42a080750a1a) (w 0x43e0f9869700f6 0x31f429980fb002d 0x4b444240178a1a 0x43c21280171136))) (q (q (w 0x1ec000854100ea 0xec07087d4802f 0x3ee355872702be 0x4cc3148207098d) (w 0xcbc4228a911406 0x156407d817b0c1e 0xe434f88790756 0x226c4488ce3089a)) (q (w 0x5c2b78c19112e 0x143429884510a66 0x42a080750ed6 0x14c43b5808500f6) (w 0x200bc00d0a1a 0x1ce461240398a82 0x5e0288016810b 0x56452e8a791769))))) (q (q (q (q (w 0x21f207dc00d19c6 0x25c446e88bd1116 0x932087c69712ba 0x229c44e83a100ae) (w 0x234a096c6971152 0x1b6406e895310fa 0x20d41eb89dd1522 0x15c3568a65106e)) (q (w 0x15641d581f30d2e 0x34d4614829e80af 0x20fc41b87b313ba 0x20cc24980ef01ce) (w 0x25244b4896705fa 0x4b41d5855900ae 0x15e0f986970286 0x25444b280cf11a1))) (q (q (w 0x1bf202bc10f00ae 0x1b2416083fb0cb6 0x121c00f848d0252 0xdcc52e844d00fe) (w 0x114407d80570242 0x2ab463e85310206 0x106c28686ab012a 0x221200fc00d002e)) (q (w 0xf5c42d80138026 0x40c5da86c90df2 0x2545568c350a62 0x7c0aa870f1722) (w 0x1a5c00b850d03e6 0x21200bc051001a 0x7e006850d18fa 0x3346864017802e)))) (q (q (q (w 0x24200bc051002e 0x2e9c2868c7d1a1e 0x5b200bc07b002e 0x20d43d987a9012e) (w 0x4e3568013107e 0x20da02bc075060d 0x224434f86ad023e 0xe434b8c19112e)) (q (w 0x15e02b801700a2 0x106c0f986970025 0x3ec006801700ae 0x143402885310bc6) (w 0x2e9c1194013802e 0x7c286801318fa 0x9a4007401380f6 0x4c00bc5830afa))) (q (q (w 0x106c1d981188027 0x291a00fc075001a 0xbf412b810b0cda 0x26c202bc0eb073e) (w 0x3c45a840858ba6 0xbf412b83df0d4e 0x105a04bc69b0742 0x1f1c1ec82c5004e)) (q (w 0x4d420a8bb10b22 0xe843e087b30f52 0x2412013c2fd0d36 0x25a066c1ef1a26) (w 0x7c4e24097834e 0x376285899e819f 0x1ae2078c07b0001 0x112400740fb82f2)))))) (q (q (q (q (w 0x3400b83d4821f 0x1a2442086f6802f 0x256a08fc35506b2 0x412090c181005e) (w 0x13542e24105801a 0x2144307832e8253 0xeac07581610f52 0x3ac52d8160825b)) (q (w 0x344e841338756 0x5660068276826b 0x2a020afc00d1589 0x341dc4161801a) (w 0x5e600685ca82db 0x10f2106c00d1091 0x34375422b801a 0x1600680048467))) (q (q (w 0x187211bc00d179d 0x343c34245801a 0x92e00684028493 0xa1a126c00d0fc1) (w 0x3422a425d801a 0x98e00683fa84bf 0xa4a0c3c00d030d 0x341584267801a)) (q (w 0x9ae00682ba84d3 0x852102c00d0409 0x340f34215801a 0x536006814c83cf) (w 0x6205dc00d0175 0x340ad4019801a 0x36006811a82b7 0x4ca08dc06f033d)))) (q (q (q (w 0x604100419f8216 0x20417f4277866e 0x223a13fc44304fb 0x11c4b2428180f6) (w 0x4841f3404780f6 0x5c2de4285938a 0xa2601580c8850f 0x22ec0a783ab02d5)) (q (w 0x9442278dd101c2 0xc4e2869b1132 0x25bc38880171336 0x1bc0ba8486829f) (w 0x22ec43a813300ce 0x11240cb81cd039e 0x5c4cd811102ee 0x15b464480a10e22))) (w 0x256c14389a7029e 0xc4e2896f1132 0x53e00b899b1362 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1835104),(1,139103723774005),(2,1085473625417711668),(3,1121500773101920308),(5,100609676443681),(6,132506655137982),(7,14631420108),(8,123154966519841),(9,1761401),(10,9445818460258180800552),(11,215),(12,8892371098749266214952),(13,105015642783865),(14,2040039),(15,139104865673336),(16,138555177050236),(18,59152998851748664503653610364264849414),(19,4828281495442836010299105454340272617519579161),(20,108202661146027513818218537),(22,130868728892618215167950853),(23,139103321989303),(24,117655261069376),(25,1612350795918532687),(26,72846340749789057327202344),(27,614056042955797040141665804313),(28,15033376793),(29,309521584181288437595578474516),(30,896314743211597958),(31,1116979577060073505),(32,12349120564),(35,1121514511158214681),(36,2194764098901450822758766978279491793866966591103096307732),(37,309519165776075734495420194841),(38,37783285587324972227100694),(39,262464748901864310168371920935),(40,15503966423),(41,860288142531305496),(43,19647073949294206656946201),(44,127557309071495),(45,1116978477548445729),(46,123155771826209),(47,1139528363938881564),(48,16711606312),(49,114362363994247),(52,132506252222623),(54,911231467481418161676664307753),(56,885524789128048197636),(58,16980508887),(60,9195020328),(61,1843415),(63,9195003944),(64,9731907624),(65,11363685274753373151252),(66,1117019159479066729),(70,123709756547255),(71,14020088509751603200051),(72,9798992004),(73,16710533160),(74,16175145000),(75,2535556245423401041441494002794520),(76,123153423196184),(77,14362271799),(78,113945095885355379520225302),(80,15101280465),(81,123710025072726),(83,136905305628891),(84,1711473419906539573),(86,139104932773974),(87,124258908332084),(88,2089303610390289922561633939619871),(89,123159664599064),(90,69520355904320177488322694),(91,1139534415145738326),(92,923325345322639495),(93,869298644212678696),(94,66527702081604),(96,4095636594410358423596),(97,11806208971389683359769),(98,5192923328737228586029703556833312),(99,14161658060),(100,3911115110478942609412),(101,129660504112334830194294803),(102,3800335556947734765588),(103,136353871265912),(104,279807093712787017768422768657),(106,274853519207739438184538759212),(107,1153053461102960785),(108,15385147566805177770004),(109,1121513967912951894),(110,1139537160098857056),(111,16175079631),(114,1071984270166253608),(116,14942159953224739758086),(118,309521584181328976589294592053),(120,1761376),(121,15034146912),(122,16711688244),(123,10000425012),(124,6936777500419930759220),(125,1153058409375342632),(126,37783101241484722665947165),(127,10000310324),(128,702643465285042229),(130,8855450571411897425960),(131,896320791733747847),(132,1139528361589784640),(135,14631420101),(137,2311096822510417748553320379460700720997770832700416270367),(138,136905305628820),(139,37783433354932895636430868),(140,1117015317564457080),(141,84626320145663420233056273),(143,633897844149721698394420207766),(144,1139547060267655288),(146,106114751766568),(147,139104395993306),(148,517493092560658185006933549073),(149,968374534258720808),(150,37783101263997224049942553),(152,117659959279767),(153,309501634506863772821818097672),(154,12953575596),(155,13134644787615803809837),(156,72240992360238507778736264),(157,6789194543928124440613),(158,633898146676320002531390759076),(159,1153045201678434320),(161,1491011),(165,1612355194434936870),(166,9445746381770670088244),(167,74962256072983499141283893),(168,95118829191208),(169,106114751782952),(170,132504104607784),(171,16712015912),(172,12483674284),(173,1085494518890094632),(174,8560081975006121230376),(175,16845750444),(176,12819292332),(177,633897844186700756583958618152),(180,11806208975238779346969),(182,139100905914420),(183,130302598029444),(184,3456759802611396243640586916833859183545827332),(186,15638257704),(187,17181712544),(188,9445872480361213517876),(189,106115288719400),(191,106115287646248),(192,139103321989175),(194,14020088505352482988085),(195,132503634845841),(197,132503030603816),(198,2535581002713029497046704324870164),(199,1153054011731747006),(200,132503030849576),(201,89464680084040121072164881),(202,97318524297256),(205,90718635196456),(207,309501634506863773921598185480),(209,123709018071197),(215,101717106917416),(216,702640713216827416),(218,100617059360808),(219,16107044928),(221,96218475716648),(222,65803073630516355561479434714822656004),(223,11363716802699946532884),(225,37783101291039163786207285),(226,1013431975908991121),(228,1085491219214360721),(233,1013416027352383512),(234,127004801294376),(235,127005875298344),(236,100616522227752),(237,11437373174605322534943),(238,131402243891334),(239,1139543211977130070),(240,6789194543930004275240),(241,11806425149670160539665),(242,8560118009300832550952),(243,472950223541218124266982146088),(244,1035923583015108649),(246,94569074032681),(249,126456051998839),(252,10773132750418941878276),(253,1116998273120780329),(254,1117024664621465641),(255,1116998273119723561),(256,864792845494951977),(257,567611759503734256303855970808217710428189),(258,77379554359468630515884072),(261,17879086130397728914892759567623590065840010714813799573110788),(262,1212550),(266,8892375584757110931508),(267,633901773527678414904399986741),(268,77378373754336014173110312),(269,343042845055793705270091545691927538376728),(270,16710942744),(271,6490965342421586892435338326908944),(272,13872514559911377379369),(273,106389641527147772424486943),(274,37783101241484723605643284),(275,139103321694260),(276,139103321718870),(277,1085489568940482612),(279,37783322710517592034361373),(280,113948010570021857602674729),(281,828760199649271860),(282,792336938111085706143752126505),(283,1153060608801169580),(284,1072088114392673716475066130461),(285,4612231018857848283177),(288,4612231018861069508649),(290,139103724904607),(292,1153060604506112052),(293,139103322136735),(294,1153060609002422324),(295,29318849441102610991226909),(296,131956496040056),(297,136345952116760),(298,11806479219254303899693),(299,287221736372633977464543240212),(300,17282053248811273806551123588829839368),(301,16711614504),(302,139104932519988),(303,1153060609606402100),(304,2535593386949125638319018499899414),(305,12819202207),(307,132506655137985),(308,16980582622),(309,9187478453940257226912),(310,136904230961248),(311,309521584181288422752305537053),(312,72544109479557728331432071),(313,8855000171859023462424),(314,13134644792563941679145),(315,9335065912921708470313),(317,13134604255219157442605),(318,1044958821762605096),(319,1044958818339430440),(320,14429192216),(321,130870204740245898366582796),(322,9150454323465794805785),(323,136347495702553),(324,3911115110478942609445),(325,623979815286658157105034461236),(332,89464347790445215033270289),(339,1032474635974962230622274428945),(345,309519165960660268822827368477),(360,132506252337342),(372,2292169807874265781643837184401433),(376,1135044003617234969),(377,1121498024322269208),(386,262463237633895815541051154436),(388,12282388532),(389,9187491927350575595573),(390,12013690932),(391,1116979029250982008),(393,8560329701575210754183),(396,1139537163924217958),(397,89464680079549716725309476),(401,9224385467181551575197),(403,103916265185332),(404,101715899752500),(405,103914923008052),(406,846777896962129972),(407,14020088505352818434077),(408,828760198978109492),(409,846774597487591476),(410,846777896022474804),(412,1396149973036613654),(413,96718677764131256136867865),(418,1135024762164027417),(430,106115288719412),(432,136901614297140),(438,136903559790678),(446,507587455961990950708201242668),(448,68177841807384),(453,106115154231348),(454,106115556941876),(471,10537189489),(473,16980517069),(474,123707272642614),(477,26296534923593984560586777),(479,1603350194404778052),(482,7268580181523022282812),(485,139100905906228),(486,139104328327220),(501,132506655137968),(503,139104395993293),(505,9261130317296189997108),(506,1080987070233444377),(514,2150098843603716459575852614696964),(524,1711436585126035507),(526,85771907293237),(527,118211594215559),(529,1711436585126035516),(532,1044949476651892871),(533,140754468864219),(536,11806353092076257116189),(538,136903560536150),(544,16979533911),(547,178125984538628),(557,14429691956),(559,1139533865389334624),(566,1040455772629557383),(568,1035945575865442438),(569,106115691282553),(571,2535588436701712204813492971274257),(581,15053020595190753755202),(585,206716307161192),(587,886461786547801479547661443104),(588,15089999660526313381934),(589,132506252222609),(593,846777896961876020),(595,279807698323392388059114111008),(596,126941195970631135958433804),(597,7896071240446439505981),(598,1153060609606942929),(602,16913375373),(605,13577312604388730724423),(606,1080987063388135449),(609,15385147566807795138620),(612,140752186695839),(614,126035128804232467466305562),(649,1117024656500121625),(651,139103321825332),(660,1029997548557217048855180664870),(674,129661795582611912733114394),(675,963856087936049173),(677,436896446344929305),(680,563012082740928557),(681,1711436585126076507),(696,846777897297674292),(703,702630265440608280),(706,111225344855152483302187025),(709,1008928926440464542),(711,10537312308),(713,178125984538633),(718,9445872513900076605599),(723,140752589430943),(724,126458199482487),(727,828760199582089268),(734,1117010363385913369),(736,4612231013362907512892),(737,3449129),(755,140752589136017),(759,15385251158945677770812),(766,76170222706938442328481833),(771,1044962121102794887),(779,14020088508101261893661),(783,58034195288665277151387676),(786,7181353014),(787,138554371571884),(791,1648379043718479918),(794,138555176222816),(798,89464680084040120937947153),(802,1080995317645164718),(806,1135039612819611855),(809,1878058223245107241),(810,13577600837514064363600),(812,13577366650333440778281),(829,15385147569556574142500),(833,189339822028424595211246660558680607642243351187865632),(855,14094147636),(857,1139547611030364308),(872,126039962567258714640031764),(873,138554371571901),(880,1010196854899879905402200621122),(881,123708950970527),(896,1139543211976876084),(909,138552827412601),(912,34156176199688194714189870),(916,11806479219254303629329),(917,1153060609002414132),(918,1022563257273840241868556894227),(919,1787965337157812228),(920,136354877857879),(922,1842008532686258180),(923,3514711),(926,123158187925568),(927,140754468184116),(928,1751958533056086060),(929,11843318661460032880688),(931,1769972931565568044),(933,3252489),(940,869296436532379672),(944,139103322226740),(946,3514649),(947,3547417),(951,3547421),(952,3514655),(953,11437373169107428777991),(955,279808000370424893023302664236),(958,3252519),(959,136904298733751),(964,3547433),(965,1071984270166843558),(966,14942340130748496445506),(967,1783483730447679532),(969,1819512527466643500),(970,1842030525603495980),(971,7084410015748688412725),(972,10846928735012546469897),(976,34155733365227789744414749),(977,111225344864161882050240529),(980,3547445),(981,15385147569556574404676),(985,3547447),(992,3547457),(993,3252549),(996,3318085),(1001,906280312082370400563080052774),(1003,132506252222621),(1005,828762946817654836),(1007,4612194981813821022249),(1014,35062833729445168740114468),(1017,16980386011),(1018,136904298455197),(1020,11806425149670295044137),(1022,106115154108468),(1023,933442456770242032665954213920),(1025,3416421),(1026,3449189),(1027,3481957),(1031,2393604140929220610521119093817382),(1032,3481959),(1040,1204276),(1041,3481969),(1043,103366442246196),(1045,3164365417335621246404594833367072),(1046,1080969473349263401),(1049,4464580473187998277652),(1052,2194621922925911223719463556997246591612496477750804234244),(1053,136904298651700),(1057,139104328884434),(1059,137454121574547),(1061,1605811),(1065,299617157098853693286259228704),(1070,963857191810539654),(1076,126034353959898983635951622),(1080,11806208974137992618001),(1086,299616552193046385068060434461),(1098,14020088509751603200059),(1106,11806479192864413949969),(1114,936857587298787463),(1115,11363487112520672714772),(1123,1153060609606942930),(1135,14021128846213059584045),(1137,37783212016539602115731488),(1141,1612349146650828841),(1142,762648444787428043437457711145),(1144,1117012568181407864),(1146,16980582588),(1147,1116968032187777040),(1151,287228385538451353318900047892),(1155,136905305628832),(1159,1396163716931960851),(1161,1044962120431952038),(1162,138553565610070),(1166,1085495068646211720),(1167,563012079855247401),(1184,14905446623357811671084),(1190,1711436586065731644),(1195,14020088509751603241019),(1205,13577348635934729969705),(1210,123710025072775),(1212,17181941933),(1213,16980476129),(1214,1153060609606942924),(1215,37782916774043986040168465),(1216,140754468864148),(1217,117659958976631),(1219,136353804632183),(1223,132506722082952),(1227,16175079646),(1245,14610298723676822274079),(1251,11806208974138932191261),(1261,3383607),(1262,3416445),(1263,140753462083795),(1265,1794196),(1266,2056340),(1277,11363757328498918924313),(1278,16980582636),(1283,9150310206077084893214),(1285,141303955292224),(1286,140753663434974),(1293,16980582632),(1299,633901773896041267748598620201),(1306,132506655138011),(1307,127008023134358),(1308,833231906056503320),(1312,14429708423),(1314,16980385980),(1317,1679508),(1319,140753663434912),(1322,262470492037476332793191841836),(1323,77380550699847784446165189),(1330,299617157098853693286393544736),(1332,11806479192865823432752),(1334,309519165960660268822827343897),(1335,127557107761288),(1336,16711688375),(1337,3416373),(1340,13758603411),(1341,131949516365848),(1345,34154552751087973879250964),(1346,1139547607203840024),(1349,1135012671898640540),(1352,3383655),(1353,8892267504963593543837),(1354,139104395993295),(1357,170160791926406753279286193563377827291161),(1371,139104932921569),(1373,287221736446443471758726299680),(1381,14905446628855839596585),(1383,1153058958460068023),(1388,136904298455185),(1392,141303955292272),(1393,14698143901),(1394,10920981434131632431142),(1400,3481897),(1412,1711436586065731676),(1413,131957301747884),(1420,1212485),(1424,11806479192864883712025),(1428,1013418780964036744),(1431,117658348609669),(1438,14430027926),(1439,1612345296749518889),(1444,896317493198864519),(1445,10330856742414945779720),(1453,563012079385387037),(1458,13134969053386447274020),(1462,9445872513900076605600),(1468,140754267127919),(1473,1080943079768596521),(1477,1080943078694789144),(1478,4612194981814156566564),(1479,8781650092015765151889),(1481,11363757328497979400217),(1483,8377402724799867251619418779992086),(1490,309519165370242859626190471200),(1493,1085494518889906311),(1502,287228385649131817761157406740),(1508,11474338714849087135773),(1512,2535563673064669834444415701450756),(1519,881448370804924711644242026517),(1520,89464975227449398050234376),(1525,11806425149670160670752),(1529,869283245211238424),(1532,111225344855152482161532969),(1537,14905446628856175190060),(1539,108203214755541697383817257),(1543,13960265861),(1548,1080990362527146008),(1552,11806208974138932191257),(1556,14020088509750529450013),(1558,1720389),(1564,93695551328666361425813529),(1570,141300197097568),(1575,11806479192865621934111),(1578,10920940892388331823109),(1579,15680241429891399876656),(1580,108203214755541699263078479),(1590,127556637491281),(1592,1126036812013772990),(1596,14698602694),(1598,122060220809351),(1601,11437274089914821238809),(1602,1117025213168541816),(1604,1117016417612955768),(1605,108203030288100962167349295),(1615,8818588628804915822788),(1616,1153045210336567320),(1618,139104932864184),(1621,1878069772278439996),(1622,1884387),(1625,16711950520),(1626,1035950524204638342),(1629,140752589668559),(1636,16980123805),(1639,86867257516055),(1641,9445818463007429894320),(1643,13134604260167631298596),(1646,563012080190791721),(1648,1212549),(1649,1286277),(1653,139104395993310),(1656,123709957578897),(1671,1761413),(1682,16712007905),(1683,2040049),(1702,15101075615),(1710,9150598493085333971064),(1711,1035937327917416615),(1715,13577312604388730724400),(1721,126456051982423),(1730,8892267488467496304775),(1743,1130507972356915350),(1753,1286291),(1764,100063679012918),(1765,105561237151808),(1766,9445872508399095390365),(1768,140752589668557)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3420b5c2871131 0x178407088750c1e 0x5dc1288163039e 0xc4e289c11132) (w 0x53c00b899b1362 0x25bc0b589a70e22 0x266c142896e81a3 0x32c105414f802e)) (q (w 0x1e9c1f189db100e 0x23fc035879f0f4a 0x21d41d5813313f6 0x73c07082e91176) (w 0x9440cb8a07039a 0x14f44d3871102ee 0x26e44c480850b4a 0xbf42d9896f1382))) (q (q (w 0x3440a7869b0222 0x32e44c80171336 0x112423f81fd02f5 0x15dc6448cb5023e) (w 0x190c05a8354823f 0x1bec47886891b3e 0x1c441f88dd1159e 0x107442e811f011a)) (q (w 0x94405081c7039a 0x269c388808d02ee 0x3442d9801702d6 0x32c4ad896f07e2) (w 0x2d605081a2811b 0xdc43a8cf11175 0x384307811708ee 0xeec46d857b04a2)))) (q (q (q (w 0xde4e2869b0742 0xe441dd859d11b5 0x266c3618703148a 0x266c4ad8037002e) (w 0x5c04689c11132 0x2db201bc16b134e 0x25e40b082171b9a 0xc3618703148a)) (q (w 0x23420380171336 0x32e01b816b134e 0x712068c7430829 0xf41ad41178af6) (w 0x181c242815d10ba 0x1ca01ec17503ae 0x2e342dc81f708b2 0x26c439880850b4a))) (q (q (w 0x1d2c3be8799007a 0xf8415b82c50f1e 0x103c20a814107ae 0x236c01f810d189e) (w 0x1d7c40684fd022e 0x36443a88f70f76 0x38466e860f08ee 0x271434d83a104a2)) (q (w 0x26e401b83370196 0x23444c89c11336 0xde0b589a7002e 0xdc0b58069134d) (w 0x357c242403d92de 0x256c0cf806702ba 0xfc421340698332 0x994147806902f6))))) (q (q (q (q (w 0x327c22486270da6 0x4844e2803d11b6 0x19a466987d71176 0x269c39284fb02aa) (w 0xdc04a896f02d6 0xdc1338899002e 0x1a64b7816b134e 0x1d9408d849b10e9)) (q (w 0x1a40f78b930f4e 0x27143eb88bb01d6 0x4340b589a70242 0x266c4b7803d11b6) (w 0xf601b8899002e 0x32d2034c09504f9 0x19c2438b290bd2 0x22dc3d387650282))) (q (q (w 0x292c0868069083a 0x322446d81d10892 0x1c340bb8a0d0af6 0x3ac0b589a709f6) (w 0x5c4cd88bb00b6 0x226401e8407006e 0x33ac1f78c8880e7 0xdc4e2816b134e)) (q (w 0x2540ff8352811b 0x58402c884b00c6 0x2ef4549830f12b6 0x322446d84491496) (w 0x269c27d89970346 0x23434d83a102d6 0x101c01b80171336 0x265a01ec073007a)))) (q (q (q (w 0x1ce52580639912 0xf4070816b134e 0x4940ac4037806e 0x91c0228868807b) (w 0x170c411806d15ca 0x1eec3de87bf1006 0xb2c0d9839f17d6 0x5da022c1ef0bc2)) (q (w 0x49409a406d8e22 0x15940a484cc811b 0x47e31f878a8197 0x4964e2812112dd) (w 0x2674446812d129d 0x4b601b8017015a 0x2b44ce818d00c1 0x258a099c037002e))) (q (q (w 0x1564096813314e2 0x22344ce81ad0756 0x5c4cc8547015a 0x94121412d806e) (w 0x243c3b9880915e2 0x7bc5e482390f4a 0x83c34e85a511da 0x1b0c50d85d102ae)) (q (w 0x6dc50588931136 0x226a012c2fd043a 0x1e84099c1571436 0xafc014414f806e) (w 0x289c127881507b2 0x1b0c50d85d10472 0x26bc4da89c315c2 0x7417e8025029e)))))) (q (q (q (q (q (w 0x14f444280370266 0x226a012c12d0286 0x11444b4029950a 0xdc030853d0052) (w 0x96a012c12d004a 0x14f448f80299472 0x1161d58037036e 0x1ecc07381710861)) (q (w 0xac42882250f82 0x183c0e18b8d065e 0x2214449889105fa 0xeac34d801d11c6) (w 0x225c01b81430ab2 0x4b401280450a7a 0x247c0148036829f 0x53c0d681b3036e))) (q (q (w 0x20e20a7c0250756 0x1b6461486790d7a 0x1a942ed8a9113ba 0x185444887b90f76) (w 0x238c07380ef0bfe 0x1840c6882b17d6 0x15641d5869b003a 0x14f402288971112)) (q (w 0x53c012812d006e 0x19140af8c70804b 0x10b42c482e705b6 0xfc413581b110f6) (w 0x67417988870e16 0x940cb81ad0366 0x9601b801d029e 0x21e2022c15701f5)))) (q (q (q (w 0x9400b88af0a7a 0x6040e940258002 0x210a073c58d0c6a 0x32d4607810101a6) (w 0x10ac0508597083a 0x1c5400b801d0d66 0x9401b858d0c6a 0x1c540ab86b081a7)) (q (w 0x116391804481df 0xdc07dc1571a49 0x34c01281b716b6 0x55c69280248203) (w 0x3374080412d806e 0x164a0a7c12d01a6 0x4344dd81410f86 0x87c2078ad911b2))) (q (q (w 0x18644da840710e2 0x1d943dd81370b56 0x1e943d38a73100e 0x16940f788b7019a) (w 0x3ac0d58d250ba2 0x26bc1d5869b112e 0x4b40a78999003a 0xdc00b80d30202)) (q (w 0xbc45340cd804a 0x1f7c02240eb8302 0x74459877f114e 0x187c01b80eb117a) (w 0x22e409680d3004a 0x2b44ce4025819a 0xbc46648024815b 0x33600b8037015a))))) (q (q (q (q (w 0x940668cc91135 0x34e29e80ac819b 0x33401b801712ca 0x2066c0cd110e) (w 0x5c06940eb8a7a 0xda069c001006e 0x2a0a080c0d30266 0x3842c580b90022)) (q (w 0x9a44c0897d0722 0xebc36186ff11ea 0xdc0668101004a 0x336069889b002e) (w 0x8dc3df862918ad 0xe441e7860d17d6 0x1bfc16588f513fa 0x5c25e80ac81a7))) (q (q (w 0x33444b8037019a 0x18f40e68864815b 0x1b4405087830b42 0x176c2f3842b03de) (w 0x742c680dd01de 0x1acc0708715004a 0x33601b80ad0042 0x2842d0819701a5)) (q (w 0x101c2ed82010856 0x742c680dd019a 0x840778ca50e2a 0x33601b8025015a) (w 0x1e0c4398b830531 0x17440f786d10bce 0x25640178ab712da 0x3840778277019a)))) (q (q (q (w 0x1c540128ca50d66 0xbe05680370042 0x215443d81a501a5 0x8042ed85e71942) (w 0x3bc0738897110e 0x742c680dd194a 0x2b401780210e2a 0x96a017c025006e)) (q (w 0xdc00b896301b6 0x1e404840ad81d6 0x139c214407f80fe 0x2f4205cc0b9001e) (w 0x6140fb83bf1916 0x202440a885112ae 0x174c3078b8d0aa2 0x264c4a780270b4a))) (q (q (w 0xdc00e8017132a 0x50c0dc83a10d36 0x2b401b80610a7a 0x5c1fa8001005e) (w 0x2b600b8434804f 0x1b3c00b85fd006e 0x4013853d005e 0xa4013c01707ea)) (q (w 0x2e41d74029806e 0xdc0ab80250102 0x137c16780d08173 0x2b8c05c801110aa) (w 0xe8430785d310f6 0x9c0008029043a 0x2e60178037004a 0x87405c80971109))))))) (q (q (q (q (q (q (w 0x59401b80610052 0x9c000802f004a 0x221c53888848053 0xbc01b821d0fbe) (w 0xa466e8029004e 0x9e0138897005e 0x744b3877f12a5 0x1863bf88848053)) (q (w 0x25e01b80fb004d 0x179c2d0812910dd 0x1c8c30781ef0bc2 0x1f7c00e8967039a) (w 0x940138097005e 0x1c8c0bb40b9806e 0x72c48340cd839a 0x20243c4863d10ca))) (q (q (w 0x176c06681ef04ea 0x25c01780b90052 0x337401b8025004e 0x221a014c02f012e) (w 0x1844434045808a 0xbc10e80450fbe 0xa60148027006e 0xbc01483a10615)) (q (w 0x46a014c027006e 0x23640708873021a 0x1c243fa825101ae 0x175c329875f112e) (w 0x26640db83a101f6 0x5c0138029135e 0xbc0128037003a 0x2a543f9800e802f)))) (q (q (q (w 0x16423840258766 0x349c01b402788fe 0xc644d94017802e 0xbe02f88bc8053) (w 0x16da01bc0b712c5 0xd4a022c5b5009e 0xdc4ce404f836a 0x17e3888162806f)) (q (w 0x29a415e86490089 0xf2024c67f0092 0x23c18e403d82a6 0x253a030c0170d2e) (w 0x4c4c9408f8026 0x2de009899c812f 0x258a05cc013119d 0x4c4c840cd8026))) (q (q (w 0x35e009899481a7 0x18206dc01312e5 0x6fa041c3a90106 0x1e8a06ec0170d2e) (w 0x2642073ca550e42 0x3be0098037806e 0x121a07dc07b0051 0x5d42888b0b00fe)) (q (w 0x1fcc46389790142 0x2454361897b0e06 0x191c2a0800101f6 0x4c4cc40fb802e) (w 0x5c2a080f08203 0x40400981de8253 0x3ec2a08001122a 0x150400b40fb802e))))) (q (q (q (q (w 0x2d657180b4825b 0x3ee00b853f01f5 0x29140cb80c51331 0x411480250e06) (w 0x3ec00181090a82 0xd1400b81290052 0xda012c0170252 0x5c07880298882)) (q (w 0x5cc3cb8216818b 0x165c05183b31496 0x1c0c11482910142 0x11044bd8a450fe6) (w 0x101c00b801308be 0x942d9812d018a 0x5c03d8344804b 0x96012812d1352))) (q (q (w 0x1b82062c013115d 0x1ea404140f18aae 0x20e41b89dd107e 0x3ee0098d4d1321) (w 0x3a084c0cd0172 0x1b8c4f280c70646 0x177c41941299496 0x73445785470756)) (q (w 0x5c069801300da 0x23a099c12d004a 0x34c323813300be 0xc209bc017025a) (w 0x34c066813700f6 0x18209bc017025a 0x22bc2a383ab0c1e 0x34c0128013020a)))) (q (q (q (w 0x23c3238017025a 0x20dc3d489dd0266 0x1a5c2ec86ad107e 0xc2099c0170d3e) (w 0x4dc04b81330026 0x2f7a099c017019a 0x38429185ef0886 0x183c40180170d2e)) (q (w 0x9c2b6810e826f 0x5c29f8132821f 0x20c024831c8267 0xe8434b80d901ba) (w 0x2a4441f87a90f82 0x20dc4ee80a9106a 0x12600b85d9080e 0x32054c1c10251))) (q (q (w 0x14fc00b40dd87ae 0x148c2ef83c48253 0x9409983a1002e 0x28c4cb414f81c2) (w 0x5c0a781011496 0x4b400080e10252 0x170413f886a829f 0x1a5c30785df08ee)) (q (w 0x5d403d83a1002e 0x53c099802502a7 0x4b4069807b1332 0x1220abc129002e) (w 0x16a42ec86ad1066 0x265c4cc8157012e 0xe8434b80b90af6 0x1ec0a780250266)))))) (q (q (q (q (q (w 0x4a400b812d01a6 0x9c22480a28093 0x13ec32689970032 0x11200cc07b012a) (w 0x1ddc18e80458cfe 0xa6c1ed87a91522 0x20d404185550ab6 0xec1378853107e)) (q (w 0x25c2d485d90d5a 0x23c00c899902ae 0x1a5c03d804900ae 0x53c01283a10d9e) (w 0x4a406980db01ae 0x4cc0d58017025a 0x640a989988077 0x233c0d08257011e))) (q (q (w 0x5c1d08697016a 0x112024c07b0d9e 0x364548831d0c92 0x20c15e83db0f52) (w 0x299441f8837106a 0x16a42ec86ad10a6 0x644cc8049012e 0x233c0d08257011e)) (q (w 0x1b3c34b807b016a 0x31400b80d70742 0x4a40a780d30076 0x9400b812d0266) (w 0x3744168800e8033 0x1c342bd84c90802 0x1ec0e4886a8077 0x261c11d404589f6)))) (q (q (q (w 0x1aac01d81090026 0x9400b80b90b1a 0x12600b81010032 0x19dc2d480dd1575) (w 0xe840d081ef0476 0x40434b80130062 0x640128049002e 0x7345ad88ae8093)) (q (w 0x4c66e80cd00da 0x12400b8019004a 0x5c29f80170072 0x96009888c8033) (w 0x242024c019002e 0x1fc48e8bab089a 0x29e40e84057812a 0x193400781770316))) (q (q (w 0x56c13383eb00ae 0x20e04a8a350e1a 0x12400b80030132 0x193408740038032) (w 0x223c27d8441132e 0x2540248525002e 0x12429d80190006 0x4dc06c4003802e)) (q (w 0x29ec30786ad106e 0x1a8434b805f110e 0x641c08003112e 0x36202fc049002e) (w 0xe8430785ef01c2 0x641c08003112e 0x1a8434b86ad106e 0x18204cc0170092))))) (q (q (q (q (w 0x277430785ef01c2 0x221c08288790756 0x20dc44b83810132 0x3064356883f0f52) (w 0x1a8434b800300be 0x17e00c80170092 0x221c43c81cd00d9 0x29ec07680990756)) (q (w 0xe0400188970d42 0x17c4428049002e 0x14ec00c888f0032 0xa02001c0170092) (w 0x15fc329405f8032 0x1ab444388370fae 0xc34b85e30476 0x17c44683810d42))) (q (q (w 0x18600c888f002e 0xe040308241112d 0x6402f888d0d42 0x12429d80170006) (w 0x44c3fc4003802e 0xcdc0a183df04aa 0x2ca00bc83f0f82 0x47403840198026)) (q (w 0x21e422888a5013a 0x19c01180b50902 0x5c18d8be110f6 0x1f0434988930596) (w 0x20fc3d9890f0f12 0x223410786a30442 0x8244a040238026 0x1e52024c339067a)))) (q (q (q (w 0x1e3402483e307ca 0x12619b81430916 0x17e28385550195 0x18618680f70661) (w 0x182033c07b1331 0x163c05440618006 0xc05c80c501a6 0xc388814c80e3)) (q (w 0x276001845a8133 0x2e5a051c0030d5d 0x1f404840a993b6 0xc196407d80ee) (w 0x32e00183308167 0xcca06cc00306b9 0xc19a40dd8006 0x416001858e81db))) (q (q (w 0xc9a07bc00301ed 0xc07f410f8006 0x44e001832881ff 0xc2208ec00303f1) (w 0xc19541298006 0x4ce00183ca825b 0x15c209bc0030a2d 0xc1c5414d8006)) (q (w 0x54e00185ae829f 0x5b20abc0030515 0xc0bc415b8006 0x57e00183f282bb) (w 0x152a0b1c0030455 0xc11941658006 0x1e001800682d7 0x128a002c0030009)))))))) (q (q (q (q (q (q (q (w 0xc395416d8006 0x5e6001873e82e7 0x1c020bdc0030eb1 0xc12441818006) (w 0x636001824c830b 0x97a0ccc00304b9 0xc1e6419d8006 0x6860018820833f)) (q (w 0x1ff20d1c003104d 0xc41d41a58006 0x6ce00187da8363 0xd820dac0030ec1) (w 0xc02041bf8006 0x706001838c8083 0x2ba0e1c0030405 0xc0bf40af8006))) (q (q (w 0x66e001819a82ff 0x6ba005c0030015 0xc0a841af8006 0x3d600180f482a3) (w 0x8520e2c0030431 0xc01a41c98006 0x24e0018092806b 0x2ea095c0030255)) (q (w 0xc10d40bb8006 0x3e600180f88397 0x2712001c003044d 0xdb44cd41d38c6a) (w 0x7de06989a683df 0x734102808d085d 0x25ba046c7110382 0x2a2c0f440cd819a)))) (q (q (q (w 0x68c0b6809083d3 0x3dc07f809082db 0x3fc0cd80ca83f3 0x3dc09181b283ff) (w 0x6bc09581ff0122 0x66c07641238252 0x3b60d1809101fe 0x754314865503c9)) (q (w 0x3fe03c817501ca 0x4ae1d6839b0f29 0x66e44d84411131 0x1b9c03c865d03c9) (w 0x2540ad818d01da 0x1fa0acc1590d8e 0x5640c881e50342 0x156443c4159812a))) (q (q (w 0x25bc22089708347 0x54e0a981ec8367 0x8320f2c71b1389 0x36cc02b420183f2) (w 0x163401481e480af 0x5bc09c40298a4a 0x2403c8d5d03a2 0x33ac5278cd30cd2)) (q (w 0x13ec04a83ef0402 0x1c640c681790322 0x6ec0ac400982fe 0x1c640b9818d0402) (w 0x37414681ec8273 0x376082817d01f2 0x35740e8809f1b09 0x8046758a4f0082))))) (q (q (q (q (w 0x5cc0bc84fb07de 0x32a04fc719031a 0x4840e940f982a6 0xa62c680290366) (w 0x1c1a981e902d9 0x1e0df8129003a 0x4763a087750239 0x37606e868f0145)) (q (w 0x37208ec02b0239 0x9a06ec1c1039a 0x2ec07640278892 0x4863e9814a8177) (w 0x66c0a9c0251131 0xe44522803882b3 0x2dc04780b91842 0x6d20b7c53f02db))) (q (q (w 0x14fc05b80390af6 0x124c41f87c102de 0x5642ea85b303e6 0x5cc067899a82e7) (w 0x269c0048138819f 0x14f40ac40098a7a 0x6540e84139819e 0x210c0dd824b03c2)) (q (w 0x614096810f00f2 0x8040018177026e 0x269c52282510e06 0x56420380090272) (w 0x260b989c5019e 0x402067c54102a5 0x31c22180df077e 0x41405185231496)))) (q (q (q (w 0x12940158446825b 0x183c1df8cd70386 0x15ec3e489970202 0x1ffc13d80b91806) (w 0x6ac59089c702d2 0x1ec09680c50956 0x35c34c85a5080e 0x20dc401883f0f82)) (q (w 0x54c00485d50926 0x34c04785b303e6 0x7e428e40b9819e 0x40c1ef8260819f) (w 0x270459e88db0c1e 0x33c64284671482 0x6e404e88bb074a 0x266c03d850d03ee))) (q (q (w 0xe541ec840e8207 0x77425a80be825b 0x1a40c58a570cd6 0x13ec04a81d10102) (w 0x54c081800880d3 0x20605c895b0d4e 0x2e61d281b91535 0x110c06f83bf112d)) (q (w 0x292c000800f0a46 0x24082853b13c6 0x1cc424988371006 0x2fe04085d50b66) (w 0x40e1ef826f10f1 0x1af42ad88930191 0x335c4a684230056 0x9cc44b860f0066)))))) (q (q (q (q (q (w 0x21e42bd83a5132e 0x200c34c810310f6 0x20d4548883713ba 0x14ec00085d50926) (w 0x2043988009017e 0x20429f88850b66 0x27043078260817f 0x1cdc2af852a8207)) (q (w 0x2fc44c41398a0a 0x9444ba899682b3 0x36cc08280911496 0x112402c416999c6) (w 0x2540bb80691912 0x40c38684fb132e 0x101c46d803f07be 0x1b3c0b488bb074a))) (q (q (w 0x31642aa8288807f 0x2a4433d84c309ba 0x1ee43dd80d112fe 0xe942d281e3059e) (w 0x45a034c60f0ba6 0x2704034887509fa 0xfc02d857b132e 0x2407581691176)) (q (w 0x4444dc85b30e62 0x20405f895b02b2 0xfe22080248013 0x1a6048815f108d) (w 0x6bc09483ff009d 0x1a60fc8068809f 0x5840a881e70299 0x7641ab835300aa)))) (q (q (q (w 0x4a40ff816b00d2 0x24027c04f035e 0x2620385b3195a 0x338c03f82710121) (w 0x4146d989e31496 0x2244041887902ea 0x1104004853b0002 0x1f04394885480d3)) (q (w 0x1ab4221883f04fa 0x20c44b8a7b04e6 0xe9434a853b0002 0x5d4220889b00d2) (w 0x4c4c380091122 0x9c41d74069804a 0x292c080808180fe 0x41402b8db313c6))) (q (q (w 0x77c041405782ea 0x47426140bf8026 0xe9446f82bd0cf6 0x6ac590812d0c1e) (w 0x5b2081c9dd1006 0x1f0408180b7048a 0x177c356883f106e 0x15c06280bf0202)) (q (w 0x1a44c3854101a6 0x25c06b8013129e 0x20202bc6950012 0x4146d989e31496) (w 0x1a429f80568103 0x266a034c89900af 0x33a04bc057013a 0x2e205fc50d190a))))) (q (q (q (q (w 0x266a05cc3df045e 0x266a05fc057017e 0x271402b80bf00ea 0x161c02840bf80ae) (w 0x22ec34c80b911b6 0x14403d81f680a3 0x266c0348097017e 0x2402b89b112b6)) (q (w 0x14429e806880a3 0x28d4093808280a3 0x1444d380091362 0xe94253406980ae) (w 0x21d44e282cf0c1e 0x31c26a84fd1086 0x47c53784850c52 0x754234807901ca))) (q (q (w 0x94445d805b03f2 0x244d881750102 0x1a44e08051134e 0x32b4027405180ae) (w 0x79c02a81f880af 0x6c0a880b30196 0x15c0eb835706a6 0x1440d78129080e)) (q (w 0x24402a81e68037 0x6bc09480610166 0x10040a88123165e 0x75c1ab835302c2) (w 0x6bc00d89b100ab 0x24c00480510252 0xcc1448cd68013 0x11ca00dc60f077e)))) (q (q (q (w 0x3b40e28079006a 0x1c3c0bf80950392 0x14ec018405182aa 0x4d202bc0090026) (w 0x3b40e28079006a 0x1c3c0aa80950392 0x6dc02b896f02fe 0x150401240358012)) (q (w 0x30b43d540578a76 0x16e00f89c50a1a 0xf403c841f0275 0x26c405780cf19ae) (w 0x244b7817f195a 0x271430786990a1a 0xc4c0fc403d803e 0x28dc2328c790a3a))) (q (q (w 0xdf2030c50d02ea 0x154c61486170446 0x213446d81191916 0x290463e87f7101a) (w 0x33c2d2805b100e 0x1844d88085007a 0x1a6430781ad0ab2 0x7c04e89c51176)) (q (w 0x16f444c89b90a1a 0xd402b889912b6 0x1fc4c7401f8286 0x15dc2b6800f0342) (w 0x244b28997012a 0x2400f81b700a2 0x32242bb8026806b 0x1ec4cb809509f6))))))) (q (q (q (q (q (q (w 0x27044d38c45002a 0x7c004803512de 0x277430b81c2802b 0x246e58962804f) (w 0x23400040358026 0x7c000403d82fe 0xa6014803680a3 0x32462c862b0c9d)) (q (w 0xac01385550ab6 0x169405e8cd71916 0x20dc401860f0d26 0x20f441188351522) (w 0x3fa01bc5df0926 0x24403f846918da 0x15e0ba80410342 0x20f441180371326))) (q (q (w 0x35c06285df0926 0xde0bf8013011e 0x156c04584dd0951 0x156c013405b8c2a) (w 0x1694401801b1916 0x159c25d852a80c3 0x156c28d80c90a0a 0xf941a140698886)) (q (w 0x1a401384190426 0x2a443d98737103a 0xac03088151026 0x200c30783bf19ae) (w 0x2aa013c05f13ba 0x11a408f80651226 0x1fc048805f83aa 0x22440ba80410342)))) (q (q (q (w 0x1866678893004e 0xb1c2398b790ca1 0x225435d879304f2 0x201c095884d129a) (w 0x156c00d848b0f1a 0x177c34987110aaa 0x31a03fc0330c1e 0x127c28d89751976)) (q (w 0x2061df801b0886 0x25d422189df0a35 0x2954314849f00b6 0x213430b8c2901ce) (w 0xcc0408807100a 0x2c242a2884e8107 0x141c35e81490aca 0x68404180908117))) (q (q (w 0x1fc020c08b0082 0x1a4c38885a51916 0x26442a88930bbe 0x15c448407f82fe) (w 0x184406881f00fe 0x1b42d38bf30262 0x1c44009814310f2 0x26401b85df0d26)) (q (w 0x372401b853f02fe 0xf40288029006e 0x5400f8009006a 0x2252014c013130e) (w 0x155403440358736 0x26e4020881f0fca 0x1ec4cd860f0d32 0x59a01bc81f101a))))) (q (q (q (q (w 0xeb40448735028a 0x22a01eca550916 0xd401e40418aaa 0x20143b7884d00b6) (w 0xdc1df8809100e 0x10c30786991372 0x266c40680330082 0x111400d403780f6)) (q (w 0x295200dc699077e 0x21c016805b03ea 0xeb41638282805b 0xb4222802b14aa) (w 0x201c402884d006a 0x21c035801b1012 0x20340198c8b006e 0x26e40a185a5004e))) (q (q (w 0x21d40d4860f0d32 0x169c66789870132 0x7e4070895b0e22 0x10444c864704a2) (w 0x1b4503807b1336 0x25bc0bf808d1176 0x2400f89a7024a 0x17a00dc0150052)) (q (w 0x6a013c07902ea 0x7e401389b1010a 0x1ec2d382510262 0x26438880150c8e) (w 0x25bc0bf801f134e 0x1cb2004c0290012 0x4a402a40158a12 0x69405d401b835e)))) (q (q (q (w 0x6bc00d8cad009e 0x54a004c0930012 0x2c200dc00104a6 0x225a00fc00907be) (w 0x3e2013c01b1a4e 0x28c67181fb0d1e 0xa600487d7020a 0xe9445289c7027d)) (q (w 0xf5c0c7402d8012 0x2a419c80338c52 0x169c4488ccf041e 0x21e4016888704ce) (w 0x66c38688850052 0x20fc3d987c1106a 0x1a8434a85e30d5a 0x349c44c807b111a))) (q (q (w 0x22d409740378012 0x1144007835b0892 0x16d42bd856d040e 0x6842cb85a50296) (w 0x340c788910c52 0xdc094805305a2 0x1a5435688351522 0x2264350819b0bc6)) (q (w 0x13ec3868d27111a 0x24013889700f6 0x2201bc039004f 0x9c075803982ca) (w 0xf413689a6807b 0x125c0904037806e 0x3e201ec0090bc6 0x24094810519c2)))))) (q (q (q (q (q (w 0x1460758164809f 0x62407c8d0f165d 0x6940b1800503f2 0x349c4b780d9029e) (w 0x160048129036e 0x21f41648045119d 0x1a5405b83a510a6 0x266c0ef88af0bc6)) (q (w 0x2403d8987076a 0x5dc0cb853f008b 0x14e69380290e1a 0x60c40b81470e8d) (w 0x23ac59f85270c5e 0x1ec44088771180e 0x26c42eb8c390f5e 0xadc15f82b907d6))) (q (q (w 0x241ef81111372 0x181c0fc815680ab 0xbec4d8800d0bd2 0x1ee44ed81db1872) (w 0x7441ef80550816 0x5dc0cb84fb11b6 0x27c4e283a50e1a 0x2469388bb080e)) (q (w 0x1542bd899680ab 0x65c022805312b6 0x5dc4c381fb0052 0x1ec013870d1a4e) (w 0xa60048407006e 0x114411f8b650901 0x1ee460381410816 0x276c40188110eca)))) (q (q (q (w 0x1dc29487af0f62 0x23640e883df1906 0x83c2d28111080e 0x962022c009032e) (w 0x20b4439805380de 0x2b6402240558012 0x8434c83a500aa 0x28445c8a45032e)) (q (w 0x43c4d781770ba2 0x29c070810503f2 0x7465987091a4a 0x26c29f89c104a2) (w 0x101c014895900ce 0xa601b807b004e 0x30e2022cd2700e5 0x1d744ed80a90066))) (q (q (w 0x83c02280e10236 0x73c4d888750bae 0x281c4b7811104ce 0x5dc4c3853f12b6) (w 0x6dc018870d1a4e 0x1ec2c680270052 0x31a014c009006e 0x4140518a4b01be)) (q (w 0xd6c0748b4a8067 0xf41038211047a 0x343a38993102e 0x2b2c3e087671522) (w 0xf5c1f083db057e 0x9bc429883f106a 0x36c00581290d5a 0x242f183370c4a))))) (q (q (q (q (w 0xfac1fc8186807b 0x74401e85a9001a 0x101c25588af119e 0x9c29f8695016e) (w 0x1c340bb818100f6 0xdc014803b0066 0xf60d88072801b 0x4f2022c44900c5)) (q (w 0x44c64486f3030e 0x265c1fc8161021e 0x11459481071692 0x3401e81f900ee) (w 0x5dc019803b03a2 0xa40d881290e1a 0x19a006c407006e 0x6c4013800d0a26))) (q (q (w 0xc2006c0370052 0xa400680050a7e 0x1601b802700f6 0x3659781f901f1) (w 0x3f2013c14f034a 0x17444d88790346 0x191c04e807501e6 0x69c00f40298012)) (q (w 0x243c20c81708063 0x1ecc4ee80f10826 0x20a440f84990f82 0xb2c26f858501a2) (w 0xeba019c009041e 0x3c2c48b8f08c6 0xde08289e31496 0x224c42a80110065)))) (q (q (q (w 0x1fb40f881eb0bc2 0x2416586990c1e 0x21e42ac82b28023 0x18b4008803700ba) (w 0x183c40786290c56 0x21ec2d2820f0bc2 0x4600482cb0062 0x1bdc131813311e9)) (q (w 0x1a0a019c6ff0d86 0x67c02e80330c52 0x169443d80111136 0x74448820f0062) (w 0x191c04d88990bc2 0x24000888d0596 0x640148143110a 0x17840044011800a))) (q (q (w 0xc615080c08053 0x66444c40339ace 0x15641d28ba4806f 0x13c003887907ae) (w 0x226c4478899037e 0x2c1658407006e 0x1400880190012 0x12b45858058800f)) (q (w 0x25ec10086c3026e 0x135401140118e06 0x183c1df8bf90886 0x20f44018823110a) (w 0x4444d8221106e 0x16cc0fe869f0052 0x6600486ab0c8e 0x183c0828b190179))))))))) (q (q (q (q (q (q (w 0x226c34a83370396 0x16cc0fe80110032 0x1aac20380050c8e 0x35200cc009000e) (w 0xe9433d840d03d6 0x359c43d80b510f2 0x183c32c801712ae 0x94411896b110a)) (q (w 0x20dc41e87c113ba 0xa44c18221107e 0xfc34a889b0596 0xcc32c40178012) (w 0x1f0441182350c1e 0x20fc41e8231072a 0x94350822110a6 0x226c34a80170016))) (q (q (w 0x141658029007e 0x2400c80070026 0x43c652819a802f 0x226c3818a451302) (w 0x200c2aa80808033 0x1ee43dd82b31522 0x5dc442802d032e 0x7e438481b110f2)) (q (w 0x226434c860f020a 0x223400c889304a2 0x191c003801700f6 0x2262003c009000a) (w 0x1e00b8007043a 0x6000800900a2 0x14fc00bca45016d 0xbc0d588530722)))) (q (q (q (w 0x20fc3e0816f016a 0x1ec4c386950926 0x11a403e80648033 0x744098822d014a) (w 0x5dc125819d03fa 0x804361801101ee 0x94438188430006 0x2403d858d03a6)) (q (w 0x101c01486470032 0x2912001c0090596 0x8465286b3021e 0x8da001c6470006) (w 0x4cc0ad81fd0c82 0x2dc00b87030022 0xc323853f0012 0x460008005000e))) (q (q (w 0x1c0c522810f02b9 0x442c681d304a2 0x1c00080030c8e 0x6fc6524011800a) (w 0x1400180110042 0x1c2001c001000e 0x1416583b50186 0xcec29f80090b1a)) (q (w 0x14110883f0f82 0x359c06440118012 0x130c33d88230056 0x15542ad87bb0f7e) (w 0x22ec1d28a6d0676 0x26e4128860f020a 0x191c4c38011002f 0xc00382cb0052))))) (q (q (q (q (w 0x24000807b000a 0x12c08288ae8023 0x1ec32381ef022a 0x215a00cc0090d56) (w 0x7c037889d15b2 0x7445988a704b2 0x12c4a9401f8012 0xc2010c0090286)) (q (w 0x19646b3826103d6 0x134307804b0cf6 0x1efc41180210222 0x7c1d2833b0f76) (w 0x5dc0708105032e 0x646b98709022a 0x191c0a18011003a 0x400382cb0052))) (q (q (w 0x4600480050006 0x110c23680bd1325 0x148c1d7868b001e 0x41405189e31496) (w 0x19cc655401980f6 0x12ac19d88530f76 0x1a4c3078019115e 0xb2c20380291336)) (q (w 0x2e004800b00f6 0x191c005853f002d 0x400382cb0052 0x2400880050006) (w 0x600080110362 0xe004816503ed 0x1e00480dd110d 0x1240f583ad054d)))) (q (q (q (w 0x21546b3865709ba 0x73c66780411716 0x1b438885a717e6 0x191c0038879110e) (w 0x110444d860f1126 0x20fc3d988370b1a 0x6c356883d1046 0xa4009888d0d42)) (q (w 0x444c8695000a 0x71c00640078012 0x1b40bd814f034a 0x44428129110e) (w 0x4c00d80070012 0x3ac00140079132 0x14fc0774003800e 0xc2c680070002))) (q (q (w 0x7ac07184048017 0x18f408d819318aa 0x42c0e7886b059a 0xa4009810900da) (w 0x35c2c68007000a 0x406680dd018a 0x277401a80090006 0x20fc41b87670f12)) (q (w 0x183c35180c50442 0x14066808f01ba 0x1a4c0a180030002 0x1c29f80090016) (w 0x3ec06c80268017 0x2c0948001019a 0x24001858d0026 0x1cba005c0070a7e)))))) (q (q (q (w 0x7ac18281bd002a 0x2bc431e819318aa 0x261c3ae876313b6 0x694166811b12b6) (w 0x7e443a810d0086 0x9440e78a0701c2 0x26e42c6802900da 0x266c06e88bb1312)) (q (w 0xc000896f00f6 0x2c0028647000e 0x3d444340038012 0x11a003c0030002) (w 0xc00089630072 0x1e00180ad000e 0x2e00380010e79 0x191c416805310c9))) (q (q (w 0x259c00380050052 0x240008003003a 0x146c09c8812801b 0x2ca42288c070b2e) (w 0x744b386a50052 0x1c08880a70142 0x65c070800d00fa 0x2524443870902ee)) (q (w 0xc08a80f70362 0x14323800b0002 0x25d465d40018012 0x7e40008449001e) (w 0x2c38480a7022a 0x3d400180050c8e 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h50 h64 h76 h100 h106 h110 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,Z926,(R u127 Z1598 127),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z186 100),(R Z3922 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1083 21),(R (R u100 Z1866 100) u108 108),(R u57 Z2928 57)⟩,⟨⟨(R Z506 u76 76),Z4004,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u57 Z1245 57),Z2057,(R u127 Z3292 127)⟩,⟨⟨Z746,Z4093,Z746,Z746⟩,(R u21 Z1456 21),(R u127 Z2424 127),Z3508⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z1644,Z2795⟩,⟨⟨Z318,Z3942,Z318,Z318⟩,(R u21 Z1144 21),(R u37 Z1906 37),(R u57 Z3002 57)⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,Z1313,(R (R (R u106 Z2168 106) u110 110) u122 122),Z3308⟩,⟨⟨Z783,Z4135,Z783,Z783⟩,Z1513,(R (R Z2487 u108 108) u110 110),Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1011 u28 28),(R u101 (R u65 Z1704 65) 101),(R u127 Z2850 127)⟩,⟨⟨Z403,Z3962,Z403,Z403⟩,Z1195,(R u37 Z1971 37),(R u57 Z3124 57)⟩,⟨⟨(R Z586 u28 28),Z4045,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1366 u28 28),(R u44 Z2242 44),Z3338⟩,⟨⟨Z807,Z4162,Z807,Z807⟩,Z1539,Z2630,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3901,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,(R u100 Z1797 100),Z2906⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,Z1219,(R Z2033 u36 36),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z669 u69 69),Z4066,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1424,Z2386,Z3434⟩,⟨(R u85 (R u65 Z868 65) 85),Z1561,(R u50 Z2660 50),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,Z1614,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z261,(R Z3926 u76 76),Z261,Z261⟩,(R u85 Z1106 85),(R u37 Z1873 37),(R u121 Z2941 121)⟩,⟨⟨Z517,Z4008,Z517,Z517⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u127 Z3296 127)⟩,⟨⟨Z757,Z4097,Z757,Z757⟩,(R u85 Z1487 85),(R u127 Z2428 127),Z3515⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,Z979,Z1655,Z2806⟩,⟨⟨Z335,Z3946,Z335,Z335⟩,(R u85 Z1159 85),Z1931,(R u57 Z3015 57)⟩,⟨⟨Z557,Z4029,Z557,Z557⟩,Z1328,(R u44 Z2179 44),Z3317⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,Z1518,(R u50 Z2562 50),Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1019,(R u106 (R u100 Z1749 100) 106),Z2863⟩,⟨⟨(R u1 Z408 1),Z3966,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1199,(R u101 Z1988 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z622,Z4050,Z622,Z622⟩,Z1370,(R u101 Z2316 101),Z3351⟩,⟨Z817,Z1543,(R Z2642 u123 123),Z3635⟩⟩,⟨⟨⟨Z149,Z3905,Z149,Z149⟩,(R u85 Z1062 85),(R u100 Z1801 100),Z2910⟩,⟨⟨Z470,Z3986,Z470,Z470⟩,Z1223,Z2045,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z694,Z4073,Z694,Z694⟩,Z1431,(R Z2408 u63 63),Z3447⟩,⟨Z894,Z1580,(R u100 Z2679 100),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R Z1630 u64 64),(R u50 Z2765 50)⟩,⟨⟨Z284,(R Z3933 u76 76),Z284,Z284⟩,(R u85 Z1111 85),(R u101 Z1891 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z522,Z4012,Z522,Z522⟩,(R u121 Z1277 121),(R u121 (R u106 Z2100 106) 121),(R u127 Z3300 127)⟩,⟨⟨Z773,Z4124,Z773,Z773⟩,Z1500,(R u44 Z2448 44),Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3841,(R u65 Z63 65),(R u65 Z63 65)⟩,Z983,Z1659,(R Z2832 u63 63)⟩,⟨⟨Z376,Z3952,Z376,Z376⟩,(R u85 Z1170 85),(R u101 Z1937 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z561 u76 76),Z4034,(R Z561 u76 76),(R Z561 u76 76)⟩,(R Z1338 u122 122),(R (R Z2217 u108 108) u123 123),Z3322⟩,⟨⟨Z792,Z4151,Z792,Z792⟩,Z1527,(R u50 Z2567 50),Z3578⟩⟩,⟨⟨⟨Z113,Z3879,Z113,Z113⟩,Z1030,Z1765,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3972,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1204,(R u101 Z2000 101),Z3167⟩,⟨⟨Z645,Z4056,Z645,Z645⟩,Z1384,(R Z2325 u110 110),Z3375⟩,⟨(R Z824 u76 76),Z1547,Z2647,Z3651⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3913,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1068 85),Z1817,(R u57 Z2918 57)⟩,⟨⟨(R Z481 u42 42),Z3990,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1228,(R u100 Z2049 100),(R u127 Z3247 127)⟩,⟨⟨Z708,Z4077,Z708,Z708⟩,(R Z1441 u76 76),Z2413,Z3465⟩,⟨(R u50 Z899 50),(R u127 Z1586 127),(R u100 Z2683 100),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,Z1635,(R u50 Z2770 50)⟩,⟨⟨Z292,(R Z3937 u76 76),Z292,Z292⟩,(R u21 Z1130 21),(R u101 Z1898 101),(R u57 (R u50 Z2951 50) 57)⟩,⟨⟨Z529,Z4018,Z529,Z529⟩,(R Z1309 u28 28),(R u106 Z2152 106),Z3304⟩,⟨⟨Z778,Z4129,Z778,Z778⟩,Z1507,(R (R Z2483 u108 108) u110 110),Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,(R u37 (R u1 Z1678 1) 37),(R u127 Z2840 127)⟩,⟨⟨Z395,Z3957,Z395,Z395⟩,Z1187,Z1958,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z576,Z4040,Z576,Z576⟩,(R Z1362 u28 28),(R Z2222 u123 123),Z3331⟩,⟨⟨Z796,Z4156,Z796,Z796⟩,Z1533,Z2618,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3897,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z1785,Z2886⟩,⟨⟨(R u65 Z447 65),Z3977,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1215,Z2021,(R Z3181 u64 64)⟩,⟨⟨Z651,Z4061,Z651,Z651⟩,(R Z1392 u123 123),Z2345,Z3408⟩,⟨(R u21 (R u1 Z842 1) 21),Z1554,Z2652,Z3668⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z3918 u76 76),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1076,(R u100 Z1850 100),(R u57 Z2923 57)⟩,⟨⟨Z502,Z3998,Z502,Z502⟩,Z1232,Z2053,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R Z720 u110 110),Z4086,(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1446 u76 76),Z2417,Z3495⟩,⟨Z904,(R u127 Z1592 127),(R u100 Z2693 100),Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z932 u114 114),(R u127 Z1599 127),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z188 u76 76),(R Z3923 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1102,(R (R u100 Z1868 100) u108 108),(R u57 Z2929 57)⟩,⟨⟨Z512,Z4005,Z512,Z512⟩,(R u57 Z1248 57),Z2061,(R u127 Z3293 127)⟩,⟨⟨Z747,Z4094,Z747,Z747⟩,(R u21 Z1462 21),(R u127 Z2425 127),Z3509⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z1646,Z2799⟩,⟨⟨Z331,Z3943,Z331,Z331⟩,(R u85 Z1156 85),(R u37 Z1907 37),(R u57 Z3003 57)⟩,⟨⟨Z554,Z4025,Z554,Z554⟩,(R Z1314 u28 28),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3309⟩,⟨⟨Z784,Z4136,Z784,Z784⟩,Z1515,Z2488,Z3566⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R Z1013 u28 28),Z1712,(R u127 Z2852 127)⟩,⟨⟨Z404,Z3963,Z404,Z404⟩,Z1196,(R u101 Z1985 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,Z1367,Z2276,Z3339⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,Z1540,Z2636,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3902,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1798 100),Z2907⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,Z1220,(R u100 Z2042 100),(R Z3206 u122 122)⟩,⟨⟨(R Z670 u69 69),Z4069,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1425,Z2391,Z3436⟩,⟨(R u85 (R u65 Z873 65) 85),Z1565,(R u50 Z2662 50),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R Z1627 u28 28),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z262,(R Z3927 u76 76),Z262,Z262⟩,(R u85 Z1107 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121)⟩,⟨⟨Z518,Z4009,Z518,Z518⟩,(R u121 Z1268 121),(R u57 Z2083 57),(R u127 Z3297 127)⟩,⟨⟨Z763,Z4098,Z763,Z763⟩,(R u85 Z1490 85),Z2430,Z3517⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z980,Z1656,Z2812⟩,⟨⟨(R Z350 u69 69),Z3947,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1166 85),(R u101 Z1932 101),Z3052⟩,⟨⟨Z558,Z4030,Z558,Z558⟩,Z1331,Z2196,Z3318⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,Z1519,(R u50 Z2563 50),Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,(R u100 Z1751 100),Z2869⟩,⟨⟨Z429,Z3967,Z429,Z429⟩,Z1200,(R u101 Z1995 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z631,Z4051,Z631,Z631⟩,Z1372,(R u101 Z2317 101),Z3353⟩,⟨Z818,Z1544,(R Z2644 u123 123),Z3639⟩⟩,⟨⟨⟨Z152,Z3908,Z152,Z152⟩,(R u85 Z1064 85),Z1808,Z2911⟩,⟨⟨Z471,Z3987,Z471,Z471⟩,Z1224,Z2046,(R u127 Z3239 127)⟩,⟨⟨Z695,Z4074,Z695,Z695⟩,Z1433,Z2409,Z3454⟩,⟨(R u50 Z896 50),(R u127 Z1583 127),Z2680,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3791,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,(R (R Z1631 u28 28) u64 64),(R u50 Z2766 50)⟩,⟨⟨Z287,(R Z3934 u76 76),Z287,Z287⟩,(R u85 Z1112 85),(R u101 Z1892 101),(R u57 Z2947 57)⟩,⟨⟨Z524,Z4013,Z524,Z524⟩,Z1282,(R u121 Z2102 121),Z3301⟩,⟨⟨Z774,Z4126,Z774,Z774⟩,Z1501,(R Z2459 u64 64),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u37 (R u1 Z1666 1) 37),(R u127 Z2837 127)⟩,⟨⟨Z378,Z3954,Z378,Z378⟩,(R u85 Z1171 85),(R u101 Z1938 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z563 u76 76),Z4035,(R Z563 u76 76),(R Z563 u76 76)⟩,(R Z1339 u122 122),(R (R Z2219 u108 108) u123 123),Z3325⟩,⟨⟨Z793,Z4152,Z793,Z793⟩,Z1529,Z2594,Z3579⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,Z1782,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z441 65),Z3974,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1206,Z2009,Z3178⟩,⟨⟨Z647,Z4058,Z647,Z647⟩,(R Z1389 u123 123),Z2332,Z3395⟩,⟨(R Z829 u76 76),Z1550,(R u50 Z2648 50),Z3661⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3914,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1069 85),(R u100 Z1845 100),(R u57 Z2919 57)⟩,⟨⟨Z491,Z3991,Z491,Z491⟩,Z1229,(R u100 Z2050 100),(R u127 Z3257 127)⟩,⟨⟨Z709,Z4083,Z709,Z709⟩,(R Z1443 u76 76),(R u127 Z2414 127),Z3467⟩,⟨(R u50 Z901 50),(R u127 Z1588 127),(R u100 Z2690 100),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,Z1637,(R u50 Z2771 50)⟩,⟨⟨Z293,(R Z3938 u76 76),Z293,Z293⟩,(R u21 Z1131 21),(R u101 Z1901 101),(R u57 Z2953 57)⟩,⟨⟨Z531,Z4019,Z531,Z531⟩,(R Z1310 u28 28),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3305⟩,⟨⟨Z780,Z4130,Z780,Z780⟩,Z1510,(R (R Z2484 u108 108) u110 110),Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,(R u101 (R u65 Z1692 65) 101),(R u127 Z2841 127)⟩,⟨⟨Z400,Z3958,Z400,Z400⟩,Z1189,(R u37 Z1959 37),Z3105⟩,⟨⟨(R u44 Z578 44),Z4041,(R u44 Z578 44),(R u44 Z578 44)⟩,(R Z1363 u28 28),(R u44 Z2229 44),Z3333⟩,⟨⟨Z797,Z4157,Z797,Z797⟩,Z1536,Z2619,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3898,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R Z1787 u36 36),Z2893⟩,⟨⟨(R u65 Z449 65),Z3978,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1216,Z2025,(R Z3182 u64 64)⟩,⟨⟨Z654,Z4062,Z654,Z654⟩,(R Z1393 u123 123),Z2349,Z3412⟩,⟨(R u21 (R u1 Z847 1) 21),Z1556,Z2654,Z3670⟩⟩,⟨⟨⟨Z179,(R Z3919 u76 76),Z179,Z179⟩,(R u21 Z1077 21),(R u100 Z1854 100),(R u57 Z2924 57)⟩,⟨⟨(R u106 Z503 106),Z3999,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1235,(R u100 Z2054 100),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R Z721 u110 110),Z4089,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1447,(R u127 Z2418 127),Z3500⟩,⟨Z920,(R u127 Z1595 127),(R Z2695 u114 114),Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z934 u114 114),Z1600,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z247,(R Z3924 u76 76),Z247,Z247⟩,(R u85 Z1103 85),(R (R u100 Z1869 100) u108 108),(R u121 Z2939 121)⟩,⟨⟨Z513,Z4006,Z513,Z513⟩,(R u57 Z1251 57),Z2064,(R u127 Z3294 127)⟩,⟨⟨Z751,Z4095,Z751,Z751⟩,(R u85 Z1475 85),Z2426,Z3510⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z1651,(R Z2802 u114 114)⟩,⟨⟨Z332,Z3944,Z332,Z332⟩,(R u85 Z1157 85),(R u37 Z1910 37),(R u57 Z3013 57)⟩,⟨⟨Z555,Z4027,Z555,Z555⟩,Z1317,Z2170,Z3310⟩,⟨⟨Z785,Z4137,Z785,Z785⟩,Z1516,(R u57 (R u50 Z2490 50) 57),Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1014 u28 28),(R u50 Z1731 50),Z2855⟩,⟨⟨Z405,Z3964,Z405,Z405⟩,Z1197,(R u101 Z1986 101),(R u121 Z3137 121)⟩,⟨⟨Z619,Z4047,Z619,Z619⟩,Z1368,Z2299,Z3341⟩,⟨⟨Z812,Z4165,Z812,Z812⟩,Z1541,Z2639,Z3632⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,(R u85 Z1060 85),(R u100 Z1799 100),Z2908⟩,⟨⟨Z462,Z3984,Z462,Z462⟩,Z1221,(R u100 Z2043 100),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z671,Z4070,Z671,Z671⟩,Z1427,Z2395,Z3437⟩,⟨(R u85 (R u65 Z875 65) 85),Z1570,Z2665,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R (R Z1628 u28 28) u64 64),Z2753⟩,⟨⟨(R Z270 u5 5),(R Z3930 u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),(R u101 Z1889 101),(R u121 Z2943 121)⟩,⟨⟨Z519,Z4010,Z519,Z519⟩,(R u121 Z1271 121),(R u121 (R u106 Z2093 106) 121),(R u127 Z3298 127)⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,(R u85 Z1493 85),Z2435,Z3519⟩⟩,⟨⟨⟨Z61,Z3835,Z61,Z61⟩,Z981,Z1657,Z2813⟩,⟨⟨(R Z352 u69 69),Z3948,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1167 85),(R u101 Z1934 101),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R Z559 u76 76),Z4031,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1336 u122 122),Z2209,Z3319⟩,⟨⟨Z790,Z4149,Z790,Z790⟩,Z1520,(R u50 Z2565 50),Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R u106 (R u100 Z1753 100) 106),Z2872⟩,⟨⟨(R u65 Z434 65),Z3968,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1201,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨(R Z642 u5 5),Z4052,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1373,(R u101 Z2320 101),Z3357⟩,⟨Z819,Z1545,(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨Z155,Z3909,Z155,Z155⟩,(R u85 Z1065 85),Z1810,(R u57 Z2914 57)⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,Z1226,Z2047,(R u127 Z3240 127)⟩,⟨⟨Z697,Z4075,Z697,Z697⟩,Z1435,(R u127 Z2411 127),Z3456⟩,⟨Z897,Z1584,(R u100 Z2681 100),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3792,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,(R (R Z1632 u28 28) u64 64),Z2767⟩,⟨⟨Z288,(R Z3935 u76 76),Z288,Z288⟩,Z1128,(R u101 Z1895 101),(R u57 (R u50 Z2948 50) 57)⟩,⟨⟨Z525,Z4014,Z525,Z525⟩,Z1288,(R u121 Z2106 121),Z3302⟩,⟨⟨Z775,Z4127,Z775,Z775⟩,Z1504,Z2470,Z3525⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z988,(R u37 (R u1 Z1672 1) 37),Z2838⟩,⟨⟨Z379,Z3955,Z379,Z379⟩,Z1180,(R u101 Z1941 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u44 Z569 44),Z4036,(R u44 Z569 44),(R u44 Z569 44)⟩,(R Z1340 u122 122),(R (R Z2220 u108 108) u123 123),Z3327⟩,⟨⟨Z794,Z4154,Z794,Z794⟩,Z1530,Z2615,Z3598⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3895 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1033,Z1783,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3975,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,Z2011,(R Z3179 u64 64)⟩,⟨⟨Z648,Z4059,Z648,Z648⟩,(R Z1390 u123 123),Z2339,Z3399⟩,⟨Z830,Z1552,(R u50 Z2649 50),Z3663⟩⟩,⟨⟨⟨Z173,Z3915,Z173,Z173⟩,(R u85 Z1073 85),(R u100 Z1847 100),(R u57 Z2920 57)⟩,⟨⟨(R u106 Z492 106),Z3992,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1230,Z2051,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z718,Z4084,Z718,Z718⟩,(R Z1444 u76 76),Z2415,Z3488⟩,⟨(R u50 Z902 50),(R u127 Z1589 127),Z2691,Z3757⟩⟩⟩,⟨⟨⟨⟨Z35,Z3826,Z35,Z35⟩,Z967,Z1638,Z2793⟩,⟨⟨(R Z296 u69 69),Z3940,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u101 (R Z1904 u69 69) 101),(R u57 (R u50 Z2955 50) 57)⟩,⟨⟨Z532,Z4020,Z532,Z532⟩,(R Z1311 u28 28),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3306⟩,⟨⟨Z781,Z4131,Z781,Z781⟩,Z1511,(R Z2485 u110 110),Z3550⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u101 (R u65 Z1698 65) 101),Z2842⟩,⟨⟨Z401,Z3959,Z401,Z401⟩,Z1191,(R u37 Z1961 37),(R u57 Z3111 57)⟩,⟨⟨(R u44 Z580 44),Z4043,(R u44 Z580 44),(R u44 Z580 44)⟩,(R Z1364 u28 28),(R u44 Z2230 44),Z3335⟩,⟨⟨Z805,Z4158,Z805,Z805⟩,Z1537,Z2623,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R Z1788 u36 36),Z2900⟩,⟨⟨(R u65 Z450 65),Z3979,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1217,Z2027,Z3183⟩,⟨⟨(R Z665 u69 69),Z4063,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1421,(R Z2351 u42 42),Z3432⟩,⟨(R u21 (R u1 Z849 1) 21),Z1558,Z2656,Z3674⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z3920 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1078 21),(R u100 Z1856 100),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z504 106),Z4000,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1239 57),(R u100 Z2055 100),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R Z723 u110 110),Z4090,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u21 Z1449 21),(R u127 Z2420 127),Z3501⟩,⟨Z921,Z1596,Z2700,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,Z1606,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z258,(R Z3925 u76 76),Z258,Z258⟩,(R u85 Z1104 85),(R (R u100 Z1870 100) u108 108),(R u121 Z2940 121)⟩,⟨⟨Z515,Z4007,Z515,Z515⟩,(R u57 Z1254 57),(R u57 Z2076 57),(R u127 Z3295 127)⟩,⟨⟨Z753,Z4096,Z753,Z753⟩,(R u85 Z1481 85),(R u127 Z2427 127),Z3512⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,Z1654,(R Z2804 u114 114)⟩,⟨⟨Z334,Z3945,Z334,Z334⟩,(R u85 Z1158 85),(R u37 Z1911 37),(R u57 Z3014 57)⟩,⟨⟨Z556,Z4028,Z556,Z556⟩,Z1326,(R u44 Z2175 44),Z3316⟩,⟨⟨Z787,Z4138,Z787,Z787⟩,Z1517,(R Z2537 u114 114),Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1015 u28 28),(R (R Z1734 u36 36) u42 42),Z2859⟩,⟨⟨Z406,Z3965,Z406,Z406⟩,Z1198,(R u101 Z1987 101),(R u121 Z3138 121)⟩,⟨⟨Z621,Z4048,Z621,Z621⟩,Z1369,(R u101 Z2313 101),Z3347⟩,⟨Z813,Z1542,(R Z2641 u123 123),Z3633⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u85 Z1061 85),(R u100 Z1800 100),Z2909⟩,⟨⟨Z465,Z3985,Z465,Z465⟩,Z1222,(R u100 Z2044 100),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z692,Z4072,Z692,Z692⟩,Z1429,Z2400,Z3439⟩,⟨Z883,(R Z1579 u63 63),Z2678,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R (R Z1629 u28 28) u64 64),(R u50 Z2764 50)⟩,⟨⟨(R Z272 u5 5),(R Z3931 u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1109 85),(R u101 Z1890 101),(R u121 Z2944 121)⟩,⟨⟨Z520,Z4011,Z520,Z520⟩,(R u121 Z1274 121),(R u121 (R u106 Z2096 106) 121),(R u127 Z3299 127)⟩,⟨⟨Z772,Z4100,Z772,Z772⟩,Z1496,(R u44 Z2446 44),Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,Z1658,(R Z2830 u63 63)⟩,⟨⟨Z353,Z3951,Z353,Z353⟩,(R u85 Z1168 85),(R u101 Z1935 101),Z3096⟩,⟨⟨(R Z560 u76 76),Z4032,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1337 u122 122),Z2214,Z3321⟩,⟨⟨Z791,Z4150,Z791,Z791⟩,Z1521,(R u50 Z2566 50),Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R u106 Z1756 106),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z437 65),Z3971,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1202,(R u101 Z1998 101),Z3158⟩,⟨⟨(R Z644 u5 5),Z4055,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1375,(R u101 Z2322 101),Z3372⟩,⟨Z823,Z1546,(R Z2646 u123 123),Z3644⟩⟩,⟨⟨⟨Z158,Z3911,Z158,Z158⟩,(R u85 Z1066 85),Z1811,(R u57 Z2915 57)⟩,⟨⟨Z476,Z3989,Z476,Z476⟩,Z1227,(R u100 Z2048 100),(R u127 Z3245 127)⟩,⟨⟨Z703,Z4076,Z703,Z703⟩,Z1438,Z2412,Z3458⟩,⟨(R u50 Z898 50),Z1585,Z2682,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,Z1633,Z2768⟩,⟨⟨Z291,(R Z3936 u76 76),Z291,Z291⟩,Z1129,(R u101 Z1896 101),(R u57 Z2950 57)⟩,⟨⟨Z528,Z4017,Z528,Z528⟩,Z1305,(R u121 Z2109 121),Z3303⟩,⟨⟨Z777,Z4128,Z777,Z777⟩,Z1506,(R (R Z2482 u108 108) u110 110),Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,(R u37 (R u1 Z1677 1) 37),Z2839⟩,⟨⟨Z389,Z3956,Z389,Z389⟩,Z1182,(R Z1957 u110 110),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u44 Z574 44),Z4037,(R u44 Z574 44),(R u44 Z574 44)⟩,Z1341,(R (R Z2221 u108 108) u123 123),Z3328⟩,⟨⟨Z795,Z4155,Z795,Z795⟩,Z1532,Z2616,Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3896,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,Z1784,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3976,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,Z2019,(R Z3180 u64 64)⟩,⟨⟨Z650,Z4060,Z650,Z650⟩,(R Z1391 u123 123),Z2343,Z3401⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,(R u50 Z2651 50),Z3665⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3916,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1848 100),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z495 106),Z3997,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1231,Z2052,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R Z719 u110 110),Z4085,(R Z719 u110 110),(R Z719 u110 110)⟩,(R Z1445 u76 76),(R u127 Z2416 127),Z3491⟩,⟨(R u50 Z903 50),Z1591,(R u100 Z2692 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,Z968,Z1641,Z2794⟩,⟨⟨(R Z298 u69 69),Z3941,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),Z1905,(R u57 Z3001 57)⟩,⟨⟨Z550,Z4021,Z550,Z550⟩,(R Z1312 u28 28),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3307⟩,⟨⟨Z782,Z4134,Z782,Z782⟩,Z1512,(R Z2486 u108 108),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u101 (R u65 Z1703 65) 101),(R u127 Z2849 127)⟩,⟨⟨Z402,Z3961,Z402,Z402⟩,Z1193,(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨⟨(R u44 Z583 44),Z4044,(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1365 u28 28),(R u44 Z2233 44),Z3337⟩,⟨⟨Z806,Z4159,Z806,Z806⟩,Z1538,Z2626,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3900,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,(R u100 Z1796 100),Z2903⟩,⟨⟨Z455,Z3981,Z455,Z455⟩,Z1218,Z2031,(R Z3184 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4065,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1422,Z2382,Z3433⟩,⟨(R u85 (R u65 Z862 65) 85),Z1559,(R u50 Z2658 50),Z3690⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z3921 u76 76),(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1080 21),(R (R u100 Z1865 100) u108 108),(R u57 Z2927 57)⟩,⟨⟨(R u106 Z505 106),Z4003,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1242 57),(R u100 Z2056 100),(R u127 Z3291 127)⟩,⟨⟨Z724,Z4092,Z724,Z724⟩,(R u21 Z1455 21),Z2421,Z3505⟩,⟨Z923,(R u127 Z1597 127),(R u37 (R u21 Z2710 21) 37),Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
