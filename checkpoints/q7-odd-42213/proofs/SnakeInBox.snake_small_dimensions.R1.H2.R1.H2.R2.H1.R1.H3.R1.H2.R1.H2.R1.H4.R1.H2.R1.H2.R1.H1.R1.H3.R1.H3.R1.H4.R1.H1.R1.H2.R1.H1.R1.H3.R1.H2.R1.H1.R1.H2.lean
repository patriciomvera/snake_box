import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 140200551866527) (lf 108202919607636519910162470) (lf 3342703)) (node (lf 1253401) (lf 1044949476249747592) (lf 68726792429645) (lf 126454307012636)) (node (lf 96218610196615) (lf 1728595) (lf 8121131061) (lf 15436636262)) (node (lf 16174686381) (lf 9298167940976811278492) (lf 141304224751857) (lf 139654620758136))) (node (node (lf 92918464454791) (lf 140750240481440) (lf 66528037642343) (lf 3473789)) (node (lf 88521223348365) (lf 6241755205) (lf 69826572574799) (lf 12080021539)) (node (lf 97318121824421) (lf 1761367) (lf 2056315) (lf 13422649416)) (node (lf 93091568025196665124454420) (lf 123710025162911) (lf 3375377) (lf 93091568025196665124454420))) (node (node (lf 112160656195725) (lf 1026932878649893058) (lf 128108608659625) (lf 15771762704)) (node (lf 10805829785) (lf 14966989007) (lf 1974385) (lf 117659019165736)) (node (lf 1532079) (lf 8120967241) (lf 14020088513050138345532) (lf 126458870415456)) (node (lf 94905178124558541550665754) (lf 123710025212113) (lf 3178821) (lf 94905178124558541550665754))) (node (node (lf 12013707411) (lf 8486430125394151096454) (lf 136904835670185) (lf 126454038577176)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 974931) (lf 126455917625396)) (node (lf 16040468655) (lf 68725987057741) (lf 14093884496544365527102) (lf 131956831289446)) (node (lf 16980091053) (lf 107598678076773038304280644) (lf 3375457) (lf 16980091053)))) (node (node (node (lf 13020315782) (lf 12819341489) (lf 131407277777063) (lf 3482023)) (node (lf 10268868744) (lf 1679555) (lf 132507057823917) (lf 136349911810076)) (node (lf 127004935774343) (lf 1728659) (lf 8523817079) (lf 16107044931)) (node (lf 1482931) (lf 53332690001951) (lf 17249050865) (lf 1482931))) (node (node (lf 110512261111943) (lf 581699) (lf 66528037642341) (lf 3383707)) (node (lf 52231030431771) (lf 14832771277) (lf 110620845065368920025317422) (lf 15033172003)) (node (lf 97318121808009) (lf 122609976631495) (lf 8523833403) (lf 138551887888456)) (node (lf 103366241173652) (lf 122610245099679) (lf 3522847) (lf 103366241173652))) (node (node (lf 927837191354318991) (lf 56630687948871) (lf 136904835915977) (lf 139647641436176)) (node (lf 10805813401) (lf 16040714439) (lf 13577312604388730732592) (lf 11275165736)) (node (lf 12685025453) (lf 1794139) (lf 141304224653533) (lf 136354475212896)) (node (lf 68723570860085) (lf 123709890896033) (lf 3375433) (lf 68723570860085))) (node (node (lf 29139004497941) (lf 5436416071) (lf 9150634525732254580904) (lf 136349643374616)) (node (lf 55528894275589) (lf 132506252353743) (lf 811059) (lf 136351522422836)) (node (lf 16040583343) (lf 15101305051) (lf 1153061709118554302) (lf 16107044971)) (node (lf 1564735) (lf 125909316706469) (lf 3514795) (lf 1564735)))) (node (node (node (lf 13355786375) (lf 17248542897) (lf 1071984270166999206) (lf 3252619)) (node (lf 32437673631771) (lf 1794255) (lf 139104127590573) (lf 109961766567966)) (node (lf 1035923583082487942) (lf 14832787605) (lf 8523800663) (lf 16912449603)) (node (lf 1466515) (lf 69825364451415) (lf 17249018081) (lf 1466515))) (node (node (lf 110512261243017) (lf 1728707) (lf 66527500738601) (lf 3539327)) (node (lf 999903581552459918) (lf 15906611405) (lf 140203907735759) (lf 16107044899)) (node (lf 1044931881915957412) (lf 14899929286) (lf 17114816731) (lf 126458199326806)) (node (lf 12752142502) (lf 140202699579551) (lf 3326251) (lf 12752142502))) (node (node (lf 114910844690577) (lf 113812943986823) (lf 132506789388489) (lf 92369177608216)) (node (lf 123705863905425) (lf 1712209) (lf 8892402629997261095088) (lf 138549740404776)) (node (lf 15906218149) (lf 16846135515) (lf 1153060609606910140) (lf 15301697636)) (node (lf 68723570745373) (lf 1153045214564843680) (lf 3162443) (lf 68723570745373))) (node (node (lf 10537312403) (lf 110514274869385) (lf 1007723) (lf 92369446043676)) (node (lf 125906229502117) (lf 132506252353741) (lf 2056403) (lf 13423370312)) (node (lf 62125695639569) (lf 15101305037) (lf 141304359002337) (lf 16912449643)) (node (lf 12819325087) (lf 1062977070778040516) (lf 3424613) (lf 12819325087)))) (node (node (node (lf 891803995215036551) (lf 17248526497) (lf 62129454243941) (lf 3375485)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 1957999) (lf 131951999451166)) (node (lf 3288670247) (lf 14765670548) (lf 17181909224) (lf 117661166649416)) (node (lf 33538661834789) (lf 140202833862875) (lf 3350935) (lf 33538661834789))) (node (node (lf 24740957921293) (lf 13758963909) (lf 62129453998121) (lf 109960827043856)) (node (lf 53328528793629) (lf 5436465223) (lf 140203773452463) (lf 98967321215016)) (node (lf 10994736881380318609442) (lf 6510272537) (lf 68726792364093) (lf 136353804124246)) (node (lf 3557105689) (lf 1843297) (lf 3506485) (lf 3557105689))) (node (node (lf 7674638256168252850316) (lf 127008023109831) (lf 128108474212521) (lf 109961363914776)) (node (lf 303139) (lf 62128917192777) (lf 1007733) (lf 109963242962996)) (node (lf 4228243495) (lf 9224371956933029675162) (lf 2089087) (lf 138553766936676)) (node (lf 12685058221) (lf 15504023779) (lf 3178833) (lf 12685058221))) (node (node (lf 12147957909) (lf 1044949476249747652) (lf 2056427) (lf 109961632350236)) (node (lf 125356406571173) (lf 132505178546321) (lf 1728691) (lf 15033983072)) (node (lf 16174686383) (lf 16980353229) (lf 17249067257) (lf 136355548954736)) (node (lf 2089151) (lf 1062977070777794724) (lf 3408231) (lf 2089151))))) (node (node (node (node (lf 1204359) (lf 17114325167) (lf 108203214755541699262988326) (lf 3375473)) (node (lf 204809) (lf 1044949476249731208) (lf 68726792429613) (lf 10469859356)) (node (lf 127005338443943) (lf 6107619411) (lf 8389566565) (lf 1925187)) (node (lf 11879653521) (lf 1826911) (lf 141304224751841) (lf 139654889193596))) (node (node (lf 110510650499207) (lf 140750106263712) (lf 62129454243913) (lf 3506557)) (node (lf 121506572181645) (lf 7315497029) (lf 69826572574767) (lf 1597475)) (node (lf 92919941079177) (lf 6376054867) (lf 8523849851) (lf 15772221512)) (node (lf 99517816152213) (lf 140202833862863) (lf 3440913) (lf 99517816152213))) (node (node (lf 112161730035853) (lf 1630279) (lf 136905372803303) (lf 131951059927056)) (node (lf 123705863954585) (lf 16040730831) (lf 13577312605488510992464) (lf 123156577386536)) (node (lf 128655344124076) (lf 6510157849) (lf 114852565098911132447113276) (lf 15033262176)) (node (lf 16845873339) (lf 123710025212065) (lf 3227973) (lf 16845873339))) (node (node (lf 14161191059) (lf 8486466157489704943750) (lf 9150666052579048063176) (lf 10201423896)) (node (lf 29139809902597) (lf 123709085573321) (lf 974899) (lf 12080472116)) (node (lf 12819226791) (lf 68725987057693) (lf 14093884494345342271550) (lf 136354877866086)) (node (lf 16980091037) (lf 107598678076773038304280612) (lf 3408225) (lf 16980091037)))) (node (node (node (lf 4630814725) (lf 12819341473) (lf 128108608413863) (lf 3359091)) (node (lf 10738671752) (lf 1794253) (lf 139104396091565) (lf 139648446742556)) (node (lf 11745419399) (lf 14698602707) (lf 8121147495) (lf 16107724912)) (node (lf 12550840499) (lf 69825498701903) (lf 17249050849) (lf 12550840499))) (node (node (lf 92919001391241) (lf 811075) (lf 62129454227529) (lf 3408255)) (node (lf 86441664369572614550798358) (lf 15906513101) (lf 140203907735783) (lf 15301640227)) (node (lf 128104984289445) (lf 122060220809414) (lf 17114833147) (lf 139651399532616)) (node (lf 99517749035156) (lf 140202699612319) (lf 3375401) (lf 99517749035156))) (node (node (lf 927837191354310790) (lf 98530627489893313900199942) (lf 136904835915945) (lf 85772107743256)) (node (lf 10805813393) (lf 13893165199) (lf 141303419347153) (lf 15771959336)) (node (lf 11879686285) (lf 6241869907) (lf 141304224522429) (lf 138553498501216)) (node (lf 68723570860061) (lf 141302345474209) (lf 3424585) (lf 68723570860061))) (node (node (lf 86321931657363) (lf 5436416069) (lf 893035) (lf 138548666662936)) (node (lf 99517413531813) (lf 132505178595473) (lf 679987) (lf 138550545711156)) (node (lf 16040452239) (lf 139103322218715) (lf 1153061709118423230) (lf 16108052592)) (node (lf 69823216705567) (lf 130307766132933) (lf 3539297) (lf 69823216705567)))) (node (node (node (lf 11208351879) (lf 17248542881) (lf 1044962122311188646) (lf 3449251)) (node (lf 50029859676187) (lf 1925327) (lf 8855504637150434525356) (lf 117658348077086)) (node (lf 1384489) (lf 14161584277) (lf 7986798679) (lf 16913031292)) (node (lf 1482805) (lf 69825364418639) (lf 17248952545) (lf 1482805))) (node (node (lf 756688309946753158) (lf 1859779) (lf 57731139051561) (lf 83572547584016)) (node (lf 1318945) (lf 14832738445) (lf 140203907735727) (lf 16643981347)) (node (lf 1044928033423917192) (lf 122060220809414) (lf 17114816699) (lf 14362173526)) (node (lf 1556658) (lf 8265145767599913156766) (lf 3375413) (lf 1556658))) (node (node (lf 6493974569610265067656) (lf 127008023060679) (lf 132506789388457) (lf 98966247473176)) (node (lf 15100813465) (lf 62128917192783) (lf 9445818464107209818288) (lf 139649252048936)) (node (lf 15906349229) (lf 14832853147) (lf 1153060609606779068) (lf 15772450916)) (node (lf 12685107381) (lf 1153045214430625952) (lf 3195211) (lf 12685107381))) (node (node (lf 12147925139) (lf 114912455614601) (lf 1941739) (lf 98966515908636)) (node (lf 98967590600869) (lf 123709085556881) (lf 2056371) (lf 14362001475)) (node (lf 11879702697) (lf 16980386013) (lf 17249067261) (lf 16913358972)) (node (lf 17114325179) (lf 1062977070778040484) (lf 3457381) (lf 17114325179)))) (node (node (node (lf 1122313) (lf 104466222547104) (lf 66527500755045) (lf 3391869)) (node (lf 1286173) (lf 5436448837) (lf 69826572574823) (lf 136350046027806)) (node (lf 3288670245) (lf 14094467220) (lf 2097401) (lf 123158724870216)) (node (lf 33538661834773) (lf 123710025195679) (lf 3416479) (lf 33538661834773))) (node (node (lf 42333143965709) (lf 125907840344261) (lf 132506789404901) (lf 117657408552976)) (node (lf 53328528777241) (lf 7449747535) (lf 8855513644349823500462) (lf 11274838056)) (node (lf 1433773) (lf 8120885321) (lf 14020088513050675347548) (lf 138552827412566)) (node (lf 8120606761) (lf 53332690051153) (lf 3522869) (lf 8120606761))) (node (node (lf 7674638256168252850312) (lf 127007486173319) (lf 136905372803273) (lf 117657945423896)) (node (lf 319523) (lf 53331750363153) (lf 958547) (lf 117659824472116)) (node (lf 7449600047) (lf 1810525) (lf 14093884496544902529118) (lf 139653278580836)) (node (lf 12685058205) (lf 1053968771944571074) (lf 3490139) (lf 12685058205))) (node (node (lf 12147990677) (lf 936859236700815496) (lf 1941613) (lf 117658213859356)) (node (lf 1368103) (lf 8855446076609906966728) (lf 137454121795762) (lf 15301640259)) (node (lf 11879686313) (lf 14832738461) (lf 141304358904033) (lf 138554572243056)) (node (lf 12819226783) (lf 1892455) (lf 3424615) (lf 12819226783))))) (node (node (node (node (lf 1597575) (lf 17114325151) (lf 108203214782563847118569510) (lf 3408241)) (node (lf 88520954912905) (lf 12175328519692063703106) (lf 139104396091621) (lf 15771861020)) (node (lf 11342766215) (lf 1761491) (lf 8389566517) (lf 1597547)) (node (lf 16174686377) (lf 69825498701915) (lf 17249050873) (lf 16174686377))) (node (node (lf 92919001325703) (lf 1597507) (lf 62129454243881) (lf 3539325)) (node (lf 1302559) (lf 5167947789) (lf 69826438291535) (lf 13422362659)) (node (lf 128104447402149) (lf 5839151175) (lf 8389615675) (lf 131954818023496)) (node (lf 103915996881045) (lf 123710025097375) (lf 3522845) (lf 103915996881045))) (node (node (lf 17043571204103) (lf 56630151028807) (lf 132506789404873) (lf 136349106503696)) (node (lf 15100813471) (lf 14027448463) (lf 13577312605488510992432) (lf 125355600674856)) (node (lf 1417261) (lf 8120967193) (lf 14020088509751603462204) (lf 15772418144)) (node (lf 16845889723) (lf 123710025113761) (lf 3211591) (lf 16845889723))) (node (node (lf 945853788618653843) (lf 1646665) (lf 9150666052579048063144) (lf 15771828248)) (node (lf 55528894308389) (lf 132505178595529) (lf 1007715) (lf 15772057652)) (node (lf 11745419407) (lf 68725718491165) (lf 115457101795695841518534718) (lf 138553901154406)) (node (lf 139100905971885) (lf 107598678058756990325784612) (lf 3473761) (lf 139100905971885)))) (node (node (node (lf 4765048839) (lf 17248542909) (lf 127008828350631) (lf 3391859)) (node (lf 87971199090824) (lf 1925325) (lf 132507057627309) (lf 10603487262)) (node (lf 15503581351) (lf 14430134419) (lf 8121147479) (lf 16643981379)) (node (lf 12148170899) (lf 53332689936415) (lf 141303956250849) (lf 12148170899))) (node (node (lf 110511187435657) (lf 1614019) (lf 62129454227497) (lf 3441023)) (node (lf 86441664369572614550765582) (lf 14832738501) (lf 132507192058063) (lf 15435874339)) (node (lf 128104447385737) (lf 14899929298) (lf 16980599003) (lf 123159664394326)) (node (lf 103366241058964) (lf 140202699579599) (lf 3244331) (lf 103366241058964))) (node (node (lf 82209907429036952849072136) (lf 118211393167559) (lf 128108608430249) (lf 86871619387416)) (node (lf 15100813469) (lf 16040845519) (lf 9445818464107210014928) (lf 131952670539816)) (node (lf 15906250925) (lf 104576584825608357357961242) (lf 139104127525053) (lf 139653010145376)) (node (lf 68723570810925) (lf 1153045214564942032) (lf 3490121) (lf 68723570810925))) (node (node (lf 99516071190675) (lf 99135754491495030974873608) (lf 909419) (lf 139648178307096)) (node (lf 125905692598437) (lf 123709085556937) (lf 111830139851395718072385586) (lf 139650057355316)) (node (lf 1450033) (lf 16980353243) (lf 1153061708313116862) (lf 16643981419)) (node (lf 69823216607263) (lf 128108474179749) (lf 3375461) (lf 69823216607263)))) (node (node (node (lf 13355835527) (lf 12685025441) (lf 1071983720075411622) (lf 3187075)) (node (lf 120407060603027) (lf 1794243) (lf 9298240007368015970476) (lf 123155906297886)) (node (lf 26940786663461) (lf 14832672917) (lf 2039929) (lf 17046683715)) (node (lf 4094074931) (lf 69825364418591) (lf 9482770506747171700960) (lf 4094074931))) (node (node (lf 900812294115631238) (lf 1613893) (lf 66528037642313) (lf 92368640737296)) (node (lf 18144022470681) (lf 15906480269) (lf 132507191861423) (lf 16912449571)) (node (lf 1044931881915957384) (lf 6510272585) (lf 9372081034554964132026) (lf 15772336214)) (node (lf 1458342) (lf 9371954918371161129118) (lf 3391797) (lf 1458342))) (node (node (lf 7674566190327676371080) (lf 118210990497927) (lf 136904835899593) (lf 10201096216)) (node (lf 15100813457) (lf 53331750412305) (lf 9445818464106941382832) (lf 12080144436)) (node (lf 15906218125) (lf 16846151899) (lf 1139548160517701820) (lf 131956697071716)) (node (lf 12685107357) (lf 1859683) (lf 3244363) (lf 12685107357))) (node (node (lf 99516339658901) (lf 128106595147913) (lf 1958123) (lf 10469531676)) (node (lf 125355869667493) (lf 132506252353737) (lf 1859795) (lf 14362894422)) (node (lf 132503030849705) (lf 15101304989) (lf 141304358969585) (lf 17046683755)) (node (lf 1564847) (lf 1044961022799544484) (lf 3539301) (lf 1564847)))) (node (node (node (lf 40134926082057) (lf 140750240579760) (lf 57731273498697) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 62129856897103) (lf 139648580960286)) (node (lf 7046832169) (lf 120960373522580) (lf 2040040) (lf 125357748158536)) (node (lf 4094074917) (lf 123710025162959) (lf 3547567) (lf 4094074917))) (node (node (lf 95118293082253) (lf 15369576645) (lf 136904835916005) (lf 123154966773776)) (node (lf 53328528777233) (lf 6375989319) (lf 9372026984762365821102) (lf 13087604776)) (node (lf 1532077) (lf 5839069209) (lf 14020088513050675347516) (lf 139652339056726)) (node (lf 8120606745) (lf 6510321745) (lf 3440955) (lf 8120606745))) (node (node (lf 7674638256168252833928) (lf 127008023044231) (lf 136905372803241) (lf 123155503644696)) (node (lf 417827) (lf 62127843385361) (lf 958515) (lf 123157382692916)) (node (lf 11879702695) (lf 68725987057755) (lf 14093884496544902529086) (lf 15435915366)) (node (lf 16980091061) (lf 1876069) (lf 3178845) (lf 16980091061))) (node (node (lf 810733705035423890) (lf 8560226109437932765320) (lf 68727060930661) (lf 123155772080156)) (node (lf 56628003282983) (lf 8855378520966094717072) (lf 8389599349) (lf 15302418532)) (node (lf 132503030833321) (lf 16980353181) (lf 17249067249) (lf 139654083887216)) (node (lf 17114325167) (lf 108203214782563847118798918) (lf 3457383) (lf 17114325167))))) (node (node (node (node (lf 1597587) (lf 140200551768223) (lf 108203214782563297027211302) (lf 3457393)) (node (lf 10738671764) (lf 1695949) (lf 132507057823949) (lf 131951865233436)) (node (lf 15503532199) (lf 1794259) (lf 7852564533) (lf 1925315)) (node (lf 1466419) (lf 69825498701911) (lf 141304224686305) (lf 1466419))) (node (node (lf 110511187370119) (lf 565315) (lf 66527500754985) (lf 3359103)) (node (lf 17044242358287) (lf 14027432133) (lf 69826438291503) (lf 14362001443)) (node (lf 97318121824393) (lf 6376054855) (lf 8523833435) (lf 136352864600136)) (node (lf 103366241173668) (lf 140202699612375) (lf 3440927) (lf 103366241173668))) (node (node (lf 25840603766799) (lf 56630687899719) (lf 132506789404841) (lf 138548129792016)) (node (lf 88521223381137) (lf 14966972615) (lf 13577312605488242360368) (lf 126455112319016)) (node (lf 11879686309) (lf 8120770585) (lf 141304224768221) (lf 131956428636256)) (node (lf 1548349) (lf 141302345474257) (lf 3227975) (lf 1548349))) (node (node (lf 1220629) (lf 44535120453701) (lf 8855486620552901755048) (lf 131951596797976)) (node (lf 55528894341157) (lf 114912858284177) (lf 1007667) (lf 131953475846196)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 1153061709118554334) (lf 139653412798566)) (node (lf 9298010295745849426076) (lf 107598678076773038304034852) (lf 3490145) (lf 9298010295745849426076)))) (node (node (node (lf 11208302727) (lf 12819243169) (lf 1071984270166999238) (lf 3473779)) (node (lf 17044376608787) (lf 1695939) (lf 139104127590605) (lf 92369580261406)) (node (lf 15503515783) (lf 14698569875) (lf 8523800679) (lf 16644595832)) (node (lf 1532083) (lf 69825498701855) (lf 17249018097) (lf 1532083))) (node (node (lf 110512261177481) (lf 1630403) (lf 66527500738633) (lf 3473791)) (node (lf 122608365609119) (lf 15906480325) (lf 132507192058031) (lf 1925155)) (node (lf 792726454291169416) (lf 14430126278) (lf 16980598971) (lf 125358687682646)) (node (lf 12819259559) (lf 122609976598687) (lf 3309867) (lf 12819259559))) (node (node (lf 82209907429036952849055752) (lf 127007486189767) (lf 136905372803301) (lf 10200834072)) (node (lf 10805780625) (lf 16040714383) (lf 9445818464107210014896) (lf 136350717116456)) (node (lf 12684992677) (lf 14967087323) (lf 1153060609606910172) (lf 126459138850916)) (node (lf 68723570810909) (lf 1153045214564941984) (lf 3539273) (lf 68723570810909))) (node (node (lf 10268876947) (lf 128106595147973) (lf 876643) (lf 10469269532)) (node (lf 125906229469349) (lf 132505178579145) (lf 2056419) (lf 13422362691)) (node (lf 62125695688745) (lf 14832853149) (lf 1148555359906676926) (lf 16644923512)) (node (lf 1564859) (lf 130307497435301) (lf 3391845) (lf 1564859)))) (node (node (node (lf 13356032135) (lf 17248526513) (lf 1908841) (lf 3219847)) (node (lf 981886983952629915) (lf 1925339) (lf 9298226494919463764140) (lf 125354929586206)) (node (lf 2751782949) (lf 14765670596) (lf 17181909224) (lf 17047249022)) (node (lf 3557187621) (lf 123710025195735) (lf 3227907) (lf 3557187621))) (node (node (lf 1155085) (lf 11953832472922519257092) (lf 66528037642281) (lf 9664225296)) (node (lf 18144022470673) (lf 1695823) (lf 140203773452495) (lf 17046683683)) (node (lf 1044931881915941000) (lf 8120967255) (lf 2072701) (lf 131955757547606)) (node (lf 1556646) (lf 9371950412022486253726) (lf 3473717) (lf 1556646))) (node (node (lf 7674638247921714299016) (lf 127007083520135) (lf 136904835899561) (lf 13087473688)) (node (lf 8264866511433774596240) (lf 62128917192781) (lf 9445818463007429755056) (lf 13087703092)) (node (lf 8707709976289488437388) (lf 14967070875) (lf 1153060608667254972) (lf 136354743648356)) (node (lf 16980091067) (lf 6913040483) (lf 3293515) (lf 16980091067))) (node (node (lf 10537345173) (lf 128106595131529) (lf 1925347) (lf 13087506460)) (node (lf 125356406538405) (lf 123709085524113) (lf 1859763) (lf 15033172035)) (node (lf 11879702673) (lf 139103322218701) (lf 141304358969569) (lf 17047576702)) (node (lf 1564831) (lf 1062975421309026468) (lf 3359079) (lf 1564831)))) (node (node (node (lf 84122371432583) (lf 140750240579744) (lf 57731273498665) (lf 3441021)) (node (lf 85837127663781805736230924) (lf 5436448781) (lf 62129856897071) (lf 11274616867)) (node (lf 89464347790445215167578120) (lf 14765555860) (lf 17181909224) (lf 126457259802696)) (node (lf 3557072917) (lf 140202833862871) (lf 3383707) (lf 3557072917))) (node (node (lf 112711552868493) (lf 15369609413) (lf 128108608659657) (lf 126453501706256)) (node (lf 10805829789) (lf 14027448519) (lf 9372022478413690945710) (lf 109962437656616)) (node (lf 1925293) (lf 8120885273) (lf 14020088513050675216444) (lf 125359358771296)) (node (lf 8120508441) (lf 12986944728738600452128) (lf 3547567) (lf 8120508441))) (node (node (lf 10403094675) (lf 7896134315035445444742) (lf 132506789159081) (lf 125354526933016)) (node (lf 811043) (lf 62128917192721) (lf 1007735) (lf 125356405981236)) (node (lf 12819243183) (lf 68725718605853) (lf 14093884496544902398014) (lf 15772467302)) (node (lf 12684992669) (lf 59930162274341) (lf 3318163) (lf 12684992669))) (node (node (lf 47830836387863) (lf 1044945627757707400) (lf 68727060930605) (lf 125354795368476)) (node (lf 11745435815) (lf 8855446076609906966672) (lf 8121131109) (lf 15435874371)) (node (lf 11879686289) (lf 139103053652125) (lf 17249067233) (lf 138555109113976)) (node (lf 17114325151) (lf 108203214782563847118798886) (lf 3539303) (lf 17114325151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ca3c2c01f0011 0x148c2af47878312 0x7cc0fe81428f13 0x1e2e013800883e7) (w 0x17ba3c6c57f07a5 0x1e3e30285ef8c3a 0xcaa3c8c1db0351 0x187430d4793875a)) (q (w 0x10423cbc5e30f2b 0x126c2ae479989ee 0xc5c24282408f37 0x1e76183852d0a9e) (w 0x1e7e2a784f10631 0x189a3d0c52b0a9d 0x1e9630c87a38c52 0x14441ca853f0abe))) (q (q (w 0x93419847a78a46 0x1e5430247a9873a 0x1eb6261853b0f57 0x1ebe2c285910e95) (w 0x7c60f881fb0285 0xff20fdc0c10115 0x15cc2a947b187ae 0x1e418c47b38a56)) (q (w 0x1d24062869a8f6b 0x15e42c287828f6f 0x34c06086948f73 0x13b23dec08b0f77) (w 0x14722cfc59f0c16 0xec4196460b8892 0x15cc3c047bf860a 0x6da3dcc7b90efe)))) (q (q (q (w 0x118428f47c1840a 0x1f1610281b28f87 0x196432f84550cd1 0x1f2622c83f08f8f) (w 0x179a3e5c1070825 0x94c19745e78bd2 0x1f3e11c83168f9b 0x18623e8c52b0aa1)) (q (w 0x116c28f47d38c52 0x19ce03c86728fab 0xc7a3ebc17b0285 0x61411147d98472) (w 0x1f7617a83d28fb7 0x180a3efc0790db1 0x1f8e2fb87e18c52 0x155a3f2c4610a39))) (q (q (w 0x1e404447e7890a 0x1fae03c86ec8fd3 0xa142d785df0bad 0x4140da45af8272) (w 0x1cc0c681a88baf 0x1fb603980088bbf 0x223f7c1850439 0x7a40d947f184aa)) (q (w 0x1fd60ee85528fe7 0x1fde06081ff0441 0x166609c85990b61 0x6ca2d8c3050631) (w 0x4140db47f983f2 0x1ff60c881b28ff7 0x50a3ffc5110f01 0x1dc33948018a5e))))) (q (q (q (q (w 0x200e1be83188ce7 0x16d2402c1890351 0x1c3c00445b58c3a 0x2026038831e900f) (w 0x197a405c23906f6 0x6da406c6670852 0x34c36e480f81fe 0x1fc611787f09023)) (q (w 0x155a409c0d30e59 0xda414c481588f6 0x18a42fb481786e2 0x157a40dc5ed1033) (w 0x13e40da481d8a4e 0x1f863f08626903f 0x208622681090269 0xa62411c2c9097d))) (q (q (w 0xf4c163834f055a 0x2541ac482587a2 0x6141104827861e 0x20ae1b1809e9053) (w 0x20b622f81850269 0x1472417c6130c3d 0xd8c29f48318816 0x20d61a884fa9067)) (q (w 0xefa41bc37b0fb1 0xb40454839817a 0x20f630284c89077 0xcb241fc35b0a7d) (w 0x151c27d4841860a 0x58c0ae821a8a8f 0x211611e83f49087 0x165a423c6130b95)))) (q (q (q (w 0x600085ad0c22 0xfc41fa81510929 0x6cc0e285348b2f 0x14fa2d6c19109f6) (w 0xf8a2cdc59b0c36 0x123c1f8461b89ca 0x212e07283e49093 0x87a426c18f0285)) (q (w 0x123414c484f83de 0x8bc26a84cf057e 0x214e299814290a3 0x21560b1815d0439) (w 0x215e086884d0365 0x50a42cc189034d 0x163c37341038206 0x1b3242dc6df08fa))) (q (q (w 0x2176362858f08fa 0x4e22cec59d0b75 0x3c442c40018002 0x16ee27283e08273) (w 0xa12219c4330ea9 0x74c0a145d58baa 0x181e30486068eab 0x53c0d4485f8bca)) (q (w 0xb6416f863890c3 0x219624883f290c7 0x214a433c4e70abd 0x14ac2b4485388f2) (w 0x19c1ad831890d3 0xc64184800890d7 0x8142b7486d8fda 0x21c601e805890df)))))) (q (q (q (q (q (w 0x1b4a02cc17f00b1 0x13ea439c6c1070e 0x14ea43ac3090322 0x73429e487788fa) (w 0xc4046447f88fe 0x1d560ec875490f3 0x1f84262487b8352 0x128c0b7887d8ab6)) (q (w 0x2206182831a90ff 0x133a441c6290bd9 0x12a442c4d50556 0x164428d416582ca) (w 0x222608b8402910f 0x15442798147034d 0x126c2ad488b829a 0x164c17a84d2911b))) (q (q (w 0x223e24c849b0ef2 0x224604880930b5d 0xf8c05580fd0546 0x17b42d4811f07ca) (w 0x18c431485bf0b56 0x148c28185650c4e 0xb341e683730efe 0x1dbc3b684bf056e)) (q (w 0xf5c3c086b30e1a 0x189a07ec763083e 0x15941f282a39106 0x155c3bf85230a06) (w 0x119413c8235062a 0x1e0408980fd09a6 0x1d8c3ab841f07ae 0x18a430184c481fb)))) (q (q (q (w 0x1dfc3bc862708fa 0x16a62c585930ac6 0x1e24441c7e1098d 0xf243bc85570efe) (w 0x88c07e82d105ea 0x20c393888f0b52 0xe543ab841f067a 0x5140a8814701e2)) (q (w 0x7d40fc81430f02 0x144c3b781e903de 0x2164070807f0ec6 0x6a403d8689016a) (w 0x6fc0dc86e90312 0x9fc17a846480ff 0x220c2ad408384f6 0xf260c481b481fb))) (q (q (w 0x6fc0dc88870dd2 0x16a6309862c88cb 0x17c22bbc5770a35 0x224e29e882f905e) (w 0xcba44ac30d065d 0x221c39c8897860a 0x43c3f64899837e 0x1a6c0d4870f00fe)) (q (w 0x58c3aa818903ee 0x6fc3b781b90dd2 0x6fc0dc86e90f0e 0x50a03fc89908ca) (w 0x17da0eac1d503be 0x11f41ff853d0fa6 0x115428e41df87ae 0x77e28181de88cb))))) (q (q (q (q (w 0x69a03fc88700fd 0x17de09e818b01ea 0x6a23e9c8870dd1 0x5c08687550fda) (w 0x1dbc0c4822f0792 0x5c0da4899910e 0x22760fa87869137 0x62444d83c90222)) (q (w 0x12f244cc1131132 0x6fc44c489f8592 0x129425385ae9133 0x1fe44c807e894f) (w 0x1f4a44cc22f0fd9 0x1fe0df81b900fe 0x6cc3e9c1630221 0x22a450c4f9103e))) (q (q (w 0x226c3e948a3801e 0x1f4e19781b50366 0x77e291849b03bd 0x1312452c079010d) (w 0x7d40ea48a78f1e 0x213a454c2210446 0x6040bc814303aa 0x1e40d5484f9152)) (q (w 0x22b617683d29157 0x184c2f848af86ee 0x16a62d485fa8be3 0x148c07e48b18aca) (w 0x17f630485fc81fb 0xf42054c0a90139 0x2459c2e9073a 0x2440478045008e)))) (q (q (q (w 0x605b80ab015a 0x150a022c47d0a79 0x6d2023c3e7105e 0x6d2047c32f0816) (w 0x18242f9409181f6 0x2b621e851c8157 0x8822a1c0790351 0x6040a145f382ba)) (q (w 0x87c11181ef03ea 0x22d608681b08c13 0x22de1eb82430805 0x199445cc89d0ea9) (w 0x22ee33481bb0ca6 0x215442183cb10d9 0x6ec32986570216 0x194c0c481f50362))) (q (q (w 0x7bc0a148438376 0x22f61b9855690db 0x194a45fc66b0b16 0x6c2460c1bb0792) (w 0x210432d48c383f2 0x7dc3268383072a 0x22462c1f90cda 0xcb419880631136)) (q (w 0xf5c11a83e4918f 0x43c00b86610106 0x195c19d86590fda 0x2326334865f09fe) (w 0x444004840d0b59 0x231c44d83970652 0x2324194c65b112e 0x16ac2f6811f0036))))))) (q (q (q (q (q (q (w 0x14dc3c486270c52 0x142407d86570226 0x3840c481a90cda 0x2164078865f0862) (w 0x22fc33486650286 0x19940a1885902a2 0x7a40fc81ef118a 0x230442181bb0ca6)) (q (w 0x194c3c386691176 0x221c03f86690376 0x47e0c4854280ff 0x1e4206c0d3010d) (w 0x16ae03c831a8863 0x16b629d87ab0991 0xf4a3d5c18d0355 0xe444848438556))) (q (q (w 0xe605b809d013e 0x16b245dc3970661 0x5e43aa48bf8a46 0x7d42f981b09183) (w 0x231608781b48be7 0x88c11081f50ea9 0x1df40b886489197 0x233e0b8863a919b)) (q (w 0x16a468c7a70d35 0x59c0d848d385ee 0x14bc44e814291ab 0x23661eb83fe91af) (w 0x6aa46dc00f0369 0xe7c196486190c2 0x237e0f481b691bb 0x7a40d848e181f6)))) (q (q (q (w 0x5760ae81b691c7 0x100a472c1f30f0d 0x3c40d348e787ae 0x23ae0a8855691d3) (w 0x7bc0fa814306e6 0x162c0ee821d034e 0x23b60c4866502da 0x62433288b90351)) (q (w 0x1fb400788c891df 0x1e2431386290bda 0x142432b8515072a 0x50c0d380f10652) (w 0x7dc0f787550c9a 0x1e1c0da889d03d2 0x15640c486650cae 0x23b4089866b11de))) (q (q (w 0x23260fc87868653 0x46c0df83290cda 0xca6218807f023a 0x3d2476c8530ad1) (w 0x6ac18d88ef847a 0x206e40d83e491e3 0x23ce32381710ef5 0x223e44788b111b1)) (q (w 0x22c617a84450501 0x5c432280d511a5 0x223c3b188b10ef2 0x5c43bc488f82da) (w 0x87406a85930c8a 0x13ea458c16d0436 0x1dbc45c48d380c6 0xc4c29084fa91eb))))) (q (q (q (q (w 0x1d5c0898083111e 0xc4e19e87268107 0x4c08783db0106 0x3c43f6800f1136) (w 0xe540d481a702a2 0x7a438781890a22 0x7bc0a181f70d36 0x20e3b788b103ea)) (q (w 0x6a4197889b0fd9 0x6d40418739060a 0x23d438786690312 0x18e2041c8c90f02) (w 0x20a31cc72502e2 0x1fc08c811d110e 0x17ea03fc3290862 0xdcc18c40838c26))) (q (q (w 0x7d40ae8220823b 0x1e2c19d87de82bb 0x1b5c043808b00de 0x10c60a780f28653) (w 0x1bc2fdc00f0011 0x1fb6043808b036e 0x1fc1dc88110651 0x75c0a143298376)) (q (w 0x44004488f83c2 0x22c627c8191065e 0x1622fdc5fb0115 0x94c01a803f05e6) (w 0x2254088829902ca 0x3c1cb839d0286 0x7dc0f781f50bf6 0x22c40d981b5118e)))) (q (q (q (w 0x1b6c01fc0870116 0x204436b86e50652 0x1fc08983b90376 0xbce20a876280b3) (w 0xca609d814103cd 0x586447816110d1 0x50a458c4f30ad1 0x134c463c1ef02a6)) (q (w 0xf6420748f58442 0x407181a091ef 0x184c2f485a70b72 0x1d8a000c5cb0b9a) (w 0x9b41f982470876 0xb4417882350482 0x1c9c38783d3062e 0xf4416688f481c7))) (q (q (w 0x70425345a785d2 0x13c026803b014e 0x16e42b281a10236 0x17a42d185bd0c5a) (w 0x172c2e680010c26 0x105c21d80e30ec6 0xbc41a4824107e6 0xf4c18b83b705a2)) (q (w 0x1db42d38817079e 0xc84359870d0e1e 0x14140e385110ab2 0xe54447877f0a46) (w 0x754344869b016e 0x603f86e90ede 0x3f424c849b05e5 0x10e40b8804d85ba)))))) (q (q (q (q (q (w 0x53c0a980010ef2 0x1a6c0a18395028a 0x7bc104818709ee 0x191439381e903ee) (w 0x6dc0da881f0022 0x17ec00487850f16 0x22c033801b00de 0x1dfc288870f010e)) (q (w 0x1dbc069815d111e 0x63c0f3400180b2 0x53445e40a78292 0x57410f81ef0286) (w 0x34c00082230ede 0x10e402640e380b2 0x6d4008872709ee 0x1bc2fd80090f16))) (q (q (w 0x21c04580e30efe 0x1de40b685110e1e 0x7dc34d83950c12 0x7bc0a1817f0c8a) (w 0x88c3b7815d043e 0x602c80d30002 0x6cc0ea888f014d 0x1e040fc821f0442)) (q (w 0x34c3b7815d0002 0x55a000c05900fe 0x13c23d80e1006e 0x5c416e853d0342) (w 0x1c9c0e780b7030e 0x1e2c34481b50c8a 0x1bc03b85fb0f0a 0x18a430c85a10b66)))) (q (q (q (w 0x50c1ca855f0c4e 0x7d410682110d36 0x1fb40f481f703de 0x21c04580670036) (w 0x148c282870f0ede 0x1dfc3bc87810a22 0x42c585930afe 0x16403f86e901a6)) (q (w 0x401f87388003 0x44c3b7870f01a6 0x1ba2000c88700b2 0x19a201fc653037e) (w 0xfc026c1bb0372 0x13e121832e807f 0x1fc0008887007d 0x16628687fe8003))) (q (q (w 0x15b42b584b310a5 0x232c460860880ff 0x50c100856a814f 0xe543c440e390a6) (w 0x59600981648293 0x12fa0e0c4790a69 0x8bc13141e788ea 0x98e23a84ba8403)) (q (w 0xf6a130c22f04c1 0x8bc12f42f38466 0x906116824084bf 0x124a1a4c4750979) (w 0x11cc24a43db88e6 0x11ce23984968927 0x227a24ac4751045 0x16343ea447588ea))))) (q (q (q (q (w 0x12ee03a8790892f 0x8da125c2290495 0x11b42544237844e 0x12f601488208953) (w 0x52225fc1e51115 0x8b441241498a22 0x159609f88508a6b 0x1e720efc41903bd)) (q (w 0x140c023458d852a 0x58610b8160808f 0xa1210bc46d094d 0x174c14244a78ba2) (w 0xd362ed834c850b 0x13b22d0c60d09d9 0x18742d044ed8c1e 0xd362f4834c8b43))) (q (q (w 0x129a2d1c5bf0b49 0x185c14244a78c2a 0x169630885c2850b 0x222d3c6110b8d) (w 0xa3c00445b98e0e 0x8c61188008851f 0x22116c22d0011 0x1c1400445bd8d46)) (q (w 0x89611280088b7f 0x22117c22f0011 0xa2400442338466 0xa5614a80088513) (w 0x222e1c6bd0011 0x1bc400445c78dfa 0x173638980088b97 0x222e8c7170011)))) (q (q (q (w 0x1bd400445d38e16 0x17a638080088bb7 0x222fdc6570011 0x1b5c004460d8df2) (w 0x2633b80088c1f 0xa62003c0070531 0x215c0db4005800a 0x77e28781de8533)) (q (w 0x5822c6c28b0b19 0x8f414141618412 0x3d2104c2f508a2 0x184e0d5861190c2) (w 0x1dbc0028007100d 0x11628180448c2b 0x185e1cc83a30009 0xf6c30ec1530aa5))) (q (q (w 0xc7c15784f10c4f 0x18a61b9879f0632 0x12f4099814701f1 0x1eaa084c109089a) (w 0x7cc0d9465781de 0x1a8e03785c28cef 0x1af617a845f0501 0x1b5e373849b0dc1)) (q (w 0x1bc640f81050461 0xf32313c6270a9d 0xabc31346f585d2 0x1e8429586f9862e) (w 0x7f411046fd86e6 0x21b20b0c88f02c2 0x88c10f817702fe 0x1c160fa82208e03)))))))) (q (q (q (q (q (q (q (w 0x1c06380888f02ee 0x50a0b0c161043d 0x87c25f815f0bee 0x53440047078446) (w 0x15aa0a6c5570aa6 0x774383470b8a56 0x69c0a880f48e0f 0x1c3e2ab855309e6)) (q (w 0x5de0bf81770285 0x6ca0bfc3851039 0x10b43ab471383ee 0xd6c40a4437886e) (w 0x1e161d386148e2f 0x1e4a3c5c25104f5 0xde43e74791849a 0xebc1d486148f27))) (q (q (w 0x1ddc00285d08f3b 0x1eae2b9870a8f3f 0xff23f6c47b0985 0x1aaa3ffc3d70936) (w 0x200606c80df07c6 0x1dc240ac47d07c1 0x205e23584710a7a 0x165240ec5230089)) (q (w 0x2086111821b03f2 0x17623e8c5730fa1 0xf8a170c2e1094e 0x77440245d988de) (w 0x209625584d49047 0x872428c1dd10b1 0x11b42ad485383f2 0x142c473485788e2)))) (q (q (q (w 0x176623585d89117 0x1f322ddc5bb0a79 0x142c46c489f860a 0x232e0f4855e9183) (w 0x239e18d82ad0701 0xc6a47ac007045d 0x180425448f984de 0x12bc08684108953)) (q (w 0x1c00285da821b 0x7d410e46018e6a 0x23f6277856e91f7 0x634039886111e1) (w 0x23fe12a832e91e3 0x137e2b184df0ac1 0x1e7419845618b52 0x15f40f9807e8ac7))) (q (q (w 0x5e40f988ec8f3b 0xc5a476c57d0302 0x1ec402490189e2 0xde430a490383b6) (w 0x14ec41783e0920b 0xa6e28184810536 0x1852240c2430661 0x17da483c2e505de)) (q (w 0xab412041c38386 0x1cc2fbc3190636 0x242e07a88589213 0x8b2486c48b0aa1) (w 0x81c03f490f800a 0xe2c1c285d480ff 0x1ddc003879e840f 0x10ce21c8432870b))))) (q (q (q (q (w 0xbea3cfc47d0991 0x5e40a142fb857e 0x163c28d41818302 0x244e06582229223) (w 0x2248ac25d065d 0x95447a491780f6 0x217c1df48f5849a 0x245a48cc4c910bf)) (q (w 0x11dc179491780e6 0x246e039831a85e7 0xc1412a826f045e 0x236408a84c4923b) (w 0x8c248fc60707c6 0x148c2ad4921861a 0x249625985689247 0xcaa493c5750a2d))) (q (q (w 0x1c9a494c305123a 0x92a495c3450686 0xae41fe400d801a 0x3fc0d8424b8576) (w 0x24b61d3832a8573 0x147a497c23d0635 0x1a8a498c45b0b1e 0x24ce043808b004e)) (q (w 0xe961d282e307a1 0x24d624d85230f59 0x143c24d852310f9 0x24de2c1851a90fb) (w 0x10a49cc06f010d 0x16c0a582b30146 0xb1c100404380aa 0x52e129889480ab)))) (q (q (q (w 0x153a159c0d31265 0x223c10f4933890a 0x58249dc1f702ba 0x44351416183f2) (w 0xc14043808b065e 0x223c0c08704927b 0x22a304c60903ae 0x12ac476493f81a6)) (q (w 0x2506008826091db 0x250e196832f073a 0x1b024a2c48709ad 0x1b3c15986bf0676) (w 0x682159c0d3127a 0x221c15949478b3a 0x25262bc851a8567 0x22c01383350d7d))) (q (q (w 0xacc361893d0d82 0x147249ec0870d46 0x9dc28e494b882e 0x1afc4a6c0890636) (w 0x253e15986c3066a 0x14fc3cbc797077d 0x141429181cf05be 0x19c431a86d10d9a)) (q (w 0x33c2c2858f0da6 0x254605989490192 0x254e0da800f0111 0x254433883630da1) (w 0x170a4a8c0c90b0a 0x253c27c830912a6 0xb1c1a78006929f 0xcbc1968011045e)))))) (q (q (q (q (q (w 0xc1418d82ad0112 0x1b2c4a786c10b62 0x25561c18840929f 0xacc36189510a35) (w 0xa4404c4951927a 0x43c2b780b104c6 0x13cc0c780130216 0x15d43e282050f82)) (q (w 0x21cc1c4868f0a36 0x1b0c1c189550d82 0x1dc03786a30566 0x161428d4013929e) (w 0x4e00989508133 0x23fc19786a311f1 0xcdc1a086c10d7e 0xc1419b86c08163))) (q (q (w 0x6ca058c0b1040b 0x6442e1457589f2 0x1b0435f88ff0366 0x6823e0c3370682) (w 0x42c0db47c580ce 0x23e610287c08217 0x1e24291859b0c55 0x135a2cdc363039e)) (q (w 0xb4416f86cd0916 0x67c152809e929f 0xf841f185af033a 0x1b1421484a30942) (w 0x11ec24584910d9a 0x148427285290aa2 0x1e8c26f855f02fe 0x178c2f085a30bde)))) (q (q (q (w 0x1aec34f83bf0bd6 0x166c36881450d92 0x23020bfc5010a12 0x10a436380830936) (w 0x1b1407d810f0c5a 0x12440da855f0d9a 0x1a8c27985210916 0xd6c18c85530aae)) (q (w 0x166c368894f02fe 0x50c3698509071e 0x83c0fa81ef03f2 0x1b2c47c81e90416) (w 0x30434782050162 0x32433880cf0c6a 0x2cc00986cf0a02 0x2c615986c3127a))) (q (q (w 0x81405882130f81 0x1b0c49e80130d9e 0x15cc0b040138566 0x5fe2b988688163) (w 0x14720cfc5890c11 0x160428d42058886 0x14a640f832e8a03 0x8c22afc2df0991)) (q (w 0x3240434635804e 0x98203ac0750ce3 0x1a8e197832d058e 0x9141fe47c1861a) (w 0x126c26f4245893a 0x4c0ee86b8893b 0x5441f780f490d3 0x13cc27c85510b56))))) (q (q (q (q (w 0x1e443481a9035a 0x1ae2434c0130d72 0x8b247cc013023e 0xc7c27c830912a6) (w 0x21a447c854b0f6a 0x21a600986b900f2 0x21a47cc3ed01e9 0x13e40d4893d8432)) (q (w 0xfa407a494f80f2 0x6240d5886109f6 0x1ed4156838106a2 0xacc03a894f0b56) (w 0x21a400986b900f2 0x146c1a086ce80eb 0x1d615986c300ea 0x3d62e180270111))) (q (q (w 0x4c35c807911e2 0x3d2159c0750d7e 0x1d435f82b30612 0x4e00986b900f2) (w 0xc7a03ac16911a9 0x1cc2e140f591de 0xace45888c282d3 0x1b3c0de88c90d71)) (q (w 0xfa600986511292 0x4c32883450d9d 0x2236287888c90d3 0x20561eb85031029) (w 0x181c29d83bd0985 0x156c315862f0f2a 0x148c281850f0936 0x1b1442e86cd0d8e)))) (q (q (q (w 0x115422d84490da2 0x147428d8099082e 0x4c32883430d7e 0xef643483e90da6) (w 0x126c44687e10985 0x1b16182831687d3 0x15aa204c4090221 0x5c19988730af2)) (q (w 0x6cc0db84f309f2 0xe3c34746c78706 0x1a3e0fc81f70da6 0x13cc03a84091185) (w 0x15e428c856b0ada 0x6cc27c832c8813 0x1b1c20488730da3 0x10261de83830d1e))) (q (q (w 0x6f435c868f0f0d 0x19441de84090d9e 0x8f418b43bd8026 0x1a3e36588b88813) (w 0x135a363c8870d9d 0xc1447f47e185ea 0xd1c36086bf10bb 0x5a444386cf067e)) (q (w 0x1a3c0098651100a 0x15720b4c3bd0d86 0x354380468f8b52 0x1ae40de86c68d83) (w 0x1b0c009865102d2 0x10641f14013877a 0x23ec436416987ae 0xf6427d43bd843a))))))) (q (q (q (q (q (q (w 0x1b1e17a83cc8ca3 0x892380c4ab0acd 0x5440794869800e 0x21ce060808690db) (w 0x154a458c0310111 0x7842a848b983c6 0x212a46ac4910a56 0xcba425c22b044e)) (q (w 0xed2478c32d058e 0xc6a4a7c32f058e 0xc624a8c319055a 0xdd41e748e791ce) (w 0x25662d483fc92af 0x22324adc0010d75 0x8ac114849b12b2 0xc1419549598a46))) (q (q (w 0xf843c784c292bb 0x2586012813492bf 0xc7c27c854b0351 0x259603c89638b56) (w 0xa0a4b3c3050f25 0x95c13f496985ca 0x210e421855692d7 0x25b62c580d3079d)) (q (w 0x1e44b7c23d063d 0x25ce184831892e3 0x21a6381800510d1 0x1fd24bac309125d) (w 0x13c42a749778b16 0xa9c155831712f3 0x30e06183b692f7 0x8924bec30b0659)))) (q (q (q (w 0xaa44bd497f80de 0x212e283884a9303 0x14724c1c3350ddd 0xc430949858896) (w 0x262603b85b0930f 0x133a4c5c2e509a9 0x9e24c6c4d70586 0x9341728451047a)) (q (w 0x264625a84ce931f 0x9c4c9c2c104f5 0x9c14749958662 0x26660128224932f) (w 0x9fa4cdc23d0d89 0x23d44348895132e 0xc43e949978e06 0x1bc032499d8f9a))) (q (q (w 0x23fc1ab82250322 0x265e4cb830b065a 0x2bc07686770769 0x1c0c0d9808b0fa6) (w 0xc34196828b050e 0x94c1fc82250322 0x9fc17682ab04aa 0x2672381c9970506)) (q (w 0x9c1128191061a 0xb1c44b47038e06 0xd3c18b49979082 0x265c434830b065a) (w 0xdc41a086f6932f 0xfc24cec305062e 0x26744cb499f89ea 0x1bbc28e89978e1a))))) (q (q (q (q (w 0x1b432b47038e06 0x26760c881b48caf 0xc340da81071285 0xfc24d0c9990322) (w 0x268e1fa886d90da 0xbd414149a589ea 0x1bcc19b86f6934f 0x26a649f87038e06)) (q (w 0x21c037899912b5 0x1c0e4d4870301a6 0x25d24ccc06f051d 0x9c04549a980de) (w 0x1c0c28e870c9357 0x24dc4c186f68e07 0x13e44a988a0935b 0x84c04549af8636))) (q (q (w 0x207c0d989b1801e 0x26c40da49b389f2 0xcd437b49b18366 0x6824dac6ef0796) (w 0x17242ce88191112 0x18dc16e826d0b9e 0x26d4045801b003e 0x8ac11382290a26)) (q (w 0x6da00dc5050dde 0x1726045822b8426 0x225c00885cf802e 0x1c440e7801a8c6f) (w 0x61c31b86f3135a 0x19d44d983171362 0x1e403b82250daa 0x105c4d7806700de)))) (q (q (q (w 0x1c2437f86bb0a36 0x113c22b80ad08aa 0x18de4cb801b8e06 0xc144d488ff0449) (w 0x228231bc6370dde 0x1e42d58089004e 0x116435d81bb0daa 0x6c3868703087e)) (q (w 0x19d419d86ee8ceb 0x18dc379801b0e1a 0x18de2c387e68037 0x1aec4b2884b0da9) (w 0x17e43f287110bde 0x8a43ff898312b2 0x144420b851b0df6 0x14744a48715070e))) (q (q (w 0x11244c1401b8036 0x6e28e801b0dfe 0x6e00d83370e19 0x19d619a89310ddd) (w 0x6c38483370e1a 0x6c44086f28037 0xd3c0fc83b48e07 0x6dc0458317015e)) (q (w 0x1c0c4bf80170022 0xc14196832f058e 0x6e00d86f30772 0x1bda057c1f9036d) (w 0x256a381c01b110e 0x1c4600d86f70062 0x1f9e0fc857511b9 0xcbc043801112fd)))))) (q (q (q (q (q (w 0x1bbc19d86f3060a 0x1bdc069808b0e22 0x6e381870d0036 0xc5a381c371062d) (w 0x15c43d0471186e6 0x41c0da488986e6 0x3444d0803491bb 0x2254044808704e2)) (q (w 0x3464bf801b044a 0x14a600780110a51 0x26aa068c0d1127e 0x25fc206493f81a6) (w 0x1bcc19d86ef127e 0x25fc04440d181a2 0xc1419788ff04e2 0xcdc1a086f30dde))) (q (q (w 0x34600d80d10dee 0x1472206c28b0769 0x892137c89504de 0x1c3400d826f10ba) (w 0x252438a422581a2 0x212c2f688190ffe 0x1bfc03c85130daa 0x112437d86bb0112)) (q (w 0x8f43f2841704ee 0x1bcc33a87090a3a 0x1c3400d8229044a 0x173a00dc6f701a2) (w 0xcbc28d897f0a52 0x1bcc068870d060a 0x1bdc00d86ef066a 0x25441a78868844b)))) (q (q (q (w 0xcbc16382250b62 0xcd43798305065a 0x221c37b801b0dde 0x147200dc0d10e1a) (w 0x33c01a40d188ba 0x224043852904e2 0x8a6227851c844b 0x22a137c0791045)) (q (w 0x261c04445cf8062 0xc3c04a80648ceb 0x1aee27981b2812b 0xcc4196825d1241) (w 0x3bc0c581a68dab 0x1bce0b987d68317 0xa0c16480110401 0xf643e546fb84f2))) (q (q (w 0x91621182448dff 0x199400280070bf5 0xb8c17680048e13 0x154c463854e8e2b) (w 0x208e185892c8faf 0x20ce29181cf1065 0x154237fc4410dfd 0x1f3a425c4ef03c6)) (q (w 0x714469486986e2 0x41c0a185bd05e6 0x62435780eb020a 0x231e03985bc838b) (w 0x1d5215cc1f50571 0x712469c89d0d5e 0x28402b41c581de 0x43c48b405b80b6))))) (q (q (q (q (w 0x223429d86ad06c6 0x17b405587a30c42 0x11f4216838f1002 0x163c2c886b10d52) (w 0x6a40da81c50d3e 0x1adc29181f70d1a 0x3c435585031192 0x22743c381ef0286)) (q (w 0x62446981a70d5e 0x28628d80990d6a 0x36c28982470805 0x11f41f141c581be) (w 0x234e000869e8d1b 0x11f4400882f0a75 0x23a40a149178d56 0x1e1c44e81ef0eaa))) (q (q (w 0x12ec3378363122e 0x1acc27e81890d5e 0x19d2474c5230142 0xd04352845100f2) (w 0x1acc0c488e90d62 0x1f4a474c4170142 0xc140928921811e 0x24b60c481b51156)) (q (w 0x1ac407a835b122d 0x105c222844d087e 0x1ac422f88d2927f 0x71c06d86ab03be) (w 0x218449f86ad0352 0x1a9403c81891156 0x1aa449686a70676 0x1acc27e852311d2)))) (q (q (q (w 0x9c2de48e98142 0x1e447489a90112 0x24b4353833b0d4a 0xffa474c0a10d66) (w 0x247444b492d8936 0x193c359833f0d4e 0x1a9248ec0a111d2 0x23a4327891d068e)) (q (w 0x6c2474c0a10d66 0x6ac430812503e6 0x230a48ec1890d5e 0x247403985bd020a) (w 0x247647486b70312 0x1e449fc1bf0c9d 0x23924acc0a10d66 0x624357895910c2))) (q (q (w 0x247434f88e90d6e 0x9bc1a2864e91cb 0x28435988e50d6a 0x3ac09583bc91d3) (w 0x1aa42c581dd0d5e 0x239435a885111d2 0x4ae47486a911a6 0x231a1dec06d0b79)) (q (w 0x231e0c481b5020a 0x21ea469c1f5101d 0xae446381890d5e 0x43c1de487b8312) (w 0x193c3aa8805036a 0x1abc21386ad037e 0x1a7c05086b30312 0x1ab21dec89d10f6))))))))) (q (q (q (q (q (q (q (q (w 0x36c12182531116 0xa0c14082351036 0x13fe27f80df01b2 0xd1440dc7e90c9d) (w 0x1acc27f82f70d52 0xbde1de812b0142 0x1acc17b802d127d 0xbde43d869f0142)) (q (w 0x21ec18288ff0065 0x16f40a58110877b 0x6241de8027036a 0x24fa1dec89d10f6) (w 0x1aac17b83bd0fd2 0x21ec34f80a10d66 0x10241e0828285ef 0x1aa41828841047a))) (q (q (w 0x4ac05086b3068a 0x246a095c81b05ee 0x16f4186889504e2 0x4ae09583bd0046) (w 0x1ed419683c3010d 0x1aa4327830500f2 0x4ac3528341068e 0x16f2095c0a10d66)) (q (w 0x23bc2d5830912a6 0x1a9403c88ab10c2 0x1a9c19f833b0c9e 0x28435981890256) (w 0x14a404540a190f6 0x1a9422d86b08257 0x36c1ff81c50936 0x154217bc41701be)))) (q (q (q (w 0x16f21dec37707b6 0x1a921e1c005000e 0x110c22d86ad038a 0x1fa6182892e89ff) (w 0xffa40dc0eb0261 0x15841ff487b8106 0x222e22b851c8ac3 0x231e3558503122d)) (q (w 0x24b2472c5790d6d 0x156a474c0df01b6 0x21e2477c523070e 0x200243cc0d300f2) (w 0x62a48ec6ab08fa 0x73c337418b83a6 0x37403380770342 0x284350850501b2))) (q (q (w 0x1e5441f8318927f 0x2843508505127e 0x7e4414483f8b6a 0x1684180883e9053) (w 0x37c05086a10a0a 0x19c4337483f81ba 0x16d449f883f039e 0x1ac22dac0a10d42)) (q (w 0x1174355880108fa 0x1a84282841708ae 0x1a7c28e866f8142 0x17bc05086a10372) (w 0x1a84282891c8ce3 0x6f435948018142 0x193c05086a10ce2 0x12c44c545b58b6a))))) (q (q (q (q (w 0x19c628e86b28963 0x148c41fc9490d6d 0x64408285bc923b 0x1a7c0fc81b3036e) (w 0x1adc05086a10376 0x16d448e86b30a46 0x249c20b84fe8b6b 0x247603b808689ff)) (q (w 0x1aa435280d30b9d 0x1a7c32783370676 0x28435081bb037a 0x1ab417b88e4924f) (w 0xc0418c48e58892 0x148c463859f06b6 0x16742bc893f0d6e 0x10f440085f50bda))) (q (q (w 0x239435281c50d5a 0x37c06e851b0a3a 0x17e405086a10a0a 0x37649386b30b6a) (w 0x81435682f70a39 0x37435884ff0d6e 0x249c35985b50bf2 0x71410286ac81bb)) (q (w 0x16d42fc89310d4a 0x19c217bc9270d66 0x6e434f4301924e 0x1a840e286ad0896) (w 0x23a441f41c58142 0x71435284490d5a 0x193c17b86b10602 0x1acc2da85f901ba)))) (q (q (q (w 0x6e435040dd924e 0x105c18041c58142 0x63c0d840dd81ba 0x37404c86b485ef) (w 0x13fe259888e8603 0x189a2cfc2c107a5 0xedc183852d0812 0x18244bd82c105fa)) (q (w 0x25b449d83d302c2 0xdcc35780d30d82 0x16d603785bc82c3 0x1aa20b0c58b02c1) (w 0x6f43278161066e 0x37435a83010d66 0x37619080a10d42 0x1adc28689490d65))) (q (q (w 0x1aa206ec0dd0a22 0x1ad411a87110686 0x17e42f7866f07ca 0x1adc24d850f07fe) (w 0x1a9435685071292 0x115c230844b0d56 0x71434f894b0a3a 0x1a8406f80d901b6)) (q (w 0xc1448886b10142 0x24b206cc0dd0d4e 0x200421e86ad0a1e 0x16cc2db88190156) (w 0x244435880df01b6 0x89419740db882e 0xc641ad891708ae 0x148c06d893f0636)))))) (q (q (q (q (q (w 0x1ad428289490d6e 0x28435084170132 0x1a9c18289110d62 0x147406c864f01ba) (w 0x36e35783c281b3 0x133c26b82c303cd 0x5861bb884281bf 0x1a9c196830d0de1)) (q (w 0xd0435241c581ba 0x23fc2da8088844b 0xc140dd869f0062 0x6f432780dd0d4e) (w 0x28435080d90d66 0x89606c86b3044a 0x36c03785290511 0xe741cb80870116))) (q (q (w 0x1a7c32781c501a6 0x28435081bb037a 0x36435980dd0d4e 0x2232050c2250d52) (w 0x6c32a40d98b52 0x36e2b988d48037 0x163206ec41b1181 0x10643ff41c586da)) (q (w 0xc0600187c0844b 0x1bf21bbc5051065 0xa7414d43c38ae2 0x10f62c586c08537) (w 0x8922b8c5030b75 0xc2448442258a1e 0x16a628888ee8b1b 0x166a084c0290211)))) (q (q (q (w 0xa4403459b8a0a 0x1bc419745b38d9e 0x3ac42845b5912a 0x158628785608b6f) (w 0xf5c072850707c9 0x16ee003890e87cb 0x16962ea85a5046d 0x9022dec2af0aad)) (q (w 0x9411845d587da 0x1d8a304c4f90c26 0xff2327c50d0a26 0x3341e94655848e) (w 0x19be2c982f506ea 0x21a338c8990631 0x1844455406d80da 0x34c046461180f2))) (q (q (w 0x8b41c0831c8d3f 0x1cf2350c289052a 0x1a72352c38f0712 0x1a763528693070e) (w 0x182603c86090d41 0x112080c101025d 0x2584304461b8c36 0x3bc0ed81dd026a)) (q (w 0x854094808c8c13 0x1824018858c8d4b 0x1e435280ef026a 0x1bcc08081428b1b) (w 0x239c3508297004a 0x74c0ed84f9031a 0x6b40d581d903ba 0x48c044410180f2))))) (q (q (q (q (w 0x24d20d5c0790202 0x4b404441d388fa 0x4040d5811f0b1a 0xd0438c410180f2) (w 0xb6c392411f866e 0x167c1e741ab85be 0x1636008833083b7 0x156a2cfc88309bd)) (q (w 0x2242304c5270722 0x28401c46a18142 0x85e05082168073 0x16ba2ccc0a10b31) (w 0xd3c1d940a18142 0x138e27188668b5f 0x1a9601281050269 0x2102353c34f0769))) (q (q (w 0x1aa61b68305129e 0xf6408384410821 0x5440a384d08d57 0x126c20c85608d5b) (w 0xb6426346af87ae 0x1ace1c384de8d63 0x1d1400380050c19 0x1ade186832c8d6b)) (q (w 0x5fa156c2ad0b79 0x12f42fd44ff89fe 0x16f6279854e897b 0xd9a01fc03f0025) (w 0xcc21b3c4a70bba 0x21322eec6d504c2 0x1b060db867701fe 0x21022b7c1f30add)))) (q (q (q (w 0x1bc60fc81f7076a 0x1b2a12fc01104bd 0x148c3cd46fd8376 0xc140c484fa8f37) (w 0xcfc0de86010dca 0x10123e0c47708f2 0x90c11244818902 0x1bf637e86e48fff)) (q (w 0x1ad423e838710f9 0xa342c785910ed6 0x13ea400c2970526 0x62423b8479060a) (w 0xa4c14687c088ef 0x21e4080428d852e 0x1f063fe85b888f3 0x20ce01680cf0119))) (q (q (w 0x22241fc0010025 0x17c117484380de 0x18460c4861080bf 0xcb2426c3050e21) (w 0x6240d84867903e 0x220e00f85b890f3 0x22460888017112d 0x982460c017065d)) (q (w 0x148c29e48c7802e 0xf8c070813091ab 0x23a619a872291cb 0x20c0b4811507fd) (w 0x18ac31686cb0bde 0x200447485a908c2 0xf5c281851d082e 0x1dac24d847d0a1e))))))) (q (q (q (q (q (q (w 0x20062bc87770b1e 0x1c8c16c895507d1 0x148c3af851d082e 0x17c448f48ef88fa) (w 0x186430f86211032 0x2624342490987ae 0x242429d835b06c6 0x1cd447784610d96)) (q (w 0x147428184171002 0x126c23e850f0a46 0x15e43bb858f0ed6 0x25243bb46858ebe) (w 0x7dc41881b6921f 0xc1442083b5065e 0xa5c14988e90e6a 0x1124225883f0e8a))) (q (q (w 0x20c628e890f0ab2 0x1daa23bc4770e69 0x200439a476b9222 0x115c230875311de) (w 0x15e43bb851d0ebe 0x16143b985910e8a 0xc0444186409003 0x3f406081710116)) (q (w 0xa5c1498383076a 0xb6440086cb0a1e 0x115439183350e6a 0x16443a286850ea6) (w 0x1dac2bc87770936 0x16143b988310ebe 0x210428e84170a36 0x115439183350e6a)))) (q (q (q (w 0x1d1428e86850ea6 0x146c2c287730b22 0xd0c39146419062 0x1e1c106890b08aa) (w 0x190433281b90dca 0x16443a288010d96 0x4fc418876b0a36 0x7c045413f8a3a)) (q (w 0x1a1600a82608c83 0x14141eb80e50d19 0xe2c252855a8d1b 0x14940e4853c8717) (w 0xd7416980a08393 0x1496291888c894b 0x4fc3b7828d0cc9 0x942dc806f051b))) (q (q (w 0xfe22adc08b010e 0x20fa2dcc27504e2 0x1d1414680d30ab6 0x223427283fe851b) (w 0xcdc3b744e58936 0xffa2adc28d027e 0x11da0acc15902b6 0x4fc3b786fd0ab6)) (q (w 0x6dc08287c0827f 0xee414b82930de2 0x4fc2ad8735051a 0x56e064891c827f) (w 0xa360ee858b0e1d 0x88a08ac11511b1 0x235a149c1dd0b16 0x43c2094297827e))))) (q (q (q (q (w 0x148446581b288ef 0x7bc0fa81428a43 0xfda2adc13f0366 0x11441fc46658922) (w 0x7e43d546cb890a 0x1bc627987f88dcb 0xfc237ec1f90ad5 0x10ec1f8470f89de)) (q (w 0x1cd624880f28e47 0x7ca391c3d90e45 0x4fc0a141f3827e 0x14d609f85348287) (w 0xa620f8c13f03e1 0x4fc2cb4299827e 0x1d1609f87548b2f 0x22a20eac13f03a9))) (q (q (w 0x4fc0534753827e 0x1d5609f888e814f 0x19da071c13f01c5 0x4fc3834677827e) (w 0x53609f814c8e0f 0x120bbc13f02ed 0x4fc0034005827e 0x185e09f8616800f)) (q (w 0x6023afc13f0f39 0x4fc4764181827e 0x67e09f819e8ed7 0x213a058c13f0161) (w 0x4fc47a476f827e 0x10f609f843c8ee7 0x1bca3bbc13f0fad 0x4fc38a46f3827e)))) (q (q (q (w 0x16ee09f85ba8e2b 0x40a2b7c13f0add 0x4fc27f4103827e 0x4fe09f86c089ff) (w 0x1eec32e80c50c99 0x324069867c8d83 0xc422f89a68f3b 0x1c002860e8f77)) (q (w 0x3b424483f28f83 0x12241fc43f388a6 0xef23ebc45301da 0x1bcc0a6818b0a5e) (w 0xa4c3ed8173097e 0x7bc379418b83ba 0x1c12149c223043e 0xa4c0eb87550de6))) (q (q (w 0x12fe01886bc877b 0x1f822b6c4990ad9 0x11f41f346bd88be 0x5d40be81428e0b) (w 0x5f6077885882eb 0x7e410e817b027d 0x4fe0f9813e8fb7 0x200617a845f09a9)) (q (w 0x50a418c19111b9 0x127c263484f83de 0x237427b87ca893f 0x62e2c5818a9107) (w 0x61422f86fb1001 0x20b6082882c911f 0x1aaa427c1f5109d 0x1dba355c6ff08ea)))))) (q (q (q (q (q (w 0x111c44146ff8b26 0x114c242870e8edf 0x374330470f9266 0x79a06ec0fb020e) (w 0x17643a8488385ca 0x7522ecc0e101de 0x1d4e149875302e6 0x156a454c4750821)) (q (w 0x1d12430c18910c2 0x4d2465c1890572 0x112c28c425f84be 0x219607688648a33) (w 0x17420c5c0d30315 0x30c1e648d7804a 0xa1c14582ab07a6 0x1912061c6270a9e))) (q (q (w 0x1fc07148e985be 0x38e066875280ff 0x1d4e243823b07f1 0x1e64164817504bd) (w 0x41c46e876f031e 0xa0c15f820082eb 0x91c112425f84fe 0x23b644d822e8edf)) (q (w 0x1e6608387990361 0xbd425f85350f75 0x14d617883d2897f 0x79a3ddc2ef09ad) (w 0x84435242e985d2 0x1b943c048ef8ff6 0x242e1c1839511eb 0x122c487c84f0439)))) (q (q (q (w 0x57c0a64917830a 0x36e06d81f2829b 0x22bc1ed415f8ad6 0x15a4166870a923f) (w 0x6e4009470b8a56 0x19562898654924f 0x1352496c16704c5 0x1cd41fa493b895a)) (q (w 0x10ac3bc43f587e2 0x6ec00947358eae 0x252e3798134927f 0xa620bfc4b902fd) (w 0x40c4a54299909e 0x20643d184e48207 0x27c01d80388973 0xee45484128073))) (q (q (w 0x16dc454c84f0361 0x5fa4a7c189020e 0x5fe3aa81e103e6 0x172a4acc5b7109d) (w 0x21224adc007000a 0xb9449d48498476 0x259624581429277 0x13bc297810d0aae)) (q (w 0x1114393497b8aa6 0x229c0b444438886 0x123c1bf854e914f 0x153c155862686ff) (w 0x1d4e228875292ff 0x18221f2c41f07c9 0x142449146098a22 0x1e6e287879a9307))))) (q (q (q (q (w 0x1a3223fc50508fd 0x143c1c5468d8832 0x1c1628187048717 0x20a237fc0cd0dfd) (w 0x140c43b48298afa 0x245e2c4891690ef 0x139225cc50f0971 0x13cc29044e58a1e)) (q (w 0x1f6e2b987da8a43 0x229a0bac44702e9 0x109448448a78832 0x155c29789649213) (w 0x11543ad49658aa6 0xdac06149878e56 0xe6c1e7498b8a5a 0x13dc0d9439b86d6))) (q (q (w 0x268612b822e932f 0x269e32f841b0cc1 0x26b600280070465 0x145a4d7c4ef0aa5) (w 0x14b431345178b06 0x10fc11e83f48b07 0xc2440149b187b2 0x7e438549b380e2)) (q (w 0x26de0bf87b2936b 0x1d5410a84af09a9 0xbd43ee844512f6 0xfa10ac58b06e6) (w 0x18743d044af8132 0x10fc422461d8a56 0x8fc1fb497b87b2 0x53411149b9891e)))) (q (q (q (w 0x54407c414d843e 0xdb448249bb8262 0x14b43c98614920b 0x26843e549bd89e2) (w 0x14624dfc4f70322 0x245c26b49c18b0a 0xce43a44917830a 0x5d24e2c9c11387)) (q (w 0x1d423a4175842a 0x26bc27984110f96 0x203a03ac1070aa6 0x1d4208c7550416) (w 0xef41b989b702ea 0x113418941758b16 0xc844e089c502ea 0x8bc3e54175895e))) (q (q (w 0x1be42de44758466 0x1f6a2dec4f309f2 0xcfc0ba417f82fe 0x26fc10581b082eb) (w 0x162c1b98075077a 0x196432e844d042a 0x5fc083833b066e 0x19a203ac4af02ea)) (q (w 0x12bc0ba8075130a 0xc2445c807c80eb 0xdcc204831f09e2 0x201a0bac23d0b16) (w 0x22bc384417f80e2 0x193436083a50736 0xc4a10ac58b0772 0x8fc2dd439b867e)))))))) (q (q (q (q (q (q (q (w 0x162c066814c895f 0x10b438e41e383c6 0xeca219c4330e4a 0x623e5c2870516) (w 0x96e12d8415059e 0x532167c06f0c19 0x8b4388414d8b16 0x143edc0070462)) (q (w 0xf4c0ed81c505e2 0x34c2c383730fba 0x12a62cc84a8838b 0x42e3aa820b0215) (w 0x8f4228899f125d 0xc1c18b4587890a 0x1bc2e9459986da 0x267e0de8666901f))) (q (q (w 0x67a01fc193007d 0x3ac0d349af8182 0x7840f984fe936f 0x8c403e831c83e7) (w 0x123c2578007000a 0x13fe1be88b8863b 0x24cc387852d095d 0x22e619d871a8e1f)) (q (w 0x19724dfc2cd09a5 0x1d544b249c1837e 0x27160de865c92cb 0x271e1b683790d69) (w 0x26460c289910ea9 0x19624e4c8d312c9 0x1e324e5c33f0676 0x8c4388478d81a6)))) (q (q (q (w 0xe6430b84af000e 0x2224247837312da 0x185e11683168733 0x13c40378981000a) (w 0x30c31483d31316 0x76a061c37301a6 0xe644bf488981a6 0xe6629583730f1a)) (q (w 0x4fe1b9861d027d 0xa5e3fa85b7052d 0x1fd407784f3034d 0xb341e645b783ba) (w 0xb3612782e3081e 0x1e4c14183090b65 0x10dc157842b0e4e 0xdcc313897f0eae))) (q (q (w 0x30a30ec4170ef2 0x22f2061c3731112 0x13cc0ee89b707b6 0xf321edc3730c4e) (w 0xb344de43cd85da 0x153a166c37309de 0x10643b182cd0c3a 0x105c3bc83730eae)) (q (w 0x18760e28660859b 0x154c1f584f10e21 0x1c421f5c373117a 0xdcc257831d12f2) (w 0x1fd600282308f1b 0x1c444d984f106fe 0x145a1bfc4af0f1a 0x34c25f43eb87d6))))) (q (q (q (q (w 0x145e19b88b8897f 0x1b723c6c0cf033d 0x9be49f865d04de 0x9ba45cc4451275) (w 0x1922137c337067e 0x157e3be88cd0abe 0x12e2324c9010aa5 0x33c41d48cd81f6)) (q (w 0x182624d86089077 0xa0a480c06f0ba1 0x24ee11e803108b2 0x9f2424c4f51091) (w 0x1fba13ec459047a 0x25b60ee89590b12 0x21424bcc4591089 0x268413f497f81de))) (q (q (w 0x262e01889a9047a 0x268615582a707e1 0x108633084210ccd 0x80400288490f25) (w 0x24ec2cc827f057e 0xbda424c23d0062 0x1d217bc94b03de 0x1d24a5c081129e)) (q (w 0x26ce4bd898b01de 0xf4c4c0843d05f9 0x27361b980d31112 0x9e24e7c83f04dd) (w 0x19b24e8c2830022 0x10c42aa49d38fd6 0x944002848f1372 0x183c013871504f6)))) (q (q (q (w 0x13c411e859912e2 0xdcc204830909ea 0x84c475812e9373 0x26ac427820f0416) (w 0x22416781050ff6 0x9ea475c031066e 0x4141288019058a 0xc44588315059e)) (q (w 0x145c4758337138e 0x23ae4e783370cba 0x27262c483731391 0x30a4eac8eb139e) (w 0xdcc2c588890732 0x275447583210187 0x18b404180dc8733 0x1e4c3138521036a))) (q (q (w 0x64c0f1807d0612 0x199c24d865f0a1a 0xe5431483730b7a 0x162c09f866d042a) (w 0x77411c8648827f 0x272c09f865307b6 0xdcc4ea83990b16 0x4fe19f89cf11d6)) (q (w 0x1c3a0f1c06f11ad 0x114c1b986371322 0x11644244215890a 0xc8432e85170733) (w 0x143609f89cf066e 0xef210ac5890429 0x18de4e7858b01a6 0x64c31b81751395)))))) (q (q (q (q (q (w 0x1b6231bc13f0a1a 0x143431b833b0316 0xc844e7813f0732 0x16de2c585b68317) (w 0x1c3e20484f512f1 0x62c32980ef1396 0x273c31b850d06e6 0x273209fc33f027e)) (q (w 0x1874061858b0732 0xcdc3a089cf0642 0x50a0c5c13f0cc2 0x14bc4db86f311f6) (w 0x7744bb839989e6 0x273c2c581bd0dc2 0x4fc19b874106e6 0xb3c458413f8316))) (q (q (w 0x197408085170212 0x252c1378337027e 0x20fc084c13f04de 0xc840e280c28317) (w 0x30e084813f00ea 0x62c061894f027d 0x42608388788187 0x40a0c5c83f0a2d)) (q (w 0x260417e81d70056 0x34c44483d3029a 0x85403a83730b16 0xf6422088650a2e) (w 0xae0c5813f0186 0x62c01583730b6d 0x26c2015c0c30a2e 0x30c09f843f1366)))) (q (q (q (w 0x26e413741038056 0x30c09f843f1366 0x53608181930056 0x26cc19b89c10d85) (w 0x30c09f802b087e 0x95c13c414d829a 0x166403982310e2a 0x5341b980f50812)) (q (w 0xfc44d984910206 0xac4bd823d087e 0xae09f80c307b2 0x30e3a483350e4d) (w 0x147c06140f58b0a 0x119a081c02b01ea 0x40e08184690a02 0x3d601580f50a35))) (q (q (w 0x30a081c83f0205 0xce432c413f8056 0x2544120414d866a 0x1e40d484f90b56) (w 0x13e447c88aa8317 0x7942a587b5063e 0x75e28e80790316 0x4fa0f2c80f010d)) (q (w 0x50a07ac83f01ea 0x14cc086840f0aca 0x1dac2b484ef0a62 0x4360fc857d0956) (w 0x4fe28e844b124d 0x16fa10ac1bd0dc5 0x16fa137c005000e 0x119e2ba81911182))))) (q (q (q (q (w 0x11a60fc87f9036e 0xd6c1b189890d05 0x1ccc23487748a03 0x143629485be88d3) (w 0x34c043808b00d6 0x1b4228fc1cf0d06 0x1b22297c38303d2 0xffc12184270b6a)) (q (w 0x109e237846d080e 0x219c0f4838309bd 0x119c0d944df836e 0x1d74182808e88cf) (w 0x11b423784170ac2 0x6bc0f480fb0a3a 0x1a3c20041af88ce 0x105c205875d0a1e))) (q (q (w 0xe0c19882430a3a 0x11bc2368471035e 0x6be23381e901f6 0x14ec28f85010e85) (w 0x137c3158795102e 0x6d40c486e30a0a 0x11ac04c8771035e 0x22a0d7c46d08e2)) (q (w 0x24fc3b644018a1a 0x1002205c113035e 0x227c390446780da 0x34c3a145018682) (w 0x109c3ae84670a02 0x3ec2ae862d0106 0x6243c381b503d2 0x1db4284846d08e2)))) (q (q (q (w 0x34c2004427835e 0xc344a144679062 0x34c04585cf0802 0x23fc2df440188ce) (w 0x22c4182806f08cf 0x10043a183410e42 0x109c371840b0d92 0x23da0d7c1af0eda)) (q (w 0x21043994401895a 0x486090821c8817 0x21440ee858b0362 0x6f4371818912b2) (w 0x109e41f89370eda 0x8b2256c5d910b1 0x94c1778279112a 0x106c39087690eba))) (q (q (w 0x12b420b842f0852 0x20fc0be85d70ea2 0x14f40e382150312 0x260c31585ef0f2a) (w 0x1dc4443876d09fa 0x11b4238846b084e 0xe741cb826f0cc6 0x11a40d7840b0706)) (q (w 0xd0c390417d8e66 0x20c0488406842b 0x1adc1c188570c5a 0x1d7428785bf0322) (w 0x11b4121825304aa 0x2254233409188de 0x1d0c10a83050122 0x11a40d7866302fa))))))) (q (q (q (q (q (q (w 0x79c35640918e66 0x5f609d828705de 0xc5a0d7c38d077d 0x10e43584215934a) (w 0xcbc1d7826084df 0x7842ab438d865a 0x10442a944078916 0x20fc1b5852d0b16)) (q (w 0x196c0de873886d7 0x109e28d839a8817 0xdac2c583bd107d 0x10a61de870686d7) (w 0x153c3ee81e1123d 0x162c1b981030aa6 0x162c1de842900ea 0x3c4427821e83c3))) (q (q (w 0xc72233c85103ba 0xdcc27f854f03b6 0x162c1b581e108ce 0x13cc2f9875483c3) (w 0xc4c334431d8b16 0xdcc204831d07d6 0x7842c584f10056 0x24dc0ed89bc8627)) (q (w 0x1d401583730206 0xef40f083130852 0xfbc32441038b16 0x162c42881dd117a) (w 0x5d421341e186e6 0x24dc334858b03c2 0x162c21341758056 0x18b407d887a83c3)))) (q (q (q (w 0x1e04290849b036a 0xc243c983c30c4e 0x16f43bc862900fa 0x162c41f89c9059a) (w 0x24dc3ab83d706e6 0x1d4327876303c2 0x1edc4858175019a 0xac08186690772)) (q (w 0x7741cc4103926e 0x5d40818977051a 0xcaa081c58b06e6 0x1f408e4175849a) (w 0xe741bf411d860a 0x1ce40f0c305065a 0x25fc0de86da851b 0x25fc14681e10cb6))) (q (q (w 0x20fc081836b0b16 0x6f432d41e1926e 0x24dc081840a851b 0x162c14b81030db6) (w 0xf6a081c373107e 0x162c0ee896d055a 0x82c1568006852f 0x64435b81b3073a)) (q (w 0xa5c07183bd023a 0x162c0f08103109a 0x134a081c83f06d6 0xe740ba411d8592) (w 0xdcc0ed87da82eb 0xdac2c589ab115e 0x1d520f0c10301a6 0xf4c17e816102ba))))) (q (q (q (q (w 0x784069858b03b6 0xdcc081843d038a 0x150426c85448207 0x8f422c83f882bb) (w 0x12dc12c840e82c3 0x20c08a83e2838b 0x21f4315862d0bde 0x140c1eb85250936)) (q (w 0x13e44a8411588fa 0xc340c8806483b7 0xa5e1b188be83c3 0x20f2156c18f0301) (w 0x83c4d542cd82da 0x262c12f87fb0d4a 0xbf60188459047a 0x62446589b7109d))) (q (q (w 0x113c4d143138f0e 0xdae2578240863b 0xdfe18f835b02b9 0xdfa1ccc3050d45) (w 0x2821bfc23507be 0xafc13042bd857a 0xf4e1b888ac8787 0x168431783230a49)) (q (w 0x148c3b785f90bfa 0x107c08a43db87ae 0xfae4a481c087bf 0x361ff800d07f9) (w 0xfbe41f85910f85 0x17ea1fec37500f9 0xda41e743ff837e 0x6f42fd43cf872e)))) (q (q (q (w 0x109e1d088408817 0x10a6118822f065d 0xf8221ec44b08e9 0x91405043e184ce) (w 0x103c0b38348848b 0x1d140d441678826 0x6f440343498312 0x6c40908858881f)) (q (w 0x1bf2090c1891196 0x165a227c1f90d76 0xdd418b446788aa 0x1dc0dc85fa88d3) (w 0xa2414a85370702 0x8c418b831b0002 0x2642e6446b845a 0x6ec403446b88d6))) (q (q (w 0x8c430b446b88d6 0x9fc01782fe88df 0x1dc205447184f2 0x1184403802b0702) (w 0x8bc11684c108e2 0xa544ad84290c02 0x11ac2e18289051e 0x7e42b6440b88de)) (q (w 0x18842e886070986 0x171c23e815d126a 0xf041e3841708b2 0xc413d827f05a2) (w 0x2403e8505039e 0x102c38883750b9a 0x8c4117822d0636 0x11ac2e1819312b6)))))) (q (q (q (q (q (w 0xa24147846f06b6 0xc41fe4009852a 0x113413f84710636 0x130423780090bd2) (w 0x256c118822f045a 0x64c144828f052a 0xc5a004c46b0b86 0x1f0c13c8471078e)) (q (w 0x8c4117822d0982 0xa3c14a895b08c2 0xcfc2fd43c18512 0xf0440385ab078f) (w 0x10a43008231045a 0x183c144828f052a 0x16ac1ff43c18012 0x183c2e18231045a))) (q (q (w 0xfaa1fec3c10012 0x130411684670386 0x183c0c484fb0782 0xa3c14a895b0012) (w 0x185411982310512 0xa24147829507fa 0x151c28d41c38a6e 0xac30a83170312)) (q (w 0x8b411981c30b9a 0xa5421486010462 0x243078289051e 0x70e22b85968013) (w 0x8c42d5833d0bf5 0x10a43008009045a 0xf0614a8289051e 0x16840b481990a79)))) (q (q (q (w 0x1dbc2fc85ef0f2a 0x144c23e85050a46 0x25242e8419987ae 0x10a430085e90332) (w 0x183c0048295051e 0x14dc0e185c70782 0x1304119822d0512 0x14642bc81668333)) (q (w 0xa3c11781990896 0x1ad20b3c4c10466 0x180449b8199866a 0xa54144828f0852) (w 0x59e0b385cd0012 0x18021e0c7110d69 0xa24147842907b6 0x136c27084eb052a))) (q (q (w 0x15dc0cc43db8012 0x10a430083db0ba2 0x59c0048295051e 0xa240e185c70b9a) (w 0x59e2608233045a 0x59e0b3843d0bd1 0x66621483350c01 0x2414a8289051e)) (q (w 0x8b414a81670782 0x20fc1188289051e 0x59c0cc86b482cf 0x2414a8289051e) (w 0x10a419d860082cf 0x201c14a8289051e 0x176a004c00902ce 0x942ed401f803e))))) (q (q (q (w 0x24c4419855e82cf 0x25442ea831a8333 0x7740c541ad835a 0x2220e1c0ef0fca) (w 0x258c1f681d704ee 0x70e0e1851b0a3a 0x11f4382878f0331 0xfb43be874d0eb6)) (q (w 0x105c22d83cb046a 0x14743da85ab035a 0x384452854309f2 0x146c36981c30f06) (w 0x6b647c851c8333 0x6640e1c93d0a35 0x23410c851a8333 0x1474230812d0316))) (q (q (w 0x1bb43f5819901de 0xc1419e873c8317 0x1474230872b0bee 0xd7c1b280a08333) (w 0x1742050c1cb03a2 0x66403981a30bae 0x62c33686ed01de 0x43a641998f02)) (q (w 0x72e00086d28347 0xc140e8c3390e79 0x6b43a6866d0636 0x1e040a781a50396) (w 0x6b612c8400834b 0x4ec0a3815101bd 0x1bf 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1843241),(2,119860593524871),(3,119860593524883),(4,9798991985),(6,59489565169092874325779411905010057288),(9,1376296),(13,548888),(15,7895895594564756512854),(21,16979533911),(28,3166850113202627106908418604445470220431294481),(29,76775645027646455489609894),(31,136350717378613),(33,66800826099900788803485832),(34,14020088513050473963580),(35,2535603290470878943056945564057636),(38,136349642825769),(39,14430126151),(42,1035950524204638342),(44,139654620700759),(45,62870636581021727692275848),(47,109411810058374),(54,99516540985491),(58,1139537711398584407),(63,9445881516150320627871),(65,3449191),(71,1049465721200459954),(72,876630),(74,986386185466314899),(76,2072825),(80,309517049787010571166800003101),(83,140753663074464),(84,5760439563852157033776580529463316),(85,3481957),(86,16711999717),(87,2089126),(88,17114833056),(97,1117015866312949847),(104,16712081577),(108,13245334269153927553118),(109,140204712960191),(110,886416151406108129200591118360),(111,77380624486820780614983845),(113,140752589234333),(122,139101644062807),(126,2576175540341064627155384631164976),(128,123157450399897),(129,2072801),(132,127006345175209),(133,139100905808007),(134,140203907678439),(138,2576175540341064600133237581004841),(142,77380144848943670346965168),(143,117661166936161),(144,140750240522409),(149,118208238657671),(156,125906699329709),(159,136904700239897),(161,12483674284),(164,14093884498192089202719),(165,127008023060627),(166,109961364119639),(172,108203214755541699262930991),(173,1286297),(174,1711436585126035516),(175,9445881522749269909726),(176,1062975419631083684),(178,113260906135695),(179,7895967656007152246870),(180,107598678099293235598630948),(186,1013428127752904905),(187,12483698833),(190,628946386297930151885490462885),(191,1116979029250982008),(192,16174760113),(197,9372067476471645454388),(204,9371707188499643826228),(207,16980517024),(209,139646433230889),(210,628930668380428021017426772088),(213,1080973868241920017),(214,8892375605650516533455),(215,106389051208812818512216095),(224,1144052860663316666),(225,136901882486932),(226,9408884439714182652111),(228,14020088509751603191861),(232,1144031961552789529),(233,2576175539736601690325922993635408),(234,12685000861),(237,13758783636),(239,38388006967746293205008422),(240,118207835963539),(241,9371707181904117702782),(242,1080951881767895152),(243,1144045712428351662),(248,12819202207),(249,140204713058493),(253,10671562888),(256,1035945575865442438),(258,16712081639),(259,119688342092277903713206338),(260,1085493419378811016),(266,8560320695475333660840),(267,314470321470415540720478142508),(274,13208440776058035019846),(276,16712081637),(277,17248338081),(278,13221642374),(279,13355860102),(280,14161166470),(281,15234908294),(283,1459208065542299652),(288,125358017413317),(290,32702415033070910310111986987623380248706257633324),(293,108203214755541699263078479),(301,8523413689380193239175),(303,70126184003803232857030790),(304,1035941177416278150),(305,1080995317645164718),(311,111225344864155832655675433),(318,8449545644995675234440),(322,14499618272979467206722),(324,13758513286),(326,963853891261874229),(327,13892731014),(329,140750106206368),(330,14698037382),(331,21104030021522241194728415153336221725),(332,1892524),(333,37783433336941040001228877),(337,3137893),(342,16174702769),(345,1153061708312854694),(348,11946811561),(350,2150170653798176453410861072367660),(358,15348488268590047101008),(359,1008890439170834528),(368,2271892346101135253292025345753104),(372,76775681952659250477670574),(377,15436906723),(379,127554691580040),(381,8855446076609772716231),(382,1031441975902281881),(384,126458267238547),(393,1482921),(398,75264524633102766765932712),(404,1135011022027219100),(420,12148129940),(422,129661795582611912733114394),(435,262472305979671133941301526556),(437,981897982156275909),(443,14020097521897922011165),(447,114853413662641073013882917),(450,1144034165945630846),(453,14093884496543895789647),(454,8486470663288422391942),(460,126458267238534),(461,136352864329753),(466,9445746389468392456351),(478,140754468282528),(481,1035942826683719814),(483,684627416702722135),(484,1482918),(486,9445746397716005101769),(487,1153045214363574432),(489,1153045213423935648),(495,314474553264290111771061764137),(496,7220825053633943386428761229041735),(498,13134545706772720951337),(500,314473646385435442613838397520),(503,16711950537),(505,1085493419445690537),(506,76473118411324069168709800),(515,1153060609002799277),(516,125908847050953),(518,9371954918370355814558),(519,1116972980929732633),(520,139100905873569),(528,8855473066865884733464),(531,15101255839),(532,14429601926),(536,103915929796773),(537,1080989268317118505),(539,1117018059497611305),(545,1085495618804056136),(551,17181958366),(562,16711983305),(564,123709152592029),(569,1135037413527748780),(571,1044962122311188615),(572,110513066680473),(575,14020088513050473570349),(576,886432171443952325678225743910),(585,1135039063399170220),(586,1144045712428294318),(587,136905372737737),(590,14093884491596093440062),(591,111225344837137533896097839),(594,170159960956085300133604519592278347857964),(595,14352044320389790793794),(596,277332120402588641210264829996),(599,125908712800453),(600,77380661380308926490812592),(604,124826276857169123925016614),(605,99517748977817),(606,69822882466588919430529048),(607,9445818456958035107993),(623,1720493266296627310),(625,1720444882952634419),(626,945894393560867997995703713830),(630,128150638416193211930918962),(651,123158725075031),(656,1720513054888607838),(658,14093884498193834369118),(660,14429528199),(663,14429184063),(666,9445818456959310471328),(673,103366241173657),(685,1458348),(689,9150553446643297149048),(695,1148555359906676908),(696,940942028867007175288410374204),(698,1728702),(705,77380587588826833874542796),(707,1139543212245459092),(710,122060220211335),(715,76171182117838041390874820),(716,16980336836),(717,314474553264218049226603929629),(718,3547445),(719,314470926191642825358326612016),(720,126035018231867610875183154),(721,3547421),(722,262470492037476336092465086468),(723,3252551),(724,14093884498193632993367),(725,115461875736729),(726,2535603292889062655211326757535792),(727,8265145769249180598430),(728,14765711508),(729,9150490364358582796328),(730,14430027945),(732,8707894637619850805385),(733,119860593524933),(740,141298385494152),(741,109960961769544),(743,110512261300377),(744,139647775719550),(745,131951194325104),(747,11946762375),(749,117657543163990),(750,999917328602300550),(751,12617949331),(755,3514721),(759,3416421),(760,3449189),(763,125358420066452),(765,83572682702872),(766,3481959),(771,3481969),(772,14093884491596093415511),(773,16711999689),(774,123155101302880),(775,98965845491764),(776,125356473647257),(777,1026920232789541012),(778,1117012568181407864),(781,63145550647122476797166260155119534116),(787,77380587633869427754893516),(794,950370032562618505),(796,8855337954475728314409),(800,87971199066247),(807,136354877857879),(808,1126026915805282482),(810,108202919607636519910301769),(811,1031423831812808851),(818,9335083949869669654692),(823,132506252288157),(824,990907380098572422),(825,84122639171612),(826,8412620620654405951636),(827,17114218668),(834,1035941177416278159),(838,107599010140683813456879657),(846,1144031963700273247),(847,123705326993544),(848,2150128559605231334346751075393563),(849,1035946125889699974),(851,9371954918371362455710),(852,9372085523310312087710),(853,9372026980363983503529),(854,8892402627796626940069),(855,38387564200851427920691238),(857,14093884489946423287870),(858,1008926177124515936),(859,14899929235),(862,77380144848953015792959657),(864,88517128732696),(866,14765711556),(867,9445818456959444811977),(869,9335137994714801275044),(874,15503966423),(875,8855473082259450224692),(882,17114833118),(888,2089211),(889,12483698857),(890,9445818456959444811983),(892,633901773896658357116427010258),(893,72241878047169870420320452),(895,16175079581),(896,9445881521099398504670),(897,123709152665796),(898,107599010140684363212816420),(900,981897982155882520),(901,1153061709319626942),(903,1031445274437165220),(905,1458335),(906,1013429776953188487),(907,1153060605445120093),(913,1085497268072390852),(922,9150666049822886010953),(930,12685058222),(937,1085493418036633764),(938,16980091054),(943,140203907596460),(949,140203907670193),(951,108203546837467422882717769),(953,981902929958609095),(955,9445872513898734149806),(962,77078171589914098054824056),(963,1556661),(964,14093884498194169839678),(965,7674777890300112208007),(966,139104395403409),(968,1148536116574019785),(970,3416445),(971,14056855885013754445856),(972,1071984270166704297),(973,14093884498193834369086),(974,88520954478620),(975,111225787599528250737033264),(976,1153061709319864540),(977,3383679),(978,3137917),(979,314474553190408551085338230815),(980,123709488226505),(981,140204712902846),(982,2535603292889062664220725840937040),(983,141303955292256),(984,108203214782563847118823494),(985,140204712886460),(987,1116981226327769118),(988,141295700902008),(989,77380144848956864352297136),(990,84121767116830),(991,17114521759),(992,981897982156111924),(994,93092785762510957579747364),(995,8596867351469420511256),(996,8707894651363880632489),(997,1008928926440464542),(998,127008023134409),(999,120960373596361),(1000,140204713017532),(1001,1035946125889519784),(1002,140754200436937),(1003,1085493417432424617),(1004,120960038019220),(1006,9445818456959310438560),(1007,900804048113434676),(1008,77380144848956865694474416),(1009,3023207),(1010,16711753897),(1011,17114603735),(1012,125908511432852),(1014,13577871053491706593360),(1015,1153054008510218409),(1016,118210990497938),(1017,1458239),(1018,981900731069595794),(1019,1153061704151851161),(1020,2089138),(1021,12752068743),(1022,1556627),(1023,13208765042928458195045),(1024,77380144857960215047700649),(1025,139102315061396),(1026,12617949332),(1027,136349240836216),(1028,120959433678995),(1029,112713432014995),(1030,8855464059666629992472),(1032,810736453881167924),(1033,963858841211764822),(1034,107599010140684363347304516),(1036,3383655),(1037,8560104498502420471974),(1038,14020097521898996146236),(1039,1728678),(1040,76171477301769266433228960),(1041,140202431144134),(1042,77380661380308928101482672),(1043,9224371956933029240979),(1044,140203907162272),(1045,703187724824897537175839735820),(1046,1085478022457393287),(1047,3121509),(1048,15503532179),(1050,1017935026519163058),(1051,112713432014996),(1052,106389051217826614903808017),(1053,13490135185),(1055,1843368),(1056,1818839),(1057,10268860552),(1058,1044961022799585444),(1059,3449161),(1060,626467786062473783473385840793),(1061,1153060608667312285),(1063,1564844),(1065,140754602655920),(1066,140750106255527),(1068,12617949348),(1069,77682671415708311308050484),(1070,14430052487),(1071,13614134027244725207072),(1072,1482900),(1073,900799097895395409),(1075,14899929254),(1076,123709152665801),(1077,14093623317),(1078,70126147164355531113824421),(1079,1148555359906676895),(1080,62870636653085369849487502),(1081,10671562900),(1082,16779067539),(1083,14020088513050473963612),(1087,2576168112700828905866535981408297),(1088,14430011540),(1089,76775681952659249403863214),(1090,9445818464106941358256),(1091,2040033),(1093,16711983273),(1094,14093884496544566927454),(1095,5192893615155299808382027507990697),(1096,1035946123473518759),(1097,13171538285660035973180),(1098,14430027923),(1099,1761478),(1100,109413554888838),(1101,13356122247),(1102,1482927),(1103,15503909065),(1104,126457998540934),(1105,91819959591047),(1106,12148015257),(1107,287236245327382478658266857508),(1108,11946786982),(1113,9445818456958974943392),(1114,127006345150639),(1115,108206203191132585085149222),(1116,9445818460256972906672),(1117,123709756727494),(1119,2576175539736601708340870654853168),(1120,118211594215559),(1121,17114218662),(1122,15503605895),(1123,1035941177416278183),(1124,2089141),(1125,12685058217),(1126,124827752659750363341840478),(1127,7895855044022208176169),(1128,41209272804524322362035595350922215484),(1129,1433769),(1130,14020097521899197530172),(1132,108203214782563847118823462),(1133,11946500231),(1134,15503605929),(1135,1359935),(1136,516135),(1137,11946737727),(1138,59155351767262780600931854200850915426),(1139,9298167939327006572692),(1140,9150233644884560715857),(1142,13356122258),(1143,1157552658925691015),(1144,14430126287),(1145,9298239956233342033961),(1146,1139547060065779832),(1150,1148548762098712766),(1151,118211594494087),(1152,1143998427991949438),(1153,1482909),(1154,1139547059999326328),(1155,9150670547930928717944),(1156,7727890247903576009709022910128169),(1158,9445872513900143411373),(1159,140750106263724),(1160,2040049),(1161,1153024870512304273),(1162,127008023134343),(1163,77380587593332631719608489),(1164,2292179711696774801765023678332960),(1165,115461875736723),(1166,10738704537),(1168,1049456924771631272),(1169,14093884498194169970782),(1170,9445881521099398168751),(1171,11274723353),(1172,1049460773398061237),(1173,136352864411673),(1174,1080995317645164711),(1175,125908175888532),(1176,16712081609),(1177,9445872513900143747292),(1178,2576175539736601708340871393149008),(1180,10738671763),(1181,1031438677367398553),(1183,11275280437),(1184,1035941177416278153),(1185,8486515702034146590857),(1186,77380144830940816776732848),(1187,130870499888153826834022420),(1188,2089209),(1190,1121511769426305172),(1192,14094540948),(1193,97866803740807),(1194,1761375),(1195,1153045214564450461),(1196,139101040189609),(1198,14899929286),(1199,2353039321721917269672125079879748),(1200,8560081976655523029127),(1202,1153060609002799278),(1203,139102650998985),(1204,8892375592454497796232),(1205,8560329692229227577479),(1207,125908846977172),(1208,1031445274437263513),(1209,14765162643),(1210,125907571474579),(1212,1031448572972048548),(1213,127008962584740),(1214,14899962071),(1218,16711999657),(1219,9372067513853228646472),(1221,8560329707622726181017),(1222,9445818463007429746864),(1223,1085493418707771593),(1225,8228180212511533465736),(1226,64987400661665223802036359),(1227,1859774),(1228,113809722351750),(1229,125908847091913),(1230,1360019),(1231,1080947481573720117),(1232,1044961022799651021),(1234,8560320690527531335848),(1235,8486529178192438960152),(1236,125907571515539),(1237,110511657263239),(1238,124809201172684),(1239,139104395452569),(1242,140754603188431),(1243,846776247694762153),(1245,71637415128336662732808358),(1246,9335183041156771029112),(1247,77380144848951916751347888),(1249,1117015860943970329),(1250,1008889887535661109),(1251,1139533865859792992),(1253,109961364316247),(1256,1044949476249731207),(1257,1143996227424518168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174444d889703a1 0x69433685df0312 0x1e04376818b0332 0x62e0cc86d30346) (w 0x14a0ccc23d1349 0x32c02ec05d058a 0x696493866c8347 0x14a40e5c3350e79)) (q (w 0x21c045806f0ba2 0x6dc44881ca83a3 0x14744c381d10426 0xf74056813b0a36) (w 0x221c3a680f701e6 0x66449741cb8326 0x7461d4897c8333 0x6963c081cb0349))) (q (q (w 0x72e04581e3010d 0x146c28e81250b91 0x1472092c781034a 0x1e040d28125025a) (w 0x4b62738044824b 0x1d343f283430e55 0x494336851b0b22 0x4963c0818b034a)) (q (w 0x62e2ad818f0285 0xe120d2c9930661 0xe741cb84af0e06 0x23fc2e841d7860a) (w 0x1b4a0eec3051352 0x6f40df86ed01de 0x77609281dd0cda 0x21040eb83410e99)))) (q (q (q (w 0x75e0ee872b024a 0x12ba0eec3410e55 0x1b54197834f058e 0x184433641e3860a) (w 0x75c36980f7037e 0x93419740f7824a 0xc641a7832c84b3 0xc1411c82590b76)) (q (w 0x1dca12cc3050bee 0x1cac3a68239072e 0x16ea13bc347068a 0x8e412a87a91176) (w 0xd142e8872b0e9a 0x1bb44e98073068e 0xb1609281d704b2 0x9dc2e8806f0cd9))) (q (q (w 0xc1436a832f04ba 0x118c15384d284ef 0x2584120808b0426 0x23fc00887fb020a) (w 0x16d403784950ba2 0x19b409d814702a2 0x9dc0c981bd01f2 0x9641828515058a)) (q (w 0x51e09281d701ee 0x72a0ebc3710a69 0x23fc480425981a6 0xd041a7872b063e) (w 0x1d340e580c1076a 0xc1442088f104b2 0x6f418986ec8397 0x3dc0a381cb0cda))))) (q (q (q (q (w 0x4142e840f7824a 0x62446581b10bbe 0x1b4c37680eb109e 0x3ae09281bf037a) (w 0x1d320a3c3091235 0x1cf40928259066e 0x3ae075866d01ee 0x3dc3a683370e79)) (q (w 0x3ae075883f024a 0x68207bc39712f9 0x2ac2ce8621025a 0x11f428281690bea) (w 0x4b60c28130824b 0xc620d8c9310e55 0x18411741cb86de 0x9de4c2883e84b3))) (q (q (w 0x146a153c025107d 0x2092162c3b90f5e 0x12343dd42c78af6 0xd96182886886bf) (w 0xe1614382910701 0xd6c1b186730631 0x81c293888c8783 0x81e2e285a7050a)) (q (w 0x1b62142c0990dd5 0xcfc19d86530b9e 0xf2e41f88870dd2 0xf2c069833f0ca5) (w 0x1ec21e5c8870dd2 0x187c40c85f107c2 0x1b6a1edc3d70c32 0xf761c183871082)))) (q (q (q (w 0xf8637488870dba 0x1b8436f847d07d1 0x147420b844b08ae 0xb64142852307c2) (w 0x221c36e80d10dce 0x252437640d18dd2 0x34637480d107c3 0xfae44383350db9)) (q (w 0xc6c03789150851 0x46c2f883e7046a 0xf0443b88bf0c3e 0x1b7c42d8503060a) (w 0x10e41428523015a 0x90c44b43c185b2 0x18b408c8083080a 0x1b5c287888d01fa))) (q (q (w 0xa1429183c10dc2 0x46637382d90872 0x1b6c08c83430ca5 0x252437686b907d6) (w 0x221c36e851b0b1e 0x3444a486ed07ba 0x34637488870dba 0x1b9c35c850f0229)) (q (w 0x24c43f286e1082e 0x1b7c142860b0a3a 0x1ba406886d908ca 0x1b641f786dd07ba) (w 0x1ba41f086e901a2 0x456156821c81a3 0x1e8c006c2070019 0xbbc4a241199032)))))) (q (q (q (q (q (w 0xa161aa84fa840f 0xc6a030c061065a 0xc14030831903c6 0x121c39141e387b2) (w 0x1c021e0c4af055b 0xb7c41c43dd8afa 0x36e06d870a87c3 0x36a0afc57302bd)) (q (w 0xa1c20640db8ae6 0x6b621d81ac87cf 0x9f21f5c58912c9 0x20221f6c02904a2) (w 0x217436c43ef847a 0xd3c138836a87fb 0x1bc2d8888112a2 0xcbc47880110c1e))) (q (q (w 0x2321b5c3051082 0xd04408408d8192 0x10063f184c287ff 0x22c11783ff07f9) (w 0xc14197836b1086 0xff6353831886d7 0x3421b5c36b01a1 0xd1436e43ff8a2a)) (q (w 0xdac1a286528817 0x194a206c3ff0dd2 0xffc374836b0816 0x1b62205c30510d2) (w 0xdac329840b068e 0x1f21ffc3ff0dd2 0x17c1ac440b8006 0xe5c1ce87c080bf)))) (q (q (q (w 0xffc20686dd065a 0x23842724359860a 0x13f446a43ff893a 0x17bc3ca8570881b) (w 0xcbc13a89408873 0x111c3cc427591e2 0x10f612b84768877 0x174a187c30f1069)) (q (w 0x97423b444b8012 0x116e0df866684bb 0x1ce44e583470e31 0xde42aa44678736) (w 0x116e22d877888d7 0x4e642787450271 0xfc2078c0f10cc9 0xdec205446f895e))) (q (q (w 0x11c627c81db062e 0xc6c18b836f0815 0x1cc2fd4475860e 0x2374130832e88ef) (w 0xdc430a44958bae 0x15cc4da449d86d2 0x12de1b989c6895b 0x119a061c5170185)) (q (w 0x1e423b44678102 0x134e0ec89b688ef 0x12fa1e6c3710799 0x11644c544bf8b26) (w 0x72628281c889b3 0x4e2103c451040d 0x11b4254413983ea 0x12a626c884888db))))) (q (q (q (q (w 0x245a26cc113127d 0x10741ed44db8b12 0xe605b803887b7 0x7bc42786f31035) (w 0xab205bc1070212 0x64404a41098476 0xab63b582c6812b 0x21da163c3630f4d)) (q (w 0x1c44b944e18a46 0x63c1f9814289cb 0xda420444e789ee 0xca442a44eb860e) (w 0x14c41d5856a89f7 0x13fe00781b68757 0xf644bd823d10d9 0xbde08382f68a03))) (q (q (w 0x5560aa82b508e5 0x1b6a15ac45f107d 0xd1419b865306d6 0xd6436d40d181a2) (w 0x164c06287dc86b3 0xfc41588596818b 0x234c27381b286d7 0xf2c36e44e7909e)) (q (w 0x1402068c35901a2 0xb2c3424359887e 0xf2e3a280d08597 0xab617a84450559) (w 0x1c62222c2f5111d 0x1e12280c7270056 0x2454225450d875a 0x6c60d8877c8a27)))) (q (q (q (w 0x146634c89310d21 0x1e1a28fc9110e49 0x2532109c51b0426 0x6cc01c84f900ce) (w 0x20400d81e903da 0x182c3b045278ed2 0xb54293859b0a1e 0x188c2d185e7077e)) (q (w 0x3440e783770c4a 0x1a1c1b1838f0426 0x3243a386430a32 0x2cc06980cf0182) (w 0x2643bd89490362 0x4420d8c51f1262 0x6cc0da81f50c16 0x24c42e7844b0322))) (q (q (w 0x6c628f81b11356 0x6d444883390e6d 0x221c3a38189113a 0x244428e844908c2) (w 0x6c448887250cce 0x249c33342d581a2 0x1466038844a8893 0x112228fc23507c9)) (q (w 0x1c943f282d50362 0x135c17484ce85ab 0xb5648882d485d3 0x149e26b8883099d) (w 0x1fc2299c7e5124d 0x14d629883a7104e 0x25f22a0c0cd12ad 0xdc43ec4545874e))))))) (q (q (q (q (q (q (w 0x1b44d5844a8a8f 0x152e128827880db 0x150a2afc54511cd 0x3440c487870416) (w 0x159609c87868ac3 0x175a22dc45b0d99 0x15ae22580d10312 0x3442b588cb0bbd)) (q (w 0x116e16a856108b6 0x23fc2b5c1910895 0x15b6182889f0fa6 0x116c16a893f0ef1) (w 0x1d1c19b87368ae3 0x210c47f844a8aef 0x1de40188577060a 0x1de422d8571133e))) (q (q (w 0x1de222dc72505aa 0x1f4a2b8c2d5037a 0x112c0c8814b061a 0x1de42bb89ab0b9e) (w 0x1c9416a85710cce 0x1d142a1457188b6 0x256437988208aef 0x1e1c36688cb03de)) (q (w 0x1b43338779037e 0xb5422d857101a2 0x26ac0f2406d8e4a 0x116e0de80d083cb) (w 0x9ea2b8c78701a1 0xbda007c017001e 0x34c0f2457b889a 0x162e039844a83cb)))) (q (q (q (w 0x20fc0de831301a1 0x1c9403681e50cce 0x62a036c2d50ef2 0x213c3c381b709f6) (w 0x45608a81b283cb 0xc4e33687950819 0x1112206c1cf0c95 0x134c05b8473047a)) (q (w 0x1af422f81030312 0x1c2205bc593030a 0x13ac13c86fb049e 0xc4c2fc44fb847a) (w 0x197c0a980dd10a6 0x73c27d84731376 0x3440de866b0c96 0x12fc17a8103016e))) (q (q (w 0x200424c845f01c6 0x20fc0c286bd08f6 0x9e205bc06d0b26 0x1dcc0028007045a) (w 0x1dca06ec7a901ee 0x372189c89501ee 0x1b405b82f5056a 0x1f41848868816f)) (q (w 0x31406983b71192 0xf341b883d30a8e 0xa1c14583650cde 0x2de0368593016e) (w 0x624269884f0241 0x19642c9883f08b6 0x213a090c0d301bb 0x41c110812d029e))))) (q (q (q (q (w 0x4b60c284470526 0x37605b80dd00d9 0x21c03782a70b95 0x1b409080dd0116) (w 0x23bc2e540b7816e 0x3760968831088e 0x624090c93f01a1 0x1b406e85cb118a)) (q (w 0x177c0dd80d0825b 0x4b40c881b3041a 0x4b603680dd0d7e 0x37409680a70241) (w 0x243439440a780da 0x13cc0f4820b0b36 0xa6408788c5036e 0xe3c06486790b96))) (q (q (w 0x8aa06ec0c10d22 0x14242e580dd021e 0x13cc490811e81bb 0x43421d856909e2) (w 0x1cac0fc857d0956 0x82c45a40dd81ba 0x4860c485430e8a 0xc41880351085)) (q (w 0x33c09080d101ba 0x2dc38d806d014e 0x140435483ea814f 0x1cac1c7859b0e52) (w 0x1c6c0f481f903ea 0x32433c80c10d22 0x172c3fd893e81bb 0x2ba090c1b30322)))) (q (q (q (w 0x374090412d9182 0x3762b0871f0a16 0x24fc090c7df010d 0x2dc05382d501ba) (w 0x15f4110420d80da 0xe6408f422183f2 0x56c33c422b8ff6 0x7dc348838f0b36)) (q (w 0x20a4395822b03d2 0x67c3948121041a 0x29c38f850b01ba 0x2dc38d806d05aa) (w 0x37648180d0814f 0x1c6c05383450cb1 0xa441640a7816e 0x8362b280d08243))) (q (q (w 0xc1447f847710c1 0x8ae06883370cb6 0x8ac0c4889d0aed 0x8ae1a280a701a2) (w 0xa4e23c85650c21 0x234c153c1bf0d85 0x48415343658e8a 0x19741b285df0c1a)) (q (w 0x2dc036822b0526 0x48649f80d1014e 0x9cc209884b01ad 0xbe417b81070062) (w 0x117c1de84db0a4e 0x213c0c0848b0242 0x1b42c480a7016e 0x1d540fa81f703de)))))) (q (q (q (q (q (w 0x1fbc09040a783ea 0x29e0368589014e 0x872115c02b0e59 0x10441de417982f2) (w 0x1b42c480a70242 0x4860e08874814f 0x10a20e0c2c50e95 0x245418285f700de)) (q (w 0xa4e182860b015a 0x162a153c1f51169 0x6241538349118a 0x1d1c19a806c85ef) (w 0x1dc2fb436584ee 0x144c0c8808e877b 0x3441498448811f 0xd9439b898505ee))) (q (q (w 0x24087881e85ef 0x23c28e43658a26 0x2314004408f860a 0xc6c27c8309079b) (w 0x73c1b18047046a 0x11f4072815b0cf2 0x1ca44a4872b0a46 0x43c46f40478132)) (q (w 0x1bc33c80090b36 0xe1c288804700ee 0x2644a487290e56 0x10cc38e87190cb2) (w 0x1dc0638086808f 0x23c19a8046818f 0xf4e09f80ad05ee 0x7c1b188cf0b59)))) (q (q (q (w 0x19ec037847d0a46 0x56c043873b0116 0x141c16c865b0132 0x11f414b401f8e7a) (w 0x104604c873a852f 0x18ec33d8171052e 0x1cf400f80cf0192 0x141c1e9865b1292)) (q (w 0x4fc02382d90866 0x7e17b80ad011e 0x1cba14bc15b0cfd 0x4fc023801f066a) (w 0x182c04782f7015a 0xf3200fc9850026 0x624309804780e6 0x2614056801f01a2))) (q (q (w 0x1e5430d401f85ee 0x23e23e85030bde 0x62415380470691 0x19f43ce891c808f) (w 0x1a543f98148827f 0x19c18d84f90e26 0xf8c11a84e90342 0x187c2ce85f10e0a)) (q (w 0x23c40e862b0c4a 0x15e43a6813f039e 0x1cb407a81c108fa 0x39421682930a36) (w 0x11c06885070d86 0x261417b860b0e7e 0x2b600f8277015a 0x34405689270cb9))))) (q (q (q (q (w 0x7c17b8985008e 0x11ca00fc20504ee 0x20bc270404782a6 0x21c0378008815b) (w 0x3d618280c1122a 0x23a09fc3070395 0x1e5423e843906fe 0x6a60d480d082a7)) (q (w 0x8c203cc07901a1 0x8c17f41cb8e2a 0x81613c827f0552 0x257213bc0050895) (w 0x1c13b42938706 0x11405084e084ef 0x6ac32140a18a46 0x1ee03d80d08357))) (q (q (w 0xa9e1b6837904ed 0x9da17bc3630cf5 0x60c48942ed85da 0xdfe3d2881c8693) (w 0x1f9432c43cd8a4a 0x186416b811887a7 0x11f420c88770f5a 0x148c1eb850f0936)) (q (w 0xeec200800c8233 0x14941c5811906c2 0x148c20c83d70a1e 0xc62006c49b08fa) (w 0x17e296836d00be 0x160a08cc4af062d 0x229406843bb8516 0x104e20c88148803)))) (q (q (q (w 0x140c00687a509c1 0xeee1b683ba801b 0x2652219c4af0d89 0x441e14439849a) (w 0xb2c01e887100a6 0x85611e8214807b 0x228203fc3b100fd 0xcb44338331002e)) (q (w 0x6360c680d08763 0xf0e29287a506ed 0x342203c589080d 0x69c068443b8976) (w 0x7660ec80d0834f 0x34203ec19300f9 0x624068407380e6 0x3be07780d08313))) (q (q (w 0x3e2079c19301e5 0x216406840f98326 0x116e46480d08893 0xca223bc5ab01a1) (w 0x201406843298326 0x12be49480d088f3 0x34225dc97101a1 0x64c4d244bf8cea)) (q (w 0x13ee32b80d089b7 0x342280c67101a1 0x226406841018202 0xf261e480d08a17) (w 0xfd2293c86101a1 0x64c03a43f58326 0x134e26980d080eb 0x10c218ec1930639)))))))) (q (q (q (q (q (q (q (w 0x51c06844318326 0x150e2ef80d0828f 0x11c209cc13901a1 0x64c23a44718326) (w 0x102e0c9840a88eb 0xd62078c0f101a1 0x84c06843598326 0x6660c9819881a3)) (q (w 0x9da0c9c1930429 0x176a109c36f06f6 0x21c0db806f1146 0x1bc0b3883e842b) (w 0x204c39680870116 0x1134083803a8a8f 0x8e01188068ac3 0x25a171c2e305d9))) (q (q (w 0x44225409786a6 0xbb60a382790506 0x18521a9c3870971 0xdda2b2c34f0552) (w 0xc5a2bbc3630f2e 0x9fc12683050aca 0x162e18287908b07 0xc5c27a843107ed)) (q (w 0x9e4205822e8863 0x8f44b783090396 0x1f3a2d3c4eb0812 0x2405b45ab860a) (w 0x16b618288ff04ca 0x23fc2d68887100d 0x16ac18945ad860a 0xa8c29245ab8b5a)))) (q (q (q (w 0x1d5c3bf87050547 0x16ac1b883128b5b 0xc140ba82768627 0x5d62d5837106d2) (w 0x8bc11682b504f1 0x5d417a87a9000a 0x16ac1b483710626 0x14c41d3856682eb)) (q (w 0xc4e2dc832a856b 0x8ec243845107e1 0x4040b3869e8477 0x5e2080c07909f6) (w 0x1e423c41678afa 0x47c41f872c82f3 0x1e40e1873886d3 0x4060bc810106d2))) (q (q (w 0x26a449786350111 0x1812080c0790202 0xdfc3cd415382a6 0xda644387388387) (w 0x126c16f81710b3d 0x26439c437f884a 0x252439c44798e76 0xb7c16d82d4890f)) (q (w 0x33c33d863b0aee 0x11e405987390192 0x294243869d0e7a 0x1ce406883690e5a) (w 0x344060869281a3 0x852200c40101a3 0x7c398879b03d2 0x1ce44a4873d01a2))))) (q (q (q (q (w 0x8544888736842b 0x1cb41bb86190f46 0x252439e840106d2 0xda639c84110e72) (w 0x3441b4891d0cf5 0xda603b892e81a3 0x8ba200c0fb06a5 0x26a431a827b04a2)) (q (w 0x3c0da4479847a 0x9ec21f84790402 0xc1427c823d0506 0x1e0223cc9a90c6a) (w 0x121e28289350ff2 0x3ac34d81e9058d 0xfdc3fc81fb0366 0x73c1b1848708f6))) (q (q (w 0x1a243b187790a0a 0x1154228877f0e92 0x13d427c823d09b6 0x11e40e582d10c6a) (w 0xc1406889a9060e 0xfde1548380858f 0xfdc0c9843f058d 0x26a418384790396)) (q (w 0x241c15584928327 0x25e43f287c901da 0x11e418384f5047a 0x23603b808c858f) (w 0xb1c4d486350326 0x64c20b84da8327 0x127a0c9c23d058e 0x24fc0c942c782de)))) (q (q (q (w 0xaac15f87f48327 0x8f422c87c904fe 0x26a431a830709ea 0x10c4235448788f2) (w 0x13c43fa82a70556 0x10c42aa42ab860e 0x13e44a982308863 0xe1c42f84c688d7)) (q (w 0x15bc3c044938936 0x10c4188846a893f 0x5c4249431189e2 0x1d8c3228689017a) (w 0x34436787490ef2 0x11ae07d88e28863 0x13e424d83530d66 0x1324301849f0f46))) (q (q (w 0x1de43b1864502e2 0x24fc06886cf0e92 0xb04188847b0922 0x10fc15582c305ce) (w 0x136c20b845508a2 0xc14278823d0326 0xc1c23c81cb05a2 0x127a0c9c4871352)) (q (w 0xd6c078837d0862 0xc4621d83f68557 0xc42155c2d10556 0x10fc15581010056) (w 0xafc160827f082e 0x1fd417282c305ce 0x64c25d82a908ca 0x18d423c81cb090e)))))) (q (q (q (q (q (w 0x13e427a8307060a 0x4064d4823d09e2 0xdc438a878b04ed 0x9c204823d09d6) (w 0x64e08089a90896 0x5613d80150085 0xfda021c43f12d5 0xcc413d82a7069e)) (q (w 0x72e01382550872 0xbfc04580510269 0x9fc1c282a9002e 0x14622c84a91276) (w 0x72c0138477127e 0x10244d4844b0326 0xaae11e810106d2 0x64c0e5802700a1))) (q (q (w 0xda420489a90896 0xbfa028c23d0202 0x64c15f83119076 0xd4e08084090552) (w 0x1f42188c2a90621 0x181c1638039038e 0x17ac2f2847b0b46 0x1db41c483bf1232)) (q (w 0x1a6a163c0bd02e2 0x1e0429582c710de 0xe1416186450862 0xc4415b82e70582) (w 0x1de43b186890d9e 0x9fc20b84550e92 0x20400d82d106a6 0x10c1ad892f00ce)))) (q (q (q (w 0x72c15580d1004e 0x10244d4844b0326 0x14411e810106d2 0x14601381fa8087) (w 0xade2bb80af0f01 0xe2434480b90efe 0x52160c7490d36 0xb0416f8645019e)) (q (w 0x1d243bc82a700a2 0x9ec007845504a2 0xaac06880430506 0x112c01381930396) (w 0xda411e84771352 0x3e0808409125e 0xa0c13c8027045d 0x9fc018831c802b))) (q (q (w 0x26a411788070466 0x1144080823d08ee 0x114428e4043801e 0xada0e5c00f0327) (w 0x191405e869b0712 0x3440fd86890e92 0x95400b81cb0efe 0x9c002827f06da)) (q (w 0xb441b484770086 0xbe417a84090552 0x404228801505ca 0x10e007823d1352) (w 0x114413f825505f9 0x24fc11e8027001e 0x8f408084770086 0xe0401883f48087))))) (q (q (q (q (w 0x8bc14a823304fe 0x5415482f50086 0xda4204800f08a2 0x8f44d4810108ee) (w 0x26b4242846e801f 0xf4c33440158702 0x10e00782650672 0x1d2205ec51d0e71)) (q (w 0x114405e80430fca 0xcdc146404385ea 0xcc1988043138a 0xbe41728015069e) (w 0x9fc13c82a905ea 0x10e228800f047a 0xd4449782590ca1 0x1f5c27340bd860e))) (q (q (w 0x1454007823d007e 0x259c2cc80148203 0x72e4c78451047a 0xca12cc5930889) (w 0x15412c83d101aa 0x82417a800f047a 0x4a407940558b26 0x96635b822e81e7)) (q (w 0x11442ac817d0ab5 0x1f5c33b417d8ea6 0x13dc0be80eb124e 0xd3c1c087530476) (w 0x19a411e81750396 0x3c12982590326 0x8020bec1010086 0xe12084c2870212)))) (q (q (q (w 0x10c02ac20100aa 0x2f400a419382fa 0x11440c9824f093a 0x5f408080430212) (w 0x1ab407984d0817b 0x1d448382c904be 0x2f42cc8485120a 0x3c0218451047a)) (q (w 0x1d60be81010e72 0x1d44bd86cb00a9 0x1560be8043047a 0xe1424285810999) (w 0x80413982c9092e 0x5f402a801f04be 0x10e228823d0086 0xa411d82090701))) (q (q (w 0x24bc2c3819909ea 0x8f4021840b08ea 0x1f2021c451001e 0x10c18b831f0612) (w 0x12021c00f047a 0x8c411d802912d2 0x139427a830709b6 0x10c228823d062e)) (q (w 0x8c417283ec80ab 0x8f418487f509b6 0xb942a5407588a2 0x1f5420740bd800a) (w 0x8cc13c83f10996 0x24bc038822f0bf6 0xdbc05e800f00ea 0x1144021805506f6))))))) (q (q (q (q (q (q (w 0x2f41474043847a 0x20dc497813f0fea 0x10c0a3845100f6 0xbd400a4055847a) (w 0xa3c1188279062e 0x51c228822f0512 0x5602a823d0086 0x5405e82ef13a1)) (q (w 0x4a00ac451047a 0xcdc32e4055837e 0x13dc47640758cb6 0x2f611e8043028e) (w 0x9fa02ac05500e9 0xa5427b80bd11b6 0x11440218147002a 0xce43344075847a))) (q (q (w 0x9542c6827e817b 0x40605e873881e7 0x1f5407980550e92 0x21141f880ef0996) (w 0xc5c1a789d100ea 0x542758307052a 0x3c11e8043028e 0x13f429d401588a2)) (q (w 0x1562be89248087 0x1ce203ac07112e9 0x3c33487e90672 0x16ca077c3750e92) (w 0x3bc079c07b009a 0x3ca03ac00f00ea 0xc7c007807507de 0x1e0203ac23d00ea)))) (q (q (q (w 0x7a40fc81f711a2 0x165c28281cf132e 0xd6c1b883730efe 0x1ce422c82ed0b4e) (w 0x13ac0ba82e3107e 0x1a240078015047a 0xbfc13c40ef80ea 0xfc420802f0402)) (q (w 0x812079c003028e 0x3ce07988070022 0x201c084c13909fd 0x3cc22c803f00e6) (w 0xc5c1c08385069e 0x8f427a83d9125e 0x3bc03a800f002a 0xce27f803281df))) (q (q (w 0xfc0a380230272 0x8f4077859708b2 0xca077c00f002a 0x51c0788023109e) (w 0x3c11e8459007e 0x201c02681088047 0x243a019c00f0b66 0xfc2a685490252)) (q (w 0xcc1848147062e 0x8c42283f102a2 0x55a011c00f047a 0x1d5409181270922) (w 0x10446981b50ab6 0xcc0a3803f005e 0x8f4077802309ee 0x62a011c075001e))))) (q (q (q (q (w 0x11641fc88d301da 0x51c18b803f0562 0xcc007823d0612 0x1cc22540238046) (w 0xdaa019c0150fd2 0x1063b183d9087e 0xb8c1418459007d 0x5411e874909d6)) (q (w 0x1d61068023001e 0x8f414185831081 0x98a077c4590046 0x165c27b88fd0572) (w 0x3c60fc82a90aca 0x9f41008017015d 0x11642bd80ef01e2 0x8f404d8385007e))) (q (q (w 0x834011800f002a 0x265a00bc0750772 0xfc22c859703f2 0x8340078015047a) (w 0x5e00b868906f6 0x5b40b881a30c89 0x1a6c1c780fc8137 0x9ec04d856305a2)) (q (w 0x1ce43f4824d0146 0x1094287849b0672 0x8f436783590ec6 0x8c00786690ef2) (w 0x1e043bf8075041a 0xdec00a8213002e 0x1ce4126827e8137 0x3c334823d0672)))) (q (q (q (w 0x5410980750046 0x28c22c809a8147 0x14944aa87388137 0x18643d180410672) (w 0x1e0404d868906ee 0x543bc823d002e 0x1d4106800f0cd2 0x266c08040178efe)) (q (w 0x5e0078075002e 0x266c482824d0349 0x8e00b8023047a 0x8c39c800f0179) (w 0x564122402380ea 0x1d61cb86148083 0x12fa04dc48f04ed 0x89203cc0790312))) (q (q (w 0xe3c35740a381b2 0x1e6c33581030cba 0x143c46c85fd0c5e 0xd0432c40bd8936) (w 0xac478865a81b3 0xde438480990cd2 0x15442ab84f10a5a 0x23c415340ef8922)) (q (w 0x1964182899b01e3 0x19a401583410cb6 0x213c07785850b12 0x40c32e81f50eaa) (w 0x3c618280f081df 0x1aba079c02b0cb6 0x227c4ce866101f6 0xc1447f8317045a)))))) (q (q (q (q (q (w 0xac32d80f301b2 0x29c2608667071e 0xd04081865d0cda 0x3bc32f80990cd2) (w 0x7e40f481030cba 0x76a077c1f70c9a 0x624079c19100fa 0x1c2441f80e3092a)) (q (w 0x5d418280f711e2 0x4260c484d281ef 0x20fc08480e30819 0x1e5419d80b7008a) (w 0x3dc32d81490c56 0x7dc326884f03d2 0x7e4336865f0a46 0x12f2071c0ef0cd6))) (q (q (w 0x10bc0838659133a 0x17ea07bc65f134e 0x22dc3304123933a 0x48c07d8107065e) (w 0x3dc1a0865911fe 0x1bcc19b865b060a 0x18b4041865f03de 0x38c32e838f0f12)) (q (w 0x19ac0f481f70c9a 0x7e4336850901de 0xc1447f85fa81ef 0x196432d83cb0a86) (w 0x3dc1a08337007e 0x7d433480e30cba 0xcdc33440e38a36 0x19841ea856081ef)))) (q (q (q (w 0x4240ce816907c6 0x203423e8045107e 0x3dc32e8593016e 0x148c334833b0cb2) (w 0x19b4335865f0a06 0x1dbc1e98012808b 0x163c330866707be 0x1e540418045003e)) (q (w 0x524315862d0bde 0x19ac3368511072a 0xb641e940458cbe 0x11f41ef83e90026) (w 0x199c20b850f071e 0x163c28e86610cba 0x2de291801f0b22 0x48c07d804f0805))) (q (q (w 0xe3c3c4862d0106 0x19640ba88ff0cba 0x269c284865b060a 0x213c02280b70cd2) (w 0x19ac07181e903ea 0x19b40fb864d01de 0x197c33083d703f2 0x17bc472883e809f)) (q (w 0x11f405e862b01f6 0x164c33384630f36 0x13c13283410cba 0x140c33089a707ae) (w 0x7a410880b70cd2 0x3bc335865f01c6 0x7e433681f70c9a 0x41c4ce8512809f))))) (q (q (q (q (w 0x19742c9883f060a 0x1f3432c40bd8682 0x2dc334804f017a 0x38c022865b060a) (w 0x213c0fa81e90cbe 0x7dc32681f90cda 0x362022c0ef0cd6 0x7c027c669002a)) (q (w 0x2dc355803e816f 0x1aac41f403f803e 0x2dc1f9883e816f 0xfe1ec803f0cba) (w 0x122441f845305d1 0x4ba05bc5930302 0xcbc4788943118e 0x2f64e5865b060a))) (q (q (w 0x1c3c23d835b0085 0x1bcc07680bd02c2 0x1e6c3158795107e 0x221c33480b70cce) (w 0x4e401f86610a46 0x213c077866b008a 0x19b40f481f503de 0xb7c3f6404383f2)) (q (w 0xd2432c863302c2 0x145421085950682 0xe3c3c4862f0c0e 0x126c287866b0cba) (w 0x2de330866d0cce 0x3b405b888b0cd1 0x21fc16b84a4816f 0x148c1f4853b0392)))) (q (q (q (w 0x2f6212850f0a0a 0x196a06cc4650cb1 0x99419a803d112e 0x32c32e882101b2) (w 0x4c1bf863302ee 0x166c3258667016e 0x143c335865d071e 0x13a01ec66d0cc2)) (q (w 0x192c0ea803d0452 0x10c32e838f0b36 0x4e401f86610a1e 0x7bc0fa81e9008a) (w 0x19340fc866d109e 0xf6077866b03ee 0x12201fc1370025 0x6412d841502d6))) (q (q (w 0x10e43181aa8033 0xcba022c0250895 0x1902024c7270fe2 0x26ac403404f819e) (w 0x32e4458012816f 0x15c206cc0230ead 0x38e0bc81d9109e 0x22077c0250025)) (q (w 0x15da084c12b0602 0x7c0844123871e 0x16442bc874c8213 0x7ec1808044824f) (w 0x1164458697003e 0x4a600f827503f5 0x172209bc30504e9 0xc141cc81399182))))))))) (q (q (q (q (q (q (q (q (w 0x147409b851b0293 0x1f942b64157803e 0x55e28d858f02ae 0x7a430188cd036d) (w 0x23cc16f837f098e 0x1dec24d883b0c8e 0x1d6420c87e50026 0x1dec19a8729001e)) (q (w 0xe1c00f87650b1e 0x55c06889490f06 0x55e28d81c10a2a 0x55a0b0c6f90a9d) (w 0x222c38e41578132 0x55c23e87e5066a 0xddc1de867e82d7 0xe3c292862b0f2a))) (q (q (w 0x3444458045060a 0x130428a80e302d6 0x5ae0ab847d0fca 0x55c23e88870e7d) (w 0x14fc43581a082ef 0x222c0bb41798a0a 0xb6439f416b82d6 0x105c2c8871d0986)) (q (w 0x104c28e851b1116 0x5de0ab831f046a 0x1e7433e85910445 0x130c26282d902da) (w 0x5dc03b86790846 0x14ec0e381cf06b6 0x18642f686030a7a 0x5b607181570a0a)))) (q (q (q (w 0x34401285a90f79 0x145403788410896 0x1b04043402582ae 0x1ffc19541778102) (w 0xe1c0688045060a 0x130428a802502ee 0x1e8c29283831032 0x126c3f2816b02da)) (q (w 0x342012c1570a46 0x941ca80459082 0x5b43d185250706 0x148c28a87e502d6) (w 0xec2012c49b02ae 0x13fc167416b803e 0x1b0444380870116 0xe0c0b580d1072a))) (q (q (w 0x2043cd852503d2 0x5ae01281570a2a 0x19f40e7811702f1 0x13a407d815b103e) (w 0x1c6c1238655080a 0x38c0ab873f001e 0x109424d850f107e 0x18b404186310b3a)) (q (w 0x9400985ef0d1a 0x148c0b5862b0f2a 0x522041c0e302ae 0x147408bc56d04ea) (w 0x20c068851b060a 0x942608515003e 0x146c00f81168107 0x94260851d060a))))) (q (q (q (q (w 0x5260078296822f 0x31c021863901f9 0x1e541bb81490cf2 0xe1c19a862b07be) (w 0x20c08b80d10b52 0x126c0128013084a 0x55c28a80e30a1e 0xcd406840258982)) (q (w 0xcd408482148107 0x15dc30c80b30f46 0x55c071851506ee 0x221c3a0871f05b2) (w 0x1a02063c01f004a 0x9400f80c702b6 0xe0c1c38044818f 0x33c3e28086808b))) (q (q (w 0xf841f1863f09d2 0x187c2f1859d0be2 0xddc1b1808f0c4a 0x3940ad8681039e) (w 0x11843a7801308fa 0x1d0402280c7001e 0x7c28e8887082e 0x55c07185050a2a)) (q (w 0x4a428e4025804a 0x10c2bb408f860a 0x2cc06480cf0d0e 0x4ac1cc404381c6) (w 0x7c19a80d1018f 0x1a641c780430a2a 0x940d882651222 0x23c041404382ae)))) (q (q (q (w 0x940d885150086 0x20e44387468087 0x9601280431222 0x252401289110ef9) (w 0x146c19a81268087 0x23e007872b004a 0x57207ec949004a 0x1a2c084c1cf06c6)) (q (w 0x11f428d812702b6 0x38c31080fd0eb6 0x10c012894902ae 0x1a34047875a81fb) (w 0x3f405580e302ae 0x7c01287670086 0x1caa021c0131292 0x146c3f28127066a))) (q (q (w 0x10e0218949004a 0x4dc42181390ba1 0x34428d83050a3a 0x14544a480250086) (w 0x23fc0ee4025803e 0x10e01287810e9a 0x4ba047c12d0851 0x213c107893f01da)) (q (w 0x2ae04580e3036e 0x15dc0fa87770efd 0x1d2416d85c9036e 0x2ac34480490c8a) (w 0x1a9c1aa83170482 0xe0c1f387f1076a 0xcb4460889711e2 0x23c021802501c6)))))) (q (q (q (q (q (w 0x2cc069815b009e 0x7ec42184290116 0x153c10c85548087 0x13e09980128093) (w 0xeb40e284ef07b9 0xebc1d486b4811f 0x259c02f87728157 0x154a02fc255060a)) (q (w 0x1e6a07ec905137a 0x1e8c0e4847f0082 0x181430187951032 0x24d4261836106ba) (w 0x148c282847d07ae 0x108c24d850f05b2 0x45e00f87308083 0x49e21184350ec5))) (q (q (w 0x1df43ad84130ecd 0xeb413b41298f06 0x1f94009412d874e 0x4de22f80128267) (w 0xc02055c3a10155 0xa1c1e04139803e 0x55e0fe81668293 0xf7a02ac1fd00a9)) (q (w 0x14ac0af41678a1e 0x5ae0c488a882bf 0x1692030c06300c1 0x3c03c4063844e) (w 0x5b622e801280f3 0x4a0bbc17b0025 0x60c009417382e6 0x5f60c2801282f7)))) (q (q (q (w 0x4a0c0c4570025 0x114c009418388c2 0x62e2208012830b 0x4a0c9c4470025) (w 0xbc0094199889a 0xc60188012805f 0x4a010c0210025 0x3fc00940298052)) (q (w 0x41e083801281ff 0x4a076c0ed0025 0x4c40094105820a 0x4be09780128263) (w 0x442009c1350025 0x44c01a41118226 0x44e0be8012806b 0x4d6018813704fd))) (q (q (w 0x10a42e5833b0bb5 0x8bc116844b026a 0x5b60b6851c826b 0x7e408a41a3900e) (w 0x38c0dd8134822b 0x4d40128806826b 0x2204234807c826b 0x6961828135045a)) (q (w 0xd141a182d5100d 0x17ec00481a50c1a 0x3fc0ea4009826a 0x6960fb81b70436) (w 0x112c0de81b90345 0x112a0d1c1350bf6 0xf1a0d5c8071222 0x10a42ed81ab026a))))) (q (q (q (q (w 0x7164ce84288363 0x72600f80250cc1 0x4a0d7c2d3035d 0x49420b8763020e) (w 0x1414274819707c6 0x4dc14041cb88fa 0xe7403a41dd8062 0x200c47f817e80eb)) (q (w 0x41c46141fd860a 0x8260c881b0840b 0x6c2015c02b0cd5 0x34c045893901de) (w 0x4ac03581b0841f 0x6c2035c0c9010e 0x2304351412b80e2 0xd92109c1b70aea))) (q (q (w 0x10a10ac107133a 0xc141cc821981de 0x88e08281b68437 0xc1447f812b063d) (w 0x89e41186b48257 0x1dca0a3c1470c19 0x225c1798191050a 0x8e444f832d0c1a)) (q (w 0x1ad2116c30511fe 0x1ec41b813f827e 0x208c1b78534845f 0x162c0de822e8463) (w 0xcfc1a3872d0e36 0x324018808a845f 0x8bc32e80790376 0x6cc101811080f3)))) (q (q (q (w 0x6c40a58191133a 0x80e0448031004e 0x1cb418283ad0659 0x254432e8077027e) (w 0x19743968077060a 0x1de11780790a2e 0x1dc03cc9490e91 0x6ec012874880ef)) (q (w 0x414057413f81c6 0xc442181b1045f 0x3e40a788528467 0x1cb411980c2829f) (w 0x812119c025027e 0xb3c35a826103b6 0x1514186889511e2 0x4fc01880ef0362))) (q (q (w 0xc14021413f8466 0x1d2209fc233027e 0x9ea0edc949138a 0x259c11c831707ee) (w 0x162c18288230d6a 0x94c179830e8467 0xcc25b818d11ce 0x95428087f10a16)) (q (w 0xce2c583050466 0x27120c6c71b03b6 0x225c1388147027e 0x1d241a3871b0052) (w 0x76e09f865d1292 0x162c11c8271044d 0x8ce0fc87fc844f 0x1d241a381db0319))))))) (q (q (q (q (q (q (w 0x4fc32e80771292 0x6e442e8146831b 0x136401941db844e 0xce4a4874903b6) (w 0xcc38d834700f1 0x4fc32e8077031a 0x1cb419f80788067 0xce09f865d0066)) (q (w 0x1de0cb81950249 0x19f4453816f0141 0x1cb403d80e10726 0x71c42081a9034e) (w 0x59c4848383103a 0x126c28787430dee 0x1e623e84dd030e 0x61c0ef846b0385))) (q (q (w 0x5a41c182a280f7 0x71c0d380e11082 0x1c6c19e872d00f6 0x1d3423e80790266) (w 0x1e626e81870066 0x1e603c820d0e7d 0xe0c051826907d1 0x1c6c19e872d1082)) (q (w 0x1064019874d0a46 0x59a03dc73f08fa 0x147425781830706 0x18ac19285a08143) (w 0x148c28785250146 0x89209fc3d70a06 0xc8c19384ed0bfa 0x1ec050872d027e)))) (q (q (q (w 0x143c39f850307ae 0x834019874d0a46 0x2643a5407980f2 0x1d1a03cc07900f7) (w 0x51a03cc0791222 0xc1447f820d045a 0xcfc1a3872d0e36 0x1c6a03cc0790e92)) (q (w 0xcfc1a3872d113e 0x1e43a0801f0e92 0x6f4299874880f3 0x9ac26140a180f2) (w 0x10742f686030826 0x90c149414788fa 0x20643d182250a4a 0x163c3a3849b028e))) (q (q (w 0x1cfc04c851b0e96 0xcf439680330e9a 0xd1c3a4801f0e82 0x210439641478e36) (w 0xe320b7c71b067a 0x8fc1f3871308e2 0x1a9a0c6c305003e 0x65e18286c511e2)) (q (w 0x18f428d821100b5 0x9b42d882dd00fa 0x90c16582fb0d4e 0x23c409c82750426) (w 0x2ac0cb8235065e 0x14740c0801d031a 0xe0c446862d108e 0xcc3a6852302de))))) (q (q (q (q (w 0x1d1c21183050102 0xcf439681470452 0xd1c3a4801f0e82 0x1d2403c807b0e36) (w 0x76050871b068e 0x137c1c180fb0901 0x126c40c87a307fe 0xc14294804280b7)) (q (w 0xb3c43983fc8087 0xc1442088f10086 0x1e600e865d0066 0xc203dc3050431) (w 0x1cb428b80e30376 0x1974012874900f2 0x5dc07c40a1803a 0x6640838013009e))) (q (q (w 0xf340cd8076809f 0xb3c0444077827e 0x1d1c09b8113020a 0x38c027874100ee) (w 0xe5439f822b0e96 0xcc3a681fb0d2a 0x1cb428b800f0142 0x1974012874900f2)) (q (w 0x943a481bb003a 0x7600e865d01c6 0x712019c8ed112d 0x58c0884077820e) (w 0x1e60c8899d0366 0x24e406780350111 0x64c00940358362 0x8bc1044013820e)))) (q (q (q (w 0x56415e40a1840a 0x85c2ae87b11246 0x2ae291850f07ae 0x141424180e707c5) (w 0x14140e684831126 0x47615f811c81cf 0x47417589bf0665 0xf2c07f816a823b)) (q (w 0x384097413983b2 0x4dc0828112827f 0x12ac08841478052 0x1fe427980550ad2) (w 0xaca02ac1f9036e 0x55a0acc4b301fe 0x26c3d041578652 0x36c0af82a7074e))) (q (q (w 0x12b415381608137 0x26e04d83050a56 0x6c206dc39d0de9 0x75c002c007000a) (w 0x68a003c8b3079e 0x4141e440ef81de 0x4540ac81d482bf 0x40c335415983f2)) (q (w 0x1224189803e82c3 0xe9c185875f01da 0x5f42588207000a 0x12076c57d026e) (w 0x7fc03f83ab06be 0x135a03fc57d0962 0xbe4017805702aa 0x1fc076804b01ae)))))) (q (q (q (q (q (w 0x15f409b817d0962 0xf6412e8076805f 0x23c002404b8316 0x2214255857d056a) (w 0x5f42be84ab0326 0x1fe071865e80af 0x112a047c8430fe1 0x17c19540ed8042)) (q (w 0x17e1828967025a 0xc14018808f065d 0x1fc44058772811f 0x15fc2a0412d8462) (w 0x58e3fe81a282ab 0x88a0b5c22f03f2 0x2674077416f83ee 0x6060c981070226))) (q (q (w 0x1207fc0ff0ea9 0x133c27784b51342 0x266c3ad418d89ae 0x1d9c21184190e56) (w 0x106406c8726832f 0x6aa06cc763024e 0x49e182806f122a 0x1600282f300c1)) (q (w 0xe6447889671336 0x186182840b00fa 0x7c40a1818f0365 0x6b40a486148287) (w 0x17e431583fe8293 0x7c0018078831f 0x266c11c80048007 0x102c03e839911e2)))) (q (q (q (w 0x7c18286c50b62 0xf6412e81aa800b 0x12140c6407d8316 0x61c0bc418b9266) (w 0x2f408d85390066 0x181c32c847f04de 0x18bc4cd859d0f2a 0x149432f86310c56)) (q (w 0x199c24d852302ce 0x6c33086630cd6 0x244404c801f0372 0xe0c00284e5060a) (w 0x2f600e835b1082 0xf9a020c0410cbd 0x4cc065824102de 0x16c40028519017a))) (q (q (w 0x15641ad88410d8a 0x1ee428d40bd9222 0x24b42b4411b8a6e 0x5be0d981b709e6) (w 0x11f42f782d90599 0x1cac29488c1025e 0x3ac3c1875b0252 0x32c28c877d032e)) (q (w 0x2524099823502da 0xc1436285b1000a 0x161ad81b9003e 0x46c00289490cd9) (w 0x25243a64005817a 0x182002c0bd000a 0x24aa030c5b1113e 0x41c4ce40bd83fa))))) (q (q (q (q (w 0x2f43a4407d80fa 0x614296818a817b 0x16241f5817d1266 0x41c25c87628237) (w 0x184495412981f6 0x2f43a4835b00c3 0x16ca097c0050cd2 0x41c0bcc04f133a)) (q (w 0x2fe05f81a48317 0x4608280110225 0x8e447880950c29 0x23fc095800902fe) (w 0xd8c344835b1256 0x4bc3a4877f060a 0x1e02002c0050cd2 0x15f40ac400982d6))) (q (q (w 0xe5c1ce8432812b 0x267408389428227 0x44e08988408257 0x99c2d6412f86b6) (w 0xf3405183e9033a 0x1dfc3ab847d0a46 0x56410a876282b3 0x56608187790e6a)) (q (w 0x67431585ef02d1 0x62c3b183cd111a 0x1d5c23e81590e4e 0x148c4208383025e) (w 0x40c3bf85050f02 0x12097c779000a 0x4be026812f0fce 0xc1418c840b0bb9)))) (q (q (q (w 0x142c9835b01b6 0x33400340db825e 0x142c980db019b 0x226a06dc265025e) (w 0x3ce1cc889701e6 0x99400280db00ea 0x135c15786c482b3 0x164c1ad81590326)) (q (w 0x36c03a82f102fa 0x164c0668005025e 0x1c9c0268005025e 0x14443800502ea) (w 0x1bc02181aa800b 0x141ad83050632 0xcb41ab8614800b 0x164c00340cd91e2))) (q (q (w 0x4be4cd875681b7 0x1f603e818b1255 0x19a20acc6690e92 0x4ba030c74900c2) (w 0xc841a18727001a 0x24386876d000a 0x1843bf87790ec6 0x3c4334874902b2)) (q (w 0x6bc04984a68013 0x8dc3df85c10d36 0x20ac04e8413054a 0x188c2d185f10bce) (w 0x42407486250c3e 0x3423e81250f02 0x24ac13280230eae 0x1db400283210ec6)))))))) (q (q (q (q (q (q (w 0x73c03480bb0e1a 0x1a24004877f00fa 0x263bc87490cd2 0x2fc0bb81730285) (w 0x2405e866880c3 0x2f644f892a80fb 0x1e04286812d0655 0x1d5c28c800d106e)) (q (w 0x24ac1a1802311fe 0x1db40028321060a 0x2f43b187790e1a 0x19a4004807d0efe) (w 0x263448240098e92 0x5f408d8185090a 0x3fc10e407d8b12 0x2fe0fb80bd836e))) (q (q (w 0x101c245811d1209 0x16240be80bd109e 0x162405f80d7060a 0x1fc205ec19f02fa) (w 0x3a638988970322 0x24c14f803905c1 0x7b404e809f0716 0x15dc2cd85a30f46)) (q (w 0x143c1c786250c32 0x24e0e783770a46 0x1e041108157005d 0x51c074869b0126) (w 0x2f43bf892b0686 0x1c343b680050ec6 0x2ec004817d0982 0x19a434480690e92)))) (q (q (q (w 0x5f42c480be805f 0x840e2409d8012 0x41c009819f01ae 0x24017809d02fa) (w 0x6840c388c48043 0x41c09880e1038a 0x73c1bb86250b3a 0x1e04010877f0a0a)) (q (w 0x1a401780570326 0x5f43a486690d12 0x4140da40218012 0xc141f3832c805f) (w 0x33403881e080af 0x51c18280570356 0x8403080951256 0x1343a486690012))) (q (q (w 0x1e6c054888c8013 0x12c34d8763016a 0x18642d187a3084e 0x1e04291853f0c4a) (w 0x1a43bc8505000a 0x40c3bf81cf0cd2 0x2434487e70012 0x128c25080388043)) (q (w 0x3b201cc2dd0986 0x4fa025c3050256 0x14c02e81a102ca 0x3540bd804b0396) (w 0x1c343b680390c8a 0x187c2f887270a0a 0x27c01b86210c0e 0x1674213869b016a))))) (q (q (q (q (w 0x18942d1866900d2 0x73c3bc847d02ba 0x1400481030efe 0xdc3f38780806f) (w 0x1c9c01087570e6a 0x1d8a010c0090d12 0x4a4292899d0a26 0x40c3bf88410706)) (q (w 0x18643d183050ef2 0x44c3ab873509c2 0x1de4081877f000a 0x8400483750e4e) (w 0x1e041cf8154806f 0x1340108009006e 0x135a010c00902ea 0xf14079848d0326))) (q (q (w 0x1c19681e500ea 0x40c0be8593060a 0x5d400480210dfe 0x462003c04d0012) (w 0xc1447881d1054e 0x860f181aa8013 0x2454478832d076a 0x10c0048399060a)) (q (w 0x17da004c0070ab2 0x10c1cc8305024e 0x26a004c0070012 0x14dc00487810f72) (w 0xde03780ee8013 0x31a01cc1270abd 0x12e00380c101ea 0x1a6a029c0b90245)))) (q (q (q (w 0xb643bf80530096 0x12e34487490e4e 0x15e00380430731 0x1e0400383050072) (w 0x263bc80090096 0x180a01cc007011e 0x19140b884c700b6 0x143c24d80071076)) (q (w 0x1f343b1883b11d2 0x8c02f84370f02 0xe40038779060a 0xd9201cc7490012) (w 0x23c003404b8296 0x1494297879a80b7 0x1761bb86190f46 0x80a02fc00f0ead))) (q (q (w 0x73c072812500ce 0x16c02e878100be 0x1de400386890ec6 0x16c025877880b7) (w 0x1d2400480390efe 0x410780068013 0x840a440098012 0x101a010c305122a)) (q (w 0x1fcc2714039920a 0x19c01a404b830e 0x16743d1804b0342 0x1e041bb86250c32) (w 0x21041c180430e92 0x15201ac1cf000e 0xe43bf80350afa 0x23c43ab850701ca)))))) (q (q (q (q (q (w 0x1a2418280430042 0x15c14c80090302 0x34c06d4021800e 0x2600480070042) (w 0x201a010c007011e 0x84003804300f2 0x1c0358009113e 0x19b4020866a800f)) (q (w 0x6c33186610cce 0x7c04c80cb0686 0x25240034009800e 0x10ac3a740098012) (w 0xf410940218846 0x1c00481b9003e 0xd604c80068013 0x1ca400680cb0e39))) (q (q (w 0x14190872b006a 0x7c38f87210dde 0x25240048725000e 0x2432c81b9000e) (w 0x143c1ed89348013 0x1cfc23e84e10936 0x8444387410e9a 0x70428280cb003e)) (q (w 0x2401a89490106 0x1c6a010c007000a 0x240038021110e 0x197201ac1b90043) (w 0x8400480350002 0x74a004c007004a 0x3432f40218832 0x1c0998008801b)))) (q (q (q (w 0x1060dc81c8806b 0x26433584650019 0x244132801b0cda 0x1b402081b90642) (w 0x2b4346400d84ca 0x197423281610cbe 0x340dc86610cda 0x1c00f800500da)) (q (w 0x252401a800904ca 0x160038025000e 0x160028911000d 0x270a003c66908ce) (w 0x1439c877f0206 0x14dc00b40098cd2 0xa8414e895e801b 0x9241c980a2803f))) (q (q (w 0x23840e140358a46 0x1c341b381cf03be 0x1439c80350eda 0x11f420c83d7003e) (w 0x19a419c85050936 0x7e3c080050e72 0xf3431581950b41 0x7c1c8834b0c12)) (q (w 0x164006875707ae 0x148c28280050e72 0x15ac45a400d8f02 0xf6421e803b03ea) (w 0x41c0bc81070332 0x1c004800d0ec6 0x62a006c04d0ef2 0x2429b8017009a))))) (q (q (q (w 0x18a00fc0070ec6 0x104c0b4829b0016 0x1d5c23e83d70042 0x14dc3b6801701b2) (w 0xe4c13283fb0a46 0x187c3d185f10a4a 0x141400287390c32 0x138400b87568017)) (q (w 0x1c29b800b002f 0x1e040068009003e 0x1e5400b400b8ef2 0x1c00586090c56) (w 0x340028739003e 0x1de43c080090a6e 0x2402680a08013 0xe8c0b7400b8ec6))) (q (q (w 0x5e0028100801b 0x15fc006857f089d 0x2c1fd80170e92 0x1272004c00903f2) (w 0x1edc2c980c5074a 0x29400380170e92 0xa4409040078012 0x8740d881f903ce)) (q (w 0x11c09d813d028e 0x1bec179823908e6 0x13543f080150206 0x1d242c982f502fa) (w 0xe6c0048137002e 0x2e33480050e72 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1843241),(1,16711311401),(2,14429388853),(3,1116980128963821621),(4,1117024659184746549),(5,9150620972045170024488),(7,15369576601),(8,1085495066900881448),(9,1085494515601571880),(10,16175112393),(11,1116976278525452341),(12,571996609764312251149975617671),(13,548888),(14,1835104),(17,136354811420792),(18,2039961),(20,110510113611816),(21,684615321202122776),(23,11946483752),(24,110511187370024),(25,14429864082),(27,689132665798303784),(28,9335169526509597991032),(30,12819038232),(31,1044931881580167208),(34,689120570029908063),(36,1139548160517701793),(38,136349642825769),(39,8523422693278899150888),(40,110511590154375),(41,38388006895676051561898013),(44,139654620700759),(57,10000425012),(59,127008022511656),(61,118207768748072),(62,9335169526511141060648),(63,125351036878872),(70,10537345160),(71,118210990121000),(73,95044101696332306989392309949884281272656528949878804),(75,995397782834741403),(76,2072825),(81,38387896287281850947977286),(83,1144053401694109768),(85,34897343597550057887119129673395410492580658888748),(87,2089126),(88,17114833056),(91,9150490372056238145656),(97,136354475868247),(104,117658012811350),(108,1117019159479066729),(110,1286196),(111,77380624486820780614983845),(113,1253428),(115,37783433336941040000999469),(117,17047003262),(123,1116976276981866520),(124,125355869642805),(126,77380587624843534990278776),(129,2072801),(130,11208286248),(131,15503515688),(132,14020088505352818434077),(133,139100905808007),(134,140203907678439),(136,1035923583015108649),(138,140754603090108),(139,136903559790678),(143,117661166936161),(152,1044931881714614312),(153,16711753768),(154,10268852358),(155,132506789158952),(156,12684001320),(166,109961364119639),(167,9445881509000407982133),(169,111528867658707442202353724),(173,1286297),(175,9060122664),(177,12751781941),(179,38388006967746293205286953),(182,16712081448),(185,11879702568),(190,16174686248),(193,136904835670056),(196,1466420),(199,15348263088608410132574),(207,16980517024),(216,1196166),(228,16710942744),(238,8892267502764704342056),(249,140204713058493),(253,10671562888),(256,1035945575865442438),(262,1876020),(263,15100747816),(269,1035946125218226216),(273,12751790120),(279,17113866280),(281,2089107),(293,108203214755541699263078479),(332,1892524),(333,37783433336941040001228877),(342,1148550411634614473),(354,16711950460),(362,16711024712),(379,7895909093815544946774),(422,129661795582611912733114394),(443,14020097521897922011165),(447,314470925933356883127793164305),(461,136352864329753),(477,1153060608935755995),(481,314474553079777631738687561757),(485,12685000756),(486,38388006967746293205286972),(496,106389641527148872808505361),(498,13134545706772720951337),(500,314473646385435442613838397520),(511,115465624213973144286584926),(512,1022588949788674976496357220439),(515,139104395952301),(520,136903559970902),(539,1117018059497611305),(545,1085495618804056136),(548,12617809972),(549,16107323526),(557,2089012),(566,33854018585804027250196524),(569,1135037413527748780),(590,1117016417478754424),(598,17114833103),(600,77380661380308926490812592),(624,14020097521898996146268),(655,13134969046239419998249),(656,1720513054888607838),(659,1212468),(665,136902686973977),(673,12617670708),(675,117658012614742),(696,1556532),(716,16980336836),(717,314474553264218049226603929629),(727,8265145769249180598430),(740,141298385494152),(749,117657543163990),(759,3416421),(787,77380587633869427754893516),(807,136354877857879),(846,1144031963700273247),(848,2150128559605231334346751075393563),(867,9445818456959444811977),(882,17114833118),(888,2089211),(907,1153060605445120093),(938,16980091054),(965,7674777890300112208007),(966,139104395403409),(971,14056855885013754445856),(975,111225787599528250737033264),(977,3383679),(981,140204712902846),(985,140204712886460),(988,141295700902008),(995,8596867351469420511256),(997,1008928926440464542),(1008,77380144848956865694474416),(1019,1153061704151851161),(1020,2089138),(1027,136349240836216),(1036,3383655),(1091,2040033),(1116,9445818460256972906672),(1122,15503605895),(1132,108203214782563847118823462),(1146,1139547060065779832),(1155,9150670547930928717944),(1156,7727890247903576009709022910128169),(1169,14093884498194169970782),(1176,16712081609),(1180,10738671763),(1187,130870499888153826834022420),(1188,2089209),(1228,113809722351750),(1239,139104395452569),(1246,9335183041156771029112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x11cc0a881070261 0x127436383b70516 0x1f8400582ad1172 0x164c003813702fa) (w 0x1ce41cd8009002a 0x1d240818669000a 0x87a003c04d002e 0x3040ff81730eaa)) (q (w 0x23d2004c5730fee 0x1ce2005c383008a 0xee4002800d8186 0x1e04004869a802f) (w 0x1eaa004c3870712 0x1ecc313820b0f96 0x1e8c1ff401f8a56 0xbc4cc40219032))) (q (q (w 0x12404484f3137a 0xf84261835b08f6 0x33c344864505be 0x180c2f080310192) (w 0x22c004849b0042 0x16bc00f40098062 0x1e043dc86e5095a 0x1d8c06c808b0012)) (q (w 0xee401881fb009e 0x8c00387790e72 0x26002877f002e 0x7a43018401036d) (w 0xb7c0b8837f098e 0x1ce404580cf0c8a 0x2c0118757085a 0xc6a00fc7630936)))) (q (q (q (w 0x1bc18485ef0a3e 0x7c013844b031e 0x8c3ab842d0ec6 0x1dfc002800b0ef2) (w 0x13dc00c400b800e 0x201c4628257021e 0x33c00cc08900de 0x25a00fc1fb0116)) (q (w 0x19409e83190182 0x1bc0c883091272 0x9c225815b0532 0x2e003800b003e) (w 0x12b41dd80c10765 0x1e043dc80b10dca 0x5c01180090016 0x143bf83b9000e))) (q (q (w 0x2e1dc80c28013 0xfc00980df01f1 0x15640058031026e 0x1c0be85890e72) (w 0x32005c00500fa 0xe407c400d8772 0xc409b84b1007e 0x1f40058781001a)) (q (w 0x1624002800702fa 0xc54172878a8017 0x6c4085855301fa 0x1e8c044852100de) (w 0x3f2006c19f0a22 0x1bc0d8810b04a2 0x1664483827b0112 0x342f683e5046a))))) (q (q (q (q (w 0x1400a87570e72 0x363b18007033e 0x5040f78111036d 0xc240328319012e) (w 0x9c04288070322 0x67c06489af001a 0x25c203400d800e 0x6441848065027a)) (q (w 0x9c04288070532 0x1e34064800d0032 0xe1c00b89af033e 0x3600280070e72) (w 0x343c081f30229 0x1dfc00485890016 0x42416f87968013 0x33c344864506c6))) (q (q (w 0x22c00380b30192 0x1d5c34d847d0712 0x1ce4003802303f6 0x5c018800b800a) (w 0x3600380090ef2 0x4410089990111 0xb4401181dd009e 0x1c018868900a6)) (q (w 0x2340028781026e 0x5c01881fb0d36 0x8c0a74011800e 0x4dc0be8031007e) (w 0x5c00880070afa 0x1a22006c009001a 0x54c3cf401182b6 0x8c0378757086e)))) (q (q (q (w 0x191422582df02e2 0x5c005802d004e 0x3400480070ef2 0x19c4a385fe8017) (w 0x61c07d808911b2 0x201c3fc80af004e 0x39420f85690932 0x1d8c01187570de2)) (q (w 0x7e400287390c9e 0x201a009c0070466 0x5606080511272 0x2ac35083030699) (w 0x7ac40c87a30496 0xa6c30c862303da 0xd8c02983770b36 0x148c1eb80e70712))) (q (q (w 0x1db4386841f0022 0x5434d80230eae 0x1ce43c08059000e 0x51414c4019800a) (w 0x1e8c49182bb08da 0x166c30c81ed03d6 0x1a6c1c4805306ee 0x1439c8007002a)) (q (w 0x16400c80110ec6 0x1c00b84c10f02 0x4a008c0050e72 0x110c08640138afa) (w 0x5c13280110026 0x24282800d0016 0x5c49c80b68017 0x240e786890192)))))) (q (q (q (q (q (w 0x4d2004c0070016 0x83c3a4400b80de 0x1d2400080070012 0xd0c32d40078012) (w 0x14004c14d0e32 0x94003400d803a 0x94336400d801a 0x4e012866a8023)) (q (w 0x4a00ac533000d 0x1c00a80138132 0xb140034015801a 0x66068865a802f) (w 0x5200fc0250ccd 0x2040044015802e 0x143968133000a 0xce400e4009800e))) (q (q (w 0x260dc8009002f 0x32011c0250cb1 0x42013c0070266 0x1f1a016c3871292) (w 0x2524008851d02ce 0xb401281c904ca 0x7400a8019000e 0x3401380050012)) (q (w 0x221c0038009003e 0x1c0b68009800e 0x8a008c1b9001b 0x400e40159262) (w 0x1c19a8014803f 0x1400880190012 0x6f4002c00d003e 0x1cb4081873a800f)))) (q (q (q (w 0xf411181628013 0x1e00281bb000e 0x22a006c01d041e 0x460038087006e) (w 0x5600283370019 0x660078031009d 0x36002811f0019 0x1c006807b00ed)) (q (w 0x176a00cc0070032 0x5439e822f0466 0x24c0338088803f 0x1a4c34e83c306c6) (w 0x440fd867b0166 0x341328031011a 0x1c040801b0a8e 0x1cc4399801f0ab2))) (q (q (w 0x1c5a00dc019002a 0x42c1f084c30b92 0x2c2f08603020a 0x1c00880890042) (w 0x1a7431d82df0936 0x2405381fb019e 0x44397867b0836 0x9940078031011a)) (q (w 0x1cc400d873b001a 0x1c00f8559002a 0x1a004c019000a 0x1c10d8009011e) (w 0x140dd80090032 0x832003c0e3000b 0xc0194009800a 0x1ca001c0050312))))) (q (q (q (q (w 0x140c4400b800a 0x3e0028448801b 0x15c2008c0050795 0x142934015800a) (w 0x6e00285428033 0x37200fc00508b5 0x140af4021800a 0x9600281388047)) (q (w 0xa02002c00500fd 0x45c39c40278052 0x6e00d81b08053 0x6ca011c023004a) (w 0x1c0df800d007a 0x2c00c40258046 0x9439c800d0066 0x2c00180228017))) (q (q (w 0x196c1a182d48007 0xc396851501a2 0xbdc270400d8016 0x11f424d89090042) (w 0x1cb4281850f001a 0xc20880290e5e 0x2400585150046 0x5c01586688007)) (q (w 0x3da005c003000e 0x360018017000e 0xc006833505a9 0x2c00b80128033) (w 0x9c00d400b8006 0x71c12182d10306 0x106405183e90cb2 0x11f419a8167079a)))) (q (w 0x148c1c380050392 0x2c00680170012 0x7400380190006 0xc00080228007) (w 0x440fa80148003 0x7c00080eb001e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h28 h44 h64 h66 h75 h81 h91 h96 h106 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1595,Z2617,Z3825⟩,⟨Z565,(R Z1869 u108 108),Z2770,Z3954⟩,⟨Z968,Z2064,(R u57 Z2950 57),Z4090⟩,⟨(R u96 Z1223 96),Z2379,Z3301,Z4166⟩⟩,⟨⟨Z173,(R u96 (R Z1657 u92 92) 96),Z2652,Z3877⟩,⟨Z708,(R u37 Z1910 37),Z2814,Z3983⟩,⟨Z1016,Z2170,Z3105,Z4108⟩,⟨Z1313,Z2415,Z3392,Z1313⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1761 u66 66),Z2677,Z3913⟩,⟨(R u96 Z809 96),(R u101 Z1986 101),Z2859,Z4024⟩,⟨(R u85 Z1066 85),(R u44 Z2240 44),(R Z3182 u64 64),Z4134⟩,⟨Z1470,Z2463,Z3632,Z1470⟩⟩,⟨⟨(R u65 Z440 65),Z1814,Z2693,Z3933⟩,⟨Z883,Z2034,(R u57 Z2921 57),Z4043⟩,⟨(R u85 Z1159 85),Z2343,(R Z3235 u64 64),Z4150⟩,⟨(R u96 Z1541 96),Z2562,Z3758,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u96 Z1634 96),Z2627,Z3830⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1890 101),Z2792,Z3958⟩,⟨Z972,(R u121 (R u106 Z2100 106) 121),(R u57 Z3000 57),Z4095⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2389,(R u96 Z3305 96),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z177,(R u37 (R u1 Z1672 1) 37),Z2658,Z3881⟩,⟨Z740,(R u101 Z1933 101),Z2829,Z3999⟩,⟨Z1027,Z2207,(R u57 Z3118 57),Z4112⟩,⟨(R (R Z1337 u92 92) u122 122),Z2421,Z3467,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R Z350 u69 69),Z1782,Z2681,Z3917⟩,⟨(R u96 Z815 96),(R u101 Z1996 101),(R Z2885 u64 64),Z4028⟩,⟨(R u85 Z1104 85),Z2276,Z3198,Z4138⟩,⟨Z1507,Z2476,Z3652,Z1507⟩⟩,⟨⟨Z471,(R u44 Z1823 44),Z2697,Z3937⟩,⟨Z903,Z2045,(R u57 Z2927 57),Z4047⟩,⟨(R u85 Z1170 85),(R u106 Z2356 106),(R Z3259 u123 123),Z4154⟩,⟨Z1553,Z2577,Z3763,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1641 96),(R Z2642 u123 123),Z3854⟩,⟨Z621,(R u101 Z1895 101),Z2797,Z3969⟩,⟨(R Z985 u81 81),(R u106 Z2150 106),(R u57 Z3011 57),Z4099⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2394,(R u96 Z3309 96),(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z187,(R u101 (R u65 Z1703 65) 101),Z2662,Z3886⟩,⟨(R Z776 u75 75),(R u101 Z1939 101),Z2840,Z4009⟩,⟨(R Z1037 u92 92),(R (R (R Z2221 u75 75) u108 108) u123 123),(R u121 Z3143 121),Z4126⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2427,Z3525,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z399,Z1798,Z2685,Z3922⟩,⟨Z821,Z2011,Z2908,Z4032⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),(R Z3206 u122 122),Z4142⟩,⟨Z1520,(R Z2486 u108 108),Z3661,Z1520⟩⟩,⟨⟨(R u106 Z492 106),Z1848,(R u37 (R u21 Z2720 21) 37),Z3943⟩,⟨Z927,Z2051,(R u121 Z2940 121),Z4080⟩,⟨Z1201,(R u106 Z2366 106),Z3293,Z4158⟩,⟨(R u96 Z1582 96),(R Z2588 u122 122),Z3778,(R u96 Z1582 96)⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u96 Z1648 96),Z2648,Z3873⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),Z2806,Z3977⟩,⟨(R u28 Z994 28),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4104⟩,⟨Z1293,Z2411,Z3328,Z1293⟩⟩,⟨⟨Z261,(R u106 Z1749 106),Z2666,Z3906⟩,⟨Z781,(R u37 Z1959 37),Z2850,Z4017⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2230 44),Z3178,Z4130⟩,⟨(R u28 Z1408 28),Z2435,Z3569,(R u28 Z1408 28)⟩⟩,⟨⟨Z403,Z1808,Z2689,Z3928⟩,⟨(R u21 (R u1 Z836 1) 21),Z2028,(R u57 Z2915 57),Z4038⟩,⟨(R u21 Z1140 21),Z2325,Z3211,Z4146⟩,⟨(R u96 Z1537 96),(R u121 Z2516 121),Z3689,(R u96 Z1537 96)⟩⟩,⟨⟨(R u106 Z501 106),(R Z1865 u108 108),(R u101 (R u85 Z2746 85) 101),Z3949⟩,⟨(R (R Z934 u66 66) u81 81),Z2056,(R u121 Z2944 121),Z4086⟩,⟨(R u96 Z1217 96),(R u106 Z2372 106),(R u96 Z3297 96),Z4162⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z2593 u122 122),Z3786,(R u96 (R u91 Z1586 91) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1597 91),Z2618,Z3826⟩,⟨(R u44 (R u28 Z585 28) 44),(R Z1870 u108 108),Z2771,Z3955⟩,⟨Z969,(R u57 Z2076 57),(R u57 Z2951 57),Z4092⟩,⟨(R u96 Z1225 96),Z2382,Z3302,Z4167⟩⟩,⟨⟨Z174,(R u96 (R Z1658 u92 92) 96),Z2653,Z3878⟩,⟨Z715,(R u37 Z1911 37),Z2815,Z3990⟩,⟨Z1018,(R u44 Z2171 44),(R u57 Z3106 57),Z4109⟩,⟨Z1322,Z2416,Z3394,Z1322⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1765,Z2678,Z3914⟩,⟨Z810,(R u101 Z1987 101),(R Z2880 u64 64),Z4025⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u44 Z2241 44),Z3183,Z4135⟩,⟨(R u85 Z1482 85),Z2465,Z3635,(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z441 65),Z1817,Z2694,Z3934⟩,⟨Z897,Z2042,(R u57 Z2922 57),Z4044⟩,⟨(R u85 Z1166 85),Z2345,(R Z3236 u64 64),Z4151⟩,⟨(R u96 Z1542 96),Z2563,Z3759,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 Z1635 96),Z2630,Z3833⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 Z1891 101),Z2794,Z3960⟩,⟨(R u91 Z979 91),(R u121 Z2102 121),(R u57 Z3001 57),Z4096⟩,⟨(R u121 Z1268 121),Z2390,(R u96 Z3306 96),(R u121 Z1268 121)⟩⟩,⟨⟨Z184,(R u37 (R u1 Z1678 1) 37),Z2659,Z3882⟩,⟨Z747,(R u101 Z1934 101),Z2837,Z4001⟩,⟨Z1028,(R (R Z2217 u108 108) u123 123),(R u121 Z3132 121),Z4113⟩,⟨(R (R Z1338 u92 92) u122 122),Z2424,Z3508,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R Z352 u69 69),Z1787,Z2682,Z3918⟩,⟨(R u96 Z817 96),(R u101 Z1997 101),Z2899,Z4029⟩,⟨(R u85 Z1105 85),(R u37 Z2281 37),Z3200,Z4139⟩,⟨Z1510,Z2477,Z3654,Z1510⟩⟩,⟨⟨Z486,(R u44 Z1829 44),(R u37 (R u21 Z2710 21) 37),Z3938⟩,⟨Z920,Z2047,(R u57 Z2928 57),Z4048⟩,⟨(R u85 Z1171 85),Z2358,(R Z3260 u123 123),Z4155⟩,⟨Z1569,Z2579,Z3764,Z1569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 Z1642 96),(R Z2644 u123 123),Z3861⟩,⟨Z622,(R u101 Z1896 101),Z2802,Z3971⟩,⟨Z989,(R u106 Z2152 106),(R u57 Z3013 57),Z4100⟩,⟨Z1288,Z2399,(R u96 Z3310 96),Z1288⟩⟩,⟨⟨(R Z188 u66 66),(R u101 (R u65 Z1704 65) 101),Z2663,Z3895⟩,⟨Z777,(R u101 Z1940 101),Z2841,Z4011⟩,⟨(R Z1039 u92 92),(R (R Z2222 u75 75) u123 123),(R u121 Z3144 121),Z4127⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2430,Z3563,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z400,Z1799,Z2686,Z3923⟩,⟨(R u96 Z822 96),Z2019,Z2909,Z4033⟩,⟨(R u85 Z1111 85),(R u101 Z2311 101),(R Z3207 u122 122),Z4143⟩,⟨(R u96 Z1527 96),(R Z2487 u108 108),Z3663,(R u96 Z1527 96)⟩⟩,⟨⟨(R u106 Z495 106),Z1851,(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨(R (R Z930 u66 66) u81 81),Z2052,(R u121 Z2941 121),Z4083⟩,⟨(R u96 Z1213 96),(R u106 Z2367 106),(R u96 Z3294 96),Z4159⟩,⟨(R u96 Z1583 96),(R Z2589 u122 122),Z3780,(R u96 Z1583 96)⟩⟩⟩,⟨⟨⟨Z141,(R u96 (R Z1653 u92 92) 96),Z2649,Z3874⟩,⟨Z671,(R u37 Z1906 37),Z2811,Z3978⟩,⟨(R u28 Z1000 28),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4105⟩,⟨Z1294,Z2412,Z3331,Z1294⟩⟩,⟨⟨Z262,Z1750,Z2674,Z3908⟩,⟨Z790,(R u37 Z1961 37),Z2855,Z4020⟩,⟨(R u85 Z1060 85),(R u44 Z2231 44),(R Z3179 u64 64),Z4131⟩,⟨(R u28 Z1409 28),Z2437,Z3570,(R u28 Z1409 28)⟩⟩,⟨⟨Z404,Z1810,Z2690,Z3930⟩,⟨(R u21 (R u1 Z842 1) 21),Z2029,(R u57 Z2917 57),Z4040⟩,⟨(R u21 Z1144 21),Z2329,(R Z3232 u64 64),Z4147⟩,⟨(R u96 Z1538 96),(R Z2537 u81 81),Z3739,(R u96 Z1538 96)⟩⟩,⟨⟨(R u106 Z504 106),(R Z1866 u108 108),Z2753,Z3951⟩,⟨Z936,Z2058,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4087⟩,⟨(R u96 Z1219 96),(R u106 Z2373 106),Z3298,Z4163⟩,⟨(R u96 Z1587 96),Z2594,Z3787,(R u96 Z1587 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u91 Z1598 91),Z2619,Z3827⟩,⟨Z602,(R u37 (R Z1888 u5 5) 37),Z2790,Z3956⟩,⟨(R u91 Z970 91),(R u121 (R u106 Z2093 106) 121),(R u57 Z2953 57),Z4093⟩,⟨(R u96 Z1226 96),Z2385,(R u96 Z3303 96),(R u96 Z1226 96)⟩⟩,⟨⟨Z175,Z1659,Z2654,Z3879⟩,⟨Z724,(R u37 Z1912 37),Z2823,Z3993⟩,⟨Z1019,(R u44 Z2172 44),(R u57 Z3112 57),Z4110⟩,⟨Z1331,Z2417,Z3458,Z1331⟩⟩,⟨⟨Z305,Z1771,Z2679,Z3915⟩,⟨(R u96 Z813 96),(R u101 Z1988 101),(R Z2881 u64 64),Z4026⟩,⟨Z1076,(R u44 Z2242 44),(R Z3184 u64 64),Z4136⟩,⟨(R u85 Z1488 85),Z2470,Z3644,(R u85 Z1488 85)⟩⟩,⟨⟨(R Z455 u75 75),Z1818,Z2695,Z3935⟩,⟨Z898,Z2043,(R u57 Z2923 57),Z4045⟩,⟨(R u85 Z1167 85),Z2349,Z3237,Z4152⟩,⟨Z1544,Z2565,Z3761,Z1544⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1636 96),Z2636,Z3835⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1892 101),Z2795,Z3961⟩,⟨(R u91 Z980 91),(R u121 Z2106 121),(R u57 Z3002 57),Z4097⟩,⟨(R u121 Z1271 121),Z2391,Z3307,(R u121 Z1271 121)⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1692 65) 101),Z2660,Z3883⟩,⟨Z749,(R u101 Z1936 101),Z2838,Z4003⟩,⟨Z1031,(R (R (R Z2219 u75 75) u108 108) u123 123),(R u121 Z3137 121),Z4124⟩,⟨(R (R Z1340 u92 92) u122 122),Z2425,Z3521,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z378,Z1796,Z2683,Z3919⟩,⟨(R u96 Z819 96),(R u101 Z1998 101),Z2906,Z4030⟩,⟨(R u85 Z1106 85),Z2299,Z3204,Z4140⟩,⟨Z1518,(R Z2482 u108 108),Z3658,Z1518⟩⟩,⟨⟨Z488,Z1841,(R u37 (R u21 Z2716 21) 37),Z3939⟩,⟨Z922,Z2048,(R u57 Z2929 57),Z4049⟩,⟨Z1182,(R u106 Z2361 106),(R Z3262 u123 123),Z4156⟩,⟨Z1573,Z2583,Z3775,Z1573⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u96 Z1646 96),(R Z2646 u123 123),Z3866⟩,⟨Z651,(R u101 Z1898 101),Z2803,Z3972⟩,⟨Z990,(R u106 Z2161 106),Z3052,Z4101⟩,⟨(R u28 Z1289 28),Z2401,Z3311,(R u28 Z1289 28)⟩⟩,⟨⟨(R Z190 u66 66),Z1712,Z2664,Z3900⟩,⟨Z778,(R u101 Z1941 101),Z2842,Z4013⟩,⟨(R Z1040 u92 92),(R u44 Z2228 44),Z3155,Z4128⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2432,Z3564,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z401,Z1800,Z2687,Z3926⟩,⟨(R u96 Z823 96),Z2020,Z2910,Z4036⟩,⟨(R u85 Z1112 85),(R u101 Z2316 101),(R Z3209 u122 122),Z4144⟩,⟨(R u96 Z1529 96),Z2488,Z3665,(R u96 Z1529 96)⟩⟩,⟨⟨Z497,Z1854,(R u101 (R u85 Z2742 85) 101),Z3947⟩,⟨(R (R Z932 u66 66) u81 81),Z2054,(R u121 Z2942 121),Z4084⟩,⟨Z1215,(R u106 Z2368 106),Z3295,Z4160⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z2591 u122 122),Z3783,(R u96 (R u91 Z1584 91) 96)⟩⟩⟩,⟨⟨⟨Z161,(R u96 (R Z1654 u92 92) 96),Z2650,Z3875⟩,⟨Z694,(R u37 Z1907 37),Z2812,Z3980⟩,⟨(R u28 Z1007 28),(R (R u106 Z2168 106) u122 122),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4106⟩,⟨(R u28 Z1299 28),Z2413,Z3339,(R u28 Z1299 28)⟩⟩,⟨⟨Z287,(R u106 Z1752 106),Z2675,Z3909⟩,⟨Z792,(R u37 Z1969 37),Z2856,Z4021⟩,⟨(R u85 Z1062 85),(R u44 Z2232 44),(R Z3180 u64 64),Z4132⟩,⟨(R u28 Z1410 28),(R u44 Z2446 44),Z3593,(R u28 Z1410 28)⟩⟩,⟨⟨Z405,Z1811,Z2691,Z3931⟩,⟨(R u21 (R u1 Z847 1) 21),Z2030,(R u57 Z2918 57),Z4041⟩,⟨(R u85 Z1156 85),Z2332,(R Z3233 u64 64),Z4148⟩,⟨(R u96 Z1539 96),Z2541,Z3742,(R u96 Z1539 96)⟩⟩,⟨⟨(R Z506 u66 66),Z1867,Z2764,Z3952⟩,⟨Z943,Z2060,(R u57 Z2947 57),Z4088⟩,⟨Z1221,(R u106 Z2374 106),(R u96 Z3299 96),Z4164⟩,⟨(R u96 Z1588 96),Z2615,Z3789,(R u96 Z1588 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1599,Z2620,Z3829⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1889 101),Z2791,Z3957⟩,⟨(R u91 Z971 91),(R u121 (R u106 Z2096 106) 121),(R u57 Z2955 57),Z4094⟩,⟨Z1235,Z2388,Z3304,Z1235⟩⟩,⟨⟨Z176,(R u37 (R u1 Z1666 1) 37),Z2656,Z3880⟩,⟨Z735,(R u101 Z1932 101),Z2824,Z3997⟩,⟨Z1021,(R u44 Z2175 44),(R u57 Z3117 57),Z4111⟩,⟨(R (R Z1336 u92 92) u122 122),Z2420,Z3463,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z308,Z1773,Z2680,Z3916⟩,⟨Z814,(R u101 Z1995 101),(R Z2884 u64 64),Z4027⟩,⟨(R u85 Z1103 85),(R u44 Z2243 44),Z3187,Z4137⟩,⟨Z1500,Z2475,Z3645,Z1500⟩⟩,⟨⟨Z459,Z1819,Z2696,Z3936⟩,⟨Z901,Z2044,(R u57 Z2925 57),Z4046⟩,⟨(R u85 Z1168 85),(R Z2351 u42 42),(R Z3258 u123 123),Z4153⟩,⟨Z1551,Z2567,Z3762,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u96 Z1640 96),(R Z2641 u123 123),Z3839⟩,⟨Z619,(R u101 Z1894 101),Z2796,Z3963⟩,⟨(R u91 Z982 91),(R u121 Z2109 121),(R u57 Z3010 57),Z4098⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2392,(R u96 Z3308 96),(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1698 65) 101),Z2661,Z3884⟩,⟨Z760,(R u101 Z1937 101),Z2839,Z4006⟩,⟨(R Z1036 u92 92),(R (R (R Z2220 u75 75) u108 108) u123 123),(R u121 Z3138 121),Z4125⟩,⟨(R u91 Z1378 91),Z2426,Z3524,(R u91 Z1378 91)⟩⟩,⟨⟨Z379,Z1797,Z2684,Z3920⟩,⟨(R u96 Z820 96),(R u101 Z2000 101),Z2907,Z4031⟩,⟨(R u85 Z1107 85),(R u101 Z2304 101),(R Z3205 u122 122),Z4141⟩,⟨Z1519,(R Z2484 u108 108),Z3660,Z1519⟩⟩,⟨⟨(R u106 Z489 106),Z1847,(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨Z924,Z2049,(R u121 Z2939 121),Z4079⟩,⟨Z1189,(R u106 Z2362 106),(R Z3263 u123 123),Z4157⟩,⟨(R u96 (R u91 Z1580 91) 96),Z2586,Z3776,(R u96 (R u91 Z1580 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u96 Z1647 96),Z2647,Z3868⟩,⟨(R Z668 u69 69),(R u101 Z1901 101),Z2804,Z3973⟩,⟨(R u28 Z991 28),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4102⟩,⟨(R u28 Z1290 28),Z2409,Z3321,(R u28 Z1290 28)⟩⟩,⟨⟨Z247,(R Z1734 u42 42),Z2665,Z3904⟩,⟨Z779,Z1958,Z2849,Z4015⟩,⟨(R Z1041 u92 92),(R u44 Z2229 44),Z3158,Z4129⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2434,Z3568,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z402,Z1801,Z2688,Z3927⟩,⟨Z825,Z2025,Z2911,Z4037⟩,⟨Z1128,(R u101 Z2317 101),(R Z3210 u122 122),Z4145⟩,⟨(R u96 Z1530 96),(R u57 Z2490 57),Z3668,(R u96 Z1530 96)⟩⟩,⟨⟨(R u106 Z498 106),Z1860,(R u101 (R u85 Z2745 85) 101),Z3948⟩,⟨(R (R Z933 u66 66) u81 81),Z2055,(R u121 Z2943 121),Z4085⟩,⟨(R u96 Z1216 96),Z2369,Z3296,Z4161⟩,⟨(R u96 (R u91 Z1585 91) 96),(R Z2592 u122 122),Z3784,(R u96 (R u91 Z1585 91) 96)⟩⟩⟩,⟨⟨⟨Z172,(R u96 (R Z1655 u92 92) 96),Z2651,Z3876⟩,⟨Z697,(R u37 Z1909 37),Z2813,Z3981⟩,⟨Z1012,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4107⟩,⟨(R u28 Z1302 28),Z2414,Z3341,(R u28 Z1302 28)⟩⟩,⟨⟨Z289,(R u106 Z1755 106),Z2676,Z3911⟩,⟨(R u96 Z806 96),(R u101 Z1985 101),Z2858,Z4022⟩,⟨(R u85 Z1064 85),(R u44 Z2233 44),(R Z3181 u64 64),Z4133⟩,⟨(R u28 Z1414 28),(R Z2459 u64 64),Z3620,(R u28 Z1414 28)⟩⟩,⟨⟨(R u65 Z437 65),Z1813,Z2692,Z3932⟩,⟨(R u21 (R u1 Z849 1) 21),Z2031,(R u57 Z2919 57),Z4042⟩,⟨(R u85 Z1157 85),Z2339,(R Z3234 u64 64),Z4149⟩,⟨(R u96 Z1540 96),Z2560,Z3756,(R u96 Z1540 96)⟩⟩,⟨⟨Z519,(R Z1868 u108 108),Z2768,Z3953⟩,⟨(R u91 Z967 91),Z2061,(R u57 Z2948 57),Z4089⟩,⟨(R u96 Z1222 96),Z2375,(R u96 Z3300 96),Z4165⟩,⟨(R u96 Z1589 96),Z2616,Z3792,(R u96 Z1589 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
