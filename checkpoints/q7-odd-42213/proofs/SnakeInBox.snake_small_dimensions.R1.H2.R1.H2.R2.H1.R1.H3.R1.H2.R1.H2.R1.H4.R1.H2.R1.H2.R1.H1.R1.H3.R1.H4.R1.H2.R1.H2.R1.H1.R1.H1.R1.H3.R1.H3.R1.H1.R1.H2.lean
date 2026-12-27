import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2677568 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 139103053652125) (lf 3440987)) (node (lf 1812111379) (lf 1531963) (lf 8121032805) (lf 10469269532)) (node (lf 84122707067016) (lf 1477237857080344584) (lf 2023635) (lf 136351522422836)) (node (lf 56627600613383) (lf 121510599237829) (lf 3252619) (lf 136354743648356))) (node (node (lf 13221798021) (lf 12550840499) (lf 53332690051153) (lf 3506535)) (node (lf 46732801122309) (lf 106115691372703) (lf 909419) (lf 100066161770526)) (node (lf 85837127537679366701088780) (lf 6241787981) (lf 7852433461) (lf 116561118134336)) (node (lf 1035927981531652230) (lf 119311441649815) (lf 3424537) (lf 1035927981531652230))) (node (node (lf 1140924423) (lf 3691405335) (lf 107598678076773038304034852) (lf 3383707)) (node (lf 7822122132367603810436) (lf 811075) (lf 139104127590573) (lf 14362001443)) (node (lf 18144022437905) (lf 14966972615) (lf 1024123) (lf 15302418532)) (node (lf 1044931881915957412) (lf 136903762026649) (lf 3309867) (lf 1044931881915957412))) (node (node (lf 918828892453707908) (lf 4362526761) (lf 13208337187768711561254) (lf 10200834072)) (node (lf 118208171548823) (lf 1630279) (lf 130857723297968) (lf 126455112319016)) (node (lf 55528088969221) (lf 6107603027) (lf 909407) (lf 138552693194836)) (node (lf 11611185293) (lf 53332555767837) (lf 3293515) (lf 11611185293)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 6510338135) (lf 3318163)) (node (lf 14161191059) (lf 16845889723) (lf 15638257893) (lf 105563585773596)) (node (lf 118757524668552) (lf 12175328519692063703106) (lf 2056371) (lf 13087719478)) (node (lf 100617059377319) (lf 990910679573217476) (lf 3350935) (lf 136354877866086))) (node (node (lf 2617434119) (lf 1482805) (lf 123709958095056) (lf 3342703)) (node (lf 117108257235091) (lf 864796144299262110) (lf 1958123) (lf 123155906297886)) (node (lf 120956816408716) (lf 14027432133) (lf 16577781975) (lf 126456722931776)) (node (lf 3288670247) (lf 9076798002144061571222) (lf 3375389) (lf 3288670247))) (node (node (lf 2751602697) (lf 105015642742935) (lf 128108474179749) (lf 83572547584016)) (node (lf 47830836387863) (lf 1859779) (lf 7449927727) (lf 1925155)) (node (lf 35736342732825) (lf 8781650092566125265038) (lf 16846119099) (lf 1597547)) (node (lf 385069) (lf 1117015867454554264) (lf 3522869) (lf 385069))) (node (node (lf 87420906365063) (lf 8120623145) (lf 9076870068535266394310) (lf 105563317338136)) (node (lf 100615985488019) (lf 5839052807) (lf 129757943038128) (lf 138549740404776)) (node (lf 125905692598437) (lf 14430150867) (lf 1024097) (lf 15772336214)) (node (lf 7449468943) (lf 105181121531399715726917660) (lf 3391829) (lf 7449468943)))) (node (node (node (lf 2483101701) (lf 11879653521) (lf 6376054863) (lf 3391845)) (node (lf 46731190509587) (lf 68723570745373) (lf 15638257833) (lf 123155772080156)) (node (lf 50029725442067) (lf 1925325) (lf 1126035161941164210) (lf 125356540198966)) (node (lf 127005875314855) (lf 990910679573102740) (lf 3178761) (lf 16912449643))) (node (node (lf 11208302727) (lf 93091568025196665124454420) (lf 6913040483) (lf 3473779)) (node (lf 99516339658901) (lf 12953567408) (lf 68726792429645) (lf 136350046027806)) (node (lf 86441664369572614550798358) (lf 15906611405) (lf 991337) (lf 138551351017536)) (node (lf 7046832169) (lf 123709622509781) (lf 3326241) (lf 7046832169))) (node (node (lf 92918464454791) (lf 1107989974220161174) (lf 1044961022799544484) (lf 105562780467216)) (node (lf 47832447049751) (lf 6778691653) (lf 16040714415) (lf 100066832859176)) (node (lf 87046201075363972785569808) (lf 6510223377) (lf 8389501021) (lf 16912449603)) (node (lf 1925293) (lf 14967087323) (lf 3547567) (lf 1925293))) (node (node (lf 927828394321764486) (lf 8120705077) (lf 9076870068535266164902) (lf 117657945423896)) (node (lf 6715326495144419672198) (lf 127008023109831) (lf 1007715) (lf 13087703092)) (node (lf 99517413499013) (lf 8043744303020015894674) (lf 794689) (lf 126458870415456)) (node (lf 12819226791) (lf 139103053766813) (lf 3539285) (lf 12819226791)))) (node (node (node (lf 13221568645) (lf 3691421747) (lf 123710025162959) (lf 3359079)) (node (lf 46730922074117) (lf 4228309023) (lf 136904835899561) (lf 138548935098396)) (node (lf 981886983818403986) (lf 1794243) (lf 8389566549) (lf 136351656640566)) (node (lf 127005875298439) (lf 1540282755446358038) (lf 3178773) (lf 127005875298439))) (node (node (lf 11208417415) (lf 99517749035156) (lf 1876069) (lf 3219847)) (node (lf 117110136316053) (lf 1581232) (lf 15906676941) (lf 12214255651)) (node (lf 999903581552427150) (lf 6375989319) (lf 16712122584) (lf 14362894422)) (node (lf 128104447402149) (lf 123709622509721) (lf 3424553) (lf 128104447402149))) (node (node (lf 92919001325701) (lf 4362526773) (lf 57731273482279) (lf 136349106503696)) (node (lf 100615582834835) (lf 125907840311429) (lf 15906709681) (lf 116559507521576)) (node (lf 811043) (lf 15101206673) (lf 16980590812) (lf 125358553464916)) (node (lf 128655344124076) (lf 53332555817045) (lf 3490121) (lf 128655344124076))) (node (node (lf 792713258540826760) (lf 4362412057) (lf 57731273498665) (lf 10201423896)) (node (lf 1677910025) (lf 963883583311200390) (lf 679987) (lf 125356405981236)) (node (lf 1026915284316102788) (lf 12544200348022960848916) (lf 3162371) (lf 138553498501216)) (node (lf 16040583343) (lf 139103322218701) (lf 3473751) (lf 16040583343))))) (node (node (node (node (lf 1106053) (lf 106114751783057) (lf 8265136760400524181660) (lf 3178845)) (node (lf 82814444134824463330082835) (lf 4228341787) (lf 66527500738601) (lf 92369446043676)) (node (lf 118757524684948) (lf 1477237857751449608) (lf 2023603) (lf 138550545711156)) (node (lf 56628540137479) (lf 121510599237781) (lf 3260675) (lf 138553766936676))) (node (node (lf 1105927) (lf 12148170899) (lf 123709890961617) (lf 3178861)) (node (lf 83417800140907063963435012) (lf 106115691307167) (lf 876643) (lf 105563719991326)) (node (lf 85837127663781805736280084) (lf 7315529805) (lf 16712130791) (lf 117660629778496)) (node (lf 1384489) (lf 122609976533143) (lf 3490073) (lf 1384489))) (node (node (lf 1677795335) (lf 3691307031) (lf 128108474425509) (lf 3408255)) (node (lf 7822230220957683957892) (lf 1614019) (lf 9298226494919463764140) (lf 15033172003)) (node (lf 53328528793625) (lf 16040714439) (lf 1007707) (lf 15435874371)) (node (lf 1044928033423917192) (lf 136904298930329) (lf 3391797) (lf 1044928033423917192))) (node (node (lf 1171471) (lf 4362526745) (lf 13208364209916567142438) (lf 92369177608216)) (node (lf 100615582834823) (lf 5839118407) (lf 1071986469257216176) (lf 11275165736)) (node (lf 55528894341157) (lf 5704933395) (lf 909375) (lf 123159664394326)) (node (lf 15906218149) (lf 68725987057693) (lf 3342667) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 53332690001951) (lf 3514795)) (node (lf 14161207443) (lf 1126004372998078618) (lf 136904835916005) (lf 13087506460)) (node (lf 17044376608787) (lf 1695949) (lf 1859795) (lf 116560447045686)) (node (lf 96218610196615) (lf 990910679573217428) (lf 3449251) (lf 138553901154406))) (node (node (lf 4764917767) (lf 3557187605) (lf 123709958062288) (lf 3482023)) (node (lf 99516339626131) (lf 860289795624386718) (lf 1925347) (lf 125354929586206)) (node (lf 120956816359564) (lf 15906513101) (lf 16577781943) (lf 12885778496)) (node (lf 2751782921) (lf 9076770979996205891734) (lf 3440925) (lf 2751782921))) (node (node (lf 2751668233) (lf 135802505322647) (lf 130307497435301) (lf 92368640737296)) (node (lf 47830433718279) (lf 1613893) (lf 13503516619794991923246) (lf 16643981347)) (node (lf 53328528777241) (lf 1712209) (lf 1135045110511911098) (lf 1925315)) (node (lf 10994736881380318609442) (lf 1794139) (lf 3473719) (lf 10994736881380318609442))) (node (node (lf 113810124955783) (lf 8120623129) (lf 9076870068535266394278) (lf 10201096216)) (node (lf 118209782145171) (lf 6912794631) (lf 958563) (lf 100067638165556)) (node (lf 99517145063557) (lf 14698586323) (lf 1024065) (lf 136353804124246)) (node (lf 11879702695) (lf 123709890978005) (lf 3424597) (lf 11879702695)))) (node (node (node (lf 9463472261) (lf 12953460881) (lf 6376054815) (lf 3424613)) (node (lf 46732801122323) (lf 1564735) (lf 136904835915945) (lf 125354795368476)) (node (lf 10404369013426366930962) (lf 1695939) (lf 8121131109) (lf 126456051843126)) (node (lf 127004935774343) (lf 1761367) (lf 3211529) (lf 16913358972))) (node (node (lf 13355786375) (lf 12148162724) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 117108525703317) (lf 1581246) (lf 68726792429613) (lf 138549069316126)) (node (lf 86441664369572614550765582) (lf 1695823) (lf 136905775456473) (lf 14227767363)) (node (lf 89464347790445215167578120) (lf 136903762043093) (lf 3211559) (lf 89464347790445215167578120))) (node (node (lf 92919001325703) (lf 1107986125593821334) (lf 1062975421309026468) (lf 9664225296)) (node (lf 47832446984199) (lf 5704818693) (lf 1076488969238724782) (lf 105564391079976)) (node (lf 303139) (lf 12396644407632502292496) (lf 114852565098911132447113276) (lf 16913031292)) (node (lf 1532079) (lf 14832853147) (lf 3375433) (lf 1532079))) (node (node (lf 927837190414786694) (lf 3557105689) (lf 9076870067985174806694) (lf 123155503644696)) (node (lf 7895918115861830975622) (lf 118211393151111) (lf 1007699) (lf 116560312827956)) (node (lf 125906229502117) (lf 1744981) (lf 8389599329) (lf 15033262176)) (node (lf 11745419407) (lf 123709890928845) (lf 3359063) (lf 11745419407)))) (node (node (node (lf 11074117765) (lf 3959857203) (lf 123710025162911) (lf 3408231)) (node (lf 46732801155093) (lf 106115691405495) (lf 16712016041) (lf 10603487262)) (node (lf 981886983952621714) (lf 1925339) (lf 8389566517) (lf 138550679928886)) (node (lf 819750800968704134) (lf 1540278906820018198) (lf 3277077) (lf 819750800968704134))) (node (node (lf 13355901063) (lf 12148048020) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 99516339626117) (lf 565315) (lf 15906676909) (lf 12885426211)) (node (lf 18144022470681) (lf 14027448519) (lf 136905708339416) (lf 15033172035)) (node (lf 128104984289445) (lf 136903762043033) (lf 3457321) (lf 128104984289445))) (node (node (lf 756683911430455428) (lf 3691421737) (lf 61029808365607) (lf 138548129792016)) (node (lf 118207768879251) (lf 125908377182341) (lf 15906513073) (lf 117659019165736)) (node (lf 1351717) (lf 1008921229322190992) (lf 139105000063196) (lf 126458065109076)) (node (lf 1417261) (lf 51133398294557) (lf 3162443) (lf 1417261))) (node (node (lf 936845489248256140) (lf 8120705065) (lf 8121032807) (lf 15771828248)) (node (lf 10330320810210796666888) (lf 1035945575395639430) (lf 13651140117477859147826) (lf 126455917625396)) (node (lf 1026919682631049348) (lf 12544308438262509879316) (lf 3187075) (lf 126459138850916)) (node (lf 8781505959783715618958) (lf 123709890863261) (lf 3490135) (lf 8781505959783715618958))))) (node (node (node (node (lf 1597573) (lf 12953460911) (lf 9298154428528259072156) (lf 3277149)) (node (lf 10134659219) (lf 12819325107) (lf 7047258153) (lf 98966515908636)) (node (lf 972861642219094152) (lf 1477237857751433224) (lf 2056419) (lf 105565330604086)) (node (lf 88858040197222780681601030) (lf 119311307415701) (lf 3293443) (lf 15435915366))) (node (node (lf 1006706695) (lf 12550856883) (lf 1013431976714764496) (lf 3342701)) (node (lf 83418980840616371454885892) (lf 105015911309471) (lf 1007723) (lf 10603749406)) (node (lf 85837127663781805736230924) (lf 6241755205) (lf 16712130775) (lf 123158187999296)) (node (lf 2751782949) (lf 9076798002144061571270) (lf 3522841) (lf 2751782949))) (node (node (lf 1677795333) (lf 34638307581975) (lf 130307766132933) (lf 3441023)) (node (lf 1237015) (lf 1630403) (lf 1957999) (lf 15301640227)) (node (lf 35736342749201) (lf 16040845519) (lf 16980599003) (lf 15436636262)) (node (lf 1044931881915957384) (lf 1008925627905638552) (lf 3424565) (lf 1044931881915957384))) (node (node (lf 25840603766799) (lf 8120705079) (lf 128108608413863) (lf 98966247473176)) (node (lf 118207768879239) (lf 6912860231) (lf 130857723101360) (lf 15771959336)) (node (lf 55528894275589) (lf 6107619411) (lf 1720442135247568958) (lf 125358687682646)) (node (lf 1433647) (lf 51132995575837) (lf 3342673) (lf 1433647)))) (node (node (node (lf 106662426886276) (lf 12953460909) (lf 6376087639) (lf 3342691)) (node (lf 1220629) (lf 35738221977629) (lf 128108608659625) (lf 116558702215196)) (node (lf 32437673631771) (lf 1679555) (lf 1859763) (lf 117659958689846)) (node (lf 127005338443943) (lf 972894631594852500) (lf 3547567) (lf 16643981419))) (node (node (lf 9597689991) (lf 29140480991253) (lf 123709823844560) (lf 3359091)) (node (lf 117110136283283) (lf 1581121) (lf 2056427) (lf 126454441230366)) (node (lf 1302559) (lf 14832738501) (lf 16577650871) (lf 15772155968)) (node (lf 2751766537) (lf 9076798002144061472918) (lf 3440927) (lf 2751766537))) (node (node (lf 79790579942186610048679940) (lf 855784546461073558) (lf 1062977070778040516) (lf 98965710602256)) (node (lf 47832447000599) (lf 5704884293) (lf 16040911055) (lf 16912449571)) (node (lf 53328528744465) (lf 6510223439) (lf 2072701) (lf 16643981379)) (node (lf 1433773) (lf 6241869851) (lf 3506487) (lf 1433773))) (node (node (lf 113811198828687) (lf 4362510377) (lf 8781695141208057757862) (lf 13087473688)) (node (lf 100615985488007) (lf 56630687948871) (lf 958547) (lf 105565196386356)) (node (lf 125906229469349) (lf 14698602707) (lf 991329) (lf 138552827412566)) (node (lf 12819243183) (lf 139103322218715) (lf 3473749) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 7084346957107568115856) (lf 123710025195735) (lf 3457381)) (node (lf 15944596496389) (lf 4362592311) (lf 16712016101) (lf 126454307012636)) (node (lf 87421711769747) (lf 1794255) (lf 8121131093) (lf 12214689846)) (node (lf 100617059360903) (lf 52232641372183) (lf 3326221) (lf 138555109113976))) (node (node (lf 10134610055) (lf 12148162708) (lf 15504023779) (lf 3449251)) (node (lf 99516071190661) (lf 12953567408) (lf 13429788191944845393964) (lf 11274616867)) (node (lf 999886538786652302) (lf 5436465223) (lf 136905708339416) (lf 14228676692)) (node (lf 97318121824421) (lf 119311441764505) (lf 3309863) (lf 97318121824421))) (node (node (lf 84122371432581) (lf 1107989974220062870) (lf 1062977070777794724) (lf 123154966773776)) (node (lf 84022336846697872777953286) (lf 6778560517) (lf 16040960177) (lf 11274838056)) (node (lf 319523) (lf 15101206735) (lf 139105000063196) (lf 117661971955796)) (node (lf 1925295) (lf 16846151899) (lf 3408201) (lf 1925295))) (node (node (lf 44531361898505) (lf 8120606761) (lf 1908841) (lf 125354526933016)) (node (lf 1253401) (lf 127008023044231) (lf 811091) (lf 117659824472116)) (node (lf 125906229436549) (lf 51132995510293) (lf 8389402689) (lf 15772418144)) (node (lf 16040452263) (lf 139103322218709) (lf 3408215) (lf 16040452263)))) (node (node (node (lf 11074183301) (lf 3557187603) (lf 123710025097375) (lf 3424615)) (node (lf 46731190509573) (lf 106115691405471) (lf 1117020816129425576) (lf 92369580261406)) (node (lf 1286173) (lf 1053962173398220994) (lf 7852564565) (lf 12885450816)) (node (lf 1035927981531660455) (lf 1540282755446259734) (lf 3211543) (lf 1035927981531660455))) (node (node (lf 13356032135) (lf 1499191) (lf 107598678076773038304280612) (lf 3441021)) (node (lf 117110136348821) (lf 581699) (lf 16980484301) (lf 1597475)) (node (lf 18144022470673) (lf 14966989007) (lf 16712007896) (lf 15033983072)) (node (lf 128104984289417) (lf 136904298930389) (lf 3506473) (lf 128104984289417))) (node (node (lf 24740957921293) (lf 3691421721) (lf 13208364209916567371846) (lf 85772107743256)) (node (lf 87421443301511) (lf 954875284410613892) (lf 15638077617) (lf 123156577386536)) (node (lf 55528357437477) (lf 1728595) (lf 16980476124) (lf 15772319828)) (node (lf 11879686309) (lf 53332555767885) (lf 3244363) (lf 11879686309))) (node (node (lf 936845489248256136) (lf 8120705049) (lf 66527500754985) (lf 136349643374616)) (node (lf 84122774184073) (lf 1477237857751449668) (lf 2056439) (lf 12080472116)) (node (lf 1368103) (lf 12544308434414017740820) (lf 3195139) (lf 15301697636)) (node (lf 1450033) (lf 139103322218653) (lf 3539287) (lf 1450033))))) (node (node (node (node (lf 1204359) (lf 106114751766697) (lf 1826911) (lf 3342685)) (node (lf 10403094675) (lf 12819325083) (lf 8121032745) (lf 100066027552796)) (node (lf 118757524684936) (lf 745551) (lf 2056403) (lf 12214362166)) (node (lf 88859811120685952352403462) (lf 121510330671253) (lf 3326211) (lf 15772467302))) (node (node (lf 2617368583) (lf 12282388627) (lf 123709958095064) (lf 3285391)) (node (lf 99516071190675) (lf 105015642808479) (lf 1941739) (lf 116558836432926)) (node (lf 120956816408724) (lf 7315628109) (lf 16712130743) (lf 125357211287616)) (node (lf 22542605918217) (lf 8191327264458147414166) (lf 3162395) (lf 22542605918217))) (node (node (lf 1677860873) (lf 11437260579116744491030) (lf 130307766132901) (lf 3506559)) (node (lf 47830433718291) (lf 1728707) (lf 7449927759) (lf 15435874339)) (node (lf 18143888220177) (lf 16040714383) (lf 16980598971) (lf 1925187)) (node (lf 1044931881915941000) (lf 1117012018962530456) (lf 3473717) (lf 1044931881915941000))) (node (node (lf 43432789811215) (lf 3691323417) (lf 131407143297191) (lf 100065759117336)) (node (lf 118209782161559) (lf 6912925767) (lf 130857454665904) (lf 136350717116456)) (node (lf 99517413531813) (lf 5839151123) (lf 1024121) (lf 126458199326806)) (node (lf 7449468967) (lf 68725718556701) (lf 3375445) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 12953460905) (lf 52232909938719) (lf 3375461)) (node (lf 15944596496403) (lf 68723570810909) (lf 16712016103) (lf 117658213859356)) (node (lf 50029859676187) (lf 1794253) (lf 1728691) (lf 123157516910646)) (node (lf 100616656707719) (lf 990909030104334484) (lf 3383707) (lf 16644923512))) (node (node (lf 10134560903) (lf 3557072917) (lf 1859683) (lf 3391859)) (node (lf 86321931657349) (lf 12953567408) (lf 1941613) (lf 10604077086)) (node (lf 86441664234464075638292494) (lf 15906480325) (lf 2039929) (lf 136352327729216)) (node (lf 3288670217) (lf 9076798001593970114710) (lf 3522847) (lf 3288670217))) (node (node (lf 84122371432583) (lf 1107989974220161190) (lf 1062977070778040484) (lf 100065222246416)) (node (lf 47832446984211) (lf 6778626117) (lf 16040911023) (lf 98967321215016)) (node (lf 53330676293657) (lf 6510223437) (lf 68727732019293) (lf 16644595832)) (node (lf 1532077) (lf 104576584825608357357961242) (lf 3350935) (lf 1532077))) (node (node (lf 783713206245908614) (lf 4362510361) (lf 9076843046387410583718) (lf 116558433779736)) (node (lf 118209782145159) (lf 56630687883271) (lf 958515) (lf 12080144436)) (node (lf 125905424130181) (lf 14430134419) (lf 991297) (lf 125359358771296)) (node (lf 16040468655) (lf 139103053766869) (lf 3490133) (lf 16040468655)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 123710025195679) (lf 3506533)) (node (lf 46731190542357) (lf 4362592287) (lf 15638241449) (lf 136349911810076)) (node (lf 120407194837147) (lf 1925327) (lf 8389566565) (lf 15772074038)) (node (lf 127005875364007) (lf 1540282755446358086) (lf 3522835) (lf 127005875364007))) (node (node (lf 11208351879) (lf 99517749035156) (lf 1053968771944571074) (lf 3187075)) (node (lf 117108257235077) (lf 12953567408) (lf 16980484325) (lf 12080021539)) (node (lf 999903581552459926) (lf 6376005711) (lf 16712122600) (lf 14362001475)) (node (lf 92919941079177) (lf 136904298930391) (lf 3408169) (lf 92919941079177))) (node (node (lf 92918464454789) (lf 9076653868811560468630) (lf 1892455) (lf 126453501706256)) (node (lf 87421443301523) (lf 125908377247941) (lf 15906709713) (lf 13087604776)) (node (lf 417827) (lf 15101206733) (lf 16980590828) (lf 123159530176596)) (node (lf 1925307) (lf 1810525) (lf 3457353) (lf 1925307))) (node (node (lf 44532435656713) (lf 8120606745) (lf 7047274597) (lf 126454038577176)) (node (lf 1677910037) (lf 1035945575865442498) (lf 811059) (lf 123157382692916)) (node (lf 810742502202318980) (lf 12544308438262509879364) (lf 8120967233) (lf 136354475212896)) (node (lf 12819226767) (lf 123709890928797) (lf 3424599) (lf 12819226767)))) (node (node (node (lf 13221666949) (lf 12282405043) (lf 1843297) (lf 3457383)) (node (lf 46732801187861) (lf 106115691372719) (lf 893035) (lf 98966650126366)) (node (lf 51129237069845) (lf 1679437) (lf 7852564533) (lf 13087801408)) (node (lf 1035923583082487942) (lf 12617996332616565440534) (lf 3375385) (lf 1035923583082487942))) (node (node (lf 1122313) (lf 4228309043) (lf 107598678058756990325784612) (lf 3539325)) (node (lf 117110136283269) (lf 680003) (lf 16980484269) (lf 14227767331)) (node (lf 35736342749213) (lf 16040730831) (lf 2056315) (lf 15301640259)) (node (lf 792726454291169416) (lf 123709622493337) (lf 3195179) (lf 792726454291169416))) (node (node (lf 9887797121270329483268) (lf 8120623157) (lf 13208364209916567371814) (lf 86871619387416)) (node (lf 100615985504407) (lf 1026932878448541828) (lf 130857723298000) (lf 125355600674856)) (node (lf 55528894308389) (lf 5839167571) (lf 1007727) (lf 136353669906516)) (node (lf 15906250925) (lf 68725987057749) (lf 3260747) (lf 15906250925))) (node (node (lf 1543675923) (lf 8120508441) (lf 7047274537) (lf 138548666662936)) (node (lf 119307280507029) (lf 1477224662940811272) (lf 2023651) (lf 15772057652)) (node (lf 56628540153895) (lf 12544308438262509764628) (lf 3227907) (lf 15772450916)) (node (lf 106114751783081) (lf 139103053717661) (lf 3359067) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5e13d82650da1 0x323ccc2e7072d 0x95202ac04f00aa 0x942126c24d0a06) (w 0xd7c1cc4255843e 0x1e7631d86108f37 0x174c3cfc6410be5 0x11fc180839d0f43)) (q (w 0x143423547a385ce 0x7c16f47a58a06 0xe241c584b70f4f 0x1ea61b585450aaa) (w 0x1eae20e84170639 0x141e2aa85070715 0x323d6c35f06f5 0x323d7c0a7016a))) (q (q (w 0xe6a3d8c0d701ba 0xeb23d9c35f01a2 0x15921d3c3a70a02 0x12dc37c43ad89e2) (w 0x15543ca44f18e06 0x1ede27e85548f6b 0xa8c0ec47b98a72 0x2e41c547bb853a)) (q (w 0x17cc32085e68f7b 0x1f061cb83790f7f 0x1f021d6c3ad08b9 0xefc36e47c186be) (w 0x1efc1be47c38db2 0xd7c28a83970f8b 0x163c31684fa8f8f 0x171631a85c48c5b)))) (q (q (q (w 0x17e22dfc6390b7d 0x1f2e30f87c98c56 0x15923e6c4f5087d 0x1f3e30e858b0c8a) (w 0x1c9a3e8c63b0bd1 0x1f4e369872f0932 0x59c0b6877f03b1 0x3562ce80d48fab)) (q (w 0x7622cec5030469 0x83c15c47d7840e 0x1b6405c86ce8fb3 0x1bac05c870a8fb7) (w 0x1c0405c875e8fbb 0x1f8625b855c8fbf 0xc242e086090bc1 0x149429c45c18396))) (q (q (w 0x1f8e0c782528bc3 0x1e523f2c5270a71 0x88c11a47e78ad2 0xac23f5c0ad0fd3) (w 0x13b41bf47ed841e 0x162c2f5837986f2 0x4861f081210b56 0xe2a1bfc5250a75)) (q (w 0x151c0ec453b86d2 0x17ae0ee81d88b17 0x322e1c63b0b85 0x12f42ae47ef8e9e) (w 0x17b2200c4010fe3 0xdf43f9c6150c56 0x182c2f747f5887e 0x1fde1ef867e8bdf))))) (q (q (q (q (w 0x7623fcc4af0ab9 0xa8e151829d03be 0x186220dc41b074d 0x1ff630787fb8c82) (w 0x1c923ffc4b709bd 0xff42ac48018ade 0x12fc10484e89007 0x39406d800c900b)) (q (w 0x20260588108900f 0x8d2405c52d04a5 0x364006480d843e 0x18d431e480f81c6) (w 0xabe0f582ae9023 0x1524288481383e2 0x205620483968a93 0x205e32286350bed))) (q (q (w 0x15fa40cc0490c91 0x18d42dc46338c66 0x431985dc8b73 0x148c29b46338612) (w 0x8da232c4651037 0x17cc40a481d843e 0x18ec2ea458f8b1e 0x16242c3481f8bd2)) (q (w 0x162630585fa8b0f 0x2ac3f448218b9a 0x2ae055880c8fd3 0x2032411c22503b1) (w 0x121421f48258176 0xa6c159482782be 0x20ae16887269053 0x14d2416c35f072d)))) (q (q (q (w 0x182c2ec482f8766 0x16962c685a49063 0x1a12419c2d106ed 0x15fc0004835812e) (w 0x1efc40a457f8b02 0x137a2c0c35f06f6 0xcac26148378696 0xc02195c4e109ce)) (q (w 0xd2c27344c3890a 0x15261b685489073 0x1be2261c04b0985 0xb44388483b85a2) (w 0x65c4118250907b 0x20fe10f82329047 0x762420c2230019 0x16342e44843831a))) (q (q (w 0x17260b9883e8b1b 0x17522eec5dd0611 0x7411a48458f3a 0x9bc13186ea908f) (w 0x1c1412e86ec9093 0x15c437648499092 0x213631585d69097 0xdf241ac09b1069)) (q (w 0x1304227484f903e 0x53c0a5868890a3 0x15ec2bc80008297 0x1a641f0837a829f) (w 0x15ee1af88148af3 0x1b42429c2a10565 0x1b4a42ac70504f2 0x215642a826304ce)))))) (q (q (q (q (q (w 0x215e05588250019 0x1a8242cc3e10d0d 0x15c4390485b8192 0x217e2b486e890bb) (w 0x1c6a430c2db08a1 0x15a43b048638ad2 0x169e31b85a690cb 0x1b4a433c4090db5)) (q (w 0x1a72434c7050322 0x174a435c6a104c2 0xdc4288486d8c82 0x21c61dd853490df) (w 0xe6a439c1f300e5 0xdc2410c2471042 0x1904307408b8116 0xa64068882086e3))) (q (q (w 0x21400e800c90eb 0x5e243bc83f046a 0x8cc15c80bb03ba 0x77415c40bb846a) (w 0x7443dc17910f3 0x118243fc23510fb 0x185c310843f034a 0x10c428e85d90c16)) (q (w 0x11fc41d86f90602 0x934150869e9103 0x2202441c0c50192 0x1bcc442c2e7092a) (w 0x14dc1db83bd0dea 0x9cc37d804b0a72 0x2ec06048878a4e 0x7404281731113)))) (q (q (q (w 0x87c0ec8235107e 0x1d2c04585109117 0x222c256831b0956 0xa7c29c83b7077a) (w 0x22e10f85270536 0x174c18084951055 0xb9c1cd85f30c82 0xef4391872106be)) (q (w 0x149c29b8539076e 0x104c1ce488d818a 0x13d422e488f85ce 0x12c44648918736) (w 0x93c045872908fe 0x149c443821f04a6 0x1a1a446c0f50346 0xf9c3d64893812e))) (q (q (w 0x14e42808388912b 0x8ca44bc3bd07ea 0x13f42818557088e 0x14da223c53d0a72) (w 0xedc2f04899892a 0x227624a883c9137 0x14e41de870b0a6e 0xdf407b839a913f)) (q (w 0x175c31585ed0bf2 0xb9c28c889f0602 0x14e41de870b06be 0xc0244fc89b0e1a) (w 0x17cc32085d3113a 0x227644d870d05ce 0x155c28481dd0465 0xae43dd88a183be))))) (q (q (q (q (w 0x32435088a38566 0x227c38d889d0736 0x14dc1de870b06be 0x1c3417387170a72) (w 0x504327489d9136 0x1eec10980fb0d42 0xae4226808d03c6 0x125411a82330566)) (q (w 0x174c18082cb107a 0xe6c2f986410b3e 0x1c341af82e70e2e 0x5cc3dd489f9136) (w 0x229611982b310fe 0x227c06488a78d42 0x227e44d870d0e2e 0xe342cf808d01f5))) (q (q (w 0x1e8c2f982cb0c82 0x32409d8413111e 0x2f434388a70096 0x227c38583bd046a) (w 0x227427f85010a06 0x11fc025889b0e1a 0x1bac42a87170e26 0x99c13981a3111a)) (q (w 0x87c423883e911b 0x3a4076800d108f 0x229e3a782a1049a 0xdec1eb85510f69) (w 0x10c423c851d087a 0x78c0b9808d0f02 0x13f441f823502b6 0xf9c1bd47b5843e)))) (q (q (q (w 0x22ae10682b89153 0x183c3da888b04a5 0xe642f986410bce 0xa6c14f81d90826) (w 0x68c1b9835f0566 0x32410f878f01ea 0x1ed639788a70d62 0x19042cf804b01f5)) (q (w 0x32444788ad8be6 0x43408785c0915f 0x23445787889163 0x8d405e86970276) (w 0x1c6445386b1043e 0x9fc139870104ce 0x1e2439787b50ebe 0x223438c82730e02))) (q (q (w 0x20fa457c26704fe 0x1fbc0ec817182e2 0x3bc075829b053e 0x1dac2968253049e) (w 0x1c0438c821f115e 0x9cc446878f0e5e 0x1fba446c26704fe 0x94c07780eb02e2)) (q (w 0xa6c3c7829f03b2 0x22be10f852b049e 0x205e3cd88170ac9 0x16ca459c8ad0f35) (w 0x7a40c381cb0b7e 0x4c42b281b3021a 0x16b432285bd0266 0xe6431a860b09e6))))))) (q (q (q (q (q (q (w 0x3ec45685a10b46 0x104c365878d0276 0x19640a088b2830f 0x1a5c05e80790ebe) (w 0xd40258485030e 0x1e040798023005e 0x8d40b9808d010a 0x20fc0ad81dd03c2)) (q (w 0x76c457876b0826 0xa6c14f86b103b2 0x93c06282930542 0x1c6410f852b04a6) (w 0x3d43c7872f0e02 0x22c127402388ae 0x22e1de853880f3 0x148c0c3c48f0a6d))) (q (q (w 0x7340e782a88397 0x7a640f830483b7 0x94a279c89b0e19 0x184a03cc21f00f2) (w 0x226c39145a19022 0x22340e580228b47 0x8e133827f04e6 0xaca2d9c89b0de9)) (q (w 0x21e441f45bd8492 0x204614d85bf83b2 0x16f412a881f83e2 0x16f6293889b0ed2) (w 0x8c13985b30b46 0x2236423870090f3 0x14b4075836f0755 0xc741fd8128915f)))) (q (q (q (w 0xdb420c80c10236 0x22bc1d583a706d2 0x1f341be411b8a5a 0xec43af851d05a2) (w 0x18ec2f686110236 0x6cc2dd85b70c56 0x7840ad8781090a 0xa6c0ec883f02e6)) (q (w 0x5f412a81f10542 0x234296874f0f1e 0x4a607587ee8237 0x2234025811b0072) (w 0x1dac38080f5101a 0x9fc13988790e5e 0x1e3c40f411b8046 0xdb613f82730e02))) (q (q (w 0x3ce07980850469 0xdb42dbc2b30e5d 0xdb6011827f0e5e 0x8d22ddc84710f5) (w 0x122c2dd481f811a 0x14dc0d1819f107e 0x21ba2ddc5271026 0x110c0ec84ad0636)) (q (w 0x8d406080bb02e6 0xef429b821f107e 0x95414d85270a72 0xc0048039032a) (w 0x3d40d185bb000e 0x18820cac5270726 0x12c44244438c16 0x14dc29c83bd0de6))))) (q (q (q (q (w 0x6642ddc6fb0a4e 0x72c0cf486f84e6 0x204c0ca886f0346 0x21e6165845290df) (w 0xdf2442c20d03b1 0x1c9c415888d8a3a 0xe6a459c495115f 0x110c2ec48b58f96)) (q (w 0x12c173830108c2 0x1254393882b0862 0x72c29b872908ea 0x21bc0be84438a4e) (w 0x176404587208bb3 0x46c1b6852710de 0x204c0ce411b8046 0x8ca0cec1a310aa))) (q (q (w 0xdb60e7822102f2 0x9fc38c81cb0339 0x8e011811b04ce 0x16f203cc52700f1) (w 0x3d40d18079032a 0x11d444e87128237 0x21fc11941958a6e 0x175c3e4839a833b)) (q (w 0x12c0e581948b7b 0x12c23f889e832b 0x148c1de87130e16 0x14dc29e84ff0a06) (w 0xcec21545d78346 0xe4c16282f70682 0xbde29185d70a66 0x65219dc63b0c35)))) (q (q (q (w 0x1c6437584f305ee 0x656133827f04e6 0xbde01d803d04a5 0x20fc042801d0fdd) (w 0x1702279c21f046a 0x94a2e0c4c70992 0x46c10f82f709e6 0x7622ebc27f032a)) (q (w 0x16dc14d85d99156 0x11823e4c1970f1e 0xa7c2db487f89ea 0xbdc0d187c9033e) (w 0x9fc0ca811b043e 0x5e22dbc0230bae 0x4ec45645d78042 0x8d404680bd0d2e))) (q (q (w 0x1ac43af80c9111e 0xbec01e88a70f6a 0x1dac3c4821f058a 0x16dc295852d0236) (w 0x46e011819504fe 0x1c0401188870329 0x16de13f82730236 0xb441af85bd0601)) (q (w 0xef444186f90de6 0x14e443784750916 0x149c17085b30a6e 0x46c3808023032a) (w 0x12c2db827f04e6 0x6563d083008237 0x46c13f81cb0e5d 0xb141db82fa8b6f)))))) (q (q (q (q (q (w 0x87c17b85b70a72 0x1cbc37688550a4e 0x9cc13f80230236 0xf4c08c40238346) (w 0xf4e01881068237 0xb9c3d687bf0735 0xf0c29c45b786be 0x1e8601186690b7b)) (q (w 0x8d23dac49502f1 0x5c11b47c98162 0x1ec4437c0b50212 0x91c27c839e9107) (w 0x18ac1cfc5cb0bf2 0xb9c21884610c3e 0x104c23a84950e4e 0x220c3518299110f))) (q (q (w 0x22761e1871f018a 0x221e14c80d1110d 0x46a44fc5e71165 0x109c09c8135050e) (w 0x19042f98397080e 0x1c841af82e7113e 0x1ebc05380b9005a 0x1a8c0838103011a)) (q (w 0x1bb43e4889d110e 0x1c8c382817f04b6 0x1e8428185250a4e 0x19a41e187290e3e) (w 0xf0c29e402d8046 0xf0c016853c8237 0x1182016c0230cd2 0x17ec27b860b0c42)))) (q (q (q (w 0x197c3d988750f43 0x5fc12d8665114a 0x68c28185270cce 0xd7c173847f0cf6) (w 0xedc33883bd0cde 0x6ac23048a78786 0x18ec2ea861b0602 0x14da0d5c8270c22)) (q (w 0x6aa413c53d114e 0x7620d5c43105a2 0xae410682051052 0xc040d6843e9053) (w 0x186432085d30c1e 0x1e40be8461035b 0x147416881ab0cca 0x1e617381a30862))) (q (q (w 0x1e4453c4950ce9 0x226c338882708ea 0x1e629c83bd0cde 0x229e2308431114d) (w 0x1e861cd87a11041 0x197c456c8ab0f75 0xacc14987a101a2 0xd7c03c866702fe)) (q (w 0xef4338866f05ce 0x209c23a85391136 0x11d445340798cf6 0x344209839e914f) (w 0x229432f439f8532 0x229c30f862b073e 0x199c0bf867b0346 0x199c12d866505ce))))) (q (q (q (q (w 0x140c29285270ce2 0xf3a03cc82700f2 0x18d430943cf821e 0x154c2d0843c914f) (w 0x12ce28b84b302ba 0x6722d0c4470339 0x22ce28181a3092a 0x22de29282e70dea)) (q (w 0x22da45cc7f30875 0x22de011882704b6 0x1c3245dc4af0aad 0x149c29288b705ce) (w 0x22f60ce86ea916f 0x22f245fc4390a3e 0x170245ec4390346 0x12c427c821b079e))) (q (q (w 0x171c22e85530462 0x18ac30d863d0c02 0x184c30a863b0c6a 0x86e2a084310c22) (w 0x48c2ff86410b51 0xd961b2810f079e 0xe241c583570f4d 0xb7a27cc501085a)) (q (w 0x1404084838d0032 0x17043e7845c8b53 0x86c1b2843d0962 0x193c2598281027a) (w 0x7b4109828f0556 0xacc15c86870526 0x1a842d4808d07ee 0xd5421584070f56)))) (q (q (q (w 0xf5c1f983eb063a 0x15040d5870b09f2 0x1c5c38483c308ea 0x10e438a87070d72) (w 0x57c0d188bf0862 0x149c292870d117a 0xfd427c421b8a06 0x1c2423a81ab0e16)) (q (w 0x86c38d84390a4e 0x209c0d188bf117a 0x140c01180790786 0x6ae293802d116e) (w 0x6ac10dc4950e21 0xb42938023104e 0x12ce1cf869e8357 0xaca2d0c5030b41))) (q (q (w 0xe7c34f85a9915a 0x10c4230861f0c56 0x1bfc2d984950df2 0x187a2e3c4750b42) (w 0xe7c23085ff8c56 0x22943c186b30862 0x1db43818793092a 0x140c1e184750b8e)) (q (w 0xcec2f445c78a4a 0x1eac1aa842a8677 0x13e41f983eb063a 0x13ec120839a89f3) (w 0x1a7c27c86f306be 0x18ac2fc8631073e 0x10c428b84610c3e 0x16cc2a084950df2)))))))) (q (q (q (q (q (q (q (w 0x171c45986f10dfe 0x22dc0d5817f04b6 0xf0c41384750346 0x6ae016802300f2) (w 0x171e1aa84190855 0x17a6388825b0df1 0x1e41e181ab0a71 0xb7a03cc02d0046)) (q (w 0x8dc1c683f30892 0x1bec43780b90f7a 0x140c293871304b6 0x14f43a285390a02) (w 0x1efc1bb41ab8786 0x104c06883e70f36 0x229405d86ad0d2a 0x1c4c1af825b0df6))) (q (q (w 0x140c29285270ece 0x12543bd82d10b7a 0xf0c29e87870346 0x2ee0d5875b0a32) (w 0x168437d825b0e25 0x2ec3c585390a4e 0xb403c86770786 0x94a016c0230346)) (q (w 0x2ee0be8079818a 0x94c018801500b5 0x14e202dc1070206 0x11261e181ab8a46) (w 0x40a2d0c62b0c29 0xb2308c107002a 0x29c02a44498892 0x1eea02ac1070206)))) (q (q (q (w 0x184e15982b90416 0x18562ac85090469 0xdf41eb8631811a 0x22ec22047a786ee) (w 0x8ec11a815b0a12 0x1f3e0cb824e8f57 0x19fa016c1cb0059 0xa7c15948278ace)) (q (w 0x302456c2690cce 0x1c2ac83f507fa 0xa6c0ec48b38006 0x209e4598826916f) (w 0x199c10f84fd046a 0x22ce13a866504d2 0x19fc2ae83f51115 0x68c41f81e30ace))) (q (q (w 0x9a433382750cca 0xa6c456867b03b2 0x87c459824f04a6 0x9d433282690cce) (w 0x87c43b824c9117 0x159c2ab867e90ef 0x22ce27e883f03c6 0x32079c39301e5)) (q (w 0x3cc33880eb02e2 0xa6c0ec88b304a6 0x19b444588770542 0x9a4333821f0cf6) (w 0x3ce45682750cca 0x199c14d867b0b7d 0x22b413a866504d2 0x5c11d41718cfa))))) (q (q (q (q (w 0x21412a488b802a 0x67c00688b38a56 0x95427e88269177 0x8d400e88bb0072) (w 0x22b40798171107e 0x9a43328667043e 0x19b4334867d04ea 0x8e01680230346)) (q (w 0x40410f80310335 0x8842ec40f3846a 0x15643ca41718f1e 0x13bc3d683d707ce) (w 0x182c2f385cd048e 0x1e6c2f985fb0c82 0x1ac414480d10826 0xae40ee87bb03b2))) (q (q (w 0x5c4119878f0526 0x8a43ef808d0e32 0xee43b580b10d2e 0x1ebc0188811020e) (w 0x1d3c0be81a301e6 0x66a079c1f10f1e 0x5c60f882490072 0xdb4124c4b70aad)) (q (w 0x16a415584ef8512 0x66c00185670e36 0x17660d181f10e2e 0x12b425385570f25) (w 0x20fc15c81dd03b2 0xa6c305c5670bf7 0x5c407982690bb2 0x3ce0d182b303e2)))) (q (q (q (w 0x5c614d829f0b7d 0x38c43b45d98ed2 0x1c342ec8811849a 0x17663b5873904d2) (w 0x1cd440848278772 0xa6c14f860a9023 0x9a438588110c17 0xefc413835f0ebe)) (q (w 0xa6c3c785be9023 0x209e30585bf853e 0xe6c21f83710be5 0xdc621882e705a2) (w 0x93443bc0ff0469 0x209e079821f104e 0x22b63c782690e2d 0x88414482490339))) (q (q (w 0xae40f688a103b2 0x17aa45dc5670e36 0x22f615c85eb83da 0x8d411d88bf8442) (w 0x68c13488ba9183 0x2c445486969177 0x922454c519011a 0x8cc2f588c38512)) (q (w 0x22a43ca819d0572 0x1e6c2f986410bce 0x229435880d10826 0x67638c83bf0ebe) (w 0x88415c81ed1109 0x22ec46081a3033a 0x204441382b3115a 0x3cc1dc85d901e6)))))) (q (q (q (q (q (w 0xa6c2a685fa81e7 0x2e41c6419d853e 0x182e30582b28bb3 0x762408c4b702f1) (w 0x2d40f688a109de 0x13be15988c10572 0x13bc3ca48278e36 0x22b40d1882704d2)) (q (w 0x2102277c2ad005a 0x209e01782351116 0x1eb4420c7bf0f35 0xf9c28c8413110b) (w 0x143411948a58d2e 0x1dac04688a49153 0x1f7c3d888070d62 0x202408480c5016a))) (q (q (w 0x3cc3a78229020e 0x8da3d8c2ad005a 0x161c00048078a1a 0x49402e88b08b0f) (w 0x209a02ec13d0246 0xab4016874f01fa 0x10541d340fd8f62 0x1dac0f487ac8247)) (q (w 0xd541ab831d0246 0x1392092c74f0696 0x7a610282b703f2 0xae4106836d03b1) (w 0xf44202833103d2 0xb44092842b085a 0x68c3c084850f02 0x1a5c1f385190a9a)))) (q (q (q (w 0x48c20c831c824b 0x3444204123874e 0x7a63b587ad0826 0x194458829100b9) (w 0x16b4099813100ce 0x11ba032c13d0b56 0x19e21a84890a52 0xa442e08361079d)) (q (w 0x159426384c900ba 0xf9c2d586010c8a 0x16e40d9405d8a82 0x1e240bf805d08fe) (w 0x48c203831f00ce 0x1d343a7878d074e 0x8cc0ad81e90d96 0x1ac40ec82810442))) (q (q (w 0x16a414981ed041a 0xf9c28c82b30572 0x1a5c0188033024a 0x2e43ef87af0cb2) (w 0x184402a808d0162 0x22b411480fd0206 0xab401687190e9e 0xb407987b1007e)) (q (w 0x124182405d855a 0x13bc2b3805c80cf 0xa7c157824e80bb 0x48e437880e81fb) (w 0x932092c21f0206 0x203c08380310b7e 0x4943a780b50f5e 0xab401680f30e9e))))) (q (q (q (q (w 0x182c02e40f380ba 0x3ce2b380f2824b 0x4943ca819d0565 0xab4016805d01e6) (w 0x3ce0fe82b880bb 0x159c3c9405d80ba 0x67617387a0824b 0x1740d9c56b0e5d)) (q (w 0x7f60ba823683d3 0xdf41bb811f0261 0x190431a85e70b5a 0xb441cc85f30bee) (w 0x93a08fc51d06be 0x7c412941f583ea 0x155a148c21f04aa 0x76c25f825509fa))) (q (q (w 0xabe14881d883b7 0x155c18fc4fd0a8e 0x8cc0ed8179096e 0x78c40841db843e) (w 0xf3e11983318aae 0x203c02a805b09fa 0x68c0f4879510de 0x98438c821f0e9e)) (q (w 0x1cc20f4c05d0e5e 0x10c422f43d18ace 0x132629587ce880b 0x1c1410f871f0245) (w 0x1740f4827b04d2 0xf3e10f83ce8247 0x184402d84fd07a2 0x1c1410f812300aa)))) (q (q (q (w 0x7a413d82690e3e 0x227202dc05d0346 0x1c8c39487050352 0x47c38841238892) (w 0x1f74343813f092a 0x104c14b82350162 0x1c24386888310d6 0x68c062812304c2)) (q (w 0x226c29e805d0452 0x14e429385230a06 0x1fec44f412380b6 0x10c4173835f08c2) (w 0x13e404687270e42 0x221c3518103092a 0x1c8c39487050352 0x17438f872d0892))) (q (q (w 0x148c29e84751136 0x48c02d85390a4e 0x13be427830083d3 0x20f428e82e70092) (w 0xd7c23a84950e22 0x193c11a808d0fba 0x1c24386871300aa 0x149c09181e904c2)) (q (w 0x226c29c85030a46 0x156114805b0a7a 0x16e39782690e09 0x16c13d82610e31) (w 0x48e10f887680b7 0xa9c12681f30271 0xf0c406805a83d3 0x76a2d5c05d00aa))))))) (q (q (q (q (q (q (w 0x13a22d6c1a3025a 0x5cc2ae849d0846 0x6640ec8233097e 0x9541298291054a) (w 0x22840ec449d843e 0x954148849d054a 0x127427e83ce893b 0x1cb40d185ad0d46)) (q (w 0x2d41e1805b0246 0x1c7c2d587af00aa 0x17439783d100ba 0x1182091c0550786) (w 0x47a1e7c2e70862 0xa5c34b8781027e 0x1ac442b81fd0826 0x37c07180ff101e))) (q (q (w 0x3fe3a7821f018a 0x76c24e84fd0661 0x2d43d7821f0466 0x68c3ca80ff101a) (w 0xefc3af874f0f1e 0x15ac1dc83c30ed6 0x48c13d805d00b6 0x19a202ac0550786)) (q (w 0x154011827f01e6 0x1743f2872e80bb 0x8c0d4844281ff 0xef439080550cd2) (w 0x1cbc07f83b70e46 0x3cc011405d80ba 0x144202ec05d00aa 0x215433440ff8112)))) (q (q (q (w 0x76e3dd82b68247 0x8c02e80f30245 0xc02011c0550346 0x6b202ec61910da) (w 0x10c41e782d10a3a 0x125433b867505ce 0x93a0d6c4750396 0x1e41b842b78072)) (q (w 0x19d40be81a50a3a 0x72c24a81ad0cee 0x19bc1af84750a4e 0x149c29b8539077a) (w 0x19f41308667043e 0x154011827b04f2 0xcc631a861c80f3 0x1e4221c89b0ce1))) (q (q (w 0x8c13d82790cfa 0xf0c3f2402380aa 0x1e62b3870280ab 0x1bfc13d88290dd9) (w 0x20a224ec02304ea 0x9b42d5c72f0f1e 0x127624e80230e02 0xe322d6c43508d1)) (q (w 0x2dc08480198032 0xa8412645b98a02 0x17ce17388808b7f 0x16ba24ec0550939) (w 0x9a437545af8ba2 0x96c38c45f78e02 0x12ca2fbc5f704ea 0x187c315853909f2))))) (q (q (q (q (w 0x17cc17383cf0de6 0x6ac24a86fb0bd2 0x17dc29e86ff0de2 0x6bc1e180230dd6) (w 0x98422481a90362 0x8c24e85f70dd6 0x8c24e85f70b66 0x1c140798448835f)) (q (w 0x8c2fb826d04b6 0x1c02079c1af093a 0x19f20d7c66504fe 0x6bc0d8c27504e6) (w 0x1bac0e585ba835f 0x3cc0d7866504ce 0x3cc0d785b30046 0x6b429b44498046))) (q (q (w 0x22c337802d0352 0x9b412d86670a4e 0x11241398023035e 0x1124139844301e6) (w 0x8e01180f3035e 0x12fc25b85d7046d 0x1ef41c885070a1e 0xb605c83bf07ea)) (q (w 0x3ce35980d10e35 0x230428484a70aad 0x15620d4c2b3046a 0x1e0a0d6c8a10b16) (w 0x7840bc41af85a2 0xdc439401b8036 0x786256854a806f 0x10da221c4a909a5)))) (q (q (q (w 0xb1417c44378592 0xb7616182dc85f3 0xbea16fc2c305bd 0x149c12a42fb858a) (w 0x1276292882e8893 0x12d2259c5270a6d 0x5540c244b5893e 0x132e25084ca830b)) (q (w 0xf3a219c4a30865 0x32444743cf88ee 0x13e6295882289a7 0xd922a5c3190f51) (w 0x12842e04365881e 0x16162c28000881f 0x22bec57d0001 0x165c04140018b06))) (q (q (w 0x160e2ed83088107 0xc222cbc5df0611 0x183421943098bc6 0x18ec31784fa8867) (w 0x20e2e8808289f7 0x15f22c1c6370b05 0x189c000457d8c72 0x165e31385968003)) (q (w 0x16522c2c6090b09 0x173c2d845958b9e 0x16ce3a5800c8b63 0x32189c3130019) (w 0xb0c00642c7858e 0x16ee35e800c8587 0x322e0c7490019 0xb2400642c5858a)))))) (q (q (q (q (q (w 0xc36186800c8593 0x3218cc3190019 0x1d0400645cf8dae 0x175e39a800c8ba3) (w 0x322edc71f0019 0x1ce400645df8ea6 0x17a6384800c8bc7 0x322f9c7450019)) (q (w 0x1cf400646018cda 0x182e378800c8c13 0xc72006c68b0019 0x1418e400b8016) (w 0x26004831c800b 0x93218ec1590865 0xc3c2a5443389f2 0xdc623b8370861f))) (q (q (w 0x1fba27cc15f0881 0x1e3c00280090016 0x38c06c87ee8a97 0x1866295846e8c1b) (w 0x5b411d461d8322 0x5b411182368c3f 0x2a405b85ce8c4f 0x18ae17386fa8153)) (q (w 0x87c317c16b046d 0x10961aa84248c6b 0x36607180d90b9d 0xacc101820b116d) (w 0x7411946378572 0xdb61b682210c73 0xacc45081ed03b2 0x4aa31dc1a90572)))) (q (q (q (w 0x18ca00dc23b0036 0xde2095c36306c2 0x56c21f4361812e 0xddc04684f50476) (w 0x1f443ce851d06f2 0x15640ef858a86c7 0xecc29c41df8aba 0x5e22c5c52509eb)) (q (w 0x8cc11a801d03c6 0x18ce2ae85590a12 0xdb6110836d0469 0x80e105820303b1) (w 0x1562105c2a104a1 0x42cd46418a8e 0x166e0bf84608003 0x176a047c08f0b09))) (q (q (w 0x191600280090016 0x193e02582d10609 0xdda094c0ef0251 0x1392336c2bf0576) (w 0x188c25a468b898a 0x2922c1c49f0b06 0xac23040018002 0x10c421d402b8052)) (q (w 0xc941938440814b 0x1af62578554864f 0xb0a36bc04b0605 0xd4418246f18042) (w 0x1c7e25f81788e13 0x1400580090ba1 0x1ce605f85de8e6b 0x4bc09982830225))))) (q (q (q (q (w 0xda405e838e8227 0x191639686448507 0x1cf624f84a30875 0x11aa3a0c36d03b1) (w 0x178a3a2c4cf032e 0x1da400580050012 0x1d2e14f82b08e93 0x1d3e2b685710e5d)) (q (w 0x155a3a9c5450a95 0x5e441f47a98a8e 0x211c0bc47af904a 0x12fc2ab47b1907e) (w 0x1416f47cf83b2 0x1f7e2b887048fbb 0xe2a404c7d106f9 0x1cf2407c3690766))) (q (q (w 0x1d7441448118f3a 0x8140ec48238e16 0x20a4388420d841a 0x15a43c148278efe) (w 0x21063ce843a905f 0x10da427c2130571 0x18e411a44378956 0x18e438f82328c73)) (q (w 0x1c7e27e85030aae 0x10ea384c0470e11 0x215e28b82cf0962 0xdda435c32f05bd) (w 0x176a436c6170bde 0xbf2028c05100ae 0x221202bc2bd0576 0xe8c17c48738a2a)))) (q (q (q (w 0x14e21a0c03b0682 0x21de29283a38776 0x1ec03e801300c1 0x186124871e8027) (w 0x1ee0be80c50499 0x76203ec7e50da1 0xae40f688a11186 0x15bc37348818dca)) (q (w 0x47e209811e9107 0x87c12985271105 0x41c1e18882910f 0x2d42e788870062) (w 0x20a2441c80d014e 0x220c36948878dca 0x2d44064883910e 0xe42441c88301b2))) (q (q (w 0x12dc2aa439187ea 0x9c441486d2911f 0x220c36780550dce 0x220415948838dca) (w 0x2276372863b1103 0xf3c44fc4950dbd 0x16dc2f382430ff6 0x148c36d86e10f5a)) (q (w 0xf0c29c853d1136 0x97c290809f0dce 0xff4341889d0d9e 0x1eb644186d107ae) (w 0x14f43dc84d70859 0x7b40d6489d8786 0x97c36782b30572 0x1b943d6889d0dce))))))))) (q (q (q (q (q (q (q (q (w 0x1ee20d6c8830da2 0x97c373853d09ae 0xfd4216802d0d9e 0x107c0d686d90f86) (w 0x15520d6c8830da2 0xf3a26bc42d09ae 0x1e7c3fd839b0486 0xb4428e83770bce)) (q (w 0x135c1eb84950dbe 0x1b8436c835f05ce 0x148c01684fd0db6 0xf0c29c853d1136) (w 0x1e5c12c86e70d9e 0x220c36881ad0da6 0x6b42b586e8835b 0x1e5e2b386e689af))) (q (q (w 0x1eb636787db0469 0x11d408d85310dcd 0x135c15c86d28f73 0x227644d86da9107) (w 0x1b8421683d70b6e 0x23408d81ab09ba 0x1ba43cb8519018a 0x41c0848883035a)) (q (w 0x215c0b1840e914b 0x1714453845d0462 0x58e218851b0662 0x18f403284b10aa5) (w 0xb9c1eb836502c6 0x137437086df085a 0x1b9c08d81ab092a 0x97c10c82990826)))) (q (q (q (w 0x1a7436d828f027a 0x37407286830da2 0x2a4059851b01b2 0x229436c87db016e) (w 0x424083808d018a 0x1ee437186d50d6a 0x192c0d686e90a82 0x220c10682810426)) (q (w 0x36626b86d30dca 0x1ba406c83c30f2d 0x1b942d440d9835a 0x1f2198c4d70da6) (w 0x1ba42b386e70786 0xb44180440f835a 0x1b8436f884d05ce 0x1e6c0d584950bf2))) (q (q (w 0xf0c08d840f01a2 0x1a7420985670dce 0xfc0d686e90662 0x1ba43cb889d01b2) (w 0x1ba2198c7b9035a 0xb7a207c1ad0f2e 0xe2c1f984dd892a 0x10b419484dc8b8b)) (q (w 0x16e428085c5070e 0x43409843878116 0x18fc31e85af02c6 0xa040b1410d851e) (w 0x12c42728065041a 0xd940868553095e 0x1a7414c80d1027a 0x10ac2038345083a))))) (q (q (q (q (w 0x192c24a83550dbe 0x24341804f051e 0xfcc1fb808d0152 0xe241c683d707d6) (w 0x1eb428d8219070e 0x1b44370854105ce 0x140c29385230db6 0x22c2c584750a02)) (q (w 0x1b643e1840f0236 0x135c36980d90662 0x1b9420f81ad0dd2 0x13e37186d50d6a) (w 0x13f415c84d90aad 0x2a62b686e680cb 0x366027856d0db9 0x36606c87e50dcd))) (q (q (w 0xae415982a30aad 0x196032853c821b 0x13c36e885f0a72 0x97c37382590da6) (w 0x1b7206cc0d90da2 0x4f6369804f0ae2 0x15a437484950e3d 0x58e054853d0a72)) (q (w 0x1b82140c0d10f35 0x58c36742a388f6 0x36602786dd01b2 0x58e081802f0211) (w 0x1e62039c0730271 0x5cc227433190fe 0xeec05443658976 0x36402786dd10ce)))) (q (q (q (w 0x13c2b486dc870f 0xfce2d4869c87d7 0x179c3cf879b01a2 0x1b9428e82d106ee) (w 0x1e7c3cd43f786be 0xfac44086e8881f 0x1b6c36c83f70dbe 0x1b441c383bb0782)) (q (w 0x1b7405480d9110e 0x112c43543f7809e 0x143c2ad838f0042 0x1f6c11d82350a12) (w 0x1a0a225c2290db2 0x112c28483e10f92 0xaca225c3d70ab2 0x1f6c11d8235117e))) (q (q (w 0xfdc22586e907be 0x13c36e86e50452 0xfde372820c809f 0xddc16884b70dbd) (w 0x3441cc85f50fa2 0xa74144869d0aae 0x7b40ef83d707ee 0xfac37482b30572)) (q (w 0x1b6c36c835f0a42 0x97c37383bb0782 0x1b441c3804f0d9e 0x4f406c86e5110e) (w 0xdf4117843e809f 0x11a4232846a81b3 0x1f443ce80d8827b 0x147441940d98a3a)))))) (q (q (q (q (q (w 0xe1e21a844e853b 0xfae2f685a1087d 0xeaa0fac1f903e9 0xadc22441f986d2) (w 0xf3a15bc21f0a4e 0xb441b043f78ff6 0x112e01c819e86c3 0x93c04280390b9d)) (q (w 0x122c29b446584a2 0x1172258c5230917 0x226226bc39d0f96 0xae226ec4b70f6e) (w 0x14242aa42038406 0x156e41486d08aa7 0x1b9412e863b0d9d 0x15c4369804f0cc6))) (q (q (w 0x2a42b486e91132 0x15c436986e50ab6 0x97403086ce8ab7 0x156c27e85270da2) (w 0x13c33185690dd2 0xb443fa40a98152 0x147421884770ab7 0x18e4232880c8b73)) (q (w 0x1fec4484465843e 0x50407d45c58f3e 0x192c2d2808d008e 0xa1410985fd046a) (w 0x4b420982ab0f36 0x13c33180cd047a 0xacc15c83f303da 0x1b7444d86db0dca)))) (q (q (q (w 0xa6c45e412d8152 0x149c41f84650283 0x4b6372812d0da2 0x13f42a381e3055d) (w 0xa1641f85590aba 0xaca1f9c29b0bd5 0x1b4441f86e50282 0x1b6409686e704d6)) (q (w 0x1ed2096c04f0cc6 0x140c31c823303ba 0x1b741de808b0a7a 0x4b615c812d0152) (w 0x1b9a0a0c3f3107d 0x504368826b025a 0x198c37282b30572 0xef43f2412d809e))) (q (q (w 0x11961fa855c87e7 0x1f22e7c8b906f9 0x1b3c13b86e704ba 0x1f60278663025a) (w 0x3e618080f90735 0xb9c06c85d50bea 0x1b7c37082d10862 0xd7c23a8495091e)) (q (w 0x22c36c83b70db6 0x1b7412e86d10a4e 0x1b3c13b86e70152 0x14dc0278663025a) (w 0x1b9c12e86d10a4e 0x198c09686cf04ee 0x3e203ec07d009e 0x179c2f6879f109a))))) (q (q (q (q (w 0xdc206cc35f06fa 0x23407b881d02b6 0xd7c28e82d101b2 0x22c36c889f05ce) (w 0x1b7444d86db0a4e 0x215425984750152 0x9f4373826f0d9e 0x13c331807d0da6)) (q (w 0x3660e586e08153 0x1b4c13e86e70152 0x13e027866300fa 0xe6a03ec2d106f1) (w 0x11c32940a9819a 0xaf41a5835905fe 0x7c1c540f78576 0x146433640f98712))) (q (q (w 0xf1429c412d87be 0x8d411186f085ff 0x11d429b438b8476 0x25c1f083788c7b) (w 0x1d0c2cd86d48c7f 0xaf423a848f0936 0x14dc325c5ff0582 0xafc15e88150bf2)) (q (w 0xafc15e80a88d07 0x1eb61df87bc8f2f 0x1c723dbc5670ea1 0x1f6436a47b98ade) (w 0xb0415e859a8f7b 0x14ee1da853a8b37 0x1cdc2f3879f0af5 0xafc15e83bb06ee)))) (q (q (q (w 0xf0c08147c38576 0x14941d983a88fb7 0x21561e085389067 0xc022cdc47f0b35) (w 0x20c42614857909a 0x72c3a1485f8c42 0x21ae1de853c90cf 0x1ccc3cb809b0f89)) (q (w 0xafc1db83bd0e6e 0xec1d4487f8576 0x126c36a43a9874a 0xbce17983a69103) (w 0x1bba1d3c5250a6d 0xecc1d448838a42 0x21c21d4c52506d2 0xedc29a48718a4a))) (q (q (w 0x12dc22748878a4a 0xf0c43f866a9123 0x227628c85690e76 0x13ec1be8217103d) (w 0x19ac3cb85f50fa2 0xb0415d82bf0786 0x227437785190a82 0xf141ef87c2842f)) (q (w 0x1cdc28c82170e76 0x148c34142178e66 0x1e9c377481f8e6e 0x1d4415d82bf10fe) (w 0x19ac3cb85f50fa2 0x1cfa43fc73b0786 0x207c43f851d0916 0x1cdc2918733042e))))))) (q (q (q (q (q (q (w 0xef4341873a842f 0x85e39b8523042e 0xafc290809b06f9 0xdc439f448b8576) (w 0x140c11b815b02da 0xdf4046849b0a6e 0x33415d82bf0a32 0x17e42ff859b0daa)) (q (w 0x17d43e8848b0dde 0x19ac1de87330f2e 0x125429e448b8786 0x12dc25e82de8d07) (w 0x194c10884e6903f 0x11741a58351098a 0xb0415d82bd05fa 0x227610c84fa8ca7))) (q (q (w 0x6b2452c26b0e0d 0x1ee43db82690fb2 0x6b638388a50cd6 0x1ea23dbc2690f79) (w 0x1edc38e47bd896e 0xbca3dbc7070ade 0x229620c82f381ca 0x1d0a440c8810a79)) (q (w 0x14f2453c48f0b36 0x8c44048b18936 0x219a440c1ad0e9a 0xedc39b87510916) (w 0x6b43a688810e0e 0x14140ee88508917 0x7bc3de855703b2 0x12dc24a84df09d2)))) (q (q (q (w 0x147439f874701ee 0x2134245854d10fe 0x1ccc33580a90bf2 0xedc1de83c30e6e) (w 0x107c0d6874d1102 0x3de38382bf057a 0x21dc39b84090f31 0x1d0c45386210b12)) (q (w 0x14f424d848f0daa 0x3dc39d8707057e 0x20c42108056835b 0x17e43108799053a) (w 0x229c3a1873f0bda 0x11d424784950c96 0x3dc39d82bf0a6e 0xeec39b83c10e66))) (q (q (w 0x14da02bc707035a 0x15c36a81ef8936 0x1f0c0b6888280af 0x137425b83d7089e) (w 0x1b5432984770e7e 0x17fc096859b0ea2 0x17d42fc87d1109a 0x148c2998743102a)) (q (w 0x1cdc399805709fe 0xaf40d683bb0782 0x3dc39d8707057e 0x6b61e2853c80af) (w 0xe1411b442186e6 0x122e0b6838588a2 0x1d0c32984770e7e 0x13fc28185230a7a))))) (q (q (q (q (w 0x97437745338a6e 0xe4c21087330a66 0x17e442685ff0c96 0x1c1c07b873b0f2e) (w 0x14d207bc0570cd6 0x166c3a18523042e 0x17fc32580f70daa 0x1c1c1c987970bf2)) (q (w 0x1cda07bc0570cd6 0x229a10bc0f7074e 0x12c10b847500ba 0x19ac38382bb057a) (w 0x14940f7405780ae 0x1b5407b873700bb 0x1edc3a6405780ae 0xcfc270405780ae))) (q (q (w 0x2e429d40f789d2 0x15c3a38828842f 0x149c44c44218f72 0x10843a680570a67) (w 0x10ec1eb86bc8a77 0x192e11684fa8b37 0x20742aa86ef0a7e 0x2343a884af02b6)) (q (w 0x4b421d843f07ae 0x1ccc28e866d06fa 0xb0415d82bf10aa 0x20542fa80570a4e) (w 0xafc15e85e70c1e 0x11dc15f82bd0b1e 0x4b40c38742825b 0x15c2b6874d0a4e)))) (q (q (q (w 0x14e2096c53b0e7e 0x1d341dd80570a5a 0x4b609687370ada 0x15c09680550e75) (w 0x4b4210874c825b 0xaf61fa8388825b 0x2152210c19104a5 0x29c11b453b8a4e)) (q (w 0x5b440e458f82da 0x1400585d68ca7 0x8ca336c75d0012 0x1f5a36ac16d0442) (w 0x8040e2470783fe 0x69c1804733831a 0x1f8239bc3cf05ce 0x113c01082dd065a))) (q (q (w 0x840bb473b889a 0xc0c23b87268e7f 0x17e411b884d02da 0xe744248123011a) (w 0x11c1a882e701f6 0x53438280cd01ea 0x11840f38184829b 0x10d430e41e788ba)) (q (w 0x24c05085868e87 0x2400586008e8f 0x4623a8c67b000a 0x37c0384119850e) (w 0xd601b824d006a 0x5600e8015037d 0x1d0a01bc1190269 0x14142ab4071891a)))))) (q (q (q (q (q (w 0x4d644d86c28233 0xe72143c35f06e1 0xdc617383cf0f96 0x2142dd47438812) (w 0xadc3cbc847046a 0x18d23dbc21f0892 0xdc43634015802a 0x124c20986c50f73)) (q (w 0x3bc0e286c10932 0x1f0e0628155005e 0x1ee60aa84930f71 0x1f5e20985270a6e) (w 0x21431386c10d8a 0x543e185bb01d6 0x2d40fe4015818a 0x1afc08f86c090cf))) (q (q (w 0x47e29c83bd1136 0x47c43fc5710d85 0x1b143d78681027e 0x31434d80150a66) (w 0xa9c0f881ed0d76 0x149c0e6829f0522 0x1f5c1b640158526 0x31436282ad0552)) (q (w 0x3bc36080ed0d36 0x87c11a80850b76 0x1aea08fc015108e 0x1b2408f813f82e2) (w 0x10dc14480fe823f 0x63c0c881d90b76 0x149c10f86c902ce 0x3fc0c3819e81ff)))) (q (q (q (w 0x8cc293811f04a6 0x87c00a8235108e 0x15c404586c282e3 0x8d442385270182) (w 0x15443f4187843e 0x1c15c86bb030e 0x3fc3a081dd02e2 0x8cc293811f04a6)) (q (w 0x1b2400a8235108e 0xff41424171843e 0x1aec0b885710d86 0x3fc3a081dd0572) (w 0x211c293811f04a6 0x1b2400a8233046a 0x1edc2938899043e 0xe40dd87c2802b))) (q (q (w 0x1ad207fc0ed0d36 0x5c6249811f84f2 0x1b1c17388b508c1 0x1b0435f835f02e2) (w 0x12cc44d808b08ea 0x21fc293815902aa 0x15a43614171818a 0x87c01c8796830f)) (q (w 0x1b0c1f98888850b 0x8cc04281730ad2 0xa6c0ec8847046a 0x68c142824f053e) (w 0x1b34293821f0d92 0x5c435d80f5002a 0x3fc0a081c4850b 0x16ec15b802f0072))))) (q (q (q (q (w 0x211c11a8233010a 0xa1435a821f0d92 0x47a07fc1710d76 0x8cc12985370372) (w 0x4fc07f8527043e 0x3fe36480ff0892 0x149c29c83c3030d 0x3fc33080150d9a)) (q (w 0x5541738460802b 0xf042ec40ff82b2 0xd7416582d10d7e 0x55c3ce84fb087e) (w 0x18ba08fc15902a6 0x3bc3f1413f817e 0x5c62b386ca8283 0x54c0c3c2d1087d))) (q (q (w 0x1b2441441b982b2 0x542b786ca850b 0x18d200ac2850d76 0x15b436142a9816a) (w 0x29c05a85ba856f 0x14c461836c8893 0x7b4072810703b2 0xae415984491142)) (q (w 0x1b2a224c6c90352 0x21dc36545bb8a7a 0x112622486bb0ade 0x3fa10bc3f5042d) (w 0x14740dc462f88ea 0x125401686c50d7e 0x186c3ce84750936 0x14f429186c70c5e)))) (q (q (q (w 0xb622486c10a72 0x5435c82690d69 0x1aea224c02d0d96 0x1124317c2650fb2) (w 0xb436580150d72 0x5413486b8805b 0x112431786b48893 0x112636580150d72)) (q (w 0x1ae2016c02d0786 0xb4330801504d6 0xa4c17388208c5f 0x33435f82b306be) (w 0x14f436086c7077a 0x55429b85250a46 0x198400a86b902ae 0x18d631786cb005a))) (q (q (w 0x18d631a82630d75 0x198400a86b908ea 0x18d435c4741805a 0x18d60168661002a) (w 0x198400a82670d71 0xb2c44b4797805a 0x13b41af843f0d7e 0x18843ce85890152)) (q (w 0x1b041e782e70c36 0x124c44d86c50d8e 0x18d43cb86b50932 0x198431786cb0e82) (w 0x5640a98155005a 0x1b1a016c0150d72 0x13b60aa85230e86 0x13b429b84090f71)))))))) (q (q (q (q (q (q (q (w 0x140c1c283c48c5f 0x5b429b853d09fe 0x33431786c50932 0x3d400a86b90726) (w 0x1b021c2c02d0d86 0xe161c2862f80ba 0x1b1431ac16d1121 0x20b42fc85ff079e)) (q (w 0x1b1c35f840905ce 0x14f427f85230782 0x21dc360849b0a6e 0x1b0c0aa83850cc2) (w 0xf043304385805a 0x15ec1ce86bf019a 0xb9c07f86210b12 0x1b04363840908fe))) (q (q (w 0x14f429b85250a46 0x18860b988508af7 0x1b0c00a857b0d71 0x1d061c286b5005a) (w 0x1ae41c282670d69 0x1b244514743802a 0x1e5c14c869a8f2f 0x5435c82610d76)) (q (w 0x21523d7c3850d6a 0x1e6c36386bf0a46 0x17342ff858901fe 0x102c3d782470b96) (w 0x1aec3cb869b01a2 0x5543a1866104c2 0x1b0c00a86b902ae 0x11d41c286b5005a)))) (q (q (q (w 0x99c33042478e82 0x1ad400a86b910ee 0x91e12386c1070a 0x91c365802d056d) (w 0x91e19782dc805b 0x4d401685690d99 0x13ec2fa80a8826b 0x1afc2a0851906be)) (q (w 0x46c29e8661077a 0x5435c815902ae 0x1b1c173802d0d9a 0xade09a86c10396) (w 0xadc24d80230d69 0x14641af84fa856f 0x47a1c2c15902ae 0x3fc28b861b0a82))) (q (q (w 0x123c24a86c70d8a 0x4d4360802d0d9a 0x1ae4133866108ea 0x15c435d411f802a) (w 0x172e24d86b48817 0x122c362411f823e 0x3d406683c509da 0x13fc29e81350d82)) (q (w 0x15ec35a85370a06 0x1ae408f82b70d86 0x17d44164015802a 0x19841e086bf070a) (w 0x150420482e7002a 0x14dc29e85230d8e 0x1b0c08f802d0d9a 0x112409a86c1056e))))) (q (q (q (q (w 0x8c41478680802b 0x54c0ab808d0166 0xb600a86b70a36 0x2ce23a85310b75) (w 0x14f421f84950d89 0xf041c682cb0166 0x1adc28d815902a6 0x170c016879d002a)) (q (w 0x13ec1ae86bf02e2 0x56400a86b70a36 0x14c080402d82ae 0x7bc35a40b381c6) (w 0x47e00a86b704e6 0xb433081710a4e 0x5412e86b6826b 0x198409a86b902a7))) (q (q (w 0x1b1a016c541005a 0xb430d80ff0396 0x1ae2016c5670d96 0x159c36581530966) (w 0x14f207fc02d08ea 0x11d407f86610782 0x1afc2b386cb005a 0x15a408d86c2805b)) (q (w 0xf3c3fe81b881ff 0x125424786c50d8e 0x3fc09ac47502aa 0xb400a86b70a36) (w 0x54c330402d82e2 0x47c33040ff805a 0x3fc35c8527005a 0x3fc13b86ca81ff)))) (q (q (q (w 0x5435b802d0cc2 0x97c14286b8805b 0x5435b82710d76 0x1fcc14e40ff8d96) (w 0x1adc2908134823f 0x1a6a0acc0ff002a 0x1b1c1738875021a 0x56429b84fd0a46)) (q (w 0xd7c364815702aa 0xb601686cd01fe 0x14841e181350a79 0x198407f80150d6e) (w 0xb4205410d82a6 0x14da016c10d0d86 0x5435b8521026a 0x3fc01686b90a4e))) (q (q (w 0x1ae412e8660805b 0x14dc29e85270782 0xb435f80150d6e 0xb442a86be821b) (w 0x9cc2e5402d8a4e 0x5435b802d0cc2 0x96c2e5402d821a 0xb435c80150d6e)) (q (w 0xcf4216402d821a 0xb407f410d884e 0x198209ac62f005b 0x9cc35b415390ee) (w 0xb43608153002a 0x110a00ac1350d6a 0xb627084e9067e 0xb7200ac01501fd)))))) (q (q (q (q (q (w 0xd5c27440ff8042 0xd642154135897a 0x5561ab842c82a7 0xc72096c12d0cd5) (w 0xda441941578582 0x4f6291813c82b3 0x1cca0a0c52d0281 0xfbc18741718922)) (q (w 0xa1628f84f88373 0x11c2147c4850c9d 0x13a15bc46d09fe 0x88c2c7427b84f6) (w 0xa1e28e82868583 0xc22187c167107d 0x10fa18ec3d907ba 0xcfe218815f0a3e))) (q (q (w 0x23e00a8095011d 0x185204ac3fd0fc1 0xa8a1c2c3ff017a 0x12c40c42a3890e) (w 0xf66325837c871b 0x12dc22a816d0245 0xde428e82cb0e4e 0x1e6c2fa87d1110a)) (q (w 0xf763828669019a 0x14e21f7c4fd0a6d 0x1c941e1840b8b3a 0x11261fe86888887) (w 0x110c33480970c62 0x1562221c08d0e4a 0x18ca1f8c54507e2 0x15643f084fd03de)))) (q (q (q (w 0x1c8c43b812288db 0x1b4c382817f079e 0xfac1bc44718e4e 0x203441f808d02b6) (w 0x14741b1861b08e2 0x1ca4393882b0862 0x11d424d848f092a 0x2c420483dc87d7)) (q (w 0x14942ce8723011a 0xf761f584b30a6e 0xfae1248505089d 0x1c82238c4370a21) (w 0xff41ff872507ba 0xf3a1eec46d07ae 0x8c201433b8676 0x1b4c1ee830b062a))) (q (q (w 0x1cdc21f44038936 0x1fec42685a108db 0xd7c14e85e70bda 0x482245c51d0862) (w 0x1c940a5870900be 0x53c2ca83f90222 0xf2c31186250c8a 0x5840ae8583096a)) (q (w 0x10ec191833505d6 0x168414784c3087e 0xd8404b85ed109a 0x122c39188770cd2) (w 0x153438e83d70806 0x1b4c23a83dd0d12 0x123c39484310936 0x1c9c390851d1056))))) (q (q (q (q (w 0x10ea02fc015092a 0xd842f685a10ff2 0x122c39188770cd2 0x1172088c51d0862) (w 0x5742c182e5098e 0x16842ff843f0876 0x486218854d0e3a 0x17b4457835f0b45)) (q (w 0xf9439284430242 0x17c08883db07c2 0x1a24390882b0a3a 0x126c369847507ba) (w 0x1254393848f0e52 0x446197855c80bf 0x203429c83830c65 0xe0c11a41218a4e))) (q (q (w 0x17c09081228297 0x102a090c4950936 0x4840aec3c10172 0x12cc091405f80be) (w 0xf3c393412180be 0x7140e3817d02da 0xc0c262883882c3 0x1c9c218847709ae)) (q (w 0xfc02880ad0c4e 0x534328821102c2 0x17e42d2884d0bfe 0x1ca4173839d0bfa) (w 0x48429b85030a46 0x1c943918409019a 0x12cc382886b093a 0x22ba028c66900be)))) (q (q (q (w 0x2a42fa87d10c6a 0x1ca439182e706be 0x14dc27f85230a4a 0x25c02f84b30e0a) (w 0xf7434480510e42 0x17c25981230cd2 0x113c19680fe80a3 0x48625b84dd089a)) (q (w 0x17d43e8829d0e4e 0xb9c1f0835f102a 0xf0439487250e42 0x1c8c27f85230786) (w 0x14443b85370a7a 0x1461ee868900be 0xb9c1b380c70735 0x48e24d84b280bf))) (q (q (w 0x11720a6c3c7084d 0x846218816185ce 0x1572172c77f0e69 0xc0614323897e) (w 0xb9c1cd40c3800e 0x53c2cc80a2866b 0x29c08140a3802a 0x15a43b6436781b6)) (q (w 0xf2e0c581be878f 0x10a21eec5670ef1 0xaf21fdc35707f6 0x540a744038762) (w 0x102e00a857c829f 0x161a095c0150255 0x542bf4443802a 0x13b600a858488bb))))))) (q (q (q (q (w 0x1d1a000c0150001 0xed43b54015802a 0xf0433843b58cfa 0x7121dac3b50766) (w 0x19ba27cc053031e 0x199a28dc7550776 0x9b4027451f8246 0x1fc04081308af7)) (q (w 0x15f625986668103 0xed629783b50a35 0x10d40c8848d08d5 0x146e1a8865a891b) (w 0x151c129818903b1 0x156a2bfc4fd0a12 0x24304455b8862 0x160e3ba800b000a))) (q (q (w 0xbf2184c4430611 0x4422c2c34d05c6 0x5c0e04111865a 0x210c15b4017838a) (w 0xba400a81568b0f 0x102c06a458f85ce 0xb36166830881ab 0x492210c52b0841)) (q (w 0x49625384ad0aae 0x16660e585958f1e 0x12b625384ad0aad 0xc4422680ff089d) (w 0x123207fc4ab094e 0xcc17c448d8a56 0x19ec05c880c8b47 0x16ee3c7827f115a)))) (q (q (w 0x8d41c5850f0bb1 0x1d720b1c0b902c6 0x170e1e0838b850e 0x170c0b585bb0dc9) (w 0xc4418d817505ca 0x2d411d815b062e 0x5d4172815b0716 0x8ec18b83110636)) (w 0x2e5816a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(2,1053962173398220933),(4,1053962173398220935),(5,1053962173398220947),(6,702641815212294172),(9,62871669684270893469147278),(10,15089819494550180372486),(11,1044931881915957381),(12,7969952822021810364549),(13,8412706189046654935188),(17,1843241),(21,13208337187768711176199),(22,1062977070844739758),(26,7600914342913118437519),(27,549711270947250233615007760526),(39,1376296),(40,1139547607808778304),(42,136904298651801),(43,1491011),(45,136352328237097),(46,16711868585),(47,1540287703248216083),(48,1139548161255579816),(50,1139547611500052673),(51,12101532530699741241361),(56,1040457421293019305),(57,549707644132965457223742521478),(60,138550545686580),(61,104465885880343),(62,1531279404817883156),(64,86441664369572614550757395),(65,130869245464505973024653331),(69,136905708282069),(71,14942159953224739758086),(74,139103590686877),(81,163423802254450952530827460612),(82,107598678076773038438522948),(84,12617964804669589348377),(85,100617461932179),(89,824251650810216583),(93,1107986125592780823),(97,954862087519248519),(106,163424406791147737239764647940),(108,136900472782888),(121,9297978755151536250903),(123,129757943029936),(124,990910679573217413),(126,1107991623487602863),(127,129208187396308),(134,123709823844559),(136,16980222149),(137,47525620721578901624694724067850338318),(140,16980476131),(141,136904768757913),(143,1607840598483181650),(144,9335174025162966974676),(145,16711606441),(146,1925241),(148,9150553435095270719608),(149,262468981064678267941168398340),(150,548888),(154,1139538264174731440),(158,1121527164670107874),(159,959366238378991749),(160,968374537145360519),(165,995414828956164274),(166,74961702850860256048349336),(167,1751936540138848260),(169,123709958062225),(170,123709823844557),(171,224307217989731),(172,1121518367436087446),(174,136903493329049),(176,13208364209916567371863),(177,118761551470745),(184,127005338443912),(194,10846928735012546469894),(195,107598678058756990325923876),(202,1544791851490902024),(206,257522661221316971963724644374),(212,139101174407316),(213,16711999704),(214,9187523506980572004504),(215,1135032458745126981),(216,136349642825769),(217,136352327770232),(220,139102919524565),(229,2040039),(237,1053948427489345695),(239,1139539363350585518),(240,138555311210682),(243,7261830578286269596025549368918022),(244,999899734335545494),(247,16712122537),(250,1108016912255041711),(252,9076770979996407218326),(254,1031423832416747653),(257,128655813984401),(261,9076667379610442522774),(262,128655813984433),(264,13208364209916567396439),(267,9335065929424987136153),(269,1121524412534521910),(291,130306356584580),(292,16980590821),(294,104465886920854),(298,1107989974220185750),(317,11275280449),(320,12617996332616766644255),(321,8117535783463230546077),(322,107598382910851808959569961),(323,3800484190580992409622),(327,12101519022650443505689),(328,1107986125795221654),(334,1531279404817883218),(337,126455112474729),(340,824258248953766021),(343,74357571820296338467553430),(347,1071984270166769830),(350,9335065929974743187652),(352,1031423831812808851),(353,108311694327940),(354,109411205955716),(355,116008275722372),(356,124804368744580),(358,2150158272886700103058918511525892),(366,116561924366468),(367,125358017388676),(370,581897409368253301385597739030),(377,8191327264457945718919),(379,1107994922022486151),(380,117661570228358),(381,126458200121478),(383,9187586557375355191448),(388,262470492037476332790507159556),(390,112709740839044),(391,100617462063273),(393,113809252466820),(396,120406322233476),(398,123314344747336099095494722),(399,76473819410093227761827990),(401,16980345005),(403,107598678058756989990314020),(405,76171108339870595208839340),(408,886468435123296017398301769766),(410,1540287703248683030),(413,1535784104560877606),(415,107598235332395619655786537),(416,14966907031),(432,12544240884268098887705),(433,126037194884609667079249988),(434,1044961022799421613),(435,972895729159970963),(438,125356876406952),(440,3800484194429417340950),(444,1531274456545656852),(447,136904768684247),(450,139102516584605),(451,1062977070912282788),(454,83572547723273),(456,9335065929974743072916),(463,15643230826159879274527),(465,136905708200089),(467,16712007895),(468,1121518367436087431),(470,945894392933638166542572634174),(474,1121515609998917656),(483,138552827191382),(485,6494042136800291520647),(487,1612345298226176038),(488,138551350992960),(489,972869339001831559),(492,69292905601646413493401385903942180901),(494,138553498476640),(501,1139540463667945636),(503,16846364904),(504,16980336797),(505,136904298897591),(507,1860043277731553318),(509,123709957972125),(512,16980222109),(513,9335065929424987373764),(514,13208364209916567396390),(517,1769950938648330244),(519,1860038328989687830),(525,8302007728899599098006),(528,1040432131183288470),(530,1013431976714764495),(537,8634116662475879710870),(539,15436906723),(545,1842008532686258180),(547,1139547610292093109),(548,9335065932722111774748),(549,1035923583082487959),(558,1787965337157812228),(562,139104060448981),(566,487343506729513891958630558711936555974697),(568,9224480048822248685746),(581,257522661737870855769774653481),(582,1071983720276615337),(590,136904768676053),(598,2072811),(600,16711999717),(601,16712007863),(602,1639378441399271468),(609,12101519014403300991001),(612,1040435979809603759),(613,1648378493358686254),(617,1540287703248265241),(619,272378244514564324466885181462),(622,139104932896988),(630,1823994134176776196),(631,287233524321834030322677874696),(632,1067452076055625780),(633,9150409318807683252344),(634,136905708200149),(636,8560113505701406646407),(637,15385134060406556999730),(643,9335115471769868869780),(653,1134986279256858705),(655,1121489226148790296),(665,16711983287),(669,136903493345433),(676,9076816018191838306482),(677,1117012568181407864),(681,139104060407987),(685,287233524986002393616418635796),(700,6896643234174050055772321172045844),(701,11274821685),(702,1121523860765065240),(703,76473819410093227157823638),(704,35062427851553545898213396),(705,1008926177124515936),(706,12101532540046865457220),(707,589330189420618157237992784041),(708,3514711),(709,16711868629),(710,3547445),(711,247617931981227830882779701269),(714,2031851),(715,14794766178158820032578),(716,1925351),(717,7221164292122016912313637610954820),(718,16577372308),(720,3481957),(721,117661570228361),(722,3547417),(723,3186971),(724,15705055391),(725,136351723749440),(726,9076870068535266418886),(727,3547423),(728,3350817),(729,129202415255684),(731,35062649212482430412439572),(732,3800484189481279455252),(734,136905708282009),(735,869295344537821334),(736,80273342496875),(738,124825649627337670324174870),(739,123709555400911),(740,125906363785389),(743,2353026940507877405000005461770260),(744,1026900988382969956),(747,954843394345042004),(749,864771401797632064),(750,14610298737421724516418),(751,1134987379439861884),(752,16711876823),(753,963850593599782998),(756,819735405523927094),(757,1053947328648847525),(759,3514709),(761,1035908187637710950),(763,136351657132073),(765,7121280982600039907452),(767,3481959),(768,684627416702812184),(772,1008886589873487968),(773,810728206269186100),(774,9150409303414520447096),(776,118757524684933),(777,128655813763217),(780,8560329705973257527462),(782,8560329705973257527465),(783,125906229469332),(784,9335097462319832539309),(789,1035926876180766772),(790,15237560107816880586802),(793,1139536064815734952),(795,128655813959825),(796,12148162693),(797,9335106468967116873896),(798,16712122473),(799,12544222866020157857817),(800,16980345019),(802,981897982156210240),(805,1032478869281591418403330236437),(809,1031424932129874068),(822,981901280825409620),(833,16711983320),(837,129756332163183),(862,139104999932013),(874,125906632220841),(875,12101532530699875459097),(888,108312969494662),(899,1053948428160475305),(900,12101532540045589946385),(911,1139546510713069736),(923,7261914758208941015404388179845157),(924,76170185763930494244798588),(925,9335115478367811158228),(926,13134604256868827963460),(927,887308094182588581),(930,9076843046387410460847),(932,981902380337037398),(933,106115154444463),(935,16644571233),(936,981897982155882520),(937,9335183041156771053688),(972,1540287703718486098),(973,1540282755446382614),(974,3416421),(975,3383639),(976,2109625640725028670359478737354774),(977,31133308234813112372609032),(978,1071984270166614182),(979,102768029534960086816538692),(980,16980476091),(981,881489779207669332229839691844),(982,8302025742199402438809),(984,1026921332502528168),(985,12617964806318856790047),(986,9187527981989809660036),(989,1053948428495978655),(990,16980418747),(991,2810197),(992,28413151353713249686683668),(994,12654988898856275050516),(995,36573474423088291454156820),(996,99517748977817),(997,2941271),(998,107598678058756989319151652),(999,1139548160383205550),(1000,3416405),(1001,8597047495454515265576),(1002,6863004042621361627236),(1004,1581225),(1005,1121520012542263444),(1006,8634103167071704154309),(1007,105565330874422),(1008,16980418780),(1010,16711876791),(1011,138555109081185),(1012,12147990675),(1013,14295670931),(1014,12953567401),(1015,1116972980930379896),(1016,16980345037),(1017,2924885),(1018,2353017036080758018233946767392788),(1019,9297843613625530097688),(1020,16980344941),(1021,3383655),(1023,1139541563179573456),(1024,123158188204128),(1025,139104999973021),(1026,1139538263033618601),(1027,124806717800596),(1028,15385107021765288689684),(1029,968374537145335958),(1030,12282405012),(1031,1121517267924459668),(1032,15385107033861393260612),(1033,12953444519),(1034,1540284404713799750),(1035,36876296205328605363290134),(1037,16712007911),(1038,100617461989524),(1039,139104127328388),(1041,116561185243190),(1042,100617461932165),(1043,125357278396470),(1044,15705055415),(1045,1026926273861558336),(1046,1540282755446382662),(1047,138553766740065),(1048,3514697),(1050,810733700538114069),(1051,130857723297873),(1053,1026919676791791668),(1054,1026920776303419446),(1055,12282405028),(1056,126034796825896133218549828),(1058,2924873),(1059,12282404997),(1060,105565331554329),(1061,105565196656692),(1062,3481929),(1063,1581201),(1064,9335097462319832473764),(1065,12953510047),(1066,136905708183705),(1067,1914087020935282696),(1068,6715317457704702353462),(1069,6715326459403781218327),(1070,116561118240852),(1071,13245217146973293191193),(1072,8560320698775009263749),(1073,138550679707702),(1074,138552692973652),(1075,1031423832416788613),(1076,8523260544995784310824),(1078,13171497736768634634308),(1079,972877037260972165),(1080,136904768675993),(1081,36573474445607390108893204),(1082,26297162157928486757777439),(1083,16711868569),(1084,1062975421308764229),(1085,1026926829188194436),(1086,1026926829188194453),(1090,35062317171089103640510484),(1091,136904768757975),(1093,12147826821),(1094,12544240880419607183380),(1095,139105000005852),(1096,1139538264443338916),(1097,6715317451105014849557),(1098,102763306875727298473205780),(1100,16712122597),(1101,16711950551),(1102,126035018222850514941829173),(1103,1121524411594997800),(1104,139100369068205),(1106,8302007728900203028615),(1108,15235195044),(1109,1581229),(1111,102767107247278954608328724),(1112,16711876777),(1113,8523251546600475107475),(1116,103065206253218178899132484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677568,get4 s2677568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2407080e70555 0x40408480c505ca 0x75c0ea888b016a 0xb9618d83170622) (w 0xe2e3ba80230dc9 0x160a2b9c573041e 0xc442ca83c30ad2 0x12b43c9831b062e)) (q (w 0x12b42b987928b07 0x8cc0dd87b48ae7 0x74429e85390a06 0x160c2cc878705ca) (w 0x6ec2b9878e8377 0x41c04281088377 0x15ce12d86e485cb 0x37415541bd837a))) (q (q (w 0x6f408382e50b66 0x1bfc0eb81d5047a 0x4943c7853d0376 0x6f43f28716837b) (w 0x16520dec1250f1e 0x6f4308824b0a72 0x1c5c1078572837b 0x160c0dd86ff037a)) (q (w 0x6f613386e48377 0x1c5c3d882730dfd 0x1b9421c81d1037a 0xc6c0dd8751041e) (w 0x3fa0ddc311062e 0x137c29e835b077a 0x6ec3bf8213092a 0xc4425481250f1e)))) (q (q (q (w 0x3fe15984a7062e 0x496127844b04a1 0xb720ddc5690f25 0x1cfc22641bd803e) (w 0x2bc080424b889e 0xb96011804e815f 0x1cb201cc03907a5 0x137a188c0ff0ade)) (q (w 0x12a409e431786b2 0x12a418b413d8956 0x7540e88215094e 0x15dc3ba431781fe) (w 0x1cb409e878f062e 0x15bc3c7413d81fe 0x1cb409e848f062f 0xf942ee413d81fe))) (q (q (w 0x28e22e80a307b6 0x1dd407f85710e59 0x1dfc3ea844e8637 0x12ac25381d703aa) (w 0xd6e249881a83af 0x4f609e83110f1e 0x3e21e9c3690805 0x932201c3f506d2)) (q (w 0x12cc3c7444b81be 0x20dc17e445d8622 0x1bfc0eb847705a2 0x2a42fc884d04ba) (w 0xd7c173845d0e2e 0xedc3ae867b0ed2 0x129c25483bd0786 0x4f43c383110f1e))))) (q (q (q (q (w 0x75e2b88774827b 0x14f407f872d027a 0x75a09ec3110f1e 0x129c25484df06b2) (w 0x1cb40ea81d1042a 0xcfa09ec13d01fe 0xb9c19841d185a2 0x126c172831a83ab)) (q (w 0x140c119413d827a 0x1cb409e831683af 0x1fec0ea40ff81fe 0x11fc245413d8f3e) (w 0x129c25484e083ab 0x13b42da40ff81fe 0x126c07f421583ce 0x6ee25681ba81ff))) (q (q (w 0xc4621d884505f9 0xe2a07fc0ff0dc9 0x165407f81a30376 0x6ee025830481ff) (w 0x2ba18bc03b05f1 0x56c0df40af80b2 0xb443e6431b82fa 0x165c30283e88663)) (q (w 0x1f44168837c867f 0xede168873c8717 0x6a22ec27f009d 0x1f843bc401b8162) (w 0x6e00d86988927 0x10e42b3863b0ef1 0xf9c24944a781fe 0x87c3e4869107ae)))) (q (q (q (w 0x5cc27e82ae8927 0x1de441f82490f7a 0x124c43980c50ace 0x1c9438784a70ede) (w 0x3fc22e86f70ce6 0x8c13d82690ada 0xc7e07f831e855f 0xc22249c19908dd)) (q (w 0x27604e83db07ca 0xf9625284a30c59 0x1592253c80d0e09 0x12a618385430996) (w 0xf721e8c56f07a1 0x8c13d87250352 0xabe11482af011a 0x1c3a255c4c108a5))) (q (q (w 0x1bda256c0ff1052 0x15b4157802304ea 0x11262248724855f 0x1f84265c8270e4d) (w 0x114e08c84528ae7 0x1bda0a6c14d0ce5 0xaba2c1c70f107e 0x1ac01a45958812)) (q (w 0x1aa4150813900d2 0x29c304841301c6 0x1c3c39286f7101a 0x101c22e85950ce6) (w 0x9ec0118275055e 0x19cc3b786f710ce 0xd6011827508ba 0xd4387821f0ded)))))) (q (q (q (q (q (w 0xabc20482750046 0x1a6282844c806b 0x1132048c0910139 0x762071c4350912) (w 0x3fc3dd41d981fe 0xabe07f843284f7 0x16a2195c0ff0655 0x3fc414443381fe)) (q (w 0x165e07f85ea88bb 0x76a2ccc0ff0c25 0x3fc00241db81fe 0x16a607f863a800b) (w 0x77a2d9c0ff0c6d 0x3fc00441df81fe 0x2e07f800a8013 0x1f722ddc0ff0f9d))) (q (q (w 0x3fc10645c381fe 0x80e07f8202841b 0x161a2e5c0ff0e0d 0x3fc2bf458781fe) (w 0x68c134803481ff 0x15fe0d18594806b 0x1fe096807f01a9 0x182a06ac0d70bbd)) (q (w 0x3b412640d7800a 0x1de40d486f68b2b 0x5e40e685fa8b9b 0x1bdc2e6801d06da) (w 0x15fc392870f0b06 0x10e40d182750046 0x15bc1348567006a 0x2c00485f2803b)))) (q (q (q (w 0x42c0414035800a 0xdb613b86688107 0xcdc17e457f8dda 0x22ac0ed43378672) (w 0x1efc19a41db841e 0x2c00480d68673 0x5a425d845481af 0xa6c2e544bb892e)) (q (w 0x4e22c1c2b90566 0xde06e806b006e 0x1ae375809b0ccd 0x1bda015c02b03cd) (w 0x11520f3c6730136 0x10fa22ac497096e 0x27c33245cd8862 0x19d22ecc8350cba))) (q (q (w 0x7622eec6f90136 0x20fa2f5c2010412 0xa940ec45fb82da 0x142440142a7854e) (w 0x1fa305c7c90c0b 0x224c333407f8142 0x184e08a81268c23 0x1082041c21d0105)) (q (w 0x8762ed8729044e 0x1d2c30ac29b03b1 0xc3c10786238562 0x189e10f8420861f) (w 0x10f2316c01d009d 0x181411a443d895e 0x18be3ec862c8c0b 0x4da2cac18f0b29))))) (q (q (q (q (w 0x16542ed8085010e 0x20fc31c8167054e 0x9ac382880d043e 0x18b431786690d46) (w 0x1baa318c413080e 0x1bb4332826b0b06 0x18c631686310c6b 0x129e135808d094d)) (q (w 0x15642ed808501fd 0xa9c2ca821f0c72 0x145444283d70646 0xa2c0ec4637901a) (w 0x9342ed8189010e 0x59c15380ff0b2a 0x203410f883f0c72 0x22ba043c637018a))) (q (q (w 0x1e6c2fa87d10bf6 0x1cc404386a30192 0x9ac38284a70ace 0x18b41af862f0cd2) (w 0x21e31686350c62 0x93602980dd0201 0x8d40b582230bb5 0x1a8c126828b8476)) (q (w 0x5b422a44a78826 0x7622cac2cb1056 0x12bc0b885570a8e 0x1c9c10884410e52) (w 0x18c60ad816702da 0x8842dd85eb0795 0x168431882330a12 0xdf42f385ed0ff6)))) (q (q (q (w 0x176c02985610b2a 0x129c04680a7016a 0xd7c31785670e62 0xf2e043862d0a2a) (w 0xf2c37681db0d3d 0x18521e5c62d0826 0x1f443d344a7853e 0x1a8c14086158bea)) (q (w 0x2034415824d0e0a 0x14541af861f0516 0xf2c31785670e62 0x1ea2145c62d010e) (w 0xadc0e285eb09aa 0xb9c39481930922 0x14c2ca87c705c2 0x2d42b385db0e62))) (q (q (w 0x18bc145808d014e 0x21e1e580870c5a 0x1bb20c9c56d0ded 0x18b4043828b8fb2) (w 0xb3616982cc810f 0x21a169c2a70895 0x117435140878ade 0x16562c187288797)) (q (w 0x16fc284855907a1 0x15bc2ca81910842 0x1174392461f81be 0x118c014807e8c5b) (w 0x1f443fd85c506fa 0xd2c17e85d50ba6 0x18b430f842905ce 0x3d42b785610796))))))) (q (q (q (q (q (q (w 0x101c043851506be 0xa61eb84130812 0xe4c1b982770299 0x102420380870a5e) (w 0x76c382407f87ae 0x18be350856f029b 0xa6209807f0052 0x108428684910c39)) (q (w 0x1436173859500ff 0x1244402461d85c2 0x112c2df82a707a2 0x2012318c0df0322) (w 0xa941e881d9092e 0x132c0be844b0b7e 0x18c42ca821108c6 0x7a430e82fd0696))) (q (q (w 0x104c20383cb01be 0x160c2bf45bf8ac2 0x179c3fd82290b7e 0x21c13885ed109a) (w 0x14541af802906ee 0xa40a686a08053 0xa6209808704e2 0x19a20a6c08d0201)) (q (w 0x9dc333457f8b06 0x18c61aa84288b7f 0xa600e8029009d 0x40406182a700e5) (w 0xd541ac8303007e 0x7a425d84290696 0x37c30e84cb01be 0x30e038859480e7)))) (q (q (q (w 0x20aa31ac2e105ce 0x12ec0ec46378b06 0x118c0be844b054a 0x174c3fd85610c3e) (w 0x101c06f81e900e6 0x4742b786370c6a 0xdcc1688567067e 0xb2c20480870452)) (q (w 0x1044206832507ae 0xf2a039c0290576 0x1cc209811d8ade 0x454153813680e7) (w 0xff40d785df0976 0x2cc06f82cb0852 0x11540db82d2822b 0x45434c86930976))) (q (q (w 0xf4208ac0590596 0x454211857308ba 0x23404f814d0206 0x159c203856f010e) (w 0x45601480df05a2 0xabc0be84630b29 0x37c25d82a705a6 0x4541bd85e70ff6)) (q (w 0x15bc2b086370c3a 0x37c165851506be 0x104c08e802900e6 0xa42b7862c8053) (w 0xa6209862f0812 0x15bc2bf8277010d 0x21c01485bf0052 0x1b4442986d28053))))) (q (q (q (q (w 0x104c014869d0ade 0x6541cb4029803a 0x40401f861d00e7 0x15741e8411581be) (w 0x72425482930fda 0x55c22084af096a 0x1894314854309f6 0xb8c1738015067e)) (q (w 0xf5c28a835f05d2 0x21c115822f013e 0x162432385f50f3a 0x1d4097411d8f36) (w 0xfa402683cd00ee 0x5420586070b26 0x28404f8093025a 0x16c40a88112802b))) (q (q (w 0xfa430186070b4e 0x17942d8815080eb 0xc1c1e68353025e 0x54020802500ea) (w 0x7408e830105fa 0x27c049856f025a 0x21342fe85af010e 0x1e2a00ac79b0bf2)) (q (w 0x13ec038853f111e 0x163c26582e105ce 0x54190832705fa 0xf5c2b3851506be) (w 0x8ac117856f025a 0x21342fa879d010e 0x314014879b0bf2 0x23408a83cb01ea)))) (q (q (q (w 0x107c2b7835f0052 0x9622e821c802b 0x94020c2e700e5 0x54080803f00b2) (w 0xa41af808d0166 0x15bc30e40158ade 0x179c3cf879b018a 0xd7c00a837d0f8e)) (q (w 0x18b200ac0290a2a 0x54012c56f0ada 0x1ce3ec8704802b 0x5600a80758ade) (w 0x19da03bc09b0afd 0x9dc062807f05ce 0x179c170879f0f36 0x15bc03b837d0f8e))) (q (q (w 0xa4043851506be 0x21c00a85bf002a 0xb9c06184ca802b 0x1de170856f05a2) (w 0x223c24b84b700d1 0x15bc1e888af00d3 0x17d43e882cb0b06 0xa41af8077072e)) (q (w 0x1de00a837507ae 0xb2c1eb80691079 0x159c03b871b002a 0xb84138850c802b) (w 0x1e7c3cd8397018a 0xa4043835f0bce 0xf4422480688053 0x15bc16884cb08ba)))))) (q (q (q (q (q (w 0xddc1bd82cb013e 0x5428a841f0052 0x1d4012835f010e 0x15bc22e86d2802b) (w 0x5600e80150da2 0x5600a825f010d 0x1b8c2b787d90e55 0x1fba00ac01d002a)) (q (w 0xf3a00ec0ed01d2 0x19f2012c3350f96 0x1e52014c697012e 0x59c0eb40758ad6) (w 0x21e166837c80ef 0x21a061c5a30389 0x5a442840878fa2 0x56c04687f481d3))) (q (q (w 0x11aa076c233046a 0xfc1804113899e 0x105c3f8854a822b 0x4be20e854a823b) (w 0x1e24143831b0049 0x4de100835f02e2 0x152c0a8c41d0c61 0x15642ae8545097a)) (q (w 0x8ca0b8c79502af 0x139c15b8221036a 0x124426688050b0e 0xe6c19a82e10f12) (w 0xd5414e85e70f3e 0x55c1f683f90a96 0xdc3f741b586be 0x1eac01bc0a7016a)))) (q (q (q (w 0xfb41fc854b083a 0x6de3ca860b02e2 0x7161af83390539 0x1fba0e4c0310fdd) (w 0x7a6126810100b2 0x87625b8497089d 0x762126c4c103b1 0xcb416e427190a2)) (q (w 0x1b5445482708527 0x9c60e181c703d6 0xa9602c80530bbd 0x14743d587f30f4d) (w 0xcdc00780a2855f 0x17bc4168301053a 0x183c30b879f1062 0xa1c21f80cf01a6))) (q (q (w 0xd7c21882e70ab6 0x10fa007c2d10a3a 0x9c2051c51d10da 0x5f40e1427182da) (w 0xb3628e85ce8577 0x20da183c5690e1d 0xb9c10882fd098a 0x7bc28180ec8637)) (q (w 0x10c4168851d06be 0x1a4a190c35b0e26 0xc9604680970c0a 0x5b411b850303dd) (w 0x113c00f8246866f 0x140c11b801f88a2 0x60c3d0424789fe 0x59c0ec418385de))))) (q (q (q (q (w 0xbbe11a823b0442 0xcd219cc3ef0ab1 0x65637d862b032a 0xa1c012815b0575) (w 0x22e41bb42bb86be 0xdd61e188b086a7 0x213414e85850639 0x17d42fc84430fa2)) (q (w 0x3c3cc80410022 0x5bc149400f86be 0x226427f821d089a 0x10e42a684f109ba) (w 0x166c1bb40118932 0x5bc16e431d8a3a 0x1414226844f0652 0x6ca1e5c4990aaa))) (q (q (w 0x191c1d643e98b06 0xe5c2fc85890bfe 0xbb61768411098e 0x1834191831f0ab1) (w 0xf5c1f487950552 0x15ac2d543e9802a 0xb4405143ef802a 0x8dc3c0815b0862)) (q (w 0x1f02051c21f0ca6 0x17ec209878105a2 0x94c03b82d30d62 0x23405387ef031e) (w 0x87c1af82e70146 0xaa430686270f12 0x1c6433e83e9002a 0xdd43874077802a)))) (q (q (q (w 0x1dc051c51f0246 0x314017813680ef 0x151c18f878103b2 0x2ac40180950fde) (w 0xc7a04ac323104a 0x18e42ac80c1010a 0xc8c04a821f101a 0x543ca80f506e6)) (q (w 0x1684218843c812b 0xc7c2f687890aae 0x1474042837b0c4e 0x1e040ad81670182) (w 0x17ec406883f0c72 0xff4014821f06e6 0xfbc3ca809507ae 0x541af87190eee))) (q (q (w 0x91c29b409581ea 0x1c44055c49902da 0x1dc04a81230642 0xc3c397407786e6) (w 0x48c00a87190ae2 0x2542b88072812b 0x1544420407780ee 0xc6c2578352812b)) (q (w 0x179c3fd82d10862 0xd7c14e85ed109a 0xaa63ec872e826f 0x6d2187c0150ad6) (w 0x1e6a0abc15707ae 0x55c35884130c2a 0x47a0abc51d06be 0x1ac40b881b707ae)))))))) (q (q (q (q (q (q (q (w 0x1474168815701a2 0x47e00a879506be 0x87402c80530591 0x5b4160849704e2) (w 0x6d408f8780836b 0x19f208fc0150f2a 0x1ddc00a811f04c6 0x1dc18782a9002a)) (q (w 0x804273411f802a 0xaa42b8811e836f 0xdd43bc411f802a 0x45415d42718ad6) (w 0x21341738783035e 0xb061af83350bf2 0xb040b6801f066d 0x7bc066849b09fe))) (q (q (w 0xdcc2b5867f0f16 0x17d2138c27106b6 0x10c40764095812a 0x1dc43b7851d05a2) (w 0x7bc0da83c30a06 0x47c1ad835f1162 0x3b603b811f04e2 0x60c2fa80911011)) (q (w 0x19741768137066a 0x8f402b835f0cee 0xa5413182d10a3a 0xf5c35e82cc861f) (w 0xbb42188137013a 0x33c06986770cba 0xd7c168830f019a 0x147414a823d00ae)))) (q (q (q (w 0xf14401849b06b6 0x13f445883730726 0x98c33a409d83de 0x87204ec09d061f) (w 0x7bc27f809d02da 0x1dc08f827101da 0x4dc1f38690813b 0x2ac28c87c90ede)) (q (w 0xdcc1e187710ef2 0x14f429b850306b6 0x1f6439440ed8936 0xc863ec866884e3) (w 0x33405480950581 0xb9c21881370642 0xd7c28e82d104e2 0x2a63ec8726812b))) (q (q (w 0xd6c1b980ab012a 0x47c04e80ed0936 0x1f64028409580ee 0x47c04e809501db) (w 0x33c069800e812b 0xb043c181af001f 0x15c1b980f50156 0x1e2c2048077047a)) (q (w 0x2542b4849b06b6 0x126c29e83c5023e 0x107c08f839306e6 0x15c40764057812a) (w 0x15e08f809500ae 0x1bec0ca803f0575 0x1de41d86f906be 0x15c381856b0515))))) (q (q (q (q (w 0x33e0668076812b 0x199208fc5710ded 0x543808375019e 0x20ec07a800e819f) (w 0xe4c1b983c500ee 0x102437c86fb0dde 0xd6c45880cf0dee 0x1c0424d81230dd6)) (q (w 0xdcc0088057002a 0x5402b8701012a 0xfb41fc80d6801f 0xacc260827a8023) (w 0x1f441ec40578aae 0xd7c19a82870bea 0x1de21882d10a42 0x13ec1be822d087d))) (q (q (w 0x25629087d10f3a 0x89c27c80170fdd 0x37c16984210412 0x17ac06140cf8322) (w 0x1fc11287a50686 0xb32061c1910842 0x37406a4137811a 0x37630981e881ab)) (q (w 0x1e220cac4fb0c35 0x6be0be8191079e 0x6820f4c2f70589 0x89c3f7422d83d6) (w 0xaee00a80748517 0x10a408b83550a95 0x1cba08bc3fb024e 0x1e22093c0150576)))) (q (q (q (w 0xe5c17082e700fe 0x49e3ec812680ff 0x49a15dc56b0cd1 0x8a442442c18246) (w 0xdd415d800f05a7 0x19fa15dc2c1024e 0x3c093837504de 0x12ca093c2bb0e62)) (q (w 0x15a439242bb8932 0xc8609382c18ad6 0x14da18dc49b0635 0x15c43bc43378932) (w 0xc84398812706a7 0x23401f84ee824f 0xc861e187db020e 0x19d2093c7d9024d))) (q (q (w 0x1c421ecc76f06ea 0xf1445843e78b06 0x10821f4c39306e6 0x1e22057c0af0516) (w 0xe6c19a82e100e2 0x1ac406f80dc8517 0x1ac206ec3fd0826 0x1244067839b8826)) (q (w 0x179c3cf83350f12 0xfbe1af82d106fa 0x14843fa84f70461 0xfee12c87188463) (w 0x104c205c1170d61 0x23404f869707fa 0x1ddc2038127001e 0xfe42a5440d802a)))))) (q (q (q (q (q (w 0x14841f7441187da 0x103400a867d001e 0xfbe00a800f07f6 0xe6e39781db0735) (w 0x37438c80d10815 0x23404f869707fa 0x155a205c407002a 0x70c10484d901fe)) (q (w 0xa34118815b037e 0xfc21483fd0d2e 0x6bc17e83010696 0x17b42c687fb109a) (w 0xb441be85f10bce 0x314203852106be 0x1ddc1cd840b072a 0xfbc1fd80150cfa))) (q (q (w 0x54093800f0736 0x37c0a642098812 0xcfc1178326829b 0xa5c0a28131079a) (w 0x96438c814d0d62 0xfc0a78591009a 0xbf418282e905c6 0x1f443ce884d053a)) (q (w 0x17f42fa85f90b5e 0x14840d1835f0f36 0x24c104874d0a9a 0xb44214834b0142) (w 0x27c34b812707fa 0x543bb867d001e 0x2bc0208788809b 0x135415b4093807e)))) (q (q (q (w 0x15743068341002e 0x1da050c0af0922 0x10c417384d70abe 0x2cc0d780a10f12) (w 0x17e42ff82590e32 0x49c1fe808d0f36 0x1ddc007809f0d2e 0x82433e804d002a)) (q (w 0xe2c2fa404d802a 0x3c290835f0f36 0x541548209009a 0x2cc0498100809b) (w 0x54408e81168127 0x24c38c80d10d62 0xff4046820906be 0xb4404f8697024e))) (q (q (w 0x19f43bb804d018a 0x1fa057c015001e 0xb441be85e70f3e 0x3c290807f86be) (w 0x3c1fd8015018a 0x2bc02680150412 0x1ac40688718815f 0x2bc39781db0b06)) (q (w 0xaa2026c015009a 0x13602680150ae2 0xfea057c5830e31 0x23404f869701ba) (w 0x5400781270cfa 0x1a206ec0150eee 0xdec08bc2cb07ae 0x4762fa87d106fa))))) (q (q (q (q (w 0x1c6400a835f0516 0x1e040078521002a 0x9640938015009a 0x1d4a06ec00f01ba) (w 0x10a40a8888f06ae 0x4e20a2c0150f02 0x201426f82a7068e 0x152c24b84b706aa)) (q (w 0x5141f683f90273 0x101c3c084130d62 0x31400a8719002a 0x13400780dd04b2) (w 0x37600a8777024e 0x51644785050439 0x1ddc04f869707fa 0xf5c0a2414d802a))) (q (q (w 0x18340b7814d110a 0x5433e87190a42 0x53e1658068829b 0x45e442811706f9) (w 0x1a5c1fe814f0125 0x1c641af808d013e 0x17d43e88117002a 0x534290835f0f36)) (q (w 0x24e00a867d0eee 0x3fa08bc09f0d2d 0x12dc2aa814502d2 0x1e7c3cc8788829b) (w 0xdec26f85e7099a 0x1a5c2a5809f06aa 0xf5c1fe83ed07f2 0xd7c24b84b7029a)))) (q (q (q (w 0x24c06280150a42 0x96400a87770e32 0x1343c0800f01ba 0x77a026c015024e) (w 0x13439782b903fe 0x2212049c015024e 0x24c1eb83fd022e 0x1ac42c1871901a2)) (q (w 0x134397839b03b6 0x49c00785210eee 0x3da026c571002a 0x125c25b87bd0bd6) (w 0x5402682a88127 0x376007826f009b 0x5406e85830e5d 0x3dc12e871881ef))) (q (q (w 0x13600a800f009a 0x3de10784bf0c45 0x45e38783750ccd 0xd6c29e83c30ee1) (w 0x53e2a28558824f 0x54638980550ee1 0x1c4a0b4c3c30855 0x3a0d7c49b0966)) (q (w 0x126c09341ff84b2 0x48c0ff81168413 0x15c4007826f009a 0x1f443ce831c822f) (w 0xcd403b85f50a7e 0x1de21882d106be 0x1e7404a853f0639 0x16d401540958fa2))))))) (q (q (q (q (q (q (w 0x31c06584ed0c36 0x10c403b8165012a 0x14841af855b05a2 0x402015c2e70136) (w 0x25406285d5022a 0xd7c21882d100ee 0x12bc18d40c785ce 0x1f92065c5d50c36)) (q (w 0xf9c3934115878a 0x10c4168809482cb 0x59415d8072812b 0xd7c3cc85f5012a) (w 0x28c1ad81af0812 0x13f41244073801e 0x25405483370147 0xb9c00788150bea))) (q (q (w 0x5961ad827106be 0xb320d7c27b0565 0x10c416880950196 0x20c04340cb86be) (w 0xbb42fe85f507b6 0xa643d985b70306 0x13f402b865f01a2 0x17640658675066e)) (q (w 0x1484114835f0cba 0x19dc173812d001e 0x151c2e5405786b6 0x19cc02b88030572) (w 0x15e03981650cd2 0x5943ec83750e49 0x974007405780ae 0x1aaa041c05700e7)))) (q (q (q (w 0x1c42043c6a10576 0xdec1eb858309ba 0xb9c1cb85f50fa2 0x25404d852106be) (w 0xd7c17383970bea 0x59627e81ee8197 0x68c352802b010d 0x20c065841303b6)) (q (w 0x1f4a043c057001e 0x1c1438e84b30056 0x20c0d1852f010e 0x1c4a015c057001e) (w 0xac1ad87290b06 0x28c44c402b8106 0x96c041c6df00af 0xd7c40a85f5012a))) (q (q (w 0x314190408785ce 0x14841af807705a2 0x1b7408d889f05ce 0x7b40ef40778cc6) (w 0xf5c051c2b90566 0x28e1fe80a28197 0xac043825b00ed 0xac12d80d880ef)) (q (w 0x123c33b407780ee 0xf12043c5270a6e 0x3661c98373083e 0x176406c80a303cd) (w 0x199c29385390452 0x14840af855a8147 0x36444c867481b3 0x199c29380870146))))) (q (q (q (q (w 0x1c4a043c35f0cc6 0x28e29b881b0a4e 0x1174051848f0e25 0xd4403341ff80ee) (w 0x1e6404a85f480cf 0x924388422f86be 0x132a118c4fd0a4e 0x8bc1188537092a)) (q (w 0x8be0ff80770812 0x149c38788030d0d 0x21e4020423189fa 0x130402484130232) (w 0x129c32a85970d52 0xacc2d9829b0542 0x1b7406382b90ede 0x8bc11885bd0e1e))) (q (q (w 0x21c1af808d013e 0x1260ff802b00ee 0x1c3c06c821b0235 0x1dba08cc35f0da2) (w 0x1b7429b80d9092a 0x8bc08c80550a4e 0xd7c04381ff0092 0x1c9a024c0770056)) (q (w 0x1e642fa8095092a 0x1ca2043c40906be 0x1c9429b8087091e 0x19a438280550a4e) (w 0x182024c0770092 0x22642d4407789fa 0x36616882ae810f 0x1e7442685ff08d9)))) (q (q (q (w 0x147421885f50bf2 0x1bdc37c883b102a 0x466173835f0d9e 0x46608c848f0df5) (w 0x1de3328077010d 0x14dc44c85a90231 0x122c37d40878b7a 0x1c7c37c883b0d9e)) (q (w 0x13f42ac83d70492 0x1dc043c0870a46 0x1bb203bc0490056 0x12403b811980a2) (w 0x1de139804e8093 0x77a0ffc08504a5 0x3f615c850901fa 0xe4c1b982e505fd))) (q (q (w 0x77e02480f50056 0x8be024802b00ed 0xac13380610dd5 0x77c29384fd0092) (w 0xae015804f045e 0x12612788130249 0x1df4030c2d10599 0x3641688136824b)) (q (w 0x127c1af88990efa 0x183a09bc6fd0946 0x18439e822b07ca 0x148444c877d05a2) (w 0xac251849f06be 0x1592030c02b026e 0x190c1cc845f048a 0x227209bc5f50c36)))))) (q (q (q (q (q (w 0x5b404341df8a42 0x2341bd851d0efa 0x1f44281823503ae 0x77c37e855907ae) (w 0x129425185270e2a 0x1b8a043c4fd06be 0x14743be826702da 0x75c33c808d06f6)) (q (w 0x15641eb80870b3a 0x4dc3e881df0dfa 0x1284252835f0812 0x148c3c284fd0946) (w 0x582043c5270e2a 0x12941af81df0c36 0x16a209bc4a30942 0xf0c3ec8161888e))) (q (q (w 0x104c14c88168457 0x19e406681af0d5e 0x75c2ab81e30456 0x21c3b981370dfa) (w 0x148c29387850e2a 0x1284395806109fa 0x18f4015c02b094a 0x12143ec86e080c3)) (q (w 0x18401584770a46 0xdcc090877a810f 0x4de29184ff08ea 0x6be23a81210dbd) (w 0x11fc0d781210151 0xac23a8373026e 0x21e043806109fe 0x11dc39384750241)))) (q (q (q (w 0x1ca427f802b06e6 0xae03080870a46 0x1cea030c11105b9 0x21e21a84b70912) (w 0x96c054c45d0e31 0xac00a804d0dce 0x4842d487008243 0x10e40158015009a)) (q (w 0x22843de81d88243 0x4de15982b903da 0x4843c08373010d 0x48601580150f12) (w 0x1b9c04384850f01 0x48401583730fb2 0x16a20d7c02b0f12 0x1b9a0f6c7d9026e))) (q (q (w 0x9d4027422b8fb2 0xa8c04386de845f 0x5bc030844c810f 0x18621a821d096e) (w 0x121c24087d9010d 0x6bc090816f86e6 0x1b8c030877c8243 0x5423a84870902)) (q (w 0xdcc090878d0f0a 0x11742fb41218056 0x87611581af8452 0xf5c24542318056) (w 0x68c21c82d10c66 0x4dc3c0424588fe 0x6d43c04245848a 0x914373800f08ee))))) (q (q (q (q (w 0x1e3409082310e02 0x52118c02b0cfa 0x486090823108f6 0x48438080f50361) (w 0x97409042318056 0x1c0411886e7015e 0x18438940af8056 0x11d41b985830e22)) (q (w 0x121c043847b002a 0x9ac1b980150902 0x482043c121015e 0x1ef410640af84ce) (w 0x5cc25382b10243 0x2bc38c85a9107e 0x8ac01580870346 0x5bc00a40878056))) (q (q (w 0x13343224087810e 0x44412484e10a8a 0x113c125844d03ba 0x1c9c39484b7086a) (w 0x11d40d1848308fa 0x1c9c0308728815f 0x1b4c23a848108f6 0x1cbc00a8373015e)) (q (w 0x52030c02b010e 0x21c015872f0902 0x10d423d8728815f 0x121c369816d089e) (w 0x11d40578727096e 0xac043872f002a 0x3a407f402b80c2 0x15c401540618a0a)))) (q (q (q (w 0x2be25f81d8810f 0xc42074c5710edd 0x3fe1a584af05c2 0x762088c1510ced) (w 0x14142a381518e8a 0x8c6136802a82df 0x21c11882e50ded 0x924282873a848b)) (q (w 0x5a2125c495096e 0xbf41cb834b080e 0xb9c04a85d50bea 0x1b740e586e108ee) (w 0xb441378663010e 0x20c367802b06be 0x21c3bb4083848a 0x1c0411886e6812b))) (q (q (w 0x12241c340838106 0x15742a3824c82d3 0x100a118c3fd0ab2 0x14ac3a242458762) (w 0x4ae15f812a849b 0x60a0e8c48503a1 0x124406140d381a6 0x60e23b87368187)) (q (w 0xb7a01bc315006d 0xcbc29e844501f2 0x15541de85010712 0x9b604584fd07ea) (w 0x752108c4770421 0x2c401b41d585a2 0x9c6168888c806f 0x13bc2f381a707ed))))))))) (q (q (q (q (q (q (q (q (w 0xa2e28e82710b72 0x9c2146c0b10b39 0x19ca14dc35f0676 0x15c43b8429d8ae2) (w 0x20f428e84ee8547 0x9e401542a98e22 0x16e40d3829a855f 0xb4414541a786be)) (q (w 0x11d415182e701d2 0x92c015835f0966 0x102145c1cb06e6 0x1c4c2048485034e) (w 0xa2c3878711107a 0xd7c1b9824b0396 0x69c17384ee8083 0x19d408882d10a3a))) (q (q (w 0xd7c1b9824b0396 0xabc02a84b308ea 0xaa2088c041083e 0xdcc125821b034e) (w 0x1c4c173847506be 0x16f41e185230a7a 0xabc02081110cce 0x11d406c80e88083)) (q (w 0xd7c058828d0a6e 0x3661b9824b0056 0xa8c0bf829b01d1 0xac1b9824b0396) (w 0x5fc14d41118082 0x16f20d3c6770cea 0x4440e581a70e3e 0xdcc12582af0082)))) (q (q (q (w 0x2ba020c083009e 0x2be2ac855d0a8e 0x45c24f84a30249 0x49639e81168223) (w 0x45c0d3c4770145 0x804274428b8056 0x92c388428d8796 0xa2e1b9828b0966)) (q (w 0xa2e14584b30e29 0xd7c23a84990221 0x444131828a8223 0x4440d3428b8056) (w 0x92c07441a78056 0x69c01583730537 0xaa41e1857c8553 0xa2c01581111162))) (q (q (w 0x45c09187148553 0x1bea154c02b0552 0x15c410442af8396 0xac145829d08ee) (w 0x9c42f685a1024a 0xac1af82d10a3a 0x92c2b883d88413 0xa2c104802b06e6)) (q (w 0x964332429d8082 0x44423b81270577 0x107c154828b0056 0xdcc12586748553) (w 0x46c33c81170552 0x104088828b053a 0x824074428b8056 0x3a601583730156))))) (q (q (q (q (w 0x69c23b82630ced 0x17b42d081250056 0xd7c168851d04e2 0xc3c38841258056) (w 0x12cc08d835b024a 0x44414580ab01d2 0x1061b9802b0082 0x105c09740e9812a)) (q (w 0x4962b887768223 0x1c0433e826f0055 0x33c3c4412f8082 0x4e2067c47508ee) (w 0x223c1f683f90222 0x3a4067878100c2 0x37423a812f01be 0x1043c6802b0106))) (q (q (w 0x1c6412c802a80c3 0x186020870100c2 0x1fc2f380c5081d 0x1c6403fc35f04e2) (w 0x104c04187010a42 0x33e02080610d62 0x1c40618343062d 0x4743cc4071891a)) (q (w 0xd7c1c980710f12 0x20c38c84130a42 0x1ac412c80cf0f02 0x104380802b00c2) (w 0x1c628e807e80c3 0x189c35886390039 0x11dc03887890826 0x104015878d01ba)))) (q (q (q (w 0x1c641728061043e 0x3a200ec04101d2 0x743c085fb05ca 0x76020871900c2) (w 0x133401b81b705dd 0xfb4088854b06aa 0x1e24358817107f2 0xb4423b815701a2)) (q (w 0x11d42a681b50f02 0xde3c6802b01ba 0x3a413182e50cfa 0x1840158041003a) (w 0x10626881d8803b 0x1dbc3b8817f0049 0xd7c1b9824b0356 0x19cc36e870f019a))) (q (q (w 0xe4c1e287e5010e 0x2034041402586e6 0x242030c01d011a 0x11fc0ea80d305da) (w 0x3643b8876f0d22 0xd7c1b981cb0496 0xa543b980f5025a 0x21c36e870f0056)) (q (w 0x74012808300c2 0x13ac2304025812a 0x1c6192867480c3 0x672012c2e50049) (w 0x79a03fc17f08fe 0x20e015801d0ae2 0x3c2ee8477055d 0x7404d80250dfa)))))) (q (q (q (q (q (w 0x1534278828c810f 0x8c421c83fd06e6 0x3c23a80870bb2 0x20c012809b0dfa) (w 0xaec0354083803a 0x19e408b84750966 0x20c00e80250056 0x23423b80c680d7)) (q (w 0xac1b9829b003a 0x94035835b0546 0xdd4015811f0056 0x92035c02500d6) (w 0x11dc04e408387d2 0x15c43b981270ede 0x9403583730156 0x9424d80830056))) (q (q (w 0x19dc04b86948107 0x45c0668678810f 0x21c0388477050e 0x200c11b861102b6) (w 0x14dc25984fd0a06 0xac00e808d0236 0x20c1ad83730156 0x186a038c02500d6)) (q (w 0x84428e82d11022 0x45c25087850efa 0x2ac1ad807108ea 0x9403583730056) (w 0x10a2038c09500d7 0x1834050801709b6 0xff42ae80c30322 0x514010860c8107)))) (q (q (q (w 0x11dc3c0814d00d2 0x11d405980830f12 0xac1c983fb07fa 0x27c34b878d009a) (w 0x19f4046802500e2 0x1c04035801d0136 0x234302408380d6 0x21e0418071003a)) (q (w 0x55c38c80c50c4d 0x11dc3c482d1006e 0x1e043c6804d00e2 0x21c0148025036a) (w 0x760358083003a 0x9600e856f0055 0x762014c32905b9 0x121437c402b8c82))) (q (q (w 0x15142aa40378d9e 0x1ae1ff855c809b 0x1c61f683f90cd9 0x70400b81e302f5) (w 0x2400582c2802f 0xe3a041c2db05ae 0x142e1800b058e 0x33442d40878012)) (q (w 0xb1c16182bc8123 0xd5c00480050016 0xfd4216810d0372 0x1ec1ce4095877e) (w 0x21342e985f9027a 0x1d3c2b6821c80f7 0x27605c81a8812f 0x27433e82670151))))) (q (q (q (q (w 0x73c155409f8dce 0x1f6404f40a1839a 0x25c2b687010e9e 0x27e12d804e812f) (w 0x1961e0806510a9 0x27c03b845d0ccd 0x10cc34f406580ca 0x1bac0bf837101a2)) (q (w 0x25c1e087e5055e 0xc22054c4090df2 0x4c40408001021e 0xb542d285af01f6) (w 0x6042b184c7059e 0xdc426b87a30bfa 0x10c423c804b09a6 0x50c0e582af0c56))) (q (q (w 0x1bf404b80250192 0x1b5a000c4090dde 0x11e4326835100f6 0xabc15085b30c56) (w 0x1a7c13386eb0396 0x102405486650002 0x15c03286cf0df2 0x27c3ef4001812e)) (q (w 0x404b83c10fca 0x15c412e866880af 0x1dc2bd866880cb 0x4425800100ae) (w 0x5e00b85568003 0x12dc26e83810899 0x1ee1e088b080af 0x48c3ec80650fbd)))) (q (q (q (w 0x19604b800100f6 0x223c03485450105 0x19442540698126 0x15a000c0010fb2) (w 0x16a424a889909fe 0x25c2b8805102c2 0x52c19c40518002 0x22c40f7850300af)) (q (w 0x25c02880010936 0x1bdc11787768003 0xf3a028c2e50002 0x274339406582fe) (w 0x1442b7872504fe 0x20600086dd0eee 0x20402883f50c65 0x14604083f50fc2))) (q (q (w 0x1ddc40080818fb2 0xfd40a740938002 0x27625e8464812f 0x6e428384bd010d) (w 0x9dc13e86ec810f 0xefc05c80868153 0x2541b6408787ea 0x7d438240b38dda)) (q (w 0x154c27284fd04d6 0x191425e83570aaa 0x8040438669012e 0xfd405983230056) (w 0x4fc16f40878ade 0x1eb405c83910a1e 0xc22061c3f5077e 0xb3c013810f0216))))))) (q (q (q (q (q (q (w 0x10ec099813105aa 0x135c2d7879d0ac6 0x4ec2fe85f506e2 0x10c420984d30192) (w 0x9ac38240c785ce 0x62c0fd82a7019f 0x1074036834905f6 0x124439480c70d46)) (q (w 0x134427284e7095e 0xac34486690402 0x2cc1c283230186 0xc2c1fa83930902) (w 0x1c7439583550666 0x21c2b787270a26 0x25c04e854a80db 0x11c04780fa810f))) (q (q (w 0x4c0c286590b6a 0x4cc031802704c6 0xdc42fe85a50b5e 0x68c248878909a6) (w 0xa5c34b81490e9a 0x1b404340138192 0x9e02880930102 0x254031c26f0cf9)) (q (w 0x20403687010e5e 0x1ac2043c0510126 0xc2c203841d0026 0x18c433e872f06aa) (w 0x79410084d109ce 0xe1419180c30056 0x1b43c083f5010e 0xd54185808100a2)))) (q (q (q (w 0xfd40348093004e 0x1b72009c0510126 0x1bda013c00104c2 0x9e4339402b84ba) (w 0x48c36e853b00a3 0x96c37b40698e1e 0x1b603d815d0dba 0xaa040c2670db9)) (q (w 0x22c40f7850300ae 0x1b433980810936 0x40098725095a 0x4c03d80268057) (w 0x9c1318672804f 0x4c01580690002 0x6009826d0002 0x17fc1cf84330d4d))) (q (q (w 0x1d6c173806502fe 0x401287590db2 0x15b43af81cb1046 0x217401280010eae) (w 0x4e01280010eae 0x1a9c0be80d106e1 0x102407681db002e 0xd6c0f7875b09fa)) (q (w 0x1c2c24d82ad041e 0x15b43af80130246 0x401287590eae 0x94000875710ba) (w 0x1c8200bc2e50027 0x1f6439040278ade 0x94000856f0057 0x94000875f002e))))) (q (q (q (q (w 0x1960e5875a80af 0x1c2c33782630055 0x15c00b812306ea 0x4e01280010026) (w 0x15b43af80178496 0xae01280010eae 0x1b6413a81370de5 0x1d7c00080250026)) (q (w 0x1d7c01380250002 0x5a02bc0250002 0x15e02b80178002 0xd54038804d0cd9) (w 0x125c107813509d2 0xac0098025096e 0x94013800100ae 0x92c3af40278002))) (q (q (w 0x40128013004e 0xb9c02f82148003 0x7f2009c79f0ff6 0x1fcc0524027817e) (w 0x13626685ac8057 0x1d8402bc5690ead 0x11a401e819a80bf 0x104c140403d88d6)) (q (w 0x15a4011877680d3 0x1cbc115801d0f2a 0x7600e87950ad6 0x1d52036c3ed084d) (w 0x9f406740718002 0x1bcc01286f480f7 0x21e16880a48103 0x23e3a480250cd9)))) (q (q (q (w 0x14a41d2850b08e5 0x25609085a88127 0xb92036c41500d9 0x43f340978fb2) (w 0x5d44038860813b 0x175c141800c814b 0x361eb83df07c6 0x1d82059c56f0bb5)) (q (w 0x3d41da85690002 0x30e3f283c30eae 0x452063c2250419 0x33e0618393083e) (w 0x33e06780230ead 0x33e06781230db1 0x20ec36780370375 0x437a40378de6))) (q (q (w 0x34e2b687ee81a3 0x3661dc80e10835 0x37615985970571 0xdda06fc0010f29) (w 0x14743e8879d0662 0x114021801281c3 0x10e178804c8027 0x7340ee81e30059)) (q (w 0x11625c844c805b 0x1bb2026c37505c9 0x125408d40e98ad6 0x42e000870281db) (w 0x147423b802b06c1 0x12bc25b84f11076 0x17437a402b8e06 0x84c345405d8216)))))) (q (q (q (q (q (w 0xd2c0d2864d080a 0x147421881870e12 0x1bb437c883b006e 0x21342d082791132) (w 0x14942f385ed0ff6 0x11fc1b9810b0dea 0x20ea01bc05d0d9e 0xac01b863f0496)) (q (w 0xf841b98703055e 0x13d4379402b8d0a 0x42c37a85250056 0xac1d186648057) (w 0xae08586f50a4a 0x1aa01bc24b0e05 0xffc1c4849d088a 0x1c0c01b83b306d2))) (q (q (w 0xae015810b0dea 0x155c2a3820d0571 0x17543ce8087095e 0x1bb4427864d00ce) (w 0x1b3c0e586fb08fe 0x147441d870300ba 0x42c37a83b30de6 0xae2b8802b0df2)) (q (w 0x10c423f885f08c1 0x14940158538806f 0x35a015c10b0dea 0x1b42e3801102aa) (w 0xdcc44d80808023 0x17601586f70e06 0x1bdc02e826d0de5 0x1baa015c7030056)))) (q (q (q (w 0x15a4015405d88ba 0x1ae38080970dee 0x14d2040c0c70561 0x14a402140c7892a) (w 0x1ae03580e88087 0x14941d983690749 0x10e244804281af 0x26604c812b06ed)) (q (w 0x14b411380eb04a5 0x6605b801881d3 0xae015852f00d5 0xea40ac80850589) (w 0x64c380406b81ae 0x9ac02e40858056 0x1ac407405d8152 0x1ae1b483b301f2))) (q (q (w 0x2032044c0891019 0x22428882891166 0x22610f84350a56 0x2240cb85c903b1) (w 0x2a410f81fe8153 0x5cc11c40b78a56 0x35c0fa81d881af 0x224054846b016e)) (q (w 0x22610f84350a56 0x2a60ba801f03f9 0x5bc2ac82930899 0x10d4310852b096e) (w 0x3e62b387ee816f 0x2a405b410b8bbe 0x35a05bc21f086a 0x87c21a8173003e))))) (q (q (q (q (w 0x66417b861881af 0x43610f84350a56 0x3e62ef84b301f1 0x2a405b8089021a) (w 0x22054c21f086a 0x14441b58083008a 0xbe401d82570512 0xd940ec821f08ce)) (q (w 0x14ac0548435049a 0x5d4085403b899a 0x218416140458332 0x12cc022408388a2) (w 0x11bc0cc8083096e 0x2a421a80890076 0x20c378844d0a56 0x10d401d846f0332))) (q (q (w 0xee29580a90112 0x66416281750105 0x22421a846b08d2 0xee01d852b0152) (w 0x5d40b9816f01f1 0xda428880890106 0x14ac21a821f0076 0x14ac17a8492808b)) (q (w 0xb6426680048107 0x12dc07c40a98586 0x2a4228844d02ea 0x65c06b81d90a92) (w 0x87c295846f08d2 0xec04180450112 0x15240a840a9886a 0x5d422882d9000a)))) (q (q (q (w 0x87c29580d7058a 0x10d404180450112 0x122401d80a905e2 0x1162e484a68077) (w 0x20e33780250ce1 0xde2044c1730955 0x2fc05240998132 0x2a628e83b6814b)) (q (w 0x21a05bc5270415 0x14740c340878a3a 0x38616880e081af 0x52009c04b0025) (w 0x7ac01e40158a62 0xd2201ec4e308d6 0x943ac404b86aa 0x5439140f98eca))) (q (q (w 0x114a085c72f0e42 0xa401e410d896e 0x10d4294817502da 0xa624480e302d2) (w 0x109201ec495110d 0x543b640e38832 0x43e1df83b90ec2 0xcd2088c3bd1161)) (q (w 0x1ba208ac35f0f8a 0x974381411786ea 0x19fc23b87830156 0x72c38d878b00e6) (w 0x1d8408b867f0246 0x4443b686e90f22 0x1ce011889b0dd2 0x1aca055c5330e35)))))))) (q (q (q (q (q (q (q (w 0x543ca41118532 0x1de208ec073022f 0x15b43ca411f8ada 0xd4a095c779024f) (w 0x148c31e412d823a 0x45c37484790f16 0x4c623f878a825f 0x45c09784b10f05)) (q (w 0x1c0a097c6e90262 0x72c08b4131813e 0xf8400d41338f16 0x99c374401b87ae) (w 0x1de400d81d4826b 0x4d433f86e9023a 0x6e09987830262 0x4de04680b10af1))) (q (q (w 0xfc18185990a35 0x4b4398803f8202 0x17fc23084eb026e 0x1e642e985e70bf2) (w 0x31407982e7027a 0x4bc08e877906be 0x1ba4099817f047a 0x3ce09881350cfe)) (q (w 0x91a01fc03f0221 0x125444c80d502ea 0x8fc01f88750d66 0xd7c1b982e700fe) (w 0x19fc374817f025e 0x6c0988117026a 0x3cc3cd85f9109a 0x1cc408e87790266)))) (q (q (q (w 0xb9c03081368037 0x5fc097835f0036 0x4c409a867f0dd2 0x17e42ff85f50fa2) (w 0x1de409980f30f36 0x4743bc8571023a 0x6e08e87790812 0x1cc400d845d0e35)) (q (w 0x1f64398401b825a 0x4743bc801b0ae2 0xfe0ae87948037 0x18600d81630ec1) (w 0x6600c850f10dd 0xfc030810f023d 0x177a01fc01b0ec2 0x1db2030c0e501b6))) (q (q (w 0x42400c8061007e 0x1de41df80b90206 0x640ae81268033 0x4241b382a48033) (w 0x643b0801b0eda 0xfc1dc811e807f 0x643b0801b0eda 0x1fe43b8794807f)) (q (w 0x1d8400d876d007e 0xeec095403f8032 0x18415281070772 0x1db401f80b5014e) (w 0xfe00c87610036 0xfc2b682e50ef1 0x18610f880a807f 0x6c3b6803f00fd))))) (q (q (q (q (w 0xf1200cc0190ec2 0x68c1b980f505ca 0x1dac3f2870c807f 0x1da03fc27f04ce) (w 0xfc03f40d58346 0x3441dc8010807f 0xc40d04011810a 0xac02e870080ff)) (q (w 0x1994008807880bb 0x46015870100ba 0x1c32015c20f0129 0x4202ec45d04be) (w 0x1db402e807983da 0x1762b785670e46 0x2161f683f90e91 0x1ce201fc03f0ea9))) (q (q (w 0x12241b240958fd6 0x15a400d40d1886a 0x6c3b040db804a 0x149406340f38eda) (w 0x4062b48762818f 0x19fa024c0810091 0xf8c34640818032 0x15b41ee410387be)) (q (w 0x446000805c821f 0x1d9208bc0010ec5 0xf540f0411d8002 0x49e0398778823f) (w 0x4ae34680250d1d 0x1de2096c29f0991 0x15ac093412f8002 0x1972099c0010263)))) (q (q (q (w 0x354334413581aa 0x33e0678754826f 0x4e611180ad0471 0x175209dc89b0ce5) (w 0x1b6a09ec06701c2 0x4cc3b1413f84ce 0x15c409341338e4a 0x51616087308287)) (q (w 0x52601288950035 0x420a5c6390021 0xfe43f840bd817a 0x2c60588010829b) (w 0x420a7c2230021 0x59c0084151908e 0x566119801082af 0x420aec2370021))) (q (q (w 0x8d4008416384aa 0x2e605c801082cf 0x420b7c23b0021 0x2b400840a7814e) (w 0x2d605a8010815b 0x4205fc0bf0021 0x87c008416b82d6 0x5ee110801082e3)) (q (w 0x420b6c16d0021 0x5d4008417382e6 0x5de114817682eb 0x420bfc80d0021) (w 0x20740084181907e 0x61e4458010830b 0x420c9c4f30021 0x22a400841978522)))))) (q (q (q (q (q (w 0x66e0d480108333 0x420cec3630021 0x75c00841a1842e 0x69e18f8010834b) (w 0x420d4c7e90021 0x58400841ab848e 0x296052801082c3 0x42006c00d0021)) (q (w 0x9c0084045808a 0x2260448010804f 0x4201dc03b0021 0x18400840298052) (w 0x6600c801080c3 0x42040c0810021 0x25400841398272 0xae0158010812b))) (q (q (w 0x1daa008c0d10021 0x1943af40d180ba 0x7600e876a80cb 0xf5c04387f306c1) (w 0x6d62ab8559095e 0x6de03280250ecd 0x1c63af887700e1 0xcb428481bd02b9)) (q (w 0x4363f08249021a 0x1194122881f07a5 0x6e012801a8373 0x10b2012c08d02b9) (w 0x1daa0ddc5c70822 0x15c43b1404d809a 0x1c8c0e6c04d037b 0x75e2d085cc83ab)))) (q (q (q (w 0x1e20eac7d903a9 0x7560ea86db04b6 0x38403e815b0049 0x5ec06e40258fa2) (w 0x11740ea870c81bb 0x1343b185690eda 0x174070c1cd0e46 0x7560a78166839b)) (q (w 0x1daa09fc13f0e19 0x78608881dd8002 0x4440f2c00101c1 0x43c3f3877683cf) (w 0x45e08b810e83d7 0x114a0f6c56b0035 0xad413d84c102e6 0x28415841738242))) (q (q (w 0x7d644d87808143 0xd62a581cb0069 0x1daa054c0a90ef9 0xb720fdc00104da) (w 0x5ce086817302ea 0x4aa0bac7d9009d 0x6dc23b8803036a 0x1d540b281cb0a5e)) (q (w 0x20a095c26d0002 0x9b407c812b06ea 0x99c04140f983c2 0x3e607c804f03f6) (w 0x13607c80010099 0x75c2f640f98222 0x147403e82d108ee 0x21e23b808680fb))))) (q (q (q (q (w 0x1c32088c8590e15 0x602095c70b002a 0xfaa0b2c17f10fa 0x14bc02684b7092a) (w 0x14bc24a804c83af 0x136297804c83c3 0xb43ff87bd0081 0x137404281d706aa)) (q (w 0xb60e581e1009a 0x48c027826d007d 0x384338802d0e1a 0x1060de802d8a5e) (w 0x13f425381ef027d 0x38433885590562 0x2bc10283230a5e 0x59a026c0410e46))) (q (q (w 0x140c1e2838304ba 0x48c0f788b10e1a 0x14bc0708671005a 0x1dc3384085809a) (w 0x4fa03bc52f01c2 0x5841e2838302fe 0xb4020872300ee 0x13429780e10ce2)) (q (w 0x2d40b7402d810a 0x21dc13487768083 0x1c3c020816b009e 0x10605a810501ce) (w 0x102026c1c7009d 0x2d40cd4041830e 0x1041dd8777021e 0x61c0844041839a)))) (q (q (q (w 0x73405a80410772 0x1de2b380188083 0x1824042c0a703a9 0x13a020c041012e) (w 0x21dc3bb87d904d2 0x4160b6804e81cf 0x1140a0887b0301 0xc073870f02e2)) (q (w 0xe0e680410566 0x394083805305c9 0x73402080030772 0x1060a7815c8007) (w 0x1e400c40a7814e 0xe00180e58ad2 0x39e24282d10279 0x3760b780dd02cd))) (q (q (w 0x761c980150039 0x1d5a083c5690031 0x37405c809701ca 0x1464081858081cb) (w 0x10cc35441038036 0x179c3cf87990826 0x23408186910292 0xd7c06e80b90162)) (q (w 0x25c072801b0a32 0x13a072c00305ce 0x74001405380a6 0xc0008076803b) (w 0x37405c801d00ca 0x10cc356401d81ca 0x1e7c02a871300d2 0x146404681490bce))))))) (q (q (q (w 0x2e40db80190eb6 0x72c34a852f0726 0x39406e80b1003a 0x6dc08340558006) (w 0x37429783930172 0x39402a87710006 0x13a001c01d0396 0x1e7410d837503a2)) (q (w 0xd7c20987990bea 0x1a8200ec1cb0e26 0x46c001801d0866 0x15a425683c30fca) (w 0x116c22c83ac803b 0x16240ef85ff0c8e 0xa6443a85f50bf2 0x8641af80690826))) (w 0x5585ce 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,12953264180),(2,119860593524869),(4,119860593524871),(5,119860593524883),(6,4361203381411245748106015319760948),(7,6235476935654773530676),(8,127008962355252),(9,8376892688969767052951997208797193),(10,8120885333),(11,16980582487),(12,138548733771828),(13,8322211925),(14,75262753403342586315972662),(15,8560320698774942154901),(17,1843241),(18,126037084204145224821940276),(19,1031441424602669108),(20,589330793846625478553500041268),(21,139101174374452),(22,139104932773974),(26,981897982155620454),(27,31133566412668950641164313),(28,118758464233607),(29,127008962437172),(30,136904567431383),(31,963886874261528601),(32,90169886793780),(33,127008962699471),(34,1031430430359216180),(36,9076834018295018873000),(37,8781663611061588770958),(38,1044931881580167208),(39,1376296),(40,1008889885857685545),(41,84121834545192),(42,36876037919385274513006623),(43,123159530414164),(45,136352328237097),(46,14362288214),(47,138553499222100),(48,968374536339898420),(49,1116976278525190197),(50,116556286443604),(51,12101532540045590077457),(53,1121518367771648213),(54,1139534415481471191),(56,1139527264225919060),(57,138555177050236),(58,138555109081153),(60,16980123700),(61,105565331071001),(62,3800484193329771479060),(63,1035927981531652233),(64,138546787024920),(65,1139528367697231896),(66,10268860468),(67,1603340847884836949),(68,9335083949869669654580),(69,136905708282069),(71,9335034403677772824780),(72,819741999438700567),(73,71939609662750368669941926),(74,9298118361792853803060),(75,1843393),(76,56494542842844044950830547780260536326),(78,136347495702615),(79,11274739765),(80,869294795453210782),(81,136904767750198),(82,1044961021926613044),(83,90170222338100),(84,1603406818850963541),(85,1135044010663968822),(86,117107988783156),(87,16980345006),(89,864771401797632121),(90,84122639835188),(91,9187347844052699832470),(93,1107986125592780823),(94,117108525670452),(95,117107988668468),(97,1121512867729973332),(99,136904567357655),(101,16980123741),(103,1121513969188003924),(104,16644751446),(105,1116972980930379873),(106,3557105689),(107,13134550210374361849892),(108,1013428126947205273),(109,6510272597),(111,136347764326487),(112,117658012811350),(113,1013430876934693071),(115,30528956027997584028368913),(116,118209782268051),(118,136904567431321),(121,138552828133500),(123,1139541010806137001),(124,1139536065151549495),(126,9335183040058198859959),(127,586846752337671730751123243076),(128,123159664631894),(130,125905154768936),(133,1117010369560707136),(134,1139536614034538548),(136,7822239228153448603702),(137,9076843046387410395302),(138,35062649189963331623108628),(139,123159664599136),(140,1139547607807819828),(141,136904768757913),(142,139103523487844),(143,138555311251642),(144,139103590424753),(146,136354475212865),(147,138555176222816),(148,9150553435095270719608),(149,963886880704634934),(150,1040437629077045423),(151,123153624596567),(152,138555175993409),(153,1121519466880434272),(154,702645108310614044),(155,864774695634247721),(156,117108995416116),(157,1121514514916573208),(161,138555176222785),(162,138553499058240),(165,11946467380),(166,16980385997),(168,12282011700),(169,123709958062225),(170,123709823844557),(171,95119098552372),(172,11946721332),(177,1107989974219931700),(178,1026926830194851892),(179,11946590260),(180,129757876101284),(181,92919806599220),(183,11007066164),(184,12282388532),(185,76473007654286338416697396),(186,1581096),(187,774711505958502453),(189,12550823988),(191,12282134580),(192,12282265652),(193,886464203846024866999950450725),(194,100616321007668),(201,9150409302313867870260),(202,13245311747856249012274),(203,1107986125392363572),(204,15235055668),(206,126034354072506568653963316),(208,9335065929424986906676),(210,16577232948),(211,9335183005420361007156),(212,10537295924),(213,9113736533434378256436),(214,9187523506980572004504),(215,136352394289193),(216,136349642825769),(217,136352327770232),(218,626473221579515027046623584281),(220,139103322169557),(221,76473708689114533082038392),(226,3800484193329906098198),(228,9150337241971252297848),(229,2040039),(230,14362550358),(236,12483674284),(237,12953395359),(238,139104865665144),(242,139102583464056),(243,16980295833),(244,9076694401208206639236),(245,16913465568),(246,5839167553),(247,16712122537),(250,1026944424527986788),(252,9076770979996407218326),(257,12953534609),(278,1035927981732978822),(292,16980590821),(293,139104932896980),(310,139104932864213),(322,107598382910851808959569961),(327,12101519022650443505689),(347,1071984270166769830),(352,15033958525),(353,108311694327940),(354,109411205955716),(355,116008275722372),(356,124804368744580),(361,105565330513945),(370,1843368),(377,8191327264457945718919),(387,123157517148214),(390,112709740839044),(393,113809252466820),(396,120406322233476),(401,16980345005),(405,9298230997419579277484),(410,1540287703248683030),(412,139104932921564),(432,12544240884268098887705),(438,864774699459543093),(440,3800484194429417340950),(442,136904298537113),(447,136904768684247),(454,83572547723273),(467,16712007895),(474,1121515609998917656),(483,138552827191382),(487,1612345298226176038),(488,16913006713),(489,1139534415213011140),(504,16980336797),(505,136904298897591),(512,16980222109),(520,9335169517714511872120),(537,1581215),(539,15436906723),(548,9335047902374241239068),(558,1581239),(568,9224480048822248685746),(590,136904768676053),(595,106115691372716),(598,123158255108150),(601,16712007863),(609,12101519014403300991001),(619,272378244514564324466885181462),(665,16711983287),(669,136903493345433),(676,9076816018191838306482),(677,1117012568181407864),(709,16711868629),(716,12953313425),(720,3481957),(725,136351723749440),(729,12953510033),(732,3800484189481279455252),(733,139104999653550),(736,80273342496875),(738,124825649627337670324174870),(739,123709555400911),(742,107598678058758090038738980),(744,1026900988382969956),(747,954843394345042004),(749,864771401797632064),(751,1134987379439861884),(752,16711876823),(753,963850593599782998),(756,819735405523927094),(761,1035908187637710950),(767,3481959),(768,684627416702812184),(772,1008886589873487968),(776,6715317487940734992405),(802,981897982156210240),(805,1032478869281591418403330236437),(833,16711983320),(933,106115154444463),(935,16644571233),(974,3416421),(990,16980418747),(1008,16980418780),(1010,16711876791),(1011,138555109081185),(1015,1116972980930379896),(1019,9297843613625530097688),(1020,16980344941),(1021,3383655),(1024,123158188204128),(1033,12953444519),(1035,36876296205328605363290134),(1045,1026926273861558336),(1047,138553766740065),(1058,2924873),(1062,3481929),(1063,1581201),(1067,1914087020935282696),(1073,138550679707702),(1074,138552692973652),(1076,8523260544995784310824),(1080,136904768675993),(1083,16711868569),(1091,136904768757975),(1095,139105000005852),(1096,1139538264443338916),(1100,16712122597),(1101,16711950551),(1106,8302007728900203028615),(1111,102767107247278954608328724),(1112,16711876777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dc402a81db0d51 0xc00e81cb06ea 0x7404f854101b6 0x57c073401d8006) (w 0x1a643b80e080ab 0x1a200ec52f003a 0x7600e852f0036 0x14ec38d88b1013d)) (q (w 0x21dc00180f30782 0x14bc43b81e480d3 0xdd402b406980d2 0xc04f801d00d2) (w 0x7600e80c30e16 0x1c3a02bc56900d1 0xc172806984b6 0x22c402787e500ae))) (q (q (w 0x13a00ec01d0782 0x4b402440578386 0xc8c05780f7094e 0x1de2b686088093) (w 0x178a04fc0030165 0x25c03b40b18002 0x152c2c580b080ef 0xc3418c831300ee)) (q (w 0x15dc3f740778bbe 0x2e600085de8163 0xf4c304858b0161 0x177c16180770bb6) (w 0x2ca03bc0b90bc6 0x15b4058c609012e 0x30e0f7804e8173 0x21dc30080db81aa)))) (q (q (q (w 0x23c05c854b0a4a 0xc342ef831900ee 0x5942f440dd8626 0x180413c82670bb6) (w 0x14940f7804f10ee 0xc3418c8077011e 0x3962ef80dd0626 0x272079c0010059)) (q (w 0xb0c006409d8ada 0x3de2b380dc801b 0x714043854f0c95 0x60c027800f0862) (w 0x2a42fc85ff109a 0x1e742e681150872 0x11dc1af83350bea 0x3e168801b0a32))) (q (q (w 0x13a054c49b009d 0x55c0274103840e 0x426107804e820f 0x13a087c499009d) (w 0x12440274115892e 0x4b6100804e8247 0x13a02cc059009d 0x624027413d82d6)) (q (w 0x5060c5804e827f 0x13a0a4c18d009d 0x63c027414f8322 0x5760e0804e82af) (w 0x67a027c1bf009d 0x68c0bc415f8346 0x5960d1817682c3 0x34a0b5c4770369))))) (q (q (q (q (w 0x3943f780b101ca 0x1d2c0b980f08163 0xf240ec84fd0756 0x25c09087bd0492) (w 0x23c16382c50006 0xc3403b83130632 0x12dc22684950112 0x3742ef82c90586)) (q (w 0x113424a87ef0166 0x177c16482c3096e 0x1140b140778162 0x125405c87ee8113) (w 0x2c62b48076811f 0x1fba059c10508a1 0x23e04780b9074e 0x27a059c1150165))) (q (q (w 0x2a408d409f81ee 0x176c2b5807681a7 0x27e04f87ef003a 0x182206ec2670bd1) (w 0x9bc2ed40e58162 0x35404f860102ea 0xda078c09f0c02 0x1744168800f0176)) (q (w 0x17a40b885271132 0x27c30080f104ce 0xde0e585f305ce 0x17442f480cd001d) (w 0xdc05480b30966 0x27c30082c90586 0xde0e585f301e2 0x138419581e302b9)))) (q (q (q (w 0x14f2059c4c502fa 0xef413380bb8152 0x27c30080b10c12 0x392058c0370bae) (w 0x2c42f485270116 0xde3f780370bae 0x178c045c5250185 0x178a058c7ef006e)) (q (w 0x602047c037011e 0x17b42d080d702b6 0xd341a782eb0132 0x942ea828f0986) (w 0x17042eb851905a2 0x17cc2e8843108f2 0x1dc00681710396 0x18042f1889b0c12))) (q (q (w 0x2c401b80f1013e 0x1fbc2c587ef011e 0x2c406e80370bc6 0x3605c809f0c02) (w 0x21c2012c2ad0e9d 0x4f40b74037821e 0xcc0fc4077816a 0x7c40af402f805e)) (q (w 0x89c07580e904a2 0xe4c00e81328067 0x1341168056811f 0x97c00187248133) (w 0x4140c2409f84ca 0x1ddc1c981168163 0x56c0ac408f811e 0x2e613584ac816b)))))) (q (q (q (q (q (w 0x19cc22e809f0e1d 0x13a04fc8010172 0x16ec0a08383005e 0x14240bd800d0ab2) (w 0x6940b78159017e 0x44a017c1090272 0x27a027c1230292 0x2c006409f8ada)) (q (w 0xfb4002c0050012 0x3fc273400987f2 0x4b415b842f09c2 0x48c0a484cf009e) (w 0x24c0f9806e8017 0xee40a982f301b2 0x12e20c82f10096 0x1912037c0970e41))) (q (q (w 0x1b4049c5c702aa 0x402e83b9012e 0x191205cc09f0ade 0x27c2148415029a) (w 0x2fe2b7800100ba 0x12bc2ea879d010d 0x15140238555060a 0xd5c1ac86450ca2)) (q (w 0x15bc03780bf0696 0xd2205fc47b013e 0x65c12783a103ee 0x1ec09f852d02e2) (w 0xd5407184d10046 0x1c9c41580bf0832 0x19a413b80af0fc2 0x1bc000805d0e52)))) (q (q (q (w 0x25c05c809f0ade 0x664448407b813e 0x171a05cc115020a 0x17403d80090772) (w 0x173205fc09f0002 0x17b428485a1016a 0x1c9c415836102d6 0x19a413b80230172)) (q (w 0x1ca4224847b017e 0x15bc0378515083e 0x25c04f807b07ae 0x15bc049407b813e) (w 0x402e83b900da 0x840b24093813e 0x15bc049836c8043 0x12dc01d80288127))) (q (q (w 0x1204011800a8053 0x133c01487271056 0x1bc28a8093015e 0x1ec294809f0ade) (w 0x27c04b800100ba 0x15bc04b836c8017 0x2c00484cd0096 0x27c000805d00f6)) (q (w 0x48c43482b68053 0xee334802304d6 0x8c015812309cd 0xbc402580290076) (w 0x2c0048355099a 0x15bc000805d00f6 0x402e81b9013e 0x1c6a004c3d1013e))))) (q (q (q (q (w 0x35433f400b84ce 0x8c0ba80088053 0x41c0c04009813e 0x55c07780608057) (w 0x19cc04787628077 0x1760bd85488097 0x18639380030ce9 0xdfa037c0d50c91)) (q (w 0x43c29b407b8152 0x2244010844c811f 0x1272010c88f0a0a 0x12dc0104093892a) (w 0xeec0634021892a 0x2d629280da812f 0xeec3f2806900f5 0x15c444d80b50ce6))) (q (q (w 0x72c003803280d3 0xd5c0dd40078a4a 0xce03680e30a96 0x1d2031c06900c5) (w 0x1ddc03183b90066 0x18e03483d70ae2 0x1c42019c3b90065 0x19ca03dc67504ba)) (q (w 0xa41ef80b581aa 0x149409b80c2817f 0x35e12d870a818f 0xb4414288450609) (w 0x35c037807b06a2 0x11d41018049071a 0x142419e834509ce 0xfc42ac84af000a)))) (q (q (q (w 0xecc292855d0802 0x84057820503a6 0xf8409a40218646 0x12413983b48093) (w 0x2d41eb83930042 0x149403180c70186 0xecc43240218bc2 0x1241ef80288093)) (q (w 0x30c2f08021016a 0x3f42ac40218a4a 0x35412d86668053 0x18c06380c30052) (w 0x17a014c3d70a4a 0x1ac01480c3017e 0x8629283d70042 0xa63c583df0eb5))) (q (q (w 0x1cba024c7f70cdd 0x1f9c01080630196 0x1cba010c0210eee 0x6c4031805f82ea) (w 0xae408184a680d7 0x8444d806a80f7 0x1cbc0d781748043 0x8443b806300d7)) (q (w 0x9bc0d8805e8043 0x15c403540638cfa 0xcc2e38410815f 0x1ac03a80630772) (w 0x2292019c0af0eee 0x1ec15940638772 0x1d62c5803280d7 0x13203dc08b0065))))))) (q (q (q (q (q (q (w 0x1ea03fc15d00fe 0x9cc33a40b584b6 0x1542d9806e817f 0x2fc06a866f0cce) (w 0x125405a807500ab 0x1be019807b0042 0x127412d889900a9 0x1ec292802100de)) (q (w 0x35409d40218066 0x8603d80330042 0x86010813700f5 0x21dc01080690065) (w 0x37c3b540218066 0x8c02f856b0042 0xf1a019c0af0eee 0x1560198021005a))) (q (q (w 0x1a633f801d0e61 0x76337801d0e41 0x107c01080f3024d 0x384338406f8066) (w 0xb6016876c80eb 0x14f203dc0f30e61 0xfcc38640af821e 0x2fe067870a816b)) (q (w 0x2d2063c3bd0201 0x1d5402a876304ba 0x1c8a02ac0330042 0x15ac01080b582ea) (w 0x32e0198021005a 0x1541b98021007d 0x3cc38d403f8196 0x1ea02ac0330042)))) (q (q (q (w 0x1ee010803302ea 0x2a4259825d060d 0x1c2a03dc07b0066 0x2ec1de80cf04ba) (w 0x1ee03d80330042 0x215a065c17505a5 0x179c2f682e70026 0x20ac457843108ee)) (q (w 0x8f4293808f0e4e 0x5d438e87290196 0x26c1af80330396 0x152009c03f00f6) (w 0x15d4009403f84ba 0xfe12e870f007e 0xfa009c56b0025 0x2a4259801300de))) (q (q (w 0x1c2a009c2730066 0x1c3c00d812704da 0x15a40798068807f 0x15c401080130066) (w 0x12c1de80ba80ab 0x8c01980210026 0x8400980550096 0x19bc038813080d3)) (q (w 0xcc02a8069003a 0x5d4334401d8026 0x8402a804b01a6 0x740f680130066) (w 0x8c010801300ea 0x8400980550096 0x21dc3a740138012 0x6843bb80130006))))) (q (q (q (q (w 0x64004801310ee 0x79c00c401d8026 0x17200cc013003a 0x104006401d8026) (w 0x5740268031012a 0x41408a8109014a 0x2b400640218026 0x5c401d80b1004e)) (q (w 0x4c01740338026 0x1cc2017c013020a 0x1cba010c1430042 0x1e541318267005e) (w 0xbe00480190cfa 0x9e409480890e5d 0x14b40b88033004e 0x4c00480190cfa))) (q (q (w 0x9c0178718804f 0x243ca81dd0012 0x2aa010c021004f 0x6433f802104ce) (w 0x162c0794019804e 0x15ac00cc0270032 0x9e2b480188043 0x1cba017c0090cf9)) (q (w 0xba019c0210012 0xce00980330006 0x572020c0130271 0x424052804d0392) (w 0x4c0828041022a 0x9ac13382630e5e 0xc400640338066 0x424026815d014a)))) (q (q (q (w 0x4c0828041022a 0x1c6401085aa8063 0x2bc019c0330012 0x13604980328083) (w 0x125402680c70a79 0x1c9200cc0330032 0xcc0188041077a 0x1061de86828063)) (q (w 0xc413380330096 0x8400c80270726 0x9c020870e8033 0xca00cc0330032) (w 0x26200cc0190a66 0x1cba010c00d00b2 0x94004867d0006 0x4c05c40258026))) (q (q (w 0x5bc0cc801e804f 0x4c08a81050032 0x4341338104803f 0x943f380130032) (w 0x1d82012c0090e32 0xb2018c0190496 0x1254018801b074e 0x6b2012c569004a)) (q (w 0xb2018c5370a4a 0x3b433740338036 0x243af40418032 0x6401287570082) (w 0x13600981588083 0x2f202ac01302cd 0x4c0b840598026 0x1a6009817e80bb)))))) (q (q (q (q (q (w 0x64a037c01302a1 0x4c0ce40718026 0x226009816280f7 0x52a049c0130301) (w 0x4c08c40958026 0x26e00981a68133 0x6a2052c0130355 0x4c02240ab8026)) (q (w 0x2060098080808b 0x4203cc01300f1 0x4c08240118026 0xe0098002815b) (w 0x29a042c0130109 0x4c03b40a78026 0xae009802a80ef 0x18201dc0130075))) (q (q (w 0x9c04040138026 0x1860048776804f 0x6c0e6887700b5 0x6e01380030082) (w 0x19cc041803d005d 0x20401280190036 0x12c01b80608037 0x15c1dc8038804f)) (q (w 0x2b4053802100a6 0x842b5810a8043 0x64001802701a6 0x8608a8457004a) (w 0x943398887005d 0x9e00d8021022a 0x19f401bc0a5011d 0x840138671002a)))) (q (q (q (w 0x10400c80ad022a 0x25c3bb40158036 0x86012804b0012 0x21dc00180090365) (w 0xe62b5801a804f 0x9c01c80ed0215 0x6c00c80030042 0x6c01186728037)) (q (w 0xba00ac025002a 0x5400d86770396 0x1ddc24a8030802b 0x3d401280190012) (w 0x7401a401b802a 0x13c0b481d90972 0x10d400880430a52 0x52008c0ad0f12))) (q (q (w 0x6401b401d84c6 0x1fa010c115015a 0x42422b815d1026 0x454004872f0022) (w 0x6c01e801d015a 0x82008c01504ce 0x6e00c810b04ce 0x6c013c26702e9)) (q (w 0x4600a801d0022 0x5639481cb0215 0x1c6200dc08d00a9 0x44387803d0012) (w 0x8c010401d804a 0x6400e812b0e32 0x4601280110e1e 0x49200ec1270f29))))) (q (q (q (q (w 0x14cc00f80230012 0x3bc038401f8022 0x1dac022852d0112 0x7c00880090e5e) (w 0xe4c22e810a8043 0x7c00880190042 0x202008c0110a66 0x1d3c03040198ad2)) (q (w 0x8602c8054803f 0x7e00f807903d5 0x56c02640258116 0xbe0b5807d0a12) (w 0x94016c1010059 0x15ac0404025803e 0xd62c5801e8063 0x51201bc877003d))) (q (q (w 0xe600f85710132 0x21c1eb87f90091 0x19c2ea879d00f6 0x213c23c82d10c92) (w 0x72c33786750cee 0x219201ec0110006 0x44417404180f2 0x144408f83ae8087)) (q (w 0x3bc2dc81cf06ba 0x7a40ad8161011a 0x1bc0498069001a 0x10dc021886300ba) (w 0x10405585250396 0x39a020c0790022 0x24c32b802902b6 0x1d6c389884f00f2)))) (q (q (q (w 0xf413380410ef6 0x202014c0110396 0xf601c856900f2 0x1c034806f0181) (w 0xa4001870b000f 0x99c00f80350072 0x218a020c025007a 0xf4012826708ba)) (q (w 0xc00340438072 0x1c44088802e800f 0x10c00386110d0e 0xe401480030082) (w 0xf4133801f006a 0x1c4a017c011004a 0xf4133802f000e 0x72c01a80390052))) (q (q (w 0x142003c025003e 0x1c3928025006e 0xc13386728053 0x940038029095a) (w 0x274003c01f005a 0x5e00b8018804b 0x6619c838300a9 0x2a4014c0b309ad)) (q (w 0x10c423b83710212 0x1e0c3c5800b05ce 0x8f40e5839301e6 0x5c2048011019a) (w 0xb601c8025000e 0x10c423b802906e1 0xb2014c01105ce 0x6438d402d8ad2)))))))) (q (q (q (q (q (w 0x2ec05485030a4e 0x117400540198186 0x5c00c839301e6 0x941c98033017e) (w 0x15a401680070072 0x4408e87828017 0x2c0978006802f 0xf3a012c2c10033)) (q (w 0xb9c3fd85c50166 0x3ea016c01108ee 0x11c016859f0036 0x1aa42cc8655028e) (w 0xa401084130d22 0x30c08480a90a06 0xe4c02580cd04ce 0x1dc400380190a9a))) (q (q (w 0x7c005876f0396 0x1aa200cc011004a 0x12c06280c9016e 0x12b200dc05d0726) (w 0x6600580250032 0x1ddc0e5800f0ee1 0xe4c02580cd013e 0x2c00c87570ede)) (q (w 0x3a00fc011000e 0x72c3b880250036 0x7c38780090eee 0x643ab876f000e) (w 0x7d2003c0110016 0x4400387650012 0x2c1c980168017 0x442b580128017)))) (q (q (q (w 0x5e2b5800a8027 0x1c9c22e80270e21 0x440058013002e 0x14031800c8017) (w 0x1b40a68077010a 0x21dc39740058772 0x53c23840038006 0xdbc07580e90136)) (q (w 0xec0158095001a 0x36008805d0a5a 0x8c00480050cf9 0x19f2002c031000e) (w 0xe00280090006 0x8c38c826300bd 0x3400e4005800e 0x1c20f80230366))) (q (q (w 0xc004800500d6 0xe06880070046 0x12cc38682630169 0x14bc44d80a900ea) (w 0xe00380230006 0x1c20f80010039 0x600180090ad6 0x107c01f80f900e5)) (q (w 0x4405484b30726 0x28c007870a800b 0x424014400d8966 0x1ab2009c0650e42) (w 0xf3a00bc6a7001e 0x3c1218241032a 0x19bc007c35f0862 0x17a00cc6670cee))))) (q (q (w 0x400380230012 0x1c1400787208013 0x4a007c393002a 0x104c14c84c5102e) (w 0x28400680170656 0x3c21981090122 0x150428b83bd0032 0x1405d84b30a9a)) (w 0x72c29780d30152 0x1c01180010012 0x880030016 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h59 h63 h64 h80 h81 h92 h94 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2677568 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1215 120),Z2375,Z3737⟩,⟨(R u1 Z411 1),Z1447,(R u36 Z2661 36),Z3941⟩,⟨(R (R Z612 u80 80) u92 92),(R (R u36 Z1842 36) u44 44),(R u121 Z2937 121),Z4047⟩,⟨Z946,Z2154,Z3322,Z4145⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2437,Z3791⟩,⟨Z479,Z1585,(R u37 (R u21 Z2716 21) 37),Z3965⟩,⟨Z693,(R u37 Z1907 37),(R u57 Z2956 57),Z4068⟩,⟨(R Z988 u81 81),Z2205,Z3434,(R Z988 u81 81)⟩⟩,⟨⟨(R u36 Z148 36),(R u28 Z1344 28),Z2567,Z3881⟩,⟨Z507,(R u37 (R u1 Z1678 1) 37),Z2797,Z3997⟩,⟨Z782,(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63),Z4088⟩,⟨(R Z1037 u92 92),Z2265,Z3524,(R Z1037 u92 92)⟩⟩,⟨⟨(R Z298 u69 69),(R u28 Z1399 28),(R Z2618 u59 59),Z3920⟩,⟨Z545,Z1765,(R (R u120 Z2907 120) u128 128),Z4027⟩,⟨Z899,(R u57 Z2070 57),(R u64 (R u63 Z3219 63) 64),Z4122⟩,⟨(R u85 Z1108 85),Z2342,Z3668,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1221 120),(R u63 Z2388 63),Z3756⟩,⟨(R u65 Z441 65),(R u85 Z1488 85),(R u120 Z2674 120),Z3946⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),Z4052⟩,⟨Z967,(R Z2164 u122 122),Z3328,Z4151⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R (R Z2485 u80 80) u128 128),Z3825⟩,⟨Z489,(R Z1603 u127 127),(R u101 (R u85 Z2742 85) 101),Z3972⟩,⟨(R (R Z721 u80 80) u94 94),(R u101 Z1932 101),(R u121 Z3039 121),Z4072⟩,⟨(R u28 Z994 28),Z2219,Z3451,(R u28 Z994 28)⟩⟩,⟨⟨(R u36 Z160 36),Z1384,Z2583,Z3895⟩,⟨Z519,(R u101 (R u65 Z1704 65) 101),(R u63 Z2824 63),Z4006⟩,⟨Z789,Z2009,(R u121 Z3150 121),Z4093⟩,⟨(R u21 Z1044 21),(R Z2275 u100 100),Z3570,(R u21 Z1044 21)⟩⟩,⟨⟨Z331,(R u28 Z1403 28),Z2641,Z3925⟩,⟨Z550,(R u36 Z1774 36),(R (R u120 Z2911 120) u128 128),Z4032⟩,⟨Z922,(R u121 Z2093 121),(R u64 (R u63 Z3267 63) 64),Z4128⟩,⟨(R u21 Z1145 21),Z2353,Z3708,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1227 120),(R u63 Z2399 63),Z3776⟩,⟨Z466,Z1520,(R u120 Z2680 120),Z3952⟩,⟨Z625,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),Z4057⟩,⟨Z971,(R Z2169 u122 122),Z3351,Z4158⟩⟩,⟨⟨(R u65 Z117 65),Z1313,(R u57 Z2490 57),Z3839⟩,⟨Z497,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2770,Z3978⟩,⟨Z747,(R u101 Z1939 101),(R u64 (R u28 Z3070 28) 64),Z4077⟩,⟨(R u28 Z1007 28),Z2250,Z3475,(R u28 Z1007 28)⟩⟩,⟨⟨Z173,(R Z1390 u92 92),(R Z2591 u122 122),Z3903⟩,⟨Z531,(R u36 Z1726 36),(R u120 Z2842 120),Z4018⟩,⟨Z803,(R u36 Z2029 36),(R u64 Z3172 64),Z4099⟩,⟨(R u85 Z1064 85),(R u101 Z2304 101),Z3620,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z348 u69 69),(R u28 Z1407 28),Z2645,Z3930⟩,⟨Z559,Z1808,(R u57 Z2923 57),Z4037⟩,⟨Z926,Z2112,(R u64 (R u63 Z3274 63) 64),Z4134⟩,⟨(R u85 Z1166 85),Z2365,Z3715,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1239 57),Z2413,Z3784⟩,⟨Z474,(R u63 Z1572 63),Z2688,Z3959⟩,⟨(R Z669 u69 69),(R u101 Z1898 101),(R u57 Z2952 57),Z4062⟩,⟨Z982,(R (R Z2193 u44 44) u59 59),Z3412,Z982⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1339 u94 94) u122 122),Z2541,Z3868⟩,⟨Z501,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u120 Z2791 120),Z3985⟩,⟨(R Z775 u80 80),(R u37 Z1969 37),(R (R (R Z3101 u92 92) u122 122) u128 128),Z4084⟩,⟨Z1019,Z2256,Z3510,Z1019⟩⟩,⟨⟨Z181,(R u28 Z1395 28),Z2598,Z3915⟩,⟨Z541,Z1757,(R u120 Z2898 120),Z4023⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2057 120),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4116⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2330,Z3658,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R Z400 u80 80),(R u28 Z1411 28),Z2651,Z3934⟩,⟨(R u28 Z573 28),(R Z1813 u100 100),(R u57 Z2928 57),Z4042⟩,⟨(R Z932 u81 81),(R Z2139 u44 44),Z3317,Z4139⟩,⟨(R u85 Z1170 85),Z2369,Z3721,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1216,Z2377,Z3742⟩,⟨Z429,(R u21 Z1461 21),Z2662,Z3943⟩,⟨(R (R Z614 u80 80) u92 92),(R (R u36 Z1843 36) u44 44),(R u121 Z2938 121),Z4048⟩,⟨Z956,Z2156,Z3323,Z4146⟩⟩,⟨⟨Z88,(R u121 Z1271 121),Z2472,Z3810⟩,⟨Z480,Z1587,(R u37 (R u21 Z2719 21) 37),Z3966⟩,⟨Z694,(R u37 Z1908 37),(R u121 Z3027 121),Z4069⟩,⟨Z989,Z2214,Z3437,Z989⟩⟩,⟨⟨(R u36 Z150 36),(R u28 Z1349 28),Z2571,Z3882⟩,⟨Z510,(R u101 (R u65 Z1692 65) 101),Z2804,Z3999⟩,⟨Z784,(R u101 Z1996 101),(R u63 (R u57 Z3117 57) 63),Z4089⟩,⟨(R Z1039 u92 92),Z2268,Z3564,(R Z1039 u92 92)⟩⟩,⟨⟨Z300,(R u28 Z1400 28),(R Z2619 u59 59),Z3922⟩,⟨Z546,(R u36 Z1770 36),(R u120 Z2908 120),Z4028⟩,⟨Z901,(R u57 Z2074 57),(R u64 (R u63 Z3220 63) 64),Z4124⟩,⟨(R u85 Z1109 85),Z2345,Z3670,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2389,Z3763⟩,⟨(R u65 Z447 65),(R Z1496 u94 94),Z2675,Z3948⟩,⟨Z619,(R u101 Z1889 101),(R u121 Z2942 121),Z4054⟩,⟨Z968,(R Z2166 u122 122),Z3333,Z4152⟩⟩,⟨⟨(R u1 Z103 1),(R u28 Z1291 28),(R (R Z2486 u80 80) u128 128),Z3830⟩,⟨Z491,(R Z1605 u127 127),(R u101 (R u85 Z2745 85) 101),Z3973⟩,⟨(R (R Z723 u80 80) u94 94),(R u101 Z1934 101),(R u121 Z3040 121),Z4073⟩,⟨(R u28 Z997 28),Z2220,Z3454,(R u28 Z997 28)⟩⟩,⟨⟨(R u36 Z161 36),Z1386,Z2586,Z3900⟩,⟨Z521,Z1712,(R Z2829 u56 56),Z4011⟩,⟨Z790,Z2011,(R Z3155 u127 127),Z4094⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2276,Z3577,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z344,(R u28 Z1404 28),Z2642,Z3926⟩,⟨Z554,(R u36 Z1775 36),(R u57 Z2916 57),Z4034⟩,⟨Z923,(R u121 Z2096 121),(R u64 (R u63 Z3268 63) 64),Z4130⟩,⟨(R u85 Z1156 85),Z2356,Z3710,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1228 120),(R u63 Z2401 63),Z3778⟩,⟨Z469,Z1553,Z2682,Z3953⟩,⟨(R Z643 u5 5),(R u101 Z1894 101),(R u57 Z2948 57),Z4058⟩,⟨Z972,Z2170,Z3352,Z4159⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2511,Z3854⟩,⟨Z498,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z2771,Z3979⟩,⟨Z749,Z1958,Z3086,Z4081⟩,⟨Z1012,Z2252,Z3500,Z1012⟩⟩,⟨⟨Z175,(R Z1391 u92 92),(R Z2592 u122 122),Z3904⟩,⟨Z532,(R u36 Z1727 36),(R Z2858 u127 127),Z4019⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2035 u56 56),Z3183,Z4100⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3652,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u28 Z1408 28),Z2646,Z3931⟩,⟨Z560,Z1809,(R u57 Z2924 57),Z4039⟩,⟨Z927,Z2117,(R u64 Z3276 64),Z4135⟩,⟨(R u85 Z1167 85),Z2366,Z3716,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1242 57),Z2415,Z3786⟩,⟨Z475,Z1580,(R u120 Z2691 120),Z3961⟩,⟨(R Z670 u69 69),(R u101 Z1901 101),(R u57 Z2953 57),Z4063⟩,⟨(R Z983 u81 81),(R (R Z2194 u44 44) u59 59),Z3417,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2562,Z3875⟩,⟨Z502,(R u37 (R u1 Z1666 1) 37),(R u120 Z2792 120),Z3987⟩,⟨Z778,(R u101 Z1985 101),(R (R Z3102 u92 92) u122 122),Z4085⟩,⟨Z1028,Z2259,Z3512,Z1028⟩⟩,⟨⟨(R Z190 u100 100),(R u28 Z1396 28),Z2607,Z3916⟩,⟨Z542,Z1758,(R u120 Z2901 120),Z4024⟩,⟨Z883,(R Z2059 u100 100),(R (R Z3209 u94 94) u122 122),Z4117⟩,⟨Z1076,Z2336,Z3661,Z1076⟩⟩,⟨⟨(R Z403 u80 80),(R u28 Z1412 28),(R u36 Z2655 36),Z3935⟩,⟨(R Z587 u44 44),(R Z1815 u100 100),(R (R u57 Z2929 57) u59 59),Z4043⟩,⟨(R Z934 u81 81),(R Z2140 u44 44),Z3318,Z4141⟩,⟨Z1180,Z2370,Z3722,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z1217 120),Z2380,Z3746⟩,⟨(R u65 Z434 65),(R u85 Z1484 85),(R u36 Z2663 36),Z3944⟩,⟨(R Z615 u92 92),(R (R u36 Z1844 36) u44 44),(R u121 Z2939 121),Z4050⟩,⟨Z957,Z2158,Z3325,Z4148⟩⟩,⟨⟨(R u1 Z89 1),(R u121 Z1274 121),(R Z2482 u128 128),Z3817⟩,⟨Z484,Z1591,(R u37 (R u21 Z2720 21) 37),Z3967⟩,⟨Z697,(R u37 Z1910 37),(R u121 Z3028 121),Z4070⟩,⟨(R u28 Z991 28),Z2217,Z3439,(R u28 Z991 28)⟩⟩,⟨⟨(R u36 Z156 36),Z1358,Z2579,Z3883⟩,⟨Z512,(R u101 (R u65 Z1698 65) 101),Z2806,Z4001⟩,⟨Z785,(R u101 Z1998 101),(R u121 Z3137 121),Z4090⟩,⟨(R Z1040 u92 92),(R Z2271 u100 100),Z3566,(R Z1040 u92 92)⟩⟩,⟨⟨Z308,(R u28 Z1401 28),Z2630,Z3923⟩,⟨Z547,(R u36 Z1771 36),(R (R u120 Z2909 120) u128 128),Z4029⟩,⟨Z903,(R u57 Z2076 57),(R u63 (R Z3237 u59 59) 63),Z4125⟩,⟨Z1129,Z2347,Z3696,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1223 120),(R u63 Z2394 63),Z3774⟩,⟨Z459,Z1512,Z2677,Z3950⟩,⟨Z621,(R u101 Z1890 101),(R u121 Z2943 121),Z4055⟩,⟨Z969,(R Z2167 u122 122),Z3339,Z4156⟩⟩,⟨⟨(R u65 Z115 65),Z1296,(R (R Z2487 u80 80) u128 128),Z3833⟩,⟨Z495,Z1606,(R u101 (R u85 Z2746 85) 101),Z3974⟩,⟨Z724,(R u101 Z1936 101),(R u121 Z3041 121),Z4074⟩,⟨(R u28 Z1003 28),Z2221,Z3463,(R u28 Z1003 28)⟩⟩,⟨⟨Z162,(R Z1388 u92 92),(R Z2588 u122 122),Z3901⟩,⟨Z522,(R u36 Z1723 36),(R u120 Z2838 120),Z4013⟩,⟨Z795,(R u36 Z2016 36),Z3158,Z4097⟩,⟨(R u85 Z1060 85),(R u37 Z2285 37),Z3578,(R u85 Z1060 85)⟩⟩,⟨⟨Z346,(R u28 Z1405 28),Z2643,Z3927⟩,⟨Z555,Z1782,(R u57 Z2917 57),Z4035⟩,⟨Z924,(R u121 Z2102 121),(R u64 (R u63 Z3270 63) 64),Z4131⟩,⟨(R u85 Z1157 85),Z2358,Z3712,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1229,Z2409,Z3780⟩,⟨Z470,(R u63 Z1560 63),(R u120 Z2684 120),Z3954⟩,⟨Z645,(R u101 Z1895 101),(R u57 Z2949 57),Z4059⟩,⟨Z979,Z2188,Z3380,Z4165⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2516 121),Z3861⟩,⟨Z499,(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z2777 u56 56),Z3981⟩,⟨(R Z772 u80 80),(R u37 Z1959 37),(R (R Z3099 u122 122) u128 128),Z4082⟩,⟨Z1016,Z2253,Z3505,Z1016⟩⟩,⟨⟨Z178,(R Z1392 u92 92),(R Z2593 u122 122),Z3909⟩,⟨Z533,(R u36 Z1728 36),(R u120 Z2889 120),Z4020⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2045 120),(R (R Z3205 u122 122) u128 128),Z4114⟩,⟨(R u85 Z1068 85),(R u101 Z2316 101),Z3653,(R u85 Z1068 85)⟩⟩,⟨⟨Z360,(R u28 Z1409 28),Z2647,Z3932⟩,⟨Z565,Z1811,(R u57 Z2926 57),Z4040⟩,⟨Z929,Z2135,(R u64 Z3280 64),Z4136⟩,⟨(R u85 Z1168 85),Z2367,Z3718,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1245 57),Z2417,Z3787⟩,⟨Z477,Z1582,(R Z2697 u100 100),Z3963⟩,⟨Z671,(R u101 (R Z1904 u69 69) 101),(R u57 Z2954 57),Z4065⟩,⟨(R Z984 u81 81),(R (R Z2195 u44 44) u59 59),Z3424,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1341,Z2563,Z3876⟩,⟨Z504,(R u37 (R u1 Z1672 1) 37),(R u120 Z2793 120),Z3990⟩,⟨Z779,(R u101 Z1986 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4086⟩,⟨Z1034,Z2261,Z3514,Z1034⟩⟩,⟨⟨Z261,(R u28 Z1397 28),(R Z2615 u59 59),Z3918⟩,⟨Z543,(R Z1760 u100 100),(R u120 Z2904 120),Z4025⟩,⟨Z896,Z2064,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4119⟩,⟨(R u85 Z1103 85),Z2340,Z3665,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z404 u80 80),(R u28 Z1413 28),Z2656,Z3937⟩,⟨Z593,(R (R u36 Z1839 36) u44 44),(R u121 Z2935 121),Z4044⟩,⟨Z936,(R Z2141 u44 44),Z3319,Z4142⟩,⟨Z1182,Z2371,Z3724,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1219,Z2382,Z3749⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),(R u36 Z2667 36),Z3945⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 Z1879 37),(R u121 Z2940 121),Z4051⟩,⟨Z962,Z2161,Z3327,Z4149⟩⟩,⟨⟨(R u1 Z100 1),(R u121 Z1277 121),(R (R Z2484 u80 80) u128 128),Z3823⟩,⟨Z488,Z1596,(R u101 (R u85 Z2736 85) 101),Z3970⟩,⟨(R (R Z720 u80 80) u94 94),(R u37 Z1913 37),(R u121 Z3029 121),Z4071⟩,⟨Z992,Z2218,Z3441,Z992⟩⟩,⟨⟨(R u36 Z159 36),(R Z1367 u59 59),Z2580,Z3885⟩,⟨Z516,(R u101 (R u65 Z1703 65) 101),(R u63 Z2823 63),Z4003⟩,⟨Z788,(R u101 Z2000 101),(R u121 Z3138 121),Z4092⟩,⟨(R Z1041 u92 92),(R Z2273 u100 100),Z3568,(R Z1041 u92 92)⟩⟩,⟨⟨Z309,(R u28 Z1402 28),Z2639,Z3924⟩,⟨Z548,(R u36 Z1773 36),(R (R u120 Z2910 120) u128 128),Z4031⟩,⟨Z920,(R u57 Z2080 57),(R u64 (R u63 Z3265 63) 64),Z4126⟩,⟨(R u21 Z1142 21),Z2348,Z3707,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1226 120),Z2395,Z3775⟩,⟨Z460,Z1519,(R u120 Z2678 120),Z3951⟩,⟨Z622,(R u101 Z1891 101),(R u121 Z2944 121),Z4056⟩,⟨Z970,(R Z2168 u122 122),Z3341,Z4157⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1302 28),Z2488,Z3835⟩,⟨Z496,(R (R (R Z1653 u80 80) u92 92) u94 94),Z2753,Z3975⟩,⟨Z746,(R u101 Z1937 101),Z3052,Z4076⟩,⟨(R u28 Z1006 28),Z2222,Z3467,(R u28 Z1006 28)⟩⟩,⟨⟨Z172,(R Z1389 u92 92),(R Z2589 u122 122),Z3902⟩,⟨Z528,(R u36 Z1724 36),(R u120 Z2839 120),Z4017⟩,⟨Z796,(R u36 Z2022 36),Z3166,Z4098⟩,⟨(R u85 Z1062 85),Z2299,Z3613,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z347 u69 69),(R u28 Z1406 28),Z2644,Z3929⟩,⟨Z558,Z1785,(R u57 Z2918 57),Z4036⟩,⟨Z925,(R u121 Z2106 121),(R u64 (R u63 Z3271 63) 64),Z4133⟩,⟨(R u85 Z1159 85),Z2361,Z3713,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,Z2412,Z3782⟩,⟨Z472,(R u63 Z1563 63),(R u120 Z2686 120),Z3958⟩,⟨Z648,(R u101 Z1896 101),(R u57 Z2951 57),Z4060⟩,⟨Z980,(R (R Z2191 u44 44) u59 59),Z3410,Z980⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1338 u92 92) u122 122),(R Z2537 u81 81),Z3866⟩,⟨Z500,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2790 120),Z3983⟩,⟨(R Z773 u80 80),(R u37 Z1960 37),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4083⟩,⟨Z1018,Z2255,Z3509,Z1018⟩⟩,⟨⟨Z179,Z1393,Z2594,Z3911⟩,⟨Z539,Z1755,(R u120 Z2897 120),Z4021⟩,⟨(R u21 (R u1 Z847 1) 21),(R u120 Z2051 120),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4115⟩,⟨(R u85 Z1073 85),Z2329,Z3656,(R u85 Z1073 85)⟩⟩,⟨⟨Z371,(R u28 Z1410 28),(R u36 Z2650 36),Z3933⟩,⟨(R u28 Z568 28),(R Z1812 u100 100),(R u57 Z2927 57),Z4041⟩,⟨(R Z930 u81 81),(R Z2138 u44 44),(R u64 Z3283 64),Z4138⟩,⟨(R u85 Z1169 85),Z2368,Z3719,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z1265 121),Z2435,Z3789⟩,⟨Z478,Z1584,(R u37 (R u21 Z2710 21) 37),Z3964⟩,⟨Z678,Z1905,(R u57 Z2955 57),Z4066⟩,⟨(R Z985 u81 81),(R Z2196 u59 59),Z3432,(R Z985 u81 81)⟩⟩,⟨⟨Z141,(R u28 Z1342 28),Z2565,Z3879⟩,⟨Z505,(R u37 (R u1 Z1677 1) 37),(R u120 Z2794 120),Z3995⟩,⟨Z780,(R u101 Z1987 101),Z3105,Z4087⟩,⟨(R Z1036 u92 92),Z2262,Z3519,(R Z1036 u92 92)⟩⟩,⟨⟨(R Z270 u5 5),(R u28 Z1398 28),(R Z2616 u59 59),Z3919⟩,⟨Z544,(R Z1761 u100 100),(R (R u120 Z2906 120) u128 128),Z4026⟩,⟨Z898,(R u57 Z2067 57),(R u64 (R u63 Z3213 63) 64),Z4121⟩,⟨(R u85 Z1106 85),Z2341,Z3666,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u28 Z1414 28),(R u36 Z2657 36),Z3938⟩,⟨Z595,(R (R u36 Z1840 36) u44 44),(R u121 Z2936 121),Z4045⟩,⟨Z945,(R Z2143 u44 44),Z3321,Z4143⟩,⟨Z1213,Z2374,Z3733,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
