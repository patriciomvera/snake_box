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
private def s2668248 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 131407143297191) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 120407194837147) (lf 3473749) (lf 120407194837147) (lf 120407194837147)) (node (lf 1387139475112755220) (lf 116561118134336) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15101206673)) (node (node (lf 11208302727) (lf 16980484325) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 10200834072) (lf 99517413531813) (lf 99517413531813)) (node (lf 16845889723) (lf 138552693194836) (lf 16845889723) (lf 16845889723)) (lf 999917878962176150)) (node (node (lf 936845489248239752) (lf 2040024) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 89464347826477860678582280) (lf 11274616867) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1859779) (lf 1925350) (lf 1859779) (lf 1859779)) (lf 68725987057749)) (node (node (lf 7822122132367603810436) (lf 3350935) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416572945) (lf 15771959336) (lf 35737416572945) (lf 35737416572945)) (lf 12175328519692063703106) (lf 122610245099679))) (node (node (node (lf 1204359) (lf 1908841) (lf 1204359) (lf 1204359)) (node (lf 990878240020267148) (lf 3482023) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99517749035156) (lf 16644571200) (lf 99517749035156) (lf 99517749035156)) (lf 14430134419)) (node (node (lf 13355901063) (lf 16980484269) (lf 13355901063) (lf 13355901063)) (node (lf 810742502202318980) (lf 15436283928) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 106115691372719) (lf 1753195) (lf 106115691372719) (lf 106115691372719)) (lf 136903762043093)) (node (node (lf 1220629) (lf 16980598971) (lf 1220629) (lf 1220629)) (node (lf 1532079) (lf 1597475) (lf 1532079) (lf 1532079)) (node (lf 125907840311429) (lf 16913465468) (lf 125907840311429) (lf 125907840311429)) (lf 123709890978005)) (node (node (lf 100615582834823) (lf 3522841) (lf 100615582834823) (lf 100615582834823)) (node (lf 106114751766673) (lf 15436513332) (lf 106114751766673) (lf 106114751766673)) (lf 14832771277) (lf 123709958095056))) (node (node (node (lf 10000343173) (lf 16712016101) (lf 10000343173) (lf 10000343173)) (node (lf 35736342732825) (lf 86871082516496) (lf 35736342732825) (lf 35736342732825)) (node (lf 104465887019158) (lf 1884355) (lf 104465887019158) (lf 104465887019158)) (lf 1531274456545656852)) (node (node (lf 1677860873) (lf 130857454665904) (lf 1677860873) (lf 1677860873)) (node (lf 127005875314855) (lf 105563585773596) (lf 127005875314855) (lf 127005875314855)) (node (lf 864796144299262110) (lf 125359358771296) (lf 864796144299262110) (lf 864796144299262110)) (lf 136904298930389)) (node (node (lf 46730922074117) (lf 16980590812) (lf 46730922074117) (lf 46730922074117)) (node (lf 11611185293) (lf 15301640227) (lf 11611185293) (lf 11611185293)) (lf 1468216364241534982) (lf 139103322218709)) (node (node (lf 118209782145159) (lf 3522869) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953460881) (lf 1753270) (lf 12953460881) (lf 12953460881)) (lf 14966989007) (lf 1053968771944571074))) (node (node (node (lf 13221666949) (lf 1925347) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 15436218384) (lf 303139) (lf 303139)) (node (lf 35737953542169) (lf 123159530176596) (lf 35737953542169) (lf 35737953542169)) (lf 990910679573217476)) (node (node (lf 84122371432581) (lf 1728691) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035923583082487942) (lf 16644276252) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1581232) (lf 15436906596) (lf 1581232) (lf 1581232)) (lf 1117012018962530456)) (node (node (lf 99516339626131) (lf 794689) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 12215189544) (lf 12819226791) (lf 12819226791)) (lf 1035941177349128326) (lf 139103053652125)) (node (node (lf 118757524684948) (lf 3195211) (lf 118757524684948) (lf 118757524684948)) (node (lf 12550856883) (lf 1925302) (lf 12550856883) (lf 12550856883)) (lf 12396644407632502292496) (lf 13134568226422339960868)))) (node (node (node (node (lf 1106053) (lf 1071984270166999238) (lf 1106053) (lf 1106053)) (node (lf 981886983952621714) (lf 3539285) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12148162724) (lf 14362869824) (lf 12148162724) (lf 12148162724)) (lf 14430150867)) (node (node (lf 13355786375) (lf 15906676941) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738221977629) (lf 15034138720) (lf 35738221977629) (lf 35738221977629)) (lf 972895731106496662)) (node (node (lf 10134659219) (lf 16712007896) (lf 10134659219) (lf 10134659219)) (node (lf 128104447402149) (lf 12080021539) (lf 128104447402149) (lf 128104447402149)) (node (lf 6778626117) (lf 2031846) (lf 6778626117) (lf 6778626117)) (lf 53332555767837)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (node (lf 106114751783057) (lf 16644374568) (lf 106114751783057) (lf 106114751783057)) (lf 1794255) (lf 1843297))) (node (node (node (lf 1597575) (lf 7047258153) (lf 1597575) (lf 1597575)) (node (lf 120956816359564) (lf 3219847) (lf 120956816359564) (lf 120956816359564)) (node (lf 12148048020) (lf 138551351017536) (lf 12148048020) (lf 12148048020)) (lf 8043744303020015894674)) (node (node (lf 13356032135) (lf 139104127590573) (lf 13356032135) (lf 13356032135)) (node (lf 1026915284316102788) (lf 16644243480) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115691372703) (lf 1925334) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930391)) (node (node (lf 46730922074131) (lf 16846119099) (lf 46730922074131) (lf 46730922074131)) (node (lf 128655344124076) (lf 14227767331) (lf 128655344124076) (lf 128655344124076)) (lf 125908377182341) (lf 139103322218715)) (node (node (lf 118209782161559) (lf 3408169) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953460909) (lf 16644472884) (lf 12953460909) (lf 12953460909)) (lf 14832738501) (lf 123709958062288))) (node (node (node (lf 11074084997) (lf 15638241449) (lf 11074084997) (lf 11074084997)) (node (lf 35736342700049) (lf 9663963152) (lf 35736342700049) (lf 35736342700049)) (node (lf 100617260679318) (lf 1925315) (lf 100617260679318) (lf 100617260679318)) (lf 186923151433748)) (node (node (lf 2751602697) (lf 129757943038128) (lf 2751602697) (lf 2751602697)) (node (lf 127005875364007) (lf 14362574876) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953567408) (lf 15436873824) (lf 12953567408) (lf 12953567408)) (lf 136903762026649)) (node (node (lf 46732801155093) (lf 16980476124) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 1925155) (lf 15906218149) (lf 15906218149)) (lf 127008023109831) (lf 139103322218701)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 15033876576) (lf 12282405043) (lf 12282405043)) (lf 14966972615) (lf 1876069))) (node (node (node (lf 13221798021) (lf 2056427) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 15771762704) (lf 319523) (lf 319523)) (node (lf 31339638497305) (lf 15436775508) (lf 31339638497305) (lf 31339638497305)) (lf 990910679573217428)) (node (node (lf 756683911430455428) (lf 137454121795762) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 10603487262) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 15772450916) (lf 581699) (lf 581699)) (lf 9224371956933029675162)) (node (node (lf 99516071190661) (lf 3227907) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 105564391079976) (lf 16040452263) (lf 16040452263)) (lf 1035945575395639430) (lf 123710025195735)) (node (node (lf 972861642219094152) (lf 3244363) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282388627) (lf 2031798) (lf 12282388627) (lf 12282388627)) (lf 15101206735) (lf 1062977070778040516)))) (node (node (node (node (lf 1204357) (lf 1071984270166999206) (lf 1204357) (lf 1204357)) (node (lf 86321998758028) (lf 3391845) (lf 86321998758028) (lf 86321998758028)) (node (lf 12148162708) (lf 125357211287616) (lf 12148162708) (lf 12148162708)) (lf 14698586323)) (node (node (lf 11208351879) (lf 15906676909) (lf 11208351879) (lf 11208351879)) (node (lf 125906229502117) (lf 14362542104) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691405495) (lf 15302574180) (lf 106115691405495) (lf 106115691405495)) (lf 999917878962077846)) (node (node (lf 14161191059) (lf 16712007896) (lf 14161191059) (lf 14161191059)) (node (lf 1433773) (lf 1490979) (lf 1433773) (lf 1433773)) (node (lf 6778691653) (lf 16913318012) (lf 6778691653) (lf 6778691653)) (lf 68725718556749)) (node (node (lf 100615582834835) (lf 3408153) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953460911) (lf 105565196386356) (lf 12953460911) (lf 12953460911)) (lf 1925339) (lf 1013431976714764496))) (node (node (node (lf 1597587) (lf 15638257893) (lf 1597587) (lf 1597587)) (node (lf 35736342749209) (lf 3416479) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015642742935) (lf 1753155) (lf 105015642742935) (lf 105015642742935)) (lf 1744981)) (node (node (lf 1122313) (lf 16040911055) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (node (lf 106115691307167) (lf 2031830) (lf 106115691307167) (lf 106115691307167)) (lf 123709622509721)) (node (node (lf 29139004497941) (lf 139105000063196) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 1753123) (lf 11879686309) (lf 11879686309)) (lf 954875284410613892) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 3457321) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953460905) (lf 12886392896) (lf 12953460905) (lf 12953460905)) (lf 15906480325) (lf 123709823844560))) (node (node (node (lf 11074117765) (lf 16712016041) (lf 11074117765) (lf 11074117765)) (node (lf 53328528744465) (lf 14362476560) (lf 53328528744465) (lf 53328528744465)) (node (lf 855784546461073558) (lf 2031811) (lf 855784546461073558) (lf 855784546461073558)) (lf 186922681532436)) (node (node (lf 2751668233) (lf 2056419) (lf 2751668233) (lf 2751668233)) (node (lf 127005875298439) (lf 123155772080156) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953567408) (lf 16644833376) (lf 12953567408) (lf 12953567408)) (lf 136904298930329)) (node (node (lf 46732801187861) (lf 1024097) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 2031651) (lf 11879702695) (lf 11879702695)) (lf 127008023044231) (lf 123709890863261)) (node (node (lf 10330428900450345598984) (lf 3408201) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12550840499) (lf 15302312036) (lf 12550840499) (lf 12550840499)) (lf 16040845519) (lf 1603340847951945796))) (node (node (node (lf 4764917767) (lf 1941613) (lf 4764917767) (lf 4764917767)) (node (lf 1351717) (lf 16644177936) (lf 1351717) (lf 1351717)) (node (lf 35737953443865) (lf 15772319828) (lf 35737953443865) (lf 35737953443865)) (lf 972894631594852500)) (node (node (lf 112710479126669) (lf 16712007896) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347790445215167578120) (lf 105563719991326) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1614019) (lf 16644866148) (lf 1614019) (lf 1614019)) (lf 1810525)) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 14362673192) (lf 16040583343) (lf 16040583343)) (lf 1477237857080344584) (lf 123710025162959)) (node (node (lf 118757524684936) (lf 3211601) (lf 118757524684936) (lf 118757524684936)) (node (lf 1482805) (lf 16912924796) (lf 1482805) (lf 1482805)) (lf 15101206733) (lf 1062977070778040484)))) (node (node (node (node (lf 1597573) (lf 1044962122311188646) (lf 1597573) (lf 1597573)) (node (lf 120956816408716) (lf 3539301) (lf 120956816408716) (lf 120956816408716)) (node (lf 99517749035156) (lf 15436611648) (lf 99517749035156) (lf 99517749035156)) (lf 14698602707)) (node (node (lf 11208417415) (lf 16980484301) (lf 11208417415) (lf 11208417415)) (node (lf 125906229436549) (lf 123155503644696) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691405471) (lf 1884374) (lf 106115691405471) (lf 106115691405471)) (lf 123709622509781)) (node (node (lf 14161207443) (lf 16980599003) (lf 14161207443) (lf 14161207443)) (node (lf 1532077) (lf 12885426211) (lf 1532077) (lf 1532077)) (node (lf 125908377247941) (lf 2031851) (lf 125908377247941) (lf 125908377247941)) (lf 68725718556701)) (node (node (lf 118207768879251) (lf 3473689) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751766697) (lf 14362771508) (lf 106114751766697) (lf 106114751766697)) (lf 1053962173398220994) (lf 123709958095064))) (node (node (node (lf 106662426886276) (lf 16712016103) (lf 106662426886276) (lf 106662426886276)) (node (lf 53328528793625) (lf 83572547584016) (lf 53328528793625) (lf 53328528793625)) (node (lf 104465887019174) (lf 15033983072) (lf 104465887019174) (lf 104465887019174)) (lf 186923151433796)) (node (node (lf 22541666230281) (lf 16040911023) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 10469269532) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015911309471) (lf 16913186940) (lf 105015911309471) (lf 105015911309471)) (lf 136903762043033)) (node (node (lf 46731190542357) (lf 16980590828) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 15033172003) (lf 15906250925) (lf 15906250925)) (lf 1026932878448541828) (lf 123709890928845)) (node (node (lf 118209782210711) (lf 3391797) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879653521) (lf 14228570196) (lf 11879653521) (lf 11879653521)) (lf 5436465223) (lf 15504023779))) (node (node (node (lf 11074183301) (lf 1941739) (lf 11074183301) (lf 11074183301)) (node (lf 53330676293657) (lf 125353990062096) (lf 53330676293657) (lf 53330676293657)) (node (lf 35737953542185) (lf 14363033684) (lf 35737953542185) (lf 35737953542185)) (lf 121510599237781)) (node (node (lf 84122371432583) (lf 2056371) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981531660455) (lf 125354795368476) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1581246) (lf 138553498501216) (lf 1581246) (lf 1581246)) (lf 1008925627905638552)) (node (node (lf 99516071190675) (lf 1024065) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 16912449571) (lf 12819243183) (lf 12819243183)) (lf 963883583311200390) (lf 139103322218653)) (node (node (lf 10330428900450345582600) (lf 3539273) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148170899) (lf 1884342) (lf 12148170899) (lf 12148170899)) (lf 6510223377) (lf 1603338648727093284))) (node (node (node (lf 4765048839) (lf 68726792429645) (lf 4765048839) (lf 4765048839)) (node (lf 55528894308389) (lf 85772107743256) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325083) (lf 16644735060) (lf 12819325083) (lf 12819325083)) (lf 999917878962176198)) (node (node (lf 792713258540826760) (lf 2040040) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 89464347826474012186542088) (lf 16644292638) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1630403) (lf 138553766936676) (lf 1630403) (lf 1630403)) (lf 68725718605909)) (node (node (lf 6641530511650192507012) (lf 3326211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 1477237857751433224) (lf 123710025162911)) (node (node (lf 118757524668552) (lf 3391829) (lf 118757524668552) (lf 118757524668552)) (node (lf 1387141674337476628) (lf 13087801408) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14027432081) (lf 1044961022799544484)))))
set_option maxRecDepth 65536 in
private def p2668248 : Prog := (q (q (q (q (q (q (q (q (w 0xde01b8039001d 0xa1201cc0f30221 0x4b40654285851a 0xa3413f4127824e) (w 0xd2e0768138825b 0x44a1a6c22104a5 0x9541a4434f815e 0xd4e12480ca86a3)) (q (w 0x9ba1aac0cd0195 0xc54007426f851a 0x89e113825286af 0x8e408941d983b2) (w 0xd660e981e48473 0x3a1adc0f30209 0x4ca032c06900ca 0x4ce06c80d581aa))) (q (q (w 0x8ea135c28d04d5 0xcc147424b8496 0xd760798106851b 0x20604081cd0375) (w 0xd6a0ddc26104bd 0x49409b425f80ba 0xd7e0a2830484c3 0x9a211ec1a90479)) (q (w 0x5140c7426984c6 0x97412d800086c3 0x2fc135827e84b7 0x9760a2820b0322) (w 0x92a0aec20b02b9 0xd40ae424b830e 0x9ae079810282bb 0x9aa131c26304e1)))) (q (q (q (w 0x9ec0b04271814a 0xb6016807684f7 0x41213fc28504e9 0x14c0804285802e) (w 0xd96096826486c7 0x99c1b3c28904d9 0xd8e04c836286d3 0xdae176811d05b1)) (q (w 0xc821b6c14b03fd 0x11c0c5436f84aa 0x62e1b48076808f 0x4e402e80cd0155) (w 0x4e21b8c1050206 0xdd60558373819a 0x1821bbc11b05d1 0x5c02180a506e2))) (q (q (w 0x3cc065810504d6 0xc4c023823a86e3 0xdc410d81650432 0x4a412081ab0362) (w 0xc1c023c0f3024a 0xddc0798113021e 0x8fa0b2c0730176 0x6ac120421b8422)) (q (w 0x8dc06681028627 0xbda1b8c0cf049e 0xa14135416582ca 0x3ac09c428581e6) (w 0x32c051826a85ef 0x1b4092812906ae 0xcb4089810f00e2 0xc2417582fb01e6))))) (q (q (q (q (w 0x46c0b280a3868e 0x11e023810e82cb 0x8fa0d8c1b10481 0x31c0984377841e) (w 0xc4c1784131818a 0x3cc023811286f3 0xdee1898302808f 0x46c0b283770145)) (q (w 0x59618982e68147 0x9aa086c10d026d 0x4941b9c0cb06e6 0xcac086803901b2) (w 0x5941bd810d8626 0x67a195c0a30236 0xbaa1bec18703b6 0x6240d1437f850a))) (q (q (w 0x754043438180da 0x774030808302ce 0x68c0d28183030e 0x5140ca40878702) (w 0x21c0d3831f034b 0x2f413682890502 0x34404e833d0416 0x494065826b014a)) (q (w 0x2b401c80d90256 0x21e0248315068e 0x21c013806d06ad 0x1cc1ad837f006a) (w 0xcac184832d05d6 0xc22043c0a30236 0x4cc05b40bd826e 0x40a05bc0bb06d6)))) (q (q (q (w 0x31e06380f50156 0x21c17d8377016d 0x43402340878146 0xbea023c0730176) (w 0xac08940a386f2 0x5c1ab402b8052 0x3cc082826b0086 0x11c079802b0226)) (q (w 0xbdc06540b78146 0x2cc1a380bd024a 0x2e409480bc821b 0x3cc01580bb021a) (w 0x21c05b80a3008e 0x11c0b282ea808f 0xddc18440478236 0x6ac0ad40a3808e))) (q (q (w 0xac0518241027e 0xc24172836b01e6 0x2ec08d8087008e 0x21e0da8240808f) (w 0x16c03f8013020d 0x39413080ca8147 0x49a05bc13901d6 0x7aa05ec13705ee)) (q (w 0xaa2086c17b03ba 0xea093c047010e 0x1e408980210022 0x15c01b403b80fa) (w 0x43a01bc07d00f2 0xddc093412b8166 0x44009810a824f 0x4e02180388023)))))) (q (q (q (q (q (w 0x11e09380470555 0x49e092812906e5 0x4e40adc0d706a9 0x986082810b01ea) (w 0x57a000c1bb0001 0x35408740338066 0x37c09c40d58252 0x6ee12b830881bf)) (q (w 0x43a083c0a7020d 0x36408940db81b6 0x32c06cc0f30072 0xea140c24904db) (w 0x2ec0518065006e 0x90417d80f3062a 0x6b40da832c806f 0xdec1844037806e))) (q (q (w 0xdc06f80468077 0x9401f403b8076 0x11411d40258042 0x11e013810e807f) (w 0xaac032c3130549 0xde01b803b023a 0x45c1848347016d 0xee043803705d6)) (q (w 0xee01d808705f5 0x28e175811b0555 0x37e01b803b02ca 0x28c06f811b00c9) (w 0x93a01bc0370076 0x4141308237042e 0x344055403b826e 0x4fc0ac4065802a)))) (q (q (q (w 0x37e0a081f08147 0x5320a0c13f02ad 0x4f40a7414d827a 0x4ee09d8150829f) (w 0x546145827902c1 0x3a09ec13d001d 0x4fc00741578592 0x56617f800e827f)) (q (w 0x3a0b0c311001d 0x340b3400f861e 0x1e0038166801b 0x7e2005c00b02cd) (w 0x341ab4165813e 0x59e1a380070016 0x40a0f2c17b03c9 0x31c07a81f1802e))) (q (q (w 0xdc406b80cb018f 0xee01d8139026e 0x642045c0650115 0xd940c841f9809e) (w 0x70c02780770323 0x98613780fe842f 0x94c12880cf06a5 0x9be0d48240819f)) (q (w 0x41400b80d30155 0x94c12882370206 0x3d4063810484f3 0x3a407180ca818f) (w 0x7840c3808081c7 0x9241284081848e 0xd40a2815e81d3 0x78604e80be81eb))))) (q (q (q (q (w 0x26e04d8099017d 0xa26084823704a1 0x32a145c03500ed 0x2cc10240c7818e) (w 0x4a409a422f845e 0xb9612c83088593 0x2ec12a803b0691 0x53a17bc2e5068e)) (q (w 0x53e0cd819d02d6 0x9aa0b5c249049d 0x2fa0cec25f0156 0x12404e807706d2) (w 0xd9c0f0835c817f 0x1d40ac826700ba 0x18c038806d015a 0x1760798039021e))) (q (q (w 0x85c15881310339 0x9ac05680be80c7 0x18c037811306b6 0xd7c10b82b100ba) (w 0x82c13780f30602 0x2ec12c830505da 0x66a02ec2f7006a 0x1d2031c1830352)) (q (w 0x2da03ac0c106d2 0x2fe13782ef063a 0x994060c12d0329 0xd6c024813180ee) (w 0x3ac07280ca82b3 0xbe401d82fc81d7 0x2ec0a2825502b2 0x2dc17a4159806a)))) (q (q (q (w 0x17405f81590676 0x27412e405d85ee 0xd6c056804904d6 0x1be079806f0226) (w 0x6f40e082790615 0xbb418280bb00de 0x25c15e8301006a 0x4e2037c26f011e)) (q (w 0x276148809781e2 0x4e405e80f10535 0x1bc04a808f013a 0x37a02ec2f700ba) (w 0x7c4082406f8432 0x9040cb81b6811f 0xcbc13c82f106b6 0x2ec0f1807304aa))) (q (q (w 0x4ea02ec2f700ba 0x87c0fa409584e6 0x6bc120409d8286 0x2f60798112815b) (w 0x93205fc2e1016d 0x90417140df8442 0x1ac11c81a281e3 0x6840b980a28277)) (q (w 0x89405281fc8287 0x2fe05f82d882b3 0x68a06dc0dd01b5 0x11c01c40dd8306) (w 0x5140fc404781e6 0x9e01380b882e7 0xb6a071c0e30271 0x9b205fc259017e))))))) (q (q (q (q (q (q (w 0x944129824901a6 0x6ac16e40d384d6 0x3c417180bf05be 0x4dc08f815a817f) (w 0x640cd40f18272 0x6040f4411f8332 0x3c6078810a832b 0xa1a07fc05501fd)) (q (w 0x6a40d0419784c6 0x6760d982408337 0x68e0cf80290341 0x7f20d9c1830352) (w 0x8840b541b78442 0x78610a823e82d7 0xf60bf803d0081 0x8601080230275))) (q (q (w 0xa14082804302ad 0x8e0798039008e 0xb32020c0710599 0x96416740478626) (w 0x4a416380470277 0x10c0208156808f 0x10614280f3020a 0xfa093c127058d)) (q (w 0x32c0ab806f0242 0xb4c05080af0162 0xddc05c403f81e6 0x40c0208113007e) (w 0x3cc0238105050a 0x9640d882ce8173 0x3cc082828500c2 0x184043813a80c3)))) (q (q (q (w 0x2e40048139058e 0x44c01f80c7019a 0x41414281030082 0x18607982d3008e) (w 0x96416781d701a5 0x33409c82c700c2 0x104089803f018e 0x11c0818105050a)) (q (w 0x8c10d80f305a6 0xfe12a82ce8047 0x12401a818b0135 0x92023c209023a) (w 0x32c0ad815701a2 0xabc149812f00b2 0x23404880930576 0x11c160402585a6))) (q (q (w 0x44c012823f0186 0x3cc08282850206 0x49c020803901b2 0x9616980410072) (w 0xb5c12081b5007d 0x8e01282a10046 0x7da012c071069d 0xb5201cc099028a)) (q (w 0xbc03b40238046 0x86010807c805f 0x532011c0230589 0x82c01c403f82da) (w 0x10605682a08073 0xd8a023c26f0595 0x10401182c30236 0xb4401c828704c6))))) (q (q (q (q (w 0xb04166823f0422 0xb54166804703c2 0xe60be81ec8047 0x3d2020c1830335) (w 0x75c1a640478416 0x18601a828c80b3 0x1f612381cd04a1 0x26611f820f060d)) (q (w 0x7da037c06f0475 0x94a04dc101032e 0x15c03c40b98452 0x7540f4406780ce) (w 0x8c000407982fa 0x8e011825a8003 0x5c00a80830111 0x48c07f4005800a))) (q (q (w 0xd041bb8346802b 0x43c0138110802f 0x7440c1811e804f 0x22602982608107) (w 0x30e0a281bf031d 0x212063c1d70511 0x7cc085806501e2 0x5c1404065802e)) (q (w 0x33605a8206810b 0x3460e281bf04f5 0x2da065c0170195 0x5c00340b7802e) (w 0xee00b803a800f 0x2a067c017019d 0x5c006400b802e 0x34e00b80ea801b)))) (q (q (q (w 0x58200bc01701c5 0x366003800d0016 0xb24071c1250195 0x4a407140eb826a) (w 0x12c028800081c7 0x3c60bd81e88003 0x3d615c804f0555 0x7b207fc2570691)) (q (w 0x6401f41018302 0x59a00cc1ff03fa 0x3aa01fc1cb03a6 0x33a075c0ed0452) (w 0x6f409c813701ae 0xce0bb803281db 0x33a081c0430225 0x33e09c823701aa))) (q (q (w 0x9e0878133004d 0x32a06ac0b705f5 0x4e406b837102d6 0xee1a5803b026e) (w 0x32a06bc2290195 0x8ac129410b845e 0x20e0d38082821f 0x944129824901ad)) (q (w 0x24c018807681af 0x4461bb82e88063 0x22e0eb808b0511 0x51c005800d0279) (w 0x10c02f41258296 0x4be1bb831a824f 0x26a02ec11d00b9 0x26e04f820b028a)))))) (q (q (q (q (q (w 0x27e19082550631 0x4ce0ed81cb03cd 0x26a069c0f901a5 0x7240f340f980a6) (w 0x24c017413b83b6 0x51e0ed81a2805f 0x7ea0a5c12d031d 0x73c01c414d8446)) (q (w 0x17e001805e8073 0xbaa0a7c127029d 0x34c09a41118222 0x6a40c1819e81a7) (w 0x3ec0368112826b 0x104021813e81f7 0x17a020c1350366 0x10403140098012))) (q (q (w 0x1060c181a9023e 0xd6a021c04506b5 0x10c11d81210026 0x32a009c0f303de) (w 0x10e00980b304e2 0x11602180f30205 0x32a02fc0a50211 0x814022805f01b6)) (q (w 0x3cc0f780130086 0x29c00c81068027 0x29400c805e8087 0x81a00cc0f303de) (w 0x3cc0f780b50056 0x11611f83568057 0x7bc02180130056 0x534005402b81e6)))) (q (q (q (w 0x48411d8185024a 0x8040a08029022a 0x8bc0ac80cb01e6 0xa6116802b03de) (w 0x10e05a80a706ad 0x17e0ff836d0279 0x2d402f823f0085 0x7bc0098029040e)) (q (w 0x29c02f40298056 0x81410180b5027e 0xa4015801303de 0xae05380448053) (w 0x10e0f7801300be 0x1a022c1550199 0x17e09e8149045a 0x92c02f802b03fd))) (q (q (w 0x80c05980190196 0x10c00980f3040e 0xae0f78029008a 0x524003824b0215) (w 0x6409f80a703fe 0x114021801301e6 0xa4015815303de 0x9c40714013841a)) (q (w 0xa60eb81948033 0x3e2015c187028d 0x1a401040438236 0xbe08e802e8043) (w 0x302022c1450295 0x7740f2405f80a6 0x5f407880d880d3 0x75c0f4807d03ae))))) (q (q (q (q (w 0x76c0ec80d8814b 0x29619380a503ba 0x29e0f3816903d5 0xd22059c313065d) (w 0x69205ac32f015a 0x30603b8265025a 0x6e4065c377064d 0x192066c18d00e6)) (q (w 0x14c17380490176 0x196181804f0566 0xa5415981d70201 0x33403b802f0122) (w 0xb9c02e8323006a 0x9a40f9811d0086 0xaca017c257065e 0xbc024804f0116))) (q (q (w 0xc8c05d8257065e 0x7cc02182e700ba 0x1740458322805f 0x13c03282e70566) (w 0x7cc05d804900a6 0x1de05b82f0809f 0xc0c01782830349 0xcbc027808b80ee)) (q (w 0x8c0688360809f 0x11c0ae816f003a 0x19401782770506 0xca4186804b00a2) (w 0x25200ec04f028a 0x38403a40018002 0x54413e81790126 0x5bc000801f013a)))) (q (q (q (w 0xa1c023815d0186 0xbc02e82770506 0x22c032801d023a 0xd402182e7009e) (w 0x82c0f98329061a 0xec0884001828a 0x60008316803b 0x9a00fc1a70275)) (q (w 0x2d4156402381a6 0xbe0d58132804f 0xc0201dc0b3066d 0x4aa023c3050086) (w 0x10c15b404b8252 0x146021833e809f 0xa7a02ec2570075 0x11c151404f809e))) (q (q (w 0xcc0228274808f 0x600083248067 0x442022c1250331 0x5f41ac4065811e) (w 0x22e0e9822680eb 0x442047c0f70221 0x41408840938142 0x15e02b8110812b)) (q (w 0x44202dc05b0221 0x3f4054409d81e6 0x2a613581108143 0x442008c0110221) (w 0x214088406780ce 0x2ce0638110810b 0x53a05bc0fd024d 0x6408840c381fa)))))))) (q (q (q (q (q (q (w 0x2607e80088033 0x442009c0130221 0x4bc18f40bd817a 0x21e043832c818f) (w 0x1160d381830089 0x7b2066c12d0325 0xcb2068c10d007e 0x96419140d38196)) (q (w 0x1dc1814087810e 0x23c04a4077810e 0xc60298030810f 0x6ac1be802b0145) (w 0xaaa015c37702c6 0x76c0b3408f8626 0x8440d88000812b 0x60f080bf047e))) (q (q (w 0x16c03d806b05e5 0x6bc19a406b8022 0x1fa035c07700d6 0x16c03581ad0022) (w 0xc4c1ab401180ee 0x21a02dc1ad00ce 0x4402d800f00ae 0xdd4054400f80ee)) (q (w 0xbcc04e8019004a 0x1dc00781370006 0x8418982fa8007 0x1dc0078003035a) (w 0x95400e80b48007 0x51401940038006 0x2b403b400f8416 0x38c02580228023)))) (q (q (q (w 0x6605c80d701d6 0x8615f808d0555 0x8e15c80910555 0x2fa012c1d70171) (w 0x85405f403383c2 0x15e07380be8097 0x2fa02dc093017d 0x3bc05f40678426)) (q (w 0x1ee05880be80d7 0x2aa03fc0af017d 0x2ec05040878176 0xd5c1bb8160811b) (w 0x12e02582448123 0x461bb80110551 0x242049c1dd0129 0x1e006800b000e))) (q (q (w 0x6ac053810d0056 0x360d580688017 0x25614e806b0465 0x2860c1814301b9) (w 0xab200dc01b0119 0x1a028c32100a2 0x69c086801f0072 0xe602d80a8803f)) (q (w 0x16e03f80710179 0x1c61478043052d 0x2605b80090141 0x8d40db801b03f5) (w 0x47c004401b81be 0xddc0c181a900c6 0x844110801a8013 0xddc05283328037))))) (q (q (q (q (w 0x17612c805d04b2 0x6c031c0430661 0x35c062803300ff 0x340458006811b) (w 0xec0048319005e 0x43c198400984ae 0xea017c07f0086 0xad415381c7011a)) (q (w 0x6f40048313037a 0xc62004c05d04b2 0xcc203fc313033a 0x45c12182110136) (w 0xad40258055035e 0x2403f8313035e 0xc7a004c25900ba 0x9640048335003e))) (q (q (w 0x59c0be80d08097 0x1a02ac13300d2 0x1760ef807901e2 0xaac021834d0679) (w 0xf4010802c80f3 0xa403581df0126 0x14c08c8031053a 0x17c13240298556)) (q (w 0xd3419e81450052 0x6f4016c2ab00f2 0x240258259066a 0x3fa01ec00901fe) (w 0xf40d6804b80aa 0x240de8259066a 0x3fc0458092807b 0x4cc034800680bf)))) (q (q (q (w 0x12c19a406980ea 0x12e0de800904b2 0x99401881950539 0x12c0d3831f0112) (w 0xae415581190246 0x96419a803d00be 0x15201ec1bd0012 0xf40de804b835a)) (q (w 0x3fc12c8009066a 0x18c15340098012 0x11a01ec0510382 0x35c06280330036) (w 0x9fc0af4047837a 0xbd40bb814502ca 0x6403080c700e2 0x5d41188209002e))) (q (q (w 0x874003823702e2 0x94c0ec807d04a2 0x35c07280c90352 0x13a00bc0b90036) (w 0x6c00b80c70386 0x5e0de80b90352 0x5c153802f0631 0x240de80470066)) (q (w 0xdba00bc2410352 0x86c02840198352 0xccc0d480190382 0xcc120801706ee) (w 0x660678250802f 0x6417a80430551 0xcc05c801b06ee 0x1040048047018e)))))) (q (q (q (q (q (w 0xf200cc1bd002e 0x64019809f0436 0x5e0de80170082 0x661a281c10635) (w 0x5c00480ed0611 0x5e00b833506a2 0x6e0ed81dd0089 0x24017c0d50611)) (q (w 0x4e402b80e28013 0x5c1898008807b 0x5c0568008802f 0x5e06a82e48013) (w 0x11600f8041866a 0x20c061805f0341 0x10418f8183034e 0x6c0344047805e))) (q (q (w 0x25200dc1a703a2 0xfc132817b0062 0x6c18f834d0112 0xbc08c80410442) (w 0xba00dc0670556 0x6c07f403184ae 0x6e01782b90246 0x5cc14182630029)) (q (w 0xd2200ac2ab0232 0xcf400a80470062 0xbc00482b90036 0x10402c80fe802b) (w 0xa200dc015005e 0xc7c02981450322 0x1041558009003e 0x6c19e80ff005e)))) (q (q (q (w 0x99200ac02f002a 0x11418f828b019a 0x2415c8023009a 0xaac00a802f0232) (w 0x7c016831e8013 0x24017804103ae 0xfa004c02f01fe 0x560d6804b021a)) (q (w 0xcd401780ff0012 0xf409b4009802e 0x6e1378008802f 0xc6a014c0330011) (w 0xddc00883390086 0xa4108801b0023 0x86c008401b8012 0x24014801b047a))) (q (q (w 0x32a008c32d0013 0xa92004c0110012 0x20402e401180ee 0x69c0e880688037) (w 0xa9400183028053 0x86c17d402d8012 0xf6004809c805f 0x21201fc00900c9)) (q (w 0x2405940438012 0x4e0048012808b 0xa00ec0090039 0x2401c40038012) (w 0x26004805a8073 0xd0a01dc03b0691 0x4e10d802f0026 0x102017c0330081))))) (q (q (q (q (w 0x96404c404784de 0x64007404b8082 0xc6c04b801d0532 0x12c00983770672) (w 0xccc0178041008e 0x104065804106ee 0x1140028086801f 0xcf41bb8338800b)) (q (w 0x75c00d40198026 0x3c05680148037 0x1a00ac257004e 0xac0eb81d9001a) (w 0xaac189800e800f 0xc22006c011002a 0xb40478003015a 0x1ba001c00f001a))) (q (q (w 0x1b407d804300f6 0xe401f80910312 0x26009803d0012 0x3d401180350181) (w 0x264184400d80e6 0xc4c00482fa8023 0x5600781e30076 0xd409880490009)) (q (w 0xc7c0748021028a 0x75c012800700fa 0x160098073003e 0x1e00c800d063d) (w 0x64002801f0626 0x3c00a81e30076 0xa40058006800b 0x5400281df0036)))) (q (q (w 0x1600781e30076 0x14008831301a9 0xc4069800f0006 0xcb2002c00f0626) (w 0x3c00180050002 0x6ec004803a8003 0x5c00781e3006e 0x3c000803705f6)) (w 0x401b8033065a 0x1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2668248 : (runProg 5 (evenMask 217) (s2668248,get4 s2668248 0) p2668248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h36 h44 h59 h63 h64 h80 h81 h92 h94 h120 h122
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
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
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2668248 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2639,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z648,Z3712,Z648,Z648⟩,⟨(R (R Z1312 u25 25) u58 58),Z4068,(R (R Z1312 u25 25) u58 58),(R (R Z1312 u25 25) u58 58)⟩,(R u120 Z2057 120)⟩,⟨⟨(R u65 Z117 65),(R u120 Z2790 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,Z3920,Z920,Z920⟩,⟨(R u85 Z1488 85),Z4122,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R Z2219 u123 123)⟩,⟨⟨(R Z405 u80 80),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1014,Z3981,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4149 u51 51),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2341⟩,⟨⟨Z507,Z3328,Z507,Z507⟩,⟨Z1199,Z4029,Z1199,Z1199⟩,(R u37 (R Z1888 u5 5) 37),Z2421⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z722 u94 94),Z3830,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z4076 u60 60),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2106 121)⟩,⟨⟨(R u65 Z129 65),(R u120 Z2794 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z930 u81 81),(R Z3933 u51 51),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1584,(R Z4127 u43 43),Z1584,Z1584⟩,Z2252⟩,⟨⟨Z459,(R u121 Z3138 121),Z459,Z459⟩,⟨(R u85 Z1066 85),Z3990,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1757,(R Z4165 u60 60),Z1757,Z1757⟩,Z2356⟩,⟨⟨Z546,Z3439,Z546,Z546⟩,⟨Z1222,(R Z4043 u51 51),Z1222,Z1222⟩,(R u101 Z1933 101),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z2684 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z789,Z3897,Z789,Z789⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z4090 u51 51),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R (R Z2139 u41 41) u44 44)⟩,⟨⟨(R u36 Z159 36),(R (R u120 Z2910 120) u128 128),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z971,Z3946,Z971,Z971⟩,⟨(R Z1603 u127 127),Z4133,(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2261⟩,⟨⟨Z474,(R (R (R Z3207 u94 94) u122 122) u128 128),Z474,Z474⟩,⟨(R u85 Z1108 85),Z4001,(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R (R Z1791 u43 43) u51 51),Z2367⟩,⟨⟨Z558,Z3570,Z558,Z558⟩,⟨(R u120 Z1228 120),(R (R Z4055 u27 27) u43 43),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u101 Z1986 101),(R Z2537 u81 81)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 (R u85 Z2745 85) 101),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z3911 u51 51),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1406,Z4115,Z1406,Z1406⟩,(R Z2164 u122 122)⟩,⟨⟨Z178,(R u121 Z2944 121),Z178,Z178⟩,⟨(R Z985 u81 81),(R Z3958 u60 60),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z4141 u51 51),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,(R Z2273 u100 100)⟩,⟨⟨Z491,(R u64 (R u63 Z3274 63) 64),Z491,Z491⟩,⟨(R u85 Z1166 85),(R Z4018 u27 27),(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R Z1814 u100 100),Z2375⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3663,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u121 Z1274 121),(R Z4060 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2035 u56 56),(R Z2567 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2641 u123 123),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z670 u69 69),Z3715,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z4069 u43 43),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u65 Z118 65),(R u120 Z2791 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,Z3925,Z926,Z926⟩,⟨Z1512,(R Z4124 u43 43),Z1512,Z1512⟩,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1019,Z3983,Z1019,Z1019⟩,⟨(R u36 Z1724 36),(R (R Z4151 u51 51) u60 60),(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2342⟩,⟨⟨Z512,Z3339,Z512,Z512⟩,⟨Z1216,(R Z4031 u60 60),Z1216,Z1216⟩,(R u101 Z1895 101),Z2435⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u36 Z2663 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z723 u80 80) u94 94),Z3868,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4077,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2112⟩,⟨⟨(R u65 Z130 65),Z2797,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z932 u81 81),(R Z3937 u60 60),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1585,(R Z4128 u43 43),Z1585,Z1585⟩,Z2255⟩,⟨⟨Z463,(R u121 Z3150 121),Z463,Z463⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z3995,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,Z1758,Z2358⟩,⟨⟨Z548,Z3509,Z548,Z548⟩,⟨(R u120 Z1223 120),(R Z4047 u60 60),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u101 Z1936 101),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z2686 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z794,Z3898,Z794,Z794⟩,⟨(R (R Z1391 u92 92) u123 123),Z4094,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58)⟩,⟨⟨(R u36 Z160 36),(R (R u120 Z2911 120) u128 128),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z980,(R Z3951 u43 43),Z980,Z980⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z4134 u51 51),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,Z2265⟩,⟨⟨Z475,(R (R (R Z3210 u94 94) u122 122) u128 128),Z475,Z475⟩,⟨(R u85 Z1109 85),Z4006,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z1808,Z2369⟩,⟨⟨Z565,Z3651,Z565,Z565⟩,⟨(R u121 Z1265 121),(R Z4056 u27 27),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u101 Z1995 101),Z2541⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 (R u85 Z2746 85) 101),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3913,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1408,(R Z4117 u51 51),Z1408,Z1408⟩,(R Z2166 u122 122)⟩,⟨⟨(R Z190 u100 100),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z989,Z3961,Z989,Z989⟩,⟨(R u37 (R u1 Z1672 1) 37),Z4143,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2325⟩,⟨⟨Z499,Z3321,Z499,Z499⟩,⟨(R u85 Z1168 85),Z4019,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R Z1815 u100 100),Z2409⟩,⟨⟨(R Z615 u92 92),Z3665,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u121 Z1277 121),(R (R Z4062 u27 27) u60 60),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u120 Z2045 120),(R Z2588 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2642 u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z718 u80 80) u94 94),Z3776,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4071,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 Z2096 121)⟩,⟨⟨(R u65 Z126 65),(R u120 Z2792 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z927,(R Z3930 u43 43),Z927,Z927⟩,⟨Z1580,(R Z4125 u43 43),Z1580,Z1580⟩,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1060 85),(R Z3985 u27 27),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u36 Z1726 36),(R Z4152 u51 51),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2346⟩,⟨⟨Z541,Z3433,Z541,Z541⟩,⟨(R u120 Z1217 120),Z4035,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u101 Z1901 101),(R Z2482 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2674 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z783,Z3875,Z783,Z783⟩,⟨Z1384,(R Z4083 u43 43),Z1384,Z1384⟩,Z2117⟩,⟨⟨Z141,(R u120 Z2838 120),Z141,Z141⟩,⟨Z936,Z3938,Z936,Z936⟩,⟨Z1587,(R (R Z4130 u43 43) u60 60),Z1587,Z1587⟩,Z2256⟩,⟨⟨Z471,(R (R Z3205 u122 122) u128 128),Z471,Z471⟩,⟨(R u85 Z1103 85),(R Z3997 u43 43),(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R Z1760 u100 100),Z2365⟩,⟨⟨Z554,Z3512,Z554,Z554⟩,⟨(R u120 Z1226 120),(R Z4050 u27 27),(R u120 Z1226 120),(R u120 Z1226 120)⟩,(R u101 Z1937 101),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z2691 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,(R Z3908 u43 43),Z795,Z795⟩,⟨(R Z1393 u123 123),(R Z4098 u60 60),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58)⟩,⟨⟨(R u36 Z161 36),(R u121 Z2939 121),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z982,Z3952,Z982,Z982⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z4138 u60 60),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2268⟩,⟨⟨Z478,(R u64 (R u63 Z3267 63) 64),Z478,Z478⟩,⟨(R u85 Z1156 85),(R Z4011 u60 60),(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z1811,Z2370⟩,⟨⟨(R Z590 u44 44),Z3653,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 Z1268 121),(R Z4057 u27 27),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u101 Z1998 101),(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2753,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z883,(R Z3915 u60 60),Z883,Z883⟩,⟨Z1411,Z4119,Z1411,Z1411⟩,(R Z2167 u122 122)⟩,⟨⟨Z288,(R (R (R Z3099 u122 122) u123 123) u128 128),Z288,Z288⟩,⟨Z1012,Z3966,Z1012,Z1012⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z4145 u60 60),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2329⟩,⟨⟨Z502,Z3322,Z502,Z502⟩,⟨(R u85 Z1170 85),(R Z4024 u43 43),(R u85 Z1170 85),(R u85 Z1170 85)⟩,(R (R u36 Z1842 36) u44 44),Z2413⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3690,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1288,(R Z4063 u27 27),Z1288,Z1288⟩,(R u120 Z2051 120),(R Z2589 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2644 u123 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z3783,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z4072 u51 51),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u65 Z128 65),(R u120 Z2793 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z929,Z3931,Z929,Z929⟩,⟨Z1582,(R (R Z4126 u43 43) u51 51),Z1582,Z1582⟩,Z2250⟩,⟨⟨(R u65 Z447 65),(R u121 Z3137 121),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1062 85),Z3987,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1755,(R Z4157 u60 60),Z1755,Z1755⟩,Z2348⟩,⟨⟨Z542,Z3436,Z542,Z542⟩,⟨Z1219,(R Z4040 u43 43),Z1219,Z1219⟩,(R u101 (R Z1904 u69 69) 101),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z2678 120),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z784,Z3895,Z784,Z784⟩,⟨(R (R Z1389 u92 92) u123 123),Z4086,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58)⟩,⟨⟨Z158,(R u120 Z2839 120),Z158,Z158⟩,⟨Z970,Z3941,Z970,Z970⟩,⟨Z1591,(R Z4131 u43 43),Z1591,Z1591⟩,Z2259⟩,⟨⟨Z472,(R (R (R Z3206 u94 94) u122 122) u128 128),Z472,Z472⟩,⟨(R u85 Z1106 85),Z3999,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R Z1761 u100 100),Z2366⟩,⟨⟨Z557,Z3564,Z557,Z557⟩,⟨(R u120 Z1227 120),(R Z4054 u27 27),(R u120 Z1227 120),(R u120 Z1227 120)⟩,(R u37 Z1959 37),(R u121 Z2516 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 (R u85 Z2736 85) 101),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z796,Z3910,Z796,Z796⟩,⟨Z1405,(R Z4114 u43 43),Z1405,Z1405⟩,Z2156⟩,⟨⟨Z172,(R u121 Z2941 121),Z172,Z172⟩,⟨(R Z984 u81 81),Z3953,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z4139,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R Z2271 u100 100)⟩,⟨⟨Z488,(R u64 (R u63 Z3268 63) 64),Z488,Z488⟩,⟨(R u85 Z1157 85),Z4013,(R u85 Z1157 85),(R u85 Z1157 85)⟩,(R Z1813 u100 100),Z2371⟩,⟨⟨(R Z591 u44 44),Z3660,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u121 Z1271 121),(R (R Z4058 u27 27) u51 51),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u36 Z2029 36),(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2770,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z898,Z3918,Z898,Z898⟩,⟨(R u85 Z1487 85),(R Z4121 u60 60),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2217 u123 123)⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1013,(R Z3978 u60 60),Z1013,Z1013⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4146,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2335⟩,⟨⟨Z506,Z3327,Z506,Z506⟩,⟨Z1182,Z4025,Z1182,Z1182⟩,(R (R u36 Z1844 36) u44 44),Z2415⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3708,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1311 u25 25) u58 58),Z4066,(R (R Z1311 u25 25) u58 58),(R (R Z1311 u25 25) u58 58)⟩,(R u120 Z2053 120),(R Z2591 u122 122)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2668248 ok2668248)
