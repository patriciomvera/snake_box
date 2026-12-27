import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2752224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 105014166282391) (lf 16643981379) (lf 105014166282391) (lf 105014166282391)) (lf 4228309039) (lf 1013431976714698912)) (node (node (lf 11342520455) (lf 3391845) (lf 11342520455) (lf 11342520455)) (lf 125905424130181) (lf 647245) (lf 136905372803241)) (node (node (lf 46730922074131) (lf 10201096216) (lf 46730922074131) (lf 46730922074131)) (lf 11879686309) (lf 16174948559) (lf 9445818464107210014928)) (node (node (lf 1261025489527685140) (lf 15435874339) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1387141674136010772) (lf 68725987057741) (lf 141304224686305))) (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 53328528793617) (lf 14362173526) (lf 53328528793617) (lf 53328528793617)) (lf 1597507) (lf 1603340847750348836)) (node (node (lf 9887797121271134789636) (lf 3441009) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005338443943) (lf 1925339) (lf 68726792429645)) (node (node (lf 86321931657363) (lf 98966515908636) (lf 86321931657363) (lf 86321931657363)) (lf 4228243471) (lf 14295916691) (lf 843863)) (node (node (lf 32437673631771) (lf 117659019165736) (lf 32437673631771) (lf 32437673631771)) (lf 136901614280873) (lf 123709890863261) (lf 3358983))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954577) (lf 136354743648356) (lf 123705863954577) (lf 123705863954577)) (lf 14295801989) (lf 1071984270166999206)) (node (node (lf 927837190414786694) (lf 3416479) (lf 927837190414786694) (lf 927837190414786694)) (lf 92919941079177) (lf 14832738501) (lf 9298240007368015970476)) (node (node (lf 6641530511650192507012) (lf 92369580261406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62125695688745) (lf 120960574963860) (lf 16846119099)) (node (node (lf 33537050976269) (lf 12080472116) (lf 33537050976269) (lf 33537050976269)) (lf 12550824091) (lf 53332690001951) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (lf 1859747) (lf 127008023044231) (lf 136904835916005)) (node (node (lf 1204243) (lf 116557896908816) (lf 1204243) (lf 1204243)) (lf 1433773) (lf 14027448463) (lf 16040714415)) (node (node (lf 84023517546404981246148614) (lf 12080021539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 132503030833297) (lf 14967087323) (lf 17249034479)) (node (node (lf 8117414155484147122316) (lf 16912449590) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 95509714816837451367415836) (lf 14967038159) (lf 3326245)))) (node (node (node (node (lf 286739) (lf 3424565) (lf 286739) (lf 286739)) (node (lf 8191075032088930599054) (lf 117661971955796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819325087) (lf 1153045214430625952)) (node (node (lf 92919001325701) (lf 3539301) (lf 92919001325701) (lf 92919001325701)) (lf 6641602578041397330052) (lf 745551) (lf 893035)) (node (node (lf 15944596496389) (lf 123155503644696) (lf 15944596496389) (lf 15944596496389)) (lf 12684992677) (lf 15101206733) (lf 9445818464106941382832)) (node (node (lf 84122774184073) (lf 1925283) (lf 84122774184073) (lf 84122774184073)) (lf 99517816152213) (lf 68725718556701) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 2214830097) (lf 138552827412566) (lf 2214830097) (lf 2214830097)) (lf 1630403) (lf 130307497435301)) (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 1035923583082487970) (lf 6241787981) (lf 110016824868412175078228012)) (node (node (lf 117108525670547) (lf 116558702215196) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 8043744303020015894674) (lf 25233924200)) (node (node (lf 87421711769747) (lf 15771959336) (lf 87421711769747) (lf 87421711769747)) (lf 136351858458792) (lf 139103053717661) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 123705863905425) (lf 131956831289446) (lf 123705863905425) (lf 123705863905425)) (lf 125908377182341) (lf 1908841)) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 101716168319113) (lf 14832738445) (lf 62129856897071)) (node (node (lf 30238247673875) (lf 13087522846) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 1761367) (lf 208915598770236)) (node (node (lf 85837127537679366701088780) (lf 138550545711156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4094124085) (lf 123710025195735) (lf 3473689))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (lf 29139809902597) (lf 13356277897) (lf 16175145191)) (node (node (lf 10134659219) (lf 126453501706256) (lf 10134659219) (lf 10134659219)) (lf 1532079) (lf 16040845519) (lf 62129722695761)) (node (node (lf 87421443301511) (lf 548899) (lf 87421443301511) (lf 87421443301511)) (lf 1080961229026328720) (lf 14967070875) (lf 140754267521214)) (node (node (lf 34636696870935) (lf 14362894422) (lf 34636696870935) (lf 34636696870935)) (lf 103915996946589) (lf 1843297) (lf 3309863)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 14227955796) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4228358177) (lf 59930430971973)) (node (node (lf 10268844169) (lf 3309933) (lf 10268844169) (lf 10268844169)) (lf 30239724216359) (lf 1695949) (lf 1925347)) (node (node (lf 46730922074117) (lf 15771828248) (lf 46730922074117) (lf 46730922074117)) (lf 15906218125) (lf 132505178579089) (lf 2056371)) (node (node (lf 101715631349909) (lf 16644333688) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163571364) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 53328528744465) (lf 15772418144) (lf 53328528744465) (lf 53328528744465)) (lf 55531042086981) (lf 1062975421309026468)) (node (node (lf 43432789811215) (lf 3424633) (lf 43432789811215) (lf 43432789811215)) (lf 26940786647049) (lf 7315497029) (lf 139104396091597)) (node (node (lf 117108525703317) (lf 126454307012636) (lf 117108525703317) (lf 117108525703317)) (lf 11745419407) (lf 186923151433748) (lf 17181909176)) (node (node (lf 120407060603027) (lf 12080037940) (lf 120407060603027) (lf 120407060603027)) (lf 4228358203) (lf 9298167940976811344028) (lf 3457297))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 1008894837821472912) (lf 16108052592) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 14430101703) (lf 66528037642343)) (node (node (lf 114909770817677) (lf 86871082516496) (lf 114909770817677) (lf 114909770817677)) (lf 8560118009301034123428) (lf 6376005711) (lf 16175194343)) (node (node (lf 47830836387863) (lf 125354929586206) (lf 47830836387863) (lf 47830836387863)) (lf 7583703081) (lf 122060220809414) (lf 141304224653533)) (node (node (lf 88521223397525) (lf 14362001462) (lf 88521223397525) (lf 88521223397525)) (lf 4094074925) (lf 15101321431) (lf 3293467))) (node (node (node (lf 22541666164741) (lf 3342687) (lf 22541666164741) (lf 22541666164741)) (lf 55528894341157) (lf 15637979273) (lf 15638257833)) (node (node (lf 10403111059) (lf 138548129792016) (lf 10403111059) (lf 10403111059)) (lf 1053944579064430754) (lf 62128917192783) (lf 13577312605488510992432)) (node (node (lf 118208171532423) (lf 14227767331) (lf 118208171532423) (lf 118208171532423)) (lf 837768498751226002) (lf 53332555817045) (lf 17249050873)) (node (node (lf 52231030431767) (lf 15302418532) (lf 52231030431767) (lf 52231030431767)) (lf 851282596235411612) (lf 12986944728738600452128) (lf 3424553)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 53328528793629) (lf 138552693194836) (lf 53328528793629) (lf 53328528793629)) (lf 175926021685280) (lf 1603340847951945796)) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (lf 56628540153895) (lf 1695939) (lf 62129722662989)) (node (node (lf 46732801122309) (lf 86871887822876) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 132506252353681) (lf 137454121795762)) (node (node (lf 828746454143238280) (lf 11274731560) (lf 828746454143238280) (lf 828746454143238280)) (lf 846777897163456660) (lf 123709890928845) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 88521357631633) (lf 126459138850916) (lf 88521357631633) (lf 88521357631633)) (lf 14295867589) (lf 128108608413863)) (node (node (lf 96217938927759) (lf 3539321) (lf 96217938927759) (lf 96217938927759)) (lf 10920940888539839889416) (lf 14027432133) (lf 130307497500845)) (node (node (lf 99516339626117) (lf 136349911810076) (lf 99516339626117) (lf 99516339626117)) (lf 16040452239) (lf 121510330785989) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 117659824472116) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 1826911) (lf 3227925))) (node (node (node (lf 11208302727) (lf 3391829) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 16913358972) (lf 319523) (lf 319523)) (lf 14430036103) (lf 62129454227497)) (node (node (lf 7674638247921714299016) (lf 98965710602256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8560118009301034107016) (lf 100949364644900102929432590) (lf 16175194287)) (node (node (lf 30238650327059) (lf 136350046027806) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849705) (lf 999917328870719638) (lf 1153060609606910140)) (node (node (lf 6936696433977169445004) (lf 876598) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8389107757) (lf 15101321375) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3473761) (lf 84122371432583) (lf 84122371432583)) (lf 99517413531813) (lf 1044949476048404616) (lf 16712016101)) (node (node (lf 7748434236364146507923) (lf 10939990040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288702989) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 963857191877664902) (lf 15033172003) (lf 963857191877664902) (lf 963857191877664902)) (lf 169328817643556) (lf 68725718605853) (lf 17249018081)) (node (node (lf 86441664369572614550765582) (lf 1925187) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1135011022027194524) (lf 141302345490641) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 87421577519247) (lf 16644595832) (lf 87421577519247) (lf 87421577519247)) (lf 4228309023) (lf 1153045214564941984)) (node (node (lf 84122371432581) (lf 3424613) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499013) (lf 630851) (lf 16175145129)) (node (node (lf 29139004465171) (lf 13087473688) (lf 29139004465171) (lf 29139004465171)) (lf 12685025453) (lf 14027448465) (lf 9445818464107210014896)) (node (node (lf 1261021641035644936) (lf 15436374118) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 103916265447603) (lf 53332555702301) (lf 141303956250849))) (node (node (node (lf 872488965) (lf 3277119) (lf 872488965) (lf 872488965)) (node (lf 6509830175) (lf 15772336214) (lf 6509830175) (lf 6509830175)) (lf 565315) (lf 13134568226422339960868)) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (lf 127004935774343) (lf 1053962173398220994) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 10469425180) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 14698602707) (lf 843831)) (node (node (lf 50029859676187) (lf 123156577386536) (lf 50029859676187) (lf 50029859676187)) (lf 136901614280857) (lf 139103322218653) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521223381137) (lf 138553766936676) (lf 88521223381137) (lf 88521223381137)) (lf 15369543813) (lf 1044962122311188646)) (node (node (lf 927837191354310790) (lf 3441021) (lf 927837191354310790) (lf 927837191354310790)) (lf 101716705222823) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 7822122132367603810436) (lf 98966650126366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719377) (lf 117112082825364) (lf 2072701)) (node (node (lf 51129237020685) (lf 15772057652) (lf 51129237020685) (lf 51129237020685)) (lf 16845856923) (lf 53332689936415) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (lf 1351717) (lf 8486466157489704943750) (lf 15638257893)) (node (node (lf 1543675923) (lf 117657408552976) (lf 1543675923) (lf 1543675923)) (lf 1417379) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 84023517546408279781031942) (lf 12080930868) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 132503030800529) (lf 14832853203) (lf 17248936159)) (node (node (lf 8117414157133615890572) (lf 14227767363) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103916399665309) (lf 122609976598687) (lf 3211559)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819226783) (lf 15504023779)) (node (node (lf 10268778629) (lf 3359079) (lf 10268778629) (lf 10268778629)) (lf 8412490009117514285188) (lf 876623) (lf 909419)) (node (node (lf 29139004497941) (lf 125354526933016) (lf 29139004497941) (lf 29139004497941)) (lf 11611185293) (lf 16174948557) (lf 9445818463007429755056)) (node (node (lf 101715094462613) (lf 16107044899) (lf 101715094462613) (lf 101715094462613)) (lf 103916265447589) (lf 105181121517887267174711324) (lf 3195139))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 53328528777233) (lf 125359358771296) (lf 53328528777233) (lf 53328528777233)) (lf 1728707) (lf 1062977070778040516)) (node (node (lf 112710479093893) (lf 3252619) (lf 112710479093893) (lf 112710479093893)) (lf 1035923583015338118) (lf 7315529805) (lf 139104396091621)) (node (node (lf 117110136283283) (lf 117658213859356) (lf 117110136283283) (lf 117110136283283)) (lf 11879702671) (lf 1744981) (lf 141303956185273)) (node (node (lf 102815008792731) (lf 131952670539816) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458776) (lf 139103053652125) (lf 3244301))) (node (node (node (lf 1543626759) (lf 3359055) (lf 1543626759) (lf 1543626759)) (node (lf 725166411895472272) (lf 136354877866086) (lf 725166411895472272) (lf 725166411895472272)) (lf 8412670172895966150788) (lf 62129454243941)) (node (node (lf 82209907429036952849055752) (lf 3383707) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128105521160357) (lf 15906480269) (lf 62129856700463)) (node (node (lf 47830433718291) (lf 116558836432926) (lf 47830433718291) (lf 47830433718291)) (lf 3288702993) (lf 52232641372183) (lf 208915598639164)) (node (node (lf 85837127663781805736280084) (lf 548918) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124061) (lf 15101321435) (lf 3490073))) (node (node (node (lf 13745036271623) (lf 3211615) (lf 13745036271623) (lf 13745036271623)) (lf 55528894308389) (lf 15638077639) (lf 132506789404841)) (node (node (lf 10403094675) (lf 15771762704) (lf 10403094675) (lf 10403094675)) (lf 1925295) (lf 16040714383) (lf 62129722695729)) (node (node (lf 118208171548823) (lf 1597475) (lf 118208171548823) (lf 118208171548823)) (lf 12550840499) (lf 14698569883) (lf 140754267390142)) (node (node (lf 52228882915351) (lf 15033172035) (lf 52228882915351) (lf 52228882915351)) (lf 139100905971885) (lf 53332555735073) (lf 3326247)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 1318945) (lf 15772319828) (lf 1318945) (lf 1318945)) (lf 4094042145) (lf 59930430971941)) (node (node (lf 11342585993) (lf 3342701) (lf 11342585993) (lf 11342585993)) (lf 25841275035655) (lf 1679555) (lf 2056427)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488437388) (lf 16175079633) (lf 1859795)) (node (node (lf 101715094446217) (lf 16912449571) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571348) (lf 139103053766869) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 6509830169) (lf 131956428636256) (lf 6509830169) (lf 6509830169)) (lf 55531042021381) (lf 1062977070777794724)) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (lf 57727649128457) (lf 5167947789) (lf 139104396091565)) (node (node (lf 99516071190661) (lf 10469859356) (lf 99516071190661) (lf 99516071190661)) (lf 16040452263) (lf 186922681532436) (lf 16712007864)) (node (node (lf 120409073901723) (lf 12080144436) (lf 120409073901723) (lf 120409073901723)) (lf 4094124059) (lf 9298167940976811278492) (lf 3490065))) (node (node (node (lf 79187223900077411688054791) (lf 3260753) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1008894837687255184) (lf 16643981419) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 15503843527) (lf 62129454243881)) (node (node (lf 114910844690577) (lf 9663963152) (lf 114910844690577) (lf 114910844690577)) (lf 8560081976655523119240) (lf 7449747535) (lf 132507192058063)) (node (node (lf 30238247673863) (lf 126454441230366) (lf 30238247673863) (lf 30238247673863)) (lf 62125695639569) (lf 122060220809366) (lf 141304224522429)) (node (node (lf 103914654638235) (lf 15033172022) (lf 103914654638235) (lf 103914654638235)) (lf 4094074909) (lf 123710025162911) (lf 3391773))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (lf 55528894275589) (lf 15638077577) (lf 136905372803301)) (node (node (lf 12013723795) (lf 85772107743256) (lf 12013723795) (lf 12013723795)) (lf 1417261) (lf 53331750412305) (lf 13577312605488510795824)) (node (node (lf 711652314142883974) (lf 14228414548) (lf 711652314142883974) (lf 711652314142883974)) (lf 1482805) (lf 68725987057755) (lf 17249050865)) (node (node (lf 86441664234464075638292494) (lf 15435874371) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1135011022429913260) (lf 1585320401457250336) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 2214846489) (lf 123159664394326) (lf 2214846489) (lf 2214846489)) (lf 1441185969645944864) (lf 1603340847951945764)) (node (node (lf 24740957921293) (lf 3309935) (lf 24740957921293) (lf 24740957921293)) (lf 56627600613383) (lf 1794255) (lf 62129722662957)) (node (node (lf 83417800140907063963435012) (lf 10469269532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719375) (lf 8855446076609906966672) (lf 991335)) (node (node (lf 828750302635278472) (lf 11274838056) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638307581975) (lf 139103322218709) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 123705863954589) (lf 15301697636) (lf 123705863954589) (lf 123705863954589)) (lf 15369609413) (lf 127008828350631)) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (lf 10920940892388331929608) (lf 14832771277) (lf 139104127393965)) (node (node (lf 117108525670533) (lf 138548935098396) (lf 117108525670533) (lf 117108525670533)) (lf 8781505959783715618958) (lf 121510330785941) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 123157382692916) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107379) (lf 53332690034775) (lf 3277077))) (node (node (node (lf 13355786375) (lf 3424597) (lf 13355786375) (lf 13355786375)) (node (lf 1351843) (lf 136355548954736) (lf 1351843) (lf 1351843)) (lf 15503777927) (lf 66527500738601)) (node (node (lf 7674638256168252850316) (lf 9664118800) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 368675) (lf 14027448519) (lf 132507191861423)) (node (node (lf 30238650327047) (lf 138549069316126) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 1794139) (lf 1153060609606779068)) (node (node (lf 8117288054694580748428) (lf 1925174) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8389107741) (lf 14967070935) (lf 3359007))) (node (node (node (lf 92918464454791) (lf 3490145) (lf 92918464454791) (lf 92918464454791)) (lf 125905692598437) (lf 127556637982856) (lf 136904835899561)) (node (node (lf 1220629) (lf 92369177608216) (lf 1220629) (lf 1220629)) (lf 7315267629) (lf 12396644407632502292496) (lf 141303419363537)) (node (node (lf 1253401) (lf 15033720928) (lf 1253401) (lf 1253401)) (lf 169328817643540) (lf 53332555767885) (lf 17248952545)) (node (node (lf 88521357615255) (lf 1925315) (lf 88521357615255) (lf 88521357615255)) (lf 1564735) (lf 141302345490593) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 286725) (lf 286725)) (node (lf 105014032031887) (lf 16912449603) (lf 105014032031887) (lf 105014032031887)) (lf 4228243487) (lf 9445746397716005126304)) (node (node (lf 92918464454789) (lf 3457381) (lf 92918464454789) (lf 92918464454789)) (lf 125906229502117) (lf 745549) (lf 16712016041)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 11879686285) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 1261025489527685128) (lf 1925155) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973740197) (lf 68725987057693) (lf 1157563659344281824))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1409359877) (lf 1409359877)) (node (lf 2214830105) (lf 131955757547606) (lf 2214830105) (lf 2214830105)) (lf 581699) (lf 130307766132933)) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (lf 127005338427527) (lf 1679437) (lf 110016382146554406048989228)) (node (node (lf 117108257235091) (lf 10469531676) (lf 117108257235091) (lf 117108257235091)) (lf 91277957943850287122137102) (lf 14430134419) (lf 712759)) (node (node (lf 10404369013426366930962) (lf 125355600674856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 136901614182553) (lf 139103053717709) (lf 3178761))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 123705863938201) (lf 15435915366) (lf 123705863938201) (lf 123705863938201)) (lf 125908377247941) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (lf 101716168335497) (lf 13758931085) (lf 1957999)) (node (node (lf 1237015) (lf 10603642910) (lf 1237015) (lf 1237015)) (lf 7583703087) (lf 990909030104334484) (lf 68726792364093)) (node (node (lf 51131384569877) (lf 131953475846196) (lf 51131384569877) (lf 51131384569877)) (lf 9224227824150620029082) (lf 12913153249393756520478) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3244381) (lf 13356032135) (lf 13356032135)) (lf 29140078370853) (lf 14027382981) (lf 128108608659625)) (node (node (lf 1812111379) (lf 123154966773776) (lf 1812111379) (lf 1812111379)) (lf 1532077) (lf 16040714439) (lf 1974385)) (node (node (lf 87421443301523) (lf 442403) (lf 87421443301523) (lf 87421443301523)) (lf 797232803100295312) (lf 16846135515) (lf 17248936127)) (node (node (lf 1302559) (lf 14228676692) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 14967038111) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104910) (lf 125358553464916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 105015844126878) (lf 8634112179769926238370)) (node (node (lf 11342520453) (lf 3178861) (lf 11342520453) (lf 11342520453)) (lf 8412526037914533249156) (lf 745539) (lf 1941739)) (node (node (lf 46731190542357) (lf 126454038577176) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 14027432081) (lf 2056419)) (node (node (lf 101715631349911) (lf 16107462768) (lf 101715631349911) (lf 101715631349911)) (lf 103916265447573) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 6509830173) (lf 126458870415456) (lf 6509830173) (lf 6509830173)) (lf 1859779) (lf 1062977070778040484)) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (lf 1384489) (lf 5436448781) (lf 132507057823949)) (node (node (lf 86321931657349) (lf 123155772080156) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 51132995510293) (lf 17181909224)) (node (node (lf 120407194837147) (lf 136350717116456) (lf 120407194837147) (lf 120407194837147)) (lf 136351858360472) (lf 9298167940976811344076) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 1008894837821505688) (lf 138553901154406) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1630279) (lf 66527500755045)) (node (node (lf 114908697059469) (lf 83572547584016) (lf 114908697059469) (lf 114908697059469)) (lf 128105521225897) (lf 8707854109071898083468) (lf 13503521126143666798638)) (node (node (lf 17044108140551) (lf 117658348077086) (lf 17044108140551) (lf 17044108140551)) (lf 7583703085) (lf 1540282755446259734) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280076) (lf 1597494) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8389107771) (lf 123710025195679) (lf 3522841))) (node (node (node (lf 22541666164743) (lf 3293535) (lf 22541666164743) (lf 22541666164743)) (lf 55528088969221) (lf 14027382921) (lf 16712016103)) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (lf 1532067) (lf 8781650092566125265038) (lf 62129722499121)) (node (node (lf 118207768879239) (lf 1335363) (lf 118207768879239) (lf 118207768879239)) (lf 12148170899) (lf 9224371956933029675162) (lf 140753462083774)) (node (node (lf 52231030431771) (lf 15033983072) (lf 52231030431771) (lf 52231030431771)) (lf 139100905971869) (lf 1585320401457348688) (lf 3375401)))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1204359) (lf 1204359)) (node (lf 18144022470673) (lf 131955623329876) (lf 18144022470673) (lf 18144022470673)) (lf 1441185969645944864) (lf 57731139018789)) (node (node (lf 11342651529) (lf 3162479) (lf 11342651529) (lf 11342651529)) (lf 56628003282983) (lf 1794253) (lf 1941613)) (node (node (lf 29139004465157) (lf 136349643374616) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 15101206673) (lf 1859763)) (node (node (lf 720660063086346376) (lf 16912769148) (lf 720660063086346376) (lf 720660063086346376)) (lf 828761849185206420) (lf 121510733455517) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 6509830161) (lf 136354475212896) (lf 6509830161) (lf 6509830161)) (lf 11953868503918561476612) (lf 1892455)) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (lf 10920688686960707141640) (lf 7315628109) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 15771861020) (lf 117108257235077) (lf 117108257235077)) (lf 12819226767) (lf 1531274456545656852) (lf 140754200363192)) (node (node (lf 837756402579759250) (lf 13087703092) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228341787) (lf 9298154428528259072156) (lf 3522833))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 1335331) (lf 16644923512) (lf 1335331) (lf 1335331)) (lf 13893165191) (lf 66527500754985)) (node (node (lf 6493974569610265067656) (lf 10939924496) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8560118005452542083208) (lf 5436465167) (lf 132507192058031)) (node (node (lf 47830433718279) (lf 15771877406) (lf 47830433718279) (lf 47830433718279)) (lf 7583703057) (lf 118211594469526) (lf 139104127525053)) (node (node (lf 121506840682645) (lf 15301640246) (lf 121506840682645) (lf 121506840682645)) (lf 8389107765) (lf 15101321423) (lf 3440925))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 88255274378863047984037892) (lf 127557309087940) (lf 16175145189)) (node (node (lf 12013756563) (lf 86871619387416) (lf 12013756563) (lf 12013756563)) (lf 3288703013) (lf 62127843434513) (lf 13577312605488242360368)) (node (node (lf 963857191877664914) (lf 14362001443) (lf 963857191877664914) (lf 963857191877664914)) (lf 33538661720085) (lf 53332555816989) (lf 17249050849)) (node (node (lf 86441664369572614550798358) (lf 15436636262) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913244) (lf 1585320401323032608) (lf 3506473)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 53328528793625) (lf 125358687682646) (lf 53328528793625) (lf 53328528793625)) (lf 175926021586976) (lf 13134568226422339960868)) (node (node (lf 42333143965709) (lf 3342703) (lf 42333143965709) (lf 42333143965709)) (lf 88859811120685952352403462) (lf 1925327) (lf 68727060930637)) (node (node (lf 83418980732527781374738436) (lf 10940022812) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243495) (lf 14430150867) (lf 991319)) (node (node (lf 828750302635262088) (lf 13087604776) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396149973036613654) (lf 123709890928797) (lf 3514795))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 88521357598865) (lf 15772450916) (lf 88521357598865) (lf 88521357598865)) (lf 13758931077) (lf 131407143297191)) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (lf 10920940892388331913224) (lf 15906513101) (lf 9298240007368016167116)) (node (node (lf 117110136348821) (lf 10603487262) (lf 117110136348821) (lf 117110136348821)) (lf 1450033) (lf 121510330671253) (lf 2056411)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 53332690034719) (lf 3211543))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 1368227) (lf 138554572243056) (lf 1368227) (lf 1368227)) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 7674638256168252850312) (lf 9664225296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 483373) (lf 14966989007) (lf 16040911055)) (node (node (lf 47832447049751) (lf 11274616867) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 6376104027) (lf 1139548160517701820)) (node (node (lf 8117414157133615939732) (lf 16107044918) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810925) (lf 122610245099679) (lf 3522847))) (node (node (node (lf 9731907719) (lf 3514795) (lf 9731907719) (lf 9731907719)) (lf 99517145063557) (lf 127557309087880) (lf 15638241449)) (node (node (lf 15944596496403) (lf 98966247473176) (lf 15944596496403) (lf 15944596496403)) (lf 4094009381) (lf 12396716465226540220432) (lf 141303419363505)) (node (node (lf 13745439023113) (lf 15301640227) (lf 13745439023113) (lf 13745439023113)) (lf 169328347742228) (lf 68725987057749) (lf 141304224751857)) (node (node (lf 105014166282395) (lf 16107044931) (lf 105014166282395) (lf 105014166282395)) (lf 4228341815) (lf 141302345474257) (lf 3244331))))) (node (node (node (node (node (lf 286727) (lf 3391797) (lf 286727) (lf 286727)) (node (lf 105014031999119) (lf 16913031292) (lf 105014031999119) (lf 105014031999119)) (lf 11732412989545260630046) (lf 1153045214564843680)) (node (node (lf 9731907717) (lf 3506533) (lf 9731907717) (lf 9731907717)) (lf 125906229436549) (lf 647235) (lf 9150666052579048063144)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 1261025489527668744) (lf 1335403) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101716973740181) (lf 68725718556749) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 136353804124246) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 128108474179749)) (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (lf 783718705347707014) (lf 5436448837) (lf 110016824881924623630434348)) (node (node (lf 99516339626131) (lf 13087506460) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 14698569875) (lf 2039929)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101716906541208) (lf 121510330736797) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3293515) (lf 1543577607) (lf 1543577607)) (node (lf 123705863938193) (lf 15772467302) (lf 123705863938193) (lf 123705863938193)) (lf 117111747289221) (lf 1071983720075411622)) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (lf 97318121808009) (lf 15906611405) (lf 62129856897103)) (node (node (lf 17044108140563) (lf 10603749406) (lf 17044108140563) (lf 17044108140563)) (lf 3288703017) (lf 120960574849172) (lf 208915598770268)) (node (node (lf 51131384569869) (lf 136351522422836) (lf 51131384569869) (lf 51131384569869)) (lf 1548349) (lf 12913148743045081579550) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528357437477) (lf 15637995717) (lf 136905372803303)) (node (node (lf 1812127763) (lf 125353990062096) (lf 1812127763) (lf 1812127763)) (lf 1433763) (lf 13893165199) (lf 62129856946281)) (node (node (lf 118207768879251) (lf 1335350) (lf 118207768879251) (lf 118207768879251)) (lf 1080961229026328744) (lf 14832853147) (lf 140754267521246)) (node (node (lf 17044242358287) (lf 14362001475) (lf 17044242358287) (lf 17044242358287)) (lf 139100906021021) (lf 14966972575) (lf 3260711)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843072142) (lf 126458065109076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228358193) (lf 1876069)) (node (node (lf 92919001391241) (lf 3195245) (lf 92919001391241) (lf 92919001391241)) (lf 1368103) (lf 12175328519692063703106) (lf 1958123)) (node (node (lf 29138736029701) (lf 10201423896) (lf 29138736029701) (lf 29138736029701)) (lf 15906349229) (lf 132506252353741) (lf 2056403)) (node (node (lf 101715094462601) (lf 16643981347) (lf 101715094462601) (lf 101715094462601)) (lf 101716973625493) (lf 139103322218715) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 2214797329) (lf 15033262176) (lf 2214797329) (lf 2214797329)) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786663433) (lf 6241755205) (lf 132507057823917)) (node (node (lf 99516339658901) (lf 125354795368476) (lf 99516339658901) (lf 99516339658901)) (lf 12819226791) (lf 186923151433796) (lf 140754200363192)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 8265136760400524181660) (lf 3326221))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (node (lf 1008894837821505680) (lf 16107044971) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 12027664488512300269574) (lf 57731273498665)) (node (node (lf 114910844559503) (lf 85771570872336) (lf 114910844559503) (lf 114910844559503)) (lf 128105521160329) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 30238650343447) (lf 123155906297886) (lf 30238650343447) (lf 30238650343447)) (lf 3288670225) (lf 122609976631495) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 14227767350) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 123710025162959) (lf 3277083))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 13745036271621) (lf 13745036271621)) (lf 29140078338053) (lf 15637995657) (lf 136904835915945)) (node (node (lf 14161191059) (lf 136349106503696) (lf 14161191059) (lf 14161191059)) (lf 1925307) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 118208171532435) (lf 1597603) (lf 118208171532435) (lf 118208171532435)) (lf 12550824083) (lf 1810525) (lf 137454927200446)) (node (node (lf 52228882882575) (lf 15301640259) (lf 52228882882575) (lf 52228882882575)) (lf 139100905906333) (lf 1585320401457348640) (lf 3408169)))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 1335431) (lf 1335431)) (node (lf 2214846493) (lf 136353669906516) (lf 2214846493) (lf 2214846493)) (lf 175926021685296) (lf 59930162274341)) (node (node (lf 6198790635083801870468) (lf 3211631) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 30239321546759) (lf 1925325) (lf 68727060930661)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 16174948497) (lf 1728691)) (node (node (lf 828750302635278484) (lf 98967321215016) (lf 828750302635278484) (lf 828750302635278484)) (lf 846776247694688404) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 88521357631641) (lf 138553498501216) (lf 88521357631641) (lf 88521357631641)) (lf 11953940561512599404548) (lf 13208364209916567142438)) (node (node (lf 113809185431687) (lf 3506553) (lf 113809185431687) (lf 113809185431687)) (lf 10920940892388331929636) (lf 7315496973) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 131951865233436) (lf 117110136316053) (lf 117110136316053)) (lf 16040583343) (lf 1531274456545656852) (lf 2072827)) (node (node (lf 981886983952629915) (lf 116560312827956) (lf 981886983952629915) (lf 981886983952629915)) (lf 1414164371881811994) (lf 9298167940976408625308) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 303139) (lf 16912449643) (lf 303139) (lf 303139)) (lf 15503909063) (lf 66528037642341)) (node (node (lf 7674566190327676371080) (lf 92368640737296) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8560118009301034123400) (lf 7449862223) (lf 16175194319)) (node (node (lf 47832447000599) (lf 131951999451166) (lf 47832447000599) (lf 47832447000599)) (lf 97318524493969) (lf 122060220711062) (lf 1153060609606910172)) (node (node (lf 121506572181645) (lf 15435874358) (lf 121506572181645) (lf 121506572181645)) (lf 4094009373) (lf 123710025097375) (lf 3490077))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 88255274414894044026257412) (lf 114362498449544) (lf 132506789388457)) (node (node (lf 14161240211) (lf 10200834072) (lf 14161240211) (lf 14161240211)) (lf 4094042157) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 963853893275631750) (lf 14362632278) (lf 963853893275631750) (lf 963853893275631750)) (lf 1387141674136010772) (lf 68725718605909) (lf 17249018097)) (node (node (lf 86441664369572614550798350) (lf 876611) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1135011022429847708) (lf 141302345490653) (lf 3522857)))) (node (node (node (node (lf 873787397950718084) (lf 3326269) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2214846481) (lf 126458199326806) (lf 2214846481) (lf 2214846481)) (lf 175925887369248) (lf 1603338648727093284)) (node (node (lf 9887797121270329483268) (lf 3408241) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218610196615) (lf 1794243) (lf 68727060930605)) (node (node (lf 83418980840616371454885892) (lf 92369446043676) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7449468967) (lf 14698586323) (lf 991287)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 139103322218701) (lf 3547567))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954585) (lf 131956697071716) (lf 123705863954585) (lf 123705863954585)) (lf 15369674949) (lf 1071984270166999238)) (node (node (lf 113810124955783) (lf 3391869) (lf 113810124955783) (lf 113810124955783)) (lf 101716168335525) (lf 14027432077) (lf 8855504637150434525356)) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (lf 3288719401) (lf 120960574963908) (lf 2056379)) (node (node (lf 51129237069845) (lf 126455917625396) (lf 51129237069845) (lf 51129237069845)) (lf 12819325083) (lf 53332690001999) (lf 3227927))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (lf 127007486173319) (lf 132506789404901)) (node (node (lf 7674638256168252833928) (lf 13087408144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318609442) (lf 16040730831) (lf 16040911023)) (node (node (lf 84023517438318590189256710) (lf 11275624488) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833321) (lf 6376087579) (lf 1153060608667254972)) (node (node (lf 8117414157133615939724) (lf 16643981366) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570810909) (lf 14967070879) (lf 3227941))) (node (node (node (lf 10268778631) (lf 3539297) (lf 10268778631) (lf 10268778631)) (lf 125906229469349) (lf 127557309071496) (lf 16712081641)) (node (node (lf 29138736029715) (lf 10200989720) (lf 29138736029715) (lf 29138736029715)) (lf 7315365933) (lf 15101206735) (lf 141303419347153)) (node (node (lf 10330320810210796666888) (lf 15302156388) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 53332555767837) (lf 141304224751841)) (node (node (lf 122606352326811) (lf 16107724912) (lf 122606352326811) (lf 122606352326811)) (lf 4228341791) (lf 1153045214564942032) (lf 3260715))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298610b84030831 0x298e4eb865113b9 0x17bc27b85bb091d 0x22cc43b4a658bea) (w 0xe62534c7c714cf 0x29ae09c828307d2 0x4e413ec27d0731 0xc2418581d894db)) (q (w 0x29c6461874694df 0x29d64418a738f36 0x29de03f808b003d 0x227c440c8c11101) (w 0x1e8c431854c94f3 0x29ee2e081850f86 0xdea056c4c50159 0x17842a84a7d8226))) (q (q (w 0x2a06465881094ff 0x230445f4a838f86 0x1d1c543c875150b 0x1c40054a898bde) (w 0xce40604a8b80da 0x2a3638787668183 0x76c0f183bd0375 0xfc094801e951f)) (q (w 0x1502548c53f0a82 0x1d5a549c7570e1e 0x5ac2a94a958e6e 0xe5c1648392952f) (w 0x5940b4801e9533 0x173c22885569537 0x2a7e2208542953b 0x2a1444f4aa1827e)))) (q (q (q (w 0x2a96085837a9547 0x2a523f3c8990fcd 0xe843994aa78ee2 0x1f4e46087d29553) (w 0x1f52555c1370a81 0xddc0e788091166 0x1f56460882886ef 0x1d6a556c8bd1085)) (q (w 0x232c4394aaf8e6e 0xe7c1d189ac9563 0x2ad63b8872c9567 0x28dc51a8ab78cda) (w 0x22cc4044ab9945a 0x2af645e87fa9577 0x19a55fc6510de9 0x230442c4ac188b2))) (q (q (w 0x18aa562c8751587 0x2ac44314ac78cfa 0x2b2622b86429563 0x20bc565c87d10f5) (w 0x106c567c5f3159b 0x2b4e3ea880695a3 0x21d42f84ad5882a 0x2b6622b855495af)) (q (w 0x21d256dc8b310b5 0x10e429f4add9182 0x265c1d289c695bf 0x1cdc3ac4ab39566) (w 0x2b8e22c855695c3 0x1dd45574ae58bca 0x2ba63268a2a95cf 0x1cd2575ca81104d))))) (q (q (q (q (w 0x4dc4944aed8cfe 0x1ef40af4aef9242 0x1ef621c854682bf 0x2bc62b786950eb9) (w 0x1cca579c5e50aad 0x1e743eb4af58d0a 0x2bde460889e8faf 0x123c400886f108d)) (q (w 0x1b641784af985be 0xdb41c94afb8d1e 0x7a57fc12b15fb 0x116400f4b018256) (w 0xb7c3cb88029607 0x2c1628e85409007 0x1072583c3ed0eb5 0x179454b4b0987f6))) (q (q (w 0x2c2e11b8194952f 0x26da3dfc8ab0f7d 0x2bbe577812f0262 0x128a586c5a90a81) (w 0x11f2587c5950b4e 0x201a588c47b0972 0x280c00f4b139182 0x1ac43af4a039322)) (q (w 0x203258bc5ab162b 0x2c6e42f8b1990fa 0x2c7e2998b1d86fa 0x1552590cac50be9) (w 0x4a42a34b2388b2 0x2c9e21c85a7164b 0x14da594cad3083d 0x21f442f4b2b9642)))) (q (q (q (w 0x2cbe1d0872e965b 0x253a581c4291605 0xb52598c245046e 0x1d7a599c25b04ba) (w 0x22cc4584b358d2a 0x83a59cc82b166f 0x232c4454b3b8bb2 0x2cf639c856c9117)) (q (w 0x128a59fc59f0bfd 0x200416f4b418b2e 0x2b9e2cd8ae69003 0x2d0e11f85d90c0d) (w 0x15b25a2c5a3160d 0x7a0d8c5270362 0x59c49fc93f1292 0x25324a4c16b02da))) (q (q (w 0x25244bb89e91536 0x2a6e2c281ce9293 0xdec55dcabb1185 0xf7c5a4c74b168f) (w 0x2a425a5c10b0b0a 0x22cc4614a91961e 0x2d3655d874a961f 0xe02580c13f1601)) (q (w 0x2d3e13583511652 0xe5a5a8c5850e95 0x12ec1fb847f0066 0x7c21c85470b4a) (w 0x1c5c28f85210946 0x2d562b2871896a7 0x10e400f84a306da 0x2d4c2a185410882)))))) (q (q (q (q (q (w 0x4ec2a34b019602 0x128c00f85a70872 0x2d4e548851f0a42 0x128c5abc5a70f79) (w 0x12ec2a34b598a3e 0x128c53b843908fe 0x1dba53bc51f0a42 0x10e425185610aca)) (q (w 0x10a453b85430a82 0x4d4092801e94ef 0xdea53bc42914ee 0x2440ca4b5b95a6) (w 0x88c471894916bb 0x28925afc213046a 0x2d8620f83510eee 0x1d2a5b1c22b0be1))) (q (q (w 0x2bac1ce4b658ade 0x2da62018a6116cf 0x2dae48283a3136d 0x2db647f83a31361) (w 0x2dbe0968121003d 0x10643eac7d5117d 0x201c46087ee96e3 0x2dd655d837896e7)) (q (w 0x20aa5bbc12d0339 0x29da5bcc7f11166 0x18e4032825d08a6 0x2d6c20f4a778c7a) (w 0x2df621f862e96f7 0x2d625bfc7410e31 0xba45808a91027a 0x9741d082a705c2)))) (q (q (q (w 0x1c9447f4a918e66 0x23d2580c457120e 0x2ab444b4b598446 0x1cdc3b34897891e) (w 0x2e0e455878c9703 0x1b025c2c00b0ffa 0x2e1e315862f061a 0x1b04183830d05b1)) (q (w 0x2e2e1f582f09713 0x22845c6c8b30fe1 0x2e2e1f28b8a971f 0x123c0058b831089) (w 0x2e4634a87489707 0x1e645c9c8bf0e95 0x1d2a5cbc3db172b 0x11245c34b99950e))) (q (q (w 0x2e761ea83789737 0x2e7e3cc88bf0e91 0x1d2a5d0c8ab1089 0x2b142974ba387aa) (w 0x6b42cb856c974b 0x2ea635a862a974f 0x1c625d5c6b50c59 0xbc25d6c36f0e76)) (q (w 0x2d021f3c3e707de 0x9ac30f43ef8b56 0x1e563cb87949683 0x14ba3cbc36d01f1) (w 0x11fa5d7c79910b2 0x49c57e4bb1810e 0x2ece13582b695fb 0x1ce438c4bb58cb2))))) (q (q (q (q (w 0x15fc08b8530976f 0x128c35d82f09773 0x1d7c3ad87390e76 0x201a1f7c3ef07ce) (w 0x2a1c2fa4add95ba 0x1e6c42d852e950f 0x18e43964bbb9186 0x17bc5668418977b)) (q (w 0x2f0639289b8977f 0x20441ce4bc39362 0xf5453e4bc58f46 0x2f2656285ee978f) (w 0x217c3ce880d178d 0x2f2e089857d0a62 0xdea5e6c2330bdd 0x1e744068bcf87aa))) (q (q (w 0x44c3cec53110be 0x2b7656e837a97a3 0x2f4e4ea869713b9 0x10625b8cb710e95) (w 0x2f561bd8ad395a6 0x17ba5ebc7251361 0xc1c3804bd99732 0x1c043618bdb8e12)) (q (w 0xc9c16182a697bb 0x2f8639f82f097bf 0x107c5f1c7d50e91 0x1a7c3a44be587aa) (w 0x54453d4be787aa 0x2fa654287c494f7 0x2f923e6c79f0f99 0x17ca5f5c3510d2e)))) (q (q (q (w 0x4344904bed89f2 0x2fc656d88c297df 0x1a5421787470a6e 0x14c25f9c62d0c5e) (w 0x1d2c5fac8c7165a 0x1e762be879c97ef 0x2fe63c7878d0015 0x2c025fdc3d51691)) (q (w 0x18ac50e4bfd9796 0x82a5ffc6950d2e 0x2ffc5124c018356 0x2276401889c97ff) (w 0x1d1a601c3d9079a 0xcf420e4c058962 0x17d453387f0980f 0x1e7c3fb47f18576))) (q (q (w 0x29b41b6801e8fef 0xa841784a678726 0x3026089837c94db 0xb7a605c79f101d) (w 0x21642984b85970a 0x10bc2974c0d8f32 0x30463fe82de981f 0x216a609c3fb0edd)) (q (w 0x2fd43a34a7394e6 0x123a60ac57d17eb 0xf8c1784c17908a 0xe8453383e987d2) (w 0x30663ea874e94cf 0x21e4451c8a51145 0x30762fa86f71837 0x307e3cc88bf0e8d))))))) (q (q (q (q (q (q (w 0x2972610c7711485 0x15b2611c7710eee 0x1cf42ef8c25835a 0x30a62bf8b2a984f) (w 0x30ae40388c10f89 0x1fba5dac3511769 0x1e7c4544c2d9102 0xe4a3cfc8310dee)) (q (w 0x44c5f74c2f8612 0x3d607a837097df 0x17d2618c82b0839 0x1e345454c3394d2) (w 0x1adc3164c358f1e 0x30e656187c4986f 0x1e1e3c487870015 0x61c3c4cc0d0f89))) (q (q (w 0x30f639289e09877 0x310622b8c3f9452 0x1f243f9c8a50fe5 0x31162bf85ee9887) (w 0x3022623c2270bdd 0x1ba42fa4c499816 0x1e643f78875056e 0x14bc4cc885906a2)) (q (w 0x18b4217826304fe 0x15f434a8bd30c56 0x1a423f4c4b93ba 0x1e340058155030a) (w 0x44453288450f1e 0x10bc29884f10202 0x216c2fa852f09de 0x1e643cd87c510ea)))) (q (q (q (w 0x25944e588bf1186 0x2774625874713b2 0x15f431d86391362 0x1ddc14787250466) (w 0x216e3498be0908b 0x107c532cb951051 0x14c461c818097c3 0x313612b8c089897)) (q (w 0x2aa2422cbcb1089 0x2ff44dc8c4f8c72 0x115c6208bbd108a 0x5245454c519602) (w 0x2ffa629c181030e 0x22fc29b8747085e 0x314c3e2879910b2 0xb7c3fe878f0f1a))) (q (q (w 0xd445f083d9079a 0x279c2be8777144a 0xc541198a2112ea 0x274462882a71342) (w 0x18ec31c806504ba 0x115c6208bbd108a 0x299c1534c519602 0x303c5ff4a6784ba)) (q (w 0x1d1c27786950e0a 0x1f1c3cd88770bea 0x2a2c0058153030a 0xb7c3fe878f0f1a) (w 0x22fc5c983d9079a 0x25d44f3857d10b2 0x6123cdc2331442 0x2a2c005885982a6))))) (q (q (q (q (w 0xb7c3fe878f0f1a 0x20a45b083d9079a 0x8cc3cd87990f8a 0xc5419382a11342) (w 0x43449589d114ce 0x314407d81010222 0x28845118bfd1372 0x10a442289e712ea)) (q (w 0x18ec31e863900ca 0x31045de84571602 0x1e3e10e8a7a8f1b 0x20ac3cdc8b30f8d) (w 0x10743fec1810f8f 0x299e6068828908b 0x1da253dc7710f19 0xa9c1978a8b8e6e))) (q (q (w 0x2cbe032825d165e 0x2ff653e83fb15a5 0x24ac39b83d30ed2 0xe9c4dc82a107de) (w 0x10a40ab8a23165e 0x114c397863d04ba 0x115c31c878d14f6 0x2ee2597cb010466)) (q (w 0x248c4d8857f1792 0x16e415383ef0742 0x1cdc3b48767065e 0x9742148b2f13b6) (w 0x114c397863d00ca 0x8cc31c878d14f6 0x9745ef4b2f9602 0x27441fd839c9793)))) (q (q (q (w 0x2e025efc28f1516 0x2cbc5ef854d0b72 0x18f4226881110c6 0x218e22b878d14f6) (w 0x17bc597c57f1245 0x2e0419785b907de 0x10a412e89db1516 0x1e3453d84530c7a)) (q (w 0x1e8c4398b010466 0x15fc4954bdf90c6 0xcbc2dc83ef0bde 0x9745118a8b1702) (w 0x8cc22984290e4a 0x1e8c5ef863d10e6 0x115c3c68a7b10c6 0x5444a243ef9602))) (q (q (w 0x1e8e39289dc8f1b 0x612431c7711779 0x14742a9487380d2 0x2f7e277847e94f7) (w 0x1e663cc880706f5 0x19421484531521 0x18ba31dc63b0c72 0xbac31d48078892)) (q (w 0x2a463e381848c77 0x18ec1534bff883e 0x18ee032825d189e 0xfbc22b87251411) (w 0x18ec1f7c3ef139e 0x303e1ea87488c77 0x61a627c35117c9 0x2af44354c51821e)))))) (q (q (q (q (q (w 0x10a45a94abd85be 0x288c5a9c06504ba 0x2b7656e85f498a7 0x114c5a58b531245) (w 0x218c58089e113b6 0x1c946294b5387de 0x2d4c1f7845308ae 0x314e392892a87df)) (q (w 0x53c2a985e51231 0x115c4954c55828a 0x2d2c1f78b530e4a 0x2c641bd43ef9602) (w 0x2c660c087cb1603 0xfbc22b87251451 0x17ca1f7cb5310c6 0x36a2a6c54d1562))) (q (q (w 0x11242a34ab186c2 0x18ec1f78bc296a7 0xd445f043ef88ae 0x315e3bb89c50c77) (w 0x17d262cc80d06f5 0x232c3f64c5b959a 0x218c62047ed9022 0xf7c08b8b489023)) (q (w 0xf541118bd890c7 0x2b4e56983789883 0x1cca62ec6970e8d 0x2c0442f4c5f874a) (w 0x2c065dc811710bf 0x20442be85c11881 0x1d3c376841e9773 0x24423f842f1776)))) (q (q (q (w 0x17d427784f911c6 0x230441488751777 0x28941ea82231726 0x1ddc1f786391772) (w 0x21aa5dcc8110afa 0x2ab62e3848f155a 0x3525ddc57d1775 0xe945e482a70662)) (q (w 0x2d7c04880a3033a 0x8b4495821304ba 0x24ac5b7823511c6 0x20a443a8bbb045a) (w 0x28941ea8b931182 0x15f4032842904ba 0x2e4e1de83f296bf 0x6725ddc72511b5))) (q (q (w 0x2eea5e4c3a5012a 0x2dbc0ee4c41846a 0x177c2b085691232 0x1434251873d0ede) (w 0xcc419783f301ba 0xb8417482eb064e 0xa9a1f9c09104ba 0x14c25b7c25d1792)) (q (w 0x2dbc07d885f90be 0x194214845307e6 0xdcc3a183ef0c7a 0x31041f9c8110afa) (w 0xfbc3bb8bb916be 0x84c40883d50c72 0x2c041f9463d845a 0x90c580891887e7))))) (q (q (q (q (w 0x2ee41f783f3047a 0x1d2a1f9c81107aa 0x107a580c87d118e 0x13e45dd4b6f869e) (w 0x2c042be887b0bea 0xf5431e83f30f46 0x20443bb8b5f0afa 0x1cca1f9c63907de)) (q (w 0xcbc53b463d8c72 0x273c4ed87a3854e 0x974392863d074a 0x18f61f983ef00ca) (w 0x288c39983a50f45 0x19412e863d1412 0x115c1f983ef0c72 0x18f61d1873287e7))) (q (q (w 0x2f023d1c22d17c1 0xfbc0bd8b6d0746 0x18e4399845707e6 0xfd417283f887df) (w 0x18e41f7872c87e7 0xfd63928a1a87df 0xfe64ee87251449 0x1d2231ccb670839)) (q (w 0x1c944e94811968e 0x29de2e9860090f7 0x2c0631784c30c59 0xada5afc6950de1) (w 0x1ff420f4b678fee 0x274c22b83f48ffb 0x2ee61f78bbd0ef2 0x107a5ddc51d0a85)))) (q (q (q (w 0x218a5dec3db044a 0x29cc29748638b12 0x21ee43d8a1a94e7 0x18625e0c6970e91) (w 0x310646188b31106 0x20264048b0f0e9d 0x2324419880f06f9 0x31862c48bf6901f)) (q (w 0x318e38484bd0e05 0x248a198c3310185 0x16242984c65821a 0x6840d18af898cf) (w 0x11ec28986868347 0x182c3214c6988ee 0x29c0f14c6b8cc2 0x2c3e587888298db))) (q (q (w 0x1542637c5cf0aa1 0x1552638c5230b92 0x17643b54c738a4a 0x20de45e883698eb) (w 0x19e43994c77909e 0xdac145839098f3 0x98c1cc4c7b85ca 0x31fe2da85fe98fb)) (q (w 0x2282640c66d0e65 0x1640cd48a19166 0x321653c86f09907 0x220a643c3df06fd) (w 0x2c3c30d48839166 0x322633f8a509167 0x181a645c5050c0d 0x2dda646c5050b9e)))))))) (q (q (q (q (q (q (q (w 0x2c3c3a64b778116 0x221645288848e9b 0x2c3e0cd8031032d 0xf12647c6610e65) (w 0xcc1cc4c918356 0x3ec63e4c938062 0xcbc03082a6992b 0x32663558758992f)) (q (w 0x150a64dc05b0c85 0x2a8c37b4c9d826e 0x1c343b44c9f8e8e 0x328e38a83909943) (w 0x3272652c7150729 0x12f43044ca78a3a 0x1e563ca800a9953 0x72c0e7809b0345))) (q (q (w 0x17442ab409b842a 0x197432d8a3e9957 0x32be05a80dc995b 0x11f2658c6c50ed1) (w 0x30bc1ca4cb388b6 0x228645088b0985f 0x31f2458c5d10aa5 0x2bdc3784c7d878e)) (q (w 0xd3c47648bf917e 0x1a5c5f14af786a2 0x20c64198830996b 0x13b265bc30106cd) (w 0xd4c4734cb98176 0x540ba4cbb947e 0x340a1417582f2 0x166c2a04179802a)))) (q (q (q (w 0x32fe08b8c66997b 0x18b2660c60b0c7d 0x306420d4cc3860e 0x20cc3ee441b8d2e) (w 0x331659c841c8fbb 0x331e4f083db1245 0x1db43b586d910b5 0x29341ed89309993)) (q (w 0x123c5d088389997 0x10243b54ba1886e 0x2972666c85b05e2 0xa2a667c93718ce) (w 0x302668c0390616 0xec05640c189d6 0xcc602e8330815b 0x334264bc25d192d))) (q (q (w 0x9741544cd184b6 0xdc612f83708553 0x1b8a231c42908c5 0x10b430646e38d1e) (w 0x14a621585288c1b 0xa9a225c4270895 0x97415542a784ba 0x1af634686bc8557)) (q (w 0x1b0235fc68d0d7d 0x1a3436146c18d1a 0xa2e12d828a8d87 0xa32144c25b0511) (w 0xf0407a428d84b6 0xf0634486a881eb 0x1a92353c6890d4d 0x96414e46a58d12))))) (q (q (q (q (w 0x10de2118436853b 0x1b32212c425089d 0x108c21a444f8d16 0x1aa634586ce886b) (w 0x9da13ac25704e9 0x5c4572427784ae 0x1b3e3468b888d9b 0x2a572c2ed18f5)) (q (w 0x1e2c00547938f26 0x2e3c8800a8f17 0xb7a029c7a100a5 0x1fec16f47918ff2) (w 0xb7e3ff82de8f43 0xeda192c8050649 0x205c1db47f9902a 0xede40c83b68ff7))) (q (q (w 0x123a3ffc841091d 0x211c24748059086 0x123e424848e902b 0x1f6a26cc84b09b1) (w 0x232c02947db9196 0x1fe646587f880a7 0x1fea26cc8cb09b1 0x22943d847fb9182)) (q (w 0xc9645283248f63 0x1f2a3d9c87d0f65 0x20cc3ec47cb90fa 0x1ed641987b48fb3) (w 0x20fa1dbc833076d 0x22ec43448179176 0x20ce45d88949033 0x1ffa3c8c8bb0f21)))) (q (q (q (w 0x22f444747ff9176 0x1e2e45e878a907f 0x20123d0c8bd0f41 0x22ac3dc4805917a) (w 0x1f7e45587de8f73 0x20e23f2c8ab0fc9 0x226442948399156 0x2e44c800a9083)) (q (w 0x1eb216fc89905bd 0x21bc3e847ad90de 0x20ee437883a8fa3 0x219a421c86f10a9) (w 0x21bc436484790de 0x1e4e43787929093 0x1f8240ac86f1029 0x20943f547e1904a))) (q (q (w 0x1ea641287a88fd7 0x1eba40fc825103d 0x27ec00f47af904a 0x126624c801e904b) (w 0x7a215c42b003d 0x25ac00f4427884e 0x1086210801e9097 0x7a214c429003d)) (q (w 0x124c00f442d885a 0x127e24f801e8927 0x7a429c99d003d 0x279400f485593e2) (w 0x21a6503801e90cf 0x7a436c9ff003d 0x273400f486f93d2 0x223e4fa801e90fb)))))) (q (q (q (q (q (w 0x7a44ac903003d 0x26d400f489993da 0x22ae46f801e914b 0x128a00fc927003d) (w 0x25bc251401d803a 0x4e00984a29177 0x22ea00cc0190945 0x262441244a39312)) (q (w 0x1836130860c904b 0x212a07ac25f01e9 0x25b4210425584aa 0x10b6130842c8843) (w 0x2152425c95f10a5 0x25cc433485392fe 0x219e4ca886890ab 0x21ba434c98d10d9))) (q (q (w 0x259c43e486d92ee 0x21f64c1888e90df 0x2262447c8f91129 0x258c452489592f6) (w 0x229646a88aa9133 0xdf200fc91d003d 0x4c21548ab84d6 0x2a3436b88bb8032)) (q (w 0x1a5431848bd8a42 0x9ac31148c18e9e 0x235613583789197 0x1ac445e85d51175) (w 0x2a4c290851f0d1a 0x24ea45dc59b0a82 0x11fa45ec3d307aa 0x237e2898675087e)))) (q (q (q (w 0x280a481cb1311a9 0x29540098019003a 0x25ae440861a924f 0x25be08b83d316f5) (w 0x9ac34b8b750e91 0x26d6187875a933b 0x130c38789cd8d7e 0x166c54985410a8e)) (q (w 0x27a659c841893cb 0x27b6289868308f9 0x1a2417d84b115f1 0x10324f8c61b0c3e) (w 0x1cdc5c0876b066e 0x275432b89dc93eb 0x283432b8a1493f7 0x193432b8a4893ff))) (q (q (w 0xf541ed8920940f 0x27364e6875696f7 0x2f025c4c53f0986 0xf4c5304c7b950a) (w 0xaf45c786f699a7 0x2e3e1a9807309f2 0x151266acb2906f1 0x8cc5f54cd7885e)) (q (w 0x33440eb839897d7 0x249c05d850301ae 0x107a0ebc5ab0b2e 0xcd406a4cd9878e) (w 0x179420640d58652 0xe4219aca8b1702 0x2b941b58cdb807a 0xd4465a841e95cb))))) (q (q (q (q (w 0xe6466881e299bb 0x1b1445f874699bf 0x43429848bf8eda 0x30e429b4ce18afe) (w 0x10040a48b8499c7 0x1a6427b8c1c99cb 0x339e1198cdc8d33 0x2e125fac69717e9)) (q (w 0x1daa674c2950536 0x33944e74ceb8e6e 0x61c0c0807100da 0x339650889e312e2) (w 0x42415e806d17f1 0xe641f0826301fa 0x1e4460880fb1036 0x1b14378869b19ca))) (q (q (w 0x10044a585e50ede 0x1cdc1e389cf0806 0x107420f83fb0762 0x1d0c1b9823306a2) (w 0x339650889e312e2 0x2b961b58ae50725 0x334415e806901bd 0x2fe2676c2ad04c6)) (q (w 0x33945064cef8292 0x22e43fb87cd1062 0x27fc39488b51146 0x123a4ffca170dca) (w 0x1d72672c4f109ee 0x2a41cb86bf0e22 0x33c60f18cd1014e 0x1bda679c109030d)))) (q (q (q (w 0x17ba578c5f515e2 0x101c2ba8cf58b7a 0x339440d882107c2 0xec440187910f42) (w 0x1a6c133861a99ef 0x5ec1d64cf999ee 0x27fe50489ff055a 0xaea67dc36b1921)) (q (w 0x107a67ec1850736 0x1a2c3784cff86a2 0x95c15b4d018d12 0x1ce41e24d0384b2) (w 0x249c17881a906da 0x2d405d80b91406 0x37405180a9014e 0x341652a899101be))) (q (q (w 0x1ce42ee8523174d 0x140c2868926974f 0x3e2683c0691a0a 0x6a41b6852502de) (w 0x1f45014d09824e 0x34162778d05010e 0x33f63fb87cd19f9 0x342e0518d0910a5)) (q (w 0x1f02683cba71a0d 0x13c3e0c1630016 0xaec08881011a1b 0x340c3e68187030a) (w 0x22441e04d0f8fee 0x54c3ca4d11902a 0x61c0c281110202 0x52408081809a27))))))) (q (q (q (q (q (q (w 0x1c403687949a2b 0x1e52689cd151a26 0x343c0888101029a 0x345e3e68187030a) (w 0x340c39487f31169 0x22843944d19931e 0x346e5298d011143 0x347632e86591481)) (q (w 0x33d268fc5710a5d 0x51c0c04d218ae2 0x1e54692c1011a47 0x34a626386be9a4f) (w 0x312a695c5db124d 0x325430f4d2d829e 0x325621189ef0a66 0xc74697c71b0539))) (q (q (w 0x185c3c982b70fd2 0x15bc298852f0202 0x1fdc37886950eba 0x228c4578ac31172) (w 0x107a3f4c729116a 0x1b43f4832319f2 0x1d0c1b98d0f00e2 0x22bc44088b91062)) (q (w 0x228c45b8acb15e2 0x1fa639b8729116a 0x1c40368d2517f1 0x348460b8ce51a2e) (w 0x33e627b84f10f9a 0xbc409c8283072d 0x33e43f489d49a2f 0x2b2c1198af11172)))) (q (q (q (w 0x1ca445a88a3116e 0x98c1cb47e98e6e 0x1fa420e4cf981f6 0x22e411989cb1062) (w 0x346c68c871f0e52 0xbc23f4cd1d13fe 0x342468282f3065a 0x1e4c49c88010472)) (q (w 0x3454670807100da 0x263c4c887cd19fa 0x23bc5008a5514a6 0x32da68dc3fb09f2) (w 0xdb411c8d05065a 0x4341c983991272 0x1d742b7853101f6 0x346c45486f10d2a))) (q (q (w 0x25642f2876f0d8a 0xfec1fe84010806 0xab41d682330dca 0x13e4477873702f6) (w 0x98c03482bc996f 0x8e4678839903ae 0x3484298895901f6 0x338467289390ae2)) (q (w 0x1e6c5c68acb1a26 0x32dc20e882b105e 0x294c4c78d1d0dca 0xeb457282331402) (w 0x13e447782ad02f6 0x1b1434d86f083af 0x17943c9876f1002 0x33f44ac807100da))))) (q (q (q (q (w 0xfec1fe84010806 0x1f34451841d1a2a 0x263c430885d1062 0x341a34dca0114a6) (w 0xbcc11c82f1065a 0x23bc2bf88011272 0x1b403985f50f26 0x33f45658d1500e2)) (q (w 0x1bd445488a70f9a 0x25642f2876f0d8a 0xfec1fe84010806 0x2954529898f1322) (w 0x217639b82331402 0x20bc4518acb15e1 0x75c42e841d105a 0x290468e87370d36))) (q (q (w 0x5ec1d68ae50466 0xb7c40e41d7855a 0x15ec34c469b87c2 0x61c67c82bc90bb) (w 0x339265bcb8d0f36 0x277a67ccd211a4e 0x27fc3f48a2703ae 0x33c418880ac83af)) (q (w 0x4f43ae81e30a8a 0x5bc21640ad8b52 0x11dc2aa844102e2 0x147438c860d08ae) (w 0x78c66883968fd3 0x33c24ffc5a9027a 0x248c678c5a9027a 0x33c44954d0591b6)))) (q (q (q (w 0x1c440564cf191c6 0x2c3dd40ad93fe 0x154c0b884268f77 0xc0414549ff86da) (w 0x16e44ff839719da 0x150c2b784410bde 0x1fdc28e82ad0a82 0x27fe45b8acb1172)) (q (w 0xaec07e81091a19 0x1fdc3e68187030a 0x33b60a28b228213 0x4ac09f818110de) (w 0x147468e89ff01f6 0x236c4b388b90f9a 0x186c13684349a0f 0x4f42a04d0d8c32))) (q (q (w 0x27fa693c5a91a37 0x315448c818101f6 0x247428e87cd0806 0x247645c8831083a) (w 0x341262ac5e50aa1 0x13e427788cf123a 0x22dc565873715e2 0x2b439488b51146)) (q (w 0x2b615686e50a3a 0x24760a480fd0301 0x100467e8c351821 0xf5c20e83fd186b) (w 0x1fdc6818831083e 0x22e448ec7cd123a 0x228c6808d071a0b 0x2512683cd1d116a)))))) (q (q (q (q (q (w 0xdcc67b8d31880a 0x2bc46808d030e86 0x107c1eb841d19ef 0x20c40568d051a0e) (w 0x13bc68088b90fee 0x2b2c39b8af109f2 0x1ca445a88a3116e 0x2b668e81d70466)) (q (w 0x1bc4683c2ff0d35 0x10041fd876f0d8a 0x179420e841f07fa 0x349c1264d339a02) (w 0x14743a183731a66 0x16a44914d278e6e 0x1b1437886950eba 0x179420e83fb0ede))) (q (q (w 0xbcc35f4d338e6e 0x1d742a28cf70986 0x16a409e841d083e 0x5ec6938d33049a) (w 0x147468186e50bd2 0x1ca267bcd1d0e6e 0x11440094d059a0a 0x1b342a8836d10de)) (q (w 0x164c2f2851d0fd2 0x1bc434a875d0b4a 0xfec3b7868f0d8a 0x34140848069083a) (w 0x6f412681e50bca 0x2bc427780ad19ee 0x8cc2f4817b0e6e 0x340c45b8acb1062)))) (q (q (q (w 0x228c68088b90fee 0x75c68e8729116a 0x4ac09f8420815b 0x251c1cc86cd0213) (w 0x10744e58403075a 0x108c4f7861f04c6 0x8cc156817b015a 0x220445c883103ae)) (q (w 0x2b668e8729115e 0x1cc678823911c5 0x100c67e892b129a 0x1b94156841d123a) (w 0x340445c88310466 0x279c39488b51146 0x1fa622a8476849b 0x251e17f82fd0c35))) (q (q (w 0x3474056824d13a1 0x131c3ad40ad83ae 0x33c62288a7e849b 0x2c0a67bc5a515bd) (w 0x15042a880eb027e 0x249c2c985db0ada 0x14744c88cf119ee 0x4fc2a04d058e6e)) (q (w 0x178c2ee89269a4f 0x2b46828a269a67 0x20c420f40ad83ae 0x34740ebc7291172) (w 0x34d60568233078e 0x2b0c6708d05142d 0x289c49c841f1052 0xf1c1f682331a6a))))) (q (q (q (q (w 0x21c06f40ad815a 0x1f46574d058146 0x34d627b85f4995f 0x34de036814d0309) (w 0x34e612b861b12f9 0x24c2677c15319dd 0x5c45714d3b88ae 0x2b61a880ac9a7b)) (q (w 0x281469fc6970c31 0x17d26a0c42313de 0x1d2452b4d438afa 0x1a5c4b54d458d12) (w 0xa0c26383129a8f 0xbc4009813903c6 0x6b40d588531a16 0x82c05a80bb0172))) (q (q (w 0x342451e897f041e 0x17d42af8ce49a17 0x15fc08681cb0bde 0x1bd426b85f29a93) (w 0x352e6808ce5091e 0x31726a6c71f13c1 0x35462be8d4f950a 0xf644ea8d151869)) (q (w 0x354420f841d079a 0x1f344188d4d0466 0x340c45788811a82 0x228c68088b90fee) (w 0x352a61ac729116a 0xc8c40187470ae6 0x1bc41e683d909ee 0x8cc20f841d0dee)))) (q (q (q (w 0x30d450c8a0d0d2e 0x20c41a88d031a02 0x2b2c54288b90fee 0x350445a88a3116e) (w 0x2b439488af1102 0x1c6c5264c359a3a 0x24ba6aac4571aa7 0x15bc2c28541027a)) (q (w 0x35660b88b229aaf 0x34242a1844110ce 0x87449d895b027a 0x15426adc51d044e) (w 0x33b44334d559aaa 0x3ec095813f0302 0x16e42f7856f0a82 0x22e43e68d5b1aaa))) (q (q (w 0x147439488b71596 0x188c038843499db 0x20d46864d55857a 0x1d1c2b987ff1ab7) (w 0x1a5c37b84f109ee 0x34044578a851102 0x357639488b51146 0x27fa6afc5e30aad)) (q (w 0x16f44ffc9510472 0xf341e388031a96 0x1fdc6818831083e 0x25fc45a88a31a02) (w 0x13dc27785ef1172 0x2b2c2fa84f911ce 0x24bc09e8729116e 0x107420289fe9ac3))))))))) (q (q (q (q (q (q (q (q (w 0x4f46b0831507d2 0x28f44bf8831125e 0x13e447384ef1172 0x1ca445b8acb0bea) (w 0x1ca45cb88ae93ff 0x14ac6ae823313fe 0x1a7c1ec874e93ff 0xd446768a8513fe)) (q (w 0x22bc4408d41186a 0x355c68e80ad0e52 0x14741a88ced1aba 0x22046a08c350a56) (w 0x34740568729115e 0xd446a88d5c93ff 0x35044ff8a1d1452 0x347439488af1102))) (q (q (w 0x32bc50149ff815a 0x317452f4b979a0a 0x10741fd876c986b 0x17bc36285b90f0a) (w 0x20c44518acb0de2 0x30d446488c5118e 0x1a5c37285e90466 0x169c4934c3594be)) (q (w 0x14742a08cf10b2a 0x5c45014ced827a 0x347461a4d4182de 0xd4405689ff1482) (w 0x346e28e8d1a986b 0x15f42c28a171272 0x297c61a8d578ade 0x2b605689ff144e)))) (q (q (q (w 0x1e1a4ffc4230a5d 0x61415c8259009e 0x1cc08881010c2e 0x210c27e85310a5e) (w 0x1344353888d1122 0x27fc2fa85ef0956 0x34146578866986b 0x30d2657cd090a2e)) (q (w 0x1fdc3e682fb0466 0x2b2c4578ac31172 0x13f261ac729116e 0xeb41cc4d5d869e) (w 0x61402782b89ac3 0x358e3fb87cd00da 0x358c3ca88571ab9 0x3ec0808d6104c6))) (q (q (w 0xab40bd83ed0a62 0x34e456189ff1172 0x2ebc21984311102 0x17bc26888af186a) (w 0x2b2c05682330bea 0x248a6aec729116e 0x13f442b8d1319c2 0x17bc2688d5d069e)) (q (w 0x22e43e682330bea 0x2b0c4ff88b71596 0x2ebc21888811a72 0x1ca445780ad186a) (w 0x256c65788f09abb 0x89c10e82311276 0x344c4f04caf8426 0x13441a784fd10ae))))) (q (q (q (q (w 0x297465785f50bde 0x34e45d784311aba 0x1f3419e80ad186a 0x22dc56588811172) (w 0x1ca44578ac313fe 0x1ffc44686a6986b 0x357603882b8995f 0x2132657c689195d)) (q (w 0x34326b2c4fd0ffe 0x359e27e884f106e 0x1a9a6b4c4570aa1 0x1e5441e4d6b85f6) (w 0x35b6211802f086a 0x213c41f8d6b1acd 0x12ac30c4d6f89fa 0x22bc4408d6f094e))) (q (q (w 0x35be268834f0e52 0x1b446b8c7731701 0x61a6b9c9dd13ae 0x2b46b74d75805e) (w 0x8cc2f785f5186a 0x30d639488b71596 0x2e2a6b7c77319d5 0x35de12e868f0666)) (q (w 0x1d1a6bcc7370edd 0xbdc3a74d7b8d12 0x2eba6bfc6a31afb 0x210c27e4d818862) (w 0x1d2c1e68d839002 0x1d2a6c2c4d11af6 0x36142fa4d87879a 0x1b4433487049b0b)))) (q (q (q (w 0x109422786371302 0x13f442688171066 0x1c4c58d390d2a 0xcf419f8d8504b2) (w 0x35fc456888b1102 0x17d426884ef150a 0x22bc6c088b71596 0x273a003c34f0e52)) (q (w 0x1a843a3442594f6 0x13446bd8d82889f 0x22dc56585f5089e 0x1ca44578a851b0e) (w 0x205e63b84fc8c6f 0x1412b861f086a 0x13446bf833f0c6e 0x2b2c11985f5089e))) (q (q (w 0x22bc4408a85116e 0x1eec08f48338e52 0x1c1a788328f77 0x1e61a80ad0466) (w 0x2f32419c2631ac1 0x1ca445b8acb000e 0x222e6b989e0800f 0x1c4456c111030d)) (q (w 0x14e02987c2979b 0x1e5261ac0711ae9 0x9b40c3818501c6 0x1f3445c4c778562) (w 0x35d62f2895a9ae7 0x1c226bfc4a70869 0x31dc6ae4d838da2 0x31de44688930f0e)))))) (q (q (q (q (q (w 0x3576244848509f9 0x186c16e84b5195d 0x12d431142dd93e2 0x3f42c544af895e) (w 0x14b430c49f18202 0x200c4494caf9a1a 0x1edc40c85c69a1b 0x160c3dd811f029a)) (q (w 0x38c2ae84810af6 0x12062968d6c823f 0xc6618c831b03f1 0x162a18dcd730e51) (w 0x10d407e883910ca 0x18fa21ac52d0902 0x1b44334848188ae 0x16e438d888a8b17))) (q (q (w 0x32ba6b6c0ad10cb 0x213c41b883f1ad6 0x17944a2483789fa 0x1c6c445c88b195f) (w 0x22041a788369ae7 0x1f341588187115e 0x361611987291172 0xffc20c83b303ed)) (q (w 0xece69b8bf91822 0x361424584d51ae6 0x1c0568d6d0be6 0x1f744188347067e) (w 0x38c13688b71596 0x1f341588185030e 0x35b611987291172 0x35b4254811f0be5)))) (q (q (q (w 0xac41368185030e 0x1f34119800706e6 0x1ca445b8acb1172 0xb762ae82dc823f) (w 0x2b2c16e88370be5 0x22bc44084af116e 0x1ca445c87cd0302 0x31dc42389f0906f)) (q (w 0x10d43118d6b1122 0x1c415788370912 0x1fdc3e681850302 0x220425788b91ac6) (w 0x186a157c729115e 0x13f4427883f1ad6 0xb7616e85f3095e 0x222a21ac3b30f81))) (q (q (w 0x135438d8435028e 0xb7424588650be6 0x1f743e68831068e 0x22e46b188b71596) (w 0xabc39488af1102 0xabe119834f067e 0xabc16ecc350c3d 0x8cc00380ad023e)) (q (w 0x22bc44088b90f9a 0x1d5a08fc71f0e52 0xabe3b987370d2a 0x10d64c9898b1a72) (w 0x28144fe82af0c31 0x220421a811f0846 0x15bc0568729115e 0x1a2430d411f800e))))) (q (q (q (q (w 0x278c68d8924855f 0x147409e8cd6886b 0x25c448d861f0913 0x2c144a5448b84ae) (w 0x15bc2be84250bca 0x38c3dd8153029a 0x6140c3814501f6 0xdcc158826d0466)) (q (w 0x220424588b90f9a 0x16143948435115e 0x17ca158c56f0afa 0x123c2e183b309aa) (w 0xece11987950f82 0x109a41bc0650aad 0x346c48c483f8082 0x179421248479296))) (q (q (w 0x51c432c847084b 0x20c42b985810766 0x10d456587dd0f9a 0x15f42c2848b116e) (w 0x22bc44082af0ade 0x1ca445c82331ac6 0x22043e682dd028a 0x1ca445c8233115e)) (q (w 0xece58289ce85bb 0x122e1e683ff0831 0xb740c080fb0765 0x8cc2b7857d0f9a) (w 0xd1c38f87291172 0x1c08f82b1067e 0x11640958852800f 0x14742aa8aa10a82)))) (q (q (q (w 0x1502158c145023f 0xac428e818101f6 0xb7607d83968563 0x275242cc06d10b1) (w 0x14c2003c0070e3e 0x9dc6b1488b8202 0x200460887930fbe 0x7400c885293e3)) (q (w 0xbec6be4c358026 0x22043c88d5a85f7 0x1fdc6818c77915e 0x20c420f841d0762) (w 0x1e1266bc7291172 0x356e3b5876f0da2 0x51466b840510c9 0x1ca445c8831083a))) (q (q (w 0x31de63b872890cb 0x31dc18e8833056d 0x5ec432818101f6 0x1fdc68187cd055a) (w 0xf6420e83b1078e 0x1ca445c8831083e 0x24cc244861890cb 0x16143a288651422)) (q (w 0x22bc440856f0b02 0x1ca445c8831083e 0xadc6b18d2e8913 0x208c3d087e704ce) (w 0x101c3fb8d031042 0x20c420e841f0762 0x20f23a2c7291172 0x1f9e6aa829d0fd6))))))) (q (q (q (q (q (q (w 0x1fae13680710579 0x1e4c1f080fd1a45 0x3f63c888011036 0xadc257871b0fcd) (w 0x34dc07e826705fe 0x22bc44087cd0e8a 0x107c20e83b11a06 0x22e43fb87eb1062)) (q (w 0x10bc29f40fd8e52 0x1a2450886190a3a 0x1d1628e8ad8895f 0x10743f3c4051ae5) (w 0x208639488b91062 0x18641eb8d0d0d4d 0x3f42118483086a 0xdcc24484af1042))) (q (q (w 0x340c45788810ade 0x107c20e83b10fee 0x1c7c39488b91062 0x99c17f861a81fb) (w 0x340c45788810d36 0x1ca445c87f70762 0xdcc4ec857f0afa 0x20c420f841d0fce)) (q (w 0x3f42be87291172 0x60221ac0ad000e 0xadc311839b0a5a 0x20741f0826705fe) (w 0x21641d68c950016 0x15f42bf84351a2a 0xf1c1d887eb01fa 0x220420f841d1a06)))) (q (q (q (w 0x20c43e687f71586 0x5ec39488b9115e 0x1c05682ad06e6 0x273c09e83b281fb) (w 0x1f2c0c0439b9246 0x1f243f982ba8767 0x122662182bc886b 0x1b4432244af830e)) (q (w 0xaf407d88328d4f 0x4f42a247e7830e 0x8cc07e48218a3a 0x20ce12d883e81fb) (w 0x75a41fcb390e51 0x1fdc3f34865878e 0x1f9e156817b0f9a 0x13f40808bf910a1))) (q (q (w 0x27fc03680730a62 0x2ce62538bae9423 0x2f3450888650fcd 0x17bc2688b390f9a) (w 0x22dc5618acb0bea 0x1ca468c88b9115e 0x185c3a34865815a 0x2f3450882bd0a5e)) (q (w 0x10944a54b3989a2 0x3ec6b0442594f6 0x98c21281450302 0x1e84200831d056e) (w 0x10746c383c707b2 0x20c4156817b03ae 0x22e43fb8d030f9a 0x22dc56585ef0b72))))) (q (q (q (q (w 0x1ca44578a851af6 0x113c27e884f000e 0x17bc26888af150a 0x1ca445b8acb0bea) (w 0x75a212c0ad01fa 0x1cc2124c7787b6 0x3256202841c884b 0x10946b386a30c6e)) (q (w 0x340c41880ad00e6 0x134400388b90fee 0x2b2c2fa844f0bde 0x22bc4408a85116e) (w 0x58a212c0fd0e52 0x33f418e8c110f7e 0x340c418841d1b0e 0x1fdc15d804f1af6))) (q (q (w 0x1f340c2818701c6 0x22bc54288b902c7 0x7c420e46378e52 0x61415e82670c6e) (w 0x22e43fb87cd1062 0x1ca445b8acb0bde 0x109607e8007084a 0x18de6bf84a7102d)) (q (w 0xabc311831d1a0d 0x340c4578881056e 0xabe1d888b90fee 0x20644208d5d0b8d) (w 0x99c1f0881b103a 0xabe1d884d1055e 0x27c27e87af10ad 0x120c27e47af895a)))) (q (q (q (w 0x69c3e788410016 0x1ebc0e480e70abe 0x98c6b080fb0302 0x18dc15783d70c3e) (w 0xec43f3806d00e6 0x5ec0eb841d078e 0x1f3441882ad06e6 0x340c45788810fb2)) (q (w 0x134445c87f70fd6 0x22dc56585f50bde 0x98c30f400b8e52 0x1cc07d86371ac2) (w 0xf1c0f887e70302 0xab40bd81d7083a 0x1fac45788811062 0x22e43e684d10fee))) (q (q (w 0x1c056800b0e52 0x22dc56585ef0bea 0x2e21280fd0e52 0x39e2a184c10b65) (w 0x2b820d3c6d71701 0x21920e4c3eb0d66 0x2e00580fd000e 0x3f600c801d127d)) (q (w 0x2a157cae505e1 0x10144f8400b8466 0x10963e68bcd1a4a 0x342c682817110a5) (w 0x1dba241c2391a12 0xd6c42d8cc90dfa 0x1cc473848306c2 0x16e4212895102c6)))))) (q (q (q (q (q (w 0x17d42f7892f09de 0xdcc2be8c7707b2 0x27bc4be8a3b12fe 0x2b2c4578a85078e) (w 0x10741d883fb116e 0x75c39488b91062 0x1dcc55741638466 0xac40b18a0c884b)) (q (w 0x290c39488b90f9a 0x8cc0eb83c7084a 0x18de00e84288907 0x2a8467885510032) (w 0x283428e85950b4e 0x25fc63b8163125e 0x15bc2f785b9147a 0x22dc56582330906))) (q (q (w 0x35bc52141638e52 0x15bc2f785b902c6 0x2b2c0568a3f0906 0x20c420e83fb116e) (w 0x1c11987291172 0x12ac3a340078016 0x34dc6928b828017 0x11f20b1cbcd1a42)) (q (w 0x16e402b85f309de 0x1544074842710ee 0x14fc3cd8aa10a82 0x25fc28e82b1023e) (w 0x34dc6928b84823f 0x20c43e6848b179a 0x2be2158c347067e 0x34846c3800b09a2)))) (q (q (q (w 0x21fc46485f50bde 0x15f41a3833f0562 0x1dbc64b85588563 0xac44a885e50907) (w 0x1dcc38687131486 0x1a9c36887090c7e 0x27bc4be8a3b055a 0x239c28b84ab867a)) (q (w 0x47c5068cad069e 0x192432a8a3908ae 0xf645c246fd8cb6 0x2f3469b8d25080a) (w 0x1f3420e841f0916 0x15f42f7887f1062 0x2a2c1978b8a8f9f 0x1f3c5218773084a))) (q (q (w 0x120c2dc85e512a2 0x1b4431f870d0e26 0x28f44bf82ad0d4e 0x1bf44f7897d1476) (w 0x32b4324811f141a 0x196c32a8a3908ae 0x29a40c2411f800e 0x15542dc81450bde)) (q (w 0x283237ec51d0aa2 0x239c28b86fd0956 0x32b432482b3069e 0x196c32a8a3908ae) (w 0x11f428b88e68567 0x12ae37e806900e6 0x10743b983fb0ed1 0x21fc3e788311486))))) (q (q (q (q (w 0x16e42f285ef12a2 0x18fc38687130906 0x28ec15686a70da2 0x12ac50689ef12fa) (w 0x192408f856f0566 0x195451c8457195a 0x1e11980070cb6 0x190208fc71b143d)) (q (w 0xd1c40042b38da2 0x1c7c4e84483867e 0x722003c0070957 0x6443646fd8ee6) (w 0x1f9e511801d0026 0x342440bc239172d 0x33b450b82b112b2 0x2804529898f0a2e))) (q (q (w 0x20661a788ef067a 0x2ab46c387d50915 0x2124241481d95f2 0x7340f683b50b8e) (w 0x232441887d90832 0x121435084ad0e9e 0x20720e6c3db09a2 0x107c20e83d9080a)) (q (w 0x2ab40b1879b1056 0x230c6c387a082c7 0x284427e8adb109e 0x101a256c07100e6) (w 0x1c4c31f44079046 0x19a422b86d10ab2 0xf6c40c89388d43 0x1c4ef482397b2)))) (q (q (q (w 0x10745bc82ba9083 0x285c67689389093 0x21961ed8b9890af 0x1e8446483fd076d) (w 0x13f42af884f0e96 0x17d426881cd103a 0x206449c83db10ca 0x289c5008a53131e)) (q (w 0xd1c19f834f14b6 0x289c4208d57015a 0x1e4a1dbc0071482 0x33b44008a171a2a) (w 0x24e46c3840107b2 0x107420f88590fd6 0x1f343fb891d150a 0x263c43f88751062))) (q (q (w 0x171a2afca0114a6 0x1074689840310e2 0x58c6c088290f8a 0x216240cc5f509a2) (w 0xe645fc82630912 0x30ec07d81010222 0x2ce2244cc11095a 0x2b0c542879b171a)) (q (w 0x100420e88291056 0x285c40c84850912 0xf6c1ec893919da 0x13445f083c7079a) (w 0x294c4c7855f0bea 0x12165138d571402 0x122614884011091 0x290405683b70909)))))))) (q (q (q (q (q (q (q (w 0x5ec1568841075a 0x355c41143b7800e 0x355c2f7855f090b 0x296c5138a41076e) (w 0xede4208007015a 0x18fc64b870d0edd 0x115c36886a70d42 0x207615685b90abf)) (q (w 0x107c3e783db10ad 0x157c2f28959090a 0x2804529898f055a 0x355c2f7887f1062) (w 0x193c5258649103a 0x296c51383b71482 0x11da1dbc007015a 0x15c493850b0872))) (q (q (w 0x33c42a885550bb6 0xaba242c4590a3a 0x12ec3ab42af9716 0xca449386b10e0e) (w 0x2e043b485db0bc2 0x1dcc0e482af0db2 0x297c52a89910e6e 0x1f345e642af875a)) (q (w 0x296c1db82ae8abf 0x5ec1568a27015a 0x1b446314007800e 0x14746b440ad8cd2) (w 0xede6968958855f 0x2076280850b124d 0x1f3a003c233000d 0x2b0c67048238562)))) (q (q (q (w 0x213e11c80d69083 0x1d1a42bc7770e59 0x2b0c542852f0c22 0x2e0419b8ccc90e3) (w 0xae20e4c1c919d6 0x2f345fc49f19886 0x1552508cd371a4a 0x644374b3982e6)) (q (w 0x1d9c386864096f3 0x2e0e33387770da2 0x18fa5c2c723141d 0x1b441f787670e1a) (w 0x2e0e3bb86671706 0x2dc25cbc40b1991 0x10625b8c58507b6 0xcfc2444b9997c6))) (q (q (w 0x2a0e541839c8913 0x114c3224bd9830a 0x1c8c5264be38da6 0x9dc4f8818498ef) (w 0x2f624f8c7df19de 0x17944a54bd9829e 0x100c2f289509993 0x2f662018bd899af)) (q (w 0x2b82676cacd0bdd 0x310c0c24d078ee2 0x33aa685c2bb1887 0x33f420e4d0d8ee2) (w 0x17cc43f883119fb 0x80406b4d1986a2 0x4346964207840e 0x34be2be85ee9a47))))) (q (q (q (q (w 0xe4269bc6930ecd 0x34da6aac25f04b6 0x1c441ca4d378d1e 0x35762bf8d229aaf) (w 0x35860c38a690be5 0x358e2ac87130c85 0x15526b3c57d13c1 0x15f45d74d6988c2)) (q (w 0x4f409f801e9ad7 0x35b40b889189adb 0x116431b4d73827a 0x165407e463788a2) (w 0x211c67885430982 0x14ac28e8aa1027a 0x254a07ec91912aa 0x11f422b88478e46))) (q (q (w 0xdb465b8a709afb 0x1a403e8087127e 0x15f460e84ef1afa 0x339c1e380fd1296) (w 0x19643b8895b0d2e 0x25443bb895706a2 0x32de1ed8ce694e3 0x255c65b877112b5)) (q (w 0x23444a28a710eee 0x2062538c72b12a2 0x16f420e882f1596 0xac62be88230562) (w 0x109a40cc777000d 0x35fe00e8d7d8032 0x4f42ca85a70a86 0x248c4ed839b12ce)))) (q (q (q (w 0x21a21cdc51d0a56 0x3606528801d0032 0x1a5c20e8c1f1051 0x15bc2ca8d8106a2) (w 0x4f42a18b050872 0x1aa26c2c51d1542 0xa6414884f1113a 0x228c1ce86f70de2)) (q (w 0x1074413882d1502 0xd4434b83cd07b2 0x246c49b8ce70cb2 0x53c2018d851266) (w 0x10e42ca8d7e913b 0x296409e8543160a 0x147455089951276 0x10e42ca8c349267))) (q (q (w 0x24bc09e8543160a 0xe6c499889d147a 0x1474550877119e2 0x21fc3e68a109267) (w 0x16f42e18163182e 0x19641a886991046 0x272c4ec89650afa 0x273c4ea89e113ba)) (q (w 0x13c460186a882c7 0x1bc414c829119ba 0xe7469c8d010dee 0x20b454088811146) (w 0x1a5c20e88271052 0x285234cc65906a2 0x27f4527898b0562 0xac60a784030d32)))))) (q (q (q (q (q (w 0x2b2c6898d211a95 0x20b4417879b1146 0xd4420e885d1056 0x264c50284030cb2) (w 0x208e1588a191846 0x2b2c6898ce50be9 0x20ac41785bd0f36 0x100c2be841d0f9e)) (q (w 0x28fc5068c2106a2 0x208c51d897d13de 0x24cc411c77102c6 0x300e0038a711032) (w 0x27544f08cb713b9 0x35fe5b88c2299cf 0xabc6c2c7630c89 0x32dc51c4d8988ae))) (q (q (w 0xa3c14c8d89149a 0x10744138a81073a 0x1dc42018d7f06a2 0x4ac2144d8b829e) (w 0x1bdc60d85f09b1b 0x1dc46c58ce69b1f 0x364653887770e56 0x2b0c34c8ce11431)) (q (w 0x364e1a8841d1052 0x2834610857d1a45 0x1dc42018d7f1b26 0x1ddc3b88163029e) (w 0x1c5388c031b22 0x300e28e8aa094e3 0x1434691c43d08fd 0x6b460185ad1b23)))) (q (q (q (w 0x4e405181d903c6 0x8e4684886f010e 0x339c66e8923078e 0x27544f089dd11b6) (w 0x35cc1cb4d938bd2 0x32dc12f825b078e 0x214c214886919ba 0x300c2a8816f10ce)) (q (w 0x35ce0f2851d14f6 0x115c6cac7231491 0x148c28180129b2f 0x365c2a8847d1622) (w 0x23b46848869010e 0x17943bb8a51126e 0x2e126ccc0070d9a 0x13bc06b4d9b8afa))) (q (q (w 0x28c0ec8c1d0406 0x23a411c80870272 0x1964391893110fa 0x33741e38d9b0d2e) (w 0x1c8c4f9420386a2 0x115c1018c769b3b 0x17942a9855102de 0x1b7c1534d9f8d9a)) (q (w 0x1d1a6d0c4570c86 0x2a146d08d9b9b36 0x1dbc36286f1113e 0x19641a882ad07f6) (w 0x115c6cd4da38d2e 0x5144148557150a 0xd446d18699083a 0x368463b4d9b8d2e))))) (q (q (q (q (w 0x368e15683fb0ede 0x14bc2fa842f17bd 0x344c6a585711b4b 0x2b0c3cd88a31596) (w 0x20a4415882d105e 0x21740438da3083a 0x264c4788a0510ce 0x1c4c2928d9b1432)) (q (w 0x179432c8d9f0e1e 0x3452478c3510d9a 0xadc3c987f50f96 0x1f7c4f8827700da) (w 0x107a4f8cc111002 0xf6434f8d159832 0xff420089f09a97 0x194c14c863913e3))) (q (q (w 0x15440a284571472 0x25f451d83510aa6 0xa644f84da793de 0x1dbc6d08a390ca6) (w 0x28ec1a882ad07f6 0x36926d0c9ef12fa 0x20a44178ac31596 0x1c3c3898da1083a)) (q (w 0x840438d4b1b4e 0x239c2be8d0910a6 0x23c45068c21125e 0x1794395837306a2) (w 0x364c6cc87710d9a 0x1b343b88d730e56 0x1c53887770bca 0x61c61c8c6691e3)))) (q (q (q (w 0x17d426881cd095a 0xcfc1a388650bde 0x333a0e6c10d0afa 0x73420f88291586) (w 0x2854611810d07b6 0x1ddc51f8a4f1316 0x34520e6c1bd0ee2 0x12b634b858507b6)) (q (w 0x281448e886119c1 0x19642568a1914ae 0x344c6a4486586a2 0x20bc3e9879b1596) (w 0xf6c20f88291056 0x25f44f78a0d1842 0x24761a888651476 0x73252bc4570aad))) (q (q (w 0x364c6b988f1123a 0x1ddc2f286cd0ee2 0x73653880070e56 0x23c622885e30aa1) (w 0x11ea538c07d08f9 0x35b261ccb110896 0xccc1534c678256 0x30c2667c6430c7e)) (q (w 0x21c6c84c318f36 0x1f428b847c99c3 0x2b1656285369a27 0x58a420c8411051) (w 0x1ddc3b88ce71266 0x15c04b4d49800e 0x35266a489449adb 0x24ce3bb893301f9))))))) (q (q (q (q (q (w 0x364623e8b110a35 0x362e22b8d8b108d 0x362c2aa8d6d1b21 0x5ec3bb8cf11266) (w 0x147406282ad0bd2 0x1a443064d6d9806 0x35b63958d6c8c1b 0x11d261cc0971871)) (q (w 0x11d26c5c47d006a 0x15f460e4d938896 0x366632c84f90d2e 0x255c4ad894b069e) (w 0x1ddc3b8882312a2 0x7340038d491ada 0x17943b88d729adb 0x356628e8d590eee))) (q (q (w 0x1bd42b884d71559 0x21fc45485f30bea 0x196427c8d0f10ba 0x273c1a7881913ba) (w 0x1cc4ea89cb13b2 0x35b46ac81e5039a 0x366c50a4819800e 0x2176389870f1432)) (q (w 0x10742fa857d1b45 0x6143cd882b10ee 0x1c4c387877110ba 0x15f4619818490bb) (w 0x2172619ca0d1842 0x13bc6198551069e 0xab40628c391b16 0x1cc2ab814502f6)))) (q (q (q (w 0x29346cc8a0e818b 0x1fc242ec7231492 0x13e42be86530532 0x28fc5068c211472) (w 0x115c3f8c07310ba 0x17943668771018a 0x13e468c40c5869e 0x312619c0730cb2)) (q (w 0x35b46ac88190eee 0x316003872b039a 0x35220e6ccb710d1 0x35fa40cc0071ab2) (w 0x18e261cc9570806 0x34662018d0f8532 0x2f126b6c95b149a 0x28e466b88270532))) (q (q (w 0x35b41ed84ad083e 0x5143b88c3906a2 0x19b433f85510aaa 0x219a5e2c51d0e66) (w 0x150c0958853039a 0x24cc5e2845908ce 0x1474399867f0ee2 0x150a0e6cd591806)) (q (w 0xa6442449338256 0x3140e68818978b 0xf1c66e41cd800e 0x206621588671aaa) (w 0x19fc6a48823108d 0x73406287330cda 0x20644294823800e 0x336c1c9481990d2))))) (q (q (q (q (w 0x336e6ca89dc9873 0xada6a4ccdd13c1 0xe5452682630532 0x35243fe80fb19ba) (w 0xd4420f882b171a 0xa644f8839c9aab 0x275451c857d1a96 0x35544f78a0d1842)) (q (w 0x2e344518d031a02 0x209c415882d1502 0xf1c66d8351083e 0x51440c80211872) (w 0x15442ab87170a4a 0x19b433f864906e6 0x1b342f287710e66 0x1fc410149f1800e))) (q (q (w 0x214c4378351095a 0x80e3b8886910ce 0x213a6aacd9713b9 0xbc446d8cd10172) (w 0x4e453584f90732 0x2f4c2be8923183a 0x273c4ed89e119ce 0x367a427c011055a)) (q (w 0xd443b8891d0fe2 0xf1c572884e8fe3 0xab43f889e119ba 0x5bc10187710c92) (w 0x19b42f286cd0aa6 0x1fc61a887330cfe 0x213e2be8d4b1b4d 0x1fc45068c2113aa)))) (q (w 0x80c0108d5506a2 0x19fc1b9855302de 0x11bc36685e50cda 0x73441189f108d6) (w 0x80e00380c50e66 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,74961813346609485027024921),(5,1711436584052203597),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(41,84929621543246900267909127),(77,25942836127355921462632720756362311845709443399697),(86,1153054011261821104),(96,131401304367238),(98,42706074286350191387920407719217201177),(106,7047444454062500708488),(115,623989487800172860193413234836),(122,12081062043),(126,7933059317932142870556),(132,959366236432547907),(143,126458199482454),(175,118477903297335521668382726),(177,343044507321093824176130785251918832984089),(186,117658348617879),(188,954848893111279751),(209,17613853160286055090968586459025743899),(211,1153060609002815695),(216,9224371956933029240979),(228,633901773564589933942399058079),(230,42706074286358653868657710123440144409),(235,544992733543399456),(257,42706074286357747174292999151559114777),(259,62871189992352237745176712),(294,9445872513899875115196),(298,80273342496803),(314,10773348923201055662084),(315,10773348927599370608644),(318,6936804533563372503173),(324,810742502202318980),(325,1026915284316102788),(326,1026919682362613892),(334,10847144912193109417990),(339,95668787273862),(340,126455515512999),(341,126455515504774),(343,127008492937429),(344,2676399796569384112456899440973833143960461337),(345,1085495069049110694),(366,846776247694688277),(367,14794766160564486242338),(381,1711436584051941421),(396,86441664311034065799340054),(397,18858582120),(402,128452426897000134244352014),(408,113260906135695),(410,9445872507301328797870),(440,102266662445202),(443,227799103071321209012989624332),(461,64987622045102756308893724),(473,1932061834005889044),(475,5030428807029197617490431284813844),(480,13429788191944442740780),(499,9335106447525364908189),(500,8633927506343123763357),(503,1121523314164293729),(505,138551150149788),(506,123159664394295),(508,16107880560),(515,14757679017633627095070),(525,309519165702405850142901403680),(528,80273342496835),(530,139104395952316),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(538,10367538570177045381128),(539,1459221259950268420),(549,1026937276964839556),(551,1711436584656273485),(561,1035945575865442438),(576,1071984270166999255),(577,14905446625006944854050),(578,9150670546281929171064),(580,3837170491152367091720),(581,1441220604194979871),(583,15053020595190753755202),(585,923326993851793540),(588,932334193106534532),(591,986377388634980484),(593,119860593524899),(597,14362288214),(598,37783101282034711968088093),(599,257506036793989633953746812936),(620,124825649582289029129879566),(660,981902380739747986),(678,29319919505397767626555414),(687,15975263196342934249477),(709,132506655146199),(774,15436906723),(795,70730204196258027511496836),(796,2287643989510319243286),(797,4612194975766842515488),(798,136904768397465),(844,37885533460875536670950309854135451670),(845,2515281252579394438835855339831324),(848,1085494518689226902),(850,13429734148748914294828),(851,1085495069048881318),(852,1648378493358686254),(862,1135039063399366860),(863,1080994217999302828),(864,1135039063399170220),(865,1135037413527748780),(870,14429708423),(871,623994324093810174514053849224),(881,1080995317645164718),(894,139104395632813),(930,127008023158934),(934,1607853793696514108),(963,14351864145614343290884),(964,154487558414356),(965,14499438098204019703812),(966,711616573504430103),(967,3579060201952221798408),(968,14352044302795457003554),(969,14942159955973048942596),(970,15089733908562725355524),(971,7748447747163028619411),(972,229252201357332),(973,3449113),(974,563003285439946772),(975,11843318661460032880688),(976,14499618255385133416482),(977,4612122918172804644893),(980,3350793),(982,3318029),(983,33852911673054519103692804),(984,3481873),(985,3514641),(986,3547409),(988,3252501),(989,1703885830509216145507382959587332),(990,120960574922900),(991,3252503),(992,1744450650320982405170890815881220),(995,2629913),(997,3514649),(998,3547417),(999,1393940870750534630119094804462970780283822105),(1000,3318043),(1001,3416349),(1002,3121473),(1003,3514653),(1004,3547421),(1005,3383583),(1006,3547423),(1007,3252517),(1008,3350821),(1010,3252519),(1011,981902380337037398),(1012,936862535100989575),(1013,89464348029139843910148101),(1014,2548009),(1017,3481897),(1019,3547433),(1020,1860020734991491098),(1021,1878035133500973082),(1022,2213825479221123923988),(1023,14352044320389790793794),(1024,14905446625006743552034),(1025,15089914065743839068194),(1026,14499618272979467206722),(1027,8560320698775009263749),(1028,1391681011582730300),(1031,209460522156052),(1032,563009331076177940),(1034,14942340130748496445506),(1035,614081130122138649675026276472),(1036,343044507321091374593694086865858119147552),(1038,1117025213370474616),(1039,3350845),(1040,8117535783463230546077),(1041,42706074286348981613550565699403120665),(1042,129202415255684),(1048,3547457),(1049,108312969494662),(1051,999917325984645255),(1052,3252549),(1053,3318085),(1055,21542936680),(1056,1445708812404367385),(1057,3318097),(1058,2287612455515962130452),(1059,126454440845342),(1060,31434358922440823179313160),(1061,756685010740740136),(1063,11450794582286878462868862612083704807265373693120700716621828),(1065,1026900988382969956),(1066,954843394345042004),(1067,16712081640),(1068,10330424401798990340103),(1069,138000387637410),(1070,343044507361658644592765778591512642453521),(1071,414377898989232148),(1073,68725181423645),(1074,41874982017865801984957081551261376537),(1075,1134987379439861884),(1076,1080944183911415920),(1078,963850593599782998),(1079,80273342496822),(1080,15385147565158326566997),(1081,1261083214357930006),(1085,15034138720),(1086,1035908187637710950),(1088,3416421),(1089,3449189),(1090,3481957),(1093,1531274456545304595),(1095,684627416702812184),(1098,1008886589873487968),(1099,13540387581146570522690),(1100,810728206269186100),(1102,179608962498782770987005328053948798572583614270373913),(1104,24764162152),(1105,3481969),(1106,657604719426961424),(1109,1387164214124421140),(1110,10330559504839539228677),(1112,123709488251030),(1113,1715930838636208164),(1117,77380587593328783764242580),(1118,138548934582325),(1119,5192846561340858964052003227664432),(1120,940903649198873063455611125820),(1125,107598382910851808959569961),(1130,1387164214594281513),(1135,1085493419378909320),(1144,118211594543263),(1153,1878056573977665577),(1171,1117012568181407864),(1177,959382182505652371),(1183,711649014467035166),(1187,1603338648727035949),(1188,689133764974657566),(1205,1878060425221546020),(1207,382835108606115869),(1230,4612194980714644938793),(1242,9445872513899875238061),(1254,77380587633869427754893516),(1266,77380587588826834210037908),(1268,207262103076896),(1270,1085491218543353992),(1272,23477912627258324724952919713770094151427221094425),(1274,1153060607727452318),(1277,1080989263015518262),(1279,186923151433795),(1281,1116972980930379896),(1283,1080990362527146085),(1288,8052809884763821792955880461033497),(1323,127008492937366),(1328,1441184869798633501),(1329,1080990362527146038),(1330,176480005619772),(1331,176477790969876),(1332,2892057),(1333,828761848849604741),(1334,70730683680981960566825122),(1335,6383316631413488566420),(1336,1044949476047986823),(1337,563009333223923780),(1338,196271215050844),(1339,8302025743298779676831),(1340,3023205),(1341,122060220833942),(1342,1387155418501259289),(1343,118211594543302),(1344,3383607),(1345,1265545583842869270),(1346,3416445),(1347,1715924790516776992),(1348,4612172460519766851616),(1349,140754468847806),(1350,140753462083795),(1351,544759509646406076895413289100),(1352,1445673074249875464),(1353,9445872506202152935572),(1354,140754468831452),(1355,118211594150041),(1356,6936791021115222950025),(1357,703187724824897537175839735820),(1358,123709488226454),(1359,117112082432133),(1360,117112082702469),(1361,3121521),(1362,1387141674135953433),(1363,139104932954332),(1364,136904768397481),(1365,990909030104211609),(1366,262472003637517751443241058334),(1367,140754468700348),(1368,72845455256526777146785932),(1369,833250051756556328),(1370,16980582632),(1371,16980582631),(1372,1008874494305812576),(1373,3121461),(1374,12950091753193531080738),(1375,111225640025578959729721392),(1376,7932847631706153353351),(1377,3416405),(1378,1589821251701473300),(1379,1062975421309026473),(1380,1044962122311327910),(1381,3514721),(1382,2892097),(1383,1445708813008764960),(1384,29319919473862673959354400),(1385,279256165802868768),(1386,1391646373744869408),(1387,15348127970173423058976),(1388,127008023134358),(1389,3449173),(1390,29319845686885279139627028),(1391,120960574963917),(1392,140754468831420),(1393,122060220317831),(1395,139103322153148),(1396,8412724170455587283040),(1397,2629943),(1398,140754200436920),(1399,689132662241525788),(1400,500954135271504611083693451522241779335200),(1401,118210788843670),(1402,16711614633),(1403,131951059410985),(1404,2150158270771006118241827568320546),(1405,1085498914319466658),(1406,846777897163399315),(1407,959370087072440467),(1408,1044961022799618212),(1409,968383332164452484),(1410,120960709206164),(1411,9445872513898734067869),(1412,175934678630432),(1413,5866771764703841648776),(1414,1139527817807241364),(1415,828750302635278469),(1416,127557107761288),(1417,3416373),(1418,9445872508950931939516),(1419,9445872508949925167261),(1420,2213847997219260776468),(1421,2793781),(1422,187470289600532),(1423,382843355278901268),(1424,1535780805421957152),(1425,118211594076295),(1426,990909029164490899),(1427,117111746961555),(1428,169878573416480),(1429,29319845709414273399390228),(1430,3514709),(1431,702614874425565238),(1432,725165861937872926),(1433,1044936279962443912),(1434,1153060607593250925),(1435,3449209),(1436,64987511328596873991831686),(1437,8301890605070100381838),(1438,9335052421375286984858),(1439,9445872500154973159629),(1440,13134550210372348321833),(1441,1153045213624918169),(1442,9445872513899069612189),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,169882935853116),(1447,34155880916661280966967316),(1448,1711436584387575837),(1449,1031445275242299525),(1450,1017935026519163058),(1451,117111746961556),(1452,711652310518079512),(1453,176475643224084),(1454,720660063086346385),(1455,13577871053491706593328),(1456,792359307813995982170555228192),(1457,106389051217826614903808017),(1458,208922041360444),(1459,15975348768584749072420),(1460,2213857007717453111318),(1461,9187433413538822389784),(1462,1121498015665127448),(1463,1441184868859117585),(1464,563003283896270877),(1465,2531625),(1466,209460992057380),(1467,828750302903738501),(1468,70730204155725627308146742),(1469,98966516506685),(1470,1044961022799683748),(1471,1017933926403367090),(1472,140754468847838),(1473,1121528813870366817),(1474,126458064961591),(1475,623994323983129723818510745796),(1476,5192923331761425261497770068058322),(1477,9335106447525834768546),(1478,3449129),(1479,279807093712985176152765308945),(1480,208923115102268),(1481,1135011022027194523),(1482,229256563753020),(1483,77380144785875131272806559),(1484,563009331210453024),(1485,5111761502069798697521240633606277),(1486,169333179719716),(1487,229256563884092),(1488,262473514794756239832709087236),(1489,208915598639157),(1490,194069977014340),(1491,1139531116677685405),(1492,9335097462319832735940),(1493,9335097462319832735908),(1494,1139534964633067667),(1495,229254349103172),(1496,1044949475913769093),(1497,89464348029142593159110694),(1498,10920981453922841731110),(1499,1139534965237235890),(1500,136904701436071),(1501,118211795779732),(1502,1441220603456757785),(1503,3579091739246321958944),(1504,1711436585461653564),(1505,14362771508),(1506,257522660298858163390787092488),(1507,1387177410411536409),(1508,1121489226686472340),(1509,563003285439946777),(1510,10330559509787811454981),(1511,169333179719700),(1512,563000536660877337),(1513,1080989263283986486),(1514,279256165802835988),(1515,12080308276),(1516,2029313002488157380616),(1517,9445818464106941382829),(1518,5192920853161189796119410466488524),(1519,127556503273553),(1520,563000534983114784),(1521,1085495069048955046),(1522,563009330606374944),(1523,1711436585461260333),(1524,3121433),(1525,37783101282034712303706137),(1526,12987016787982039646225),(1527,810733700538114069),(1528,3121493),(1529,574473397570256365454703108116),(1530,4612194980716792684564),(1531,563000536660934676),(1532,14647012050793696116740),(1533,68725651185684),(1534,7047039075114281074713),(1535,2213825479221123923976),(1536,67102393593621030745907350),(1537,118211795656837),(1538,1711436584052170821),(1539,175933739221024),(1540,1387155418031357977),(1541,3547445),(1542,229254349103124),(1543,208915598770229),(1544,14610298719827390726178),(1545,137454927200319),(1546,563009333559468052),(1547,14610298737421724516418),(1548,1445724207111176252),(1549,3023201),(1550,279807093712985204193264795680),(1551,229256563884124),(1552,1157562008733712484),(1553,141303955292272),(1554,75566055071195379098968221),(1555,990912328638914717),(1556,29319587432472643843104788),(1557,2531609),(1558,2924841),(1559,828761849185280148),(1560,154485544845344),(1561,2292162378420493765982705542176785),(1562,8634103167071704154212),(1563,9335097462319832473764),(1564,846777897163571333),(1565,3394583733124747919368),(1566,16912449623),(1567,16913186940),(1568,1715930838636208196),(1569,1337586683192983560),(1570,12986944728738130296861),(1571,12986944728738600034329),(1572,1950105371452669977),(1573,3394583733124747935764),(1574,1387155418031349785),(1575,4612194984562465775648),(1576,10330415389651463372805),(1577,117658213605404),(1578,118211594469535),(1579,5213195816684317401372238150967328),(1580,235299515310100),(1581,1445708812874547232),(1582,1711436585461653596),(1583,136904768299161),(1584,562996686692261908),(1585,9445818464106941358256),(1586,702608274738061333),(1587,959366236432547868),(1588,614087781132905173920030982280),(1589,1121523316177813670),(1590,66497856833787026402869393),(1591,1013428127752904902),(1592,123709756727494),(1593,118210788769939),(1594,1153058958661370015),(1595,138553901154359),(1596,16711983288),(1597,1878069771674361916),(1598,828761847171096613),(1599,5192920848324896149781944565596316),(1600,16711999672),(1601,6789154008234084974727),(1602,13171484235866900856880),(1603,11363757328497979400212),(1604,136904970150000),(1605,9445818456959444705440),(1606,9445818456958974943392),(1607,136904701681848),(1608,75564874335441879278280861),(1609,846777897163235461),(1610,1441178272192004127),(1611,105014636109975),(1612,9445872513900143747260),(1613,8560329705971109666951),(1614,959382182505652377),(1615,37783101313563760603562032),(1616,140753462124734),(1617,1022420481855627428),(1618,1022418282630906004),(1619,968391031027835033),(1620,9445800442560800989344),(1621,123709488152726),(1622,1080989263015518249),(1623,122609975345182),(1624,140754267127919),(1625,1044962121102721159),(1626,1445724207446794300),(1627,37783101282034711498301465),(1628,71939277558301698171330705),(1629,8855464055267173736489),(1630,1139534415078768788),(1631,1531292598487392285),(1632,1071984270167023814),(1633,8560320698772593418404),(1634,207262102978592),(1635,138548934582326),(1636,1004420928631373854),(1637,1135033560404377661),(1638,77379886531457549583270047),(1639,8560329705973257404550),(1640,125355601207437),(1641,1441182120885346333),(1642,270245117921886240),(1643,8412719718532670545975),(1644,175934544412704),(1645,16108011632),(1646,4612194980714644840480),(1647,4624934140076169162931527503552660),(1648,127557107327109),(1649,1265562078530797588),(1650,123314603042287727034376258),(1651,623994323761160712764617105433),(1652,17614360195764927671581866039235985412),(1653,140754468716734),(1654,1445708813008863264),(1655,119988322814686348131360772),(1656,14430126287),(1657,10330320812410021150725),(1658,12986944727639021322271),(1659,139102516822221),(1660,263423248625114337890577799455958724848169541986992132),(1661,75564874335441879479607453),(1662,8783075671440416604968886089228296),(1663,1441214007192395808),(1664,1657386792460812336),(1665,1333122667527872547),(1666,7674638256169058181253),(1667,139104932954300),(1668,968373436358566035),(1669,257506036793998641153001570312),(1670,139104932839614),(1671,31132127499066211769253910),(1672,2515288693821595319438654726225964),(1673,1085495066833854599),(1674,4612172457768705720352),(1675,4746549368930991317358360409645189),(1676,31131869213120133549252630),(1677,990910129817165981),(1678,1117018059497611305),(1679,1531277205727518788),(1680,12986944727088862855199),(1681,1044949476517675141),(1682,10330559504839942021139),(1683,990909030104211589),(1684,1080994217999442092),(1685,9150589481488167305336),(1686,27808430045344575414018068),(1687,12987070831177568526368),(1688,86865646895151),(1689,9150589481488032718968),(1690,12987016787981905797152),(1691,17181794526),(1692,1603406818918072355),(1693,968383331761438748),(1694,122060220391559),(1695,13134644792564009181252),(1696,9150553421901131186296),(1697,12987070831176964505632),(1698,208924121587772),(1699,15385147569556574478372),(1700,76166496054778847702622240),(1701,4612194975766037241888),(1702,16912449657),(1703,1878069771674361948),(1704,15385147569556373119061),(1705,138553901154425),(1706,131955825369200),(1707,1130504673687797908),(1709,76171551124778208997392574),(1710,29319587319862861882433561),(1711,968387732626989206),(1712,29319919473846178935898120),(1713,70126220933327874010955926),(1714,277330608654923736974124138512),(1715,1134960438653132854),(1716,1040449725516660871),(1717,1878069770600489028),(1718,5111736720295437136793663827083286),(1719,139104395968702),(1720,139104396099806),(1721,23021327187759953706509412447149616845512023212057),(1722,1135029716073283614),(1723,1139542110049312935),(1724,139104194642110),(1725,208915598762076),(1726,579421832443704366947898638468),(1728,8855419053362740494448),(1729,9445818460808339390640),(1730,9482671416008819392678),(1731,208915598639163),(1732,9482671416008282644646),(1733,127557309087877),(1734,64382642513860942950875268),(1735,2292179711696774801765023678332960),(1736,72544109475047531231707272),(1737,70126110207823587592159364),(1738,131956831289399),(1742,15435587639),(1743,188588428547398910435743822749100771355457358905180176),(1747,170630135868294214145044896672154100991976141716922372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752224,get4 s2752224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc66a48cdd18ed 0x24764ea87231471 0x30e46aa83c70fe2 0x80c38b85251032) (w 0x1ccc336867f13e2 0x1b343b881cd018a 0x2de2062c0071046 0x273438c859306da)) (q (w 0xe6c673873719ee 0x14746788c0313b6 0x12b444e80fc839b 0x3f61a8851d19e2) (w 0x80e4ad814f1ad9 0x341c2a1868d1af9 0x97c1b68383070e 0x33dc4e687190b26))) (q (q (w 0x183433f87310e6e 0x34621cdc72d0cda 0x254451c87f1829e 0x36541a8820301fa) (w 0x35ca07ec66d0cfe 0x10a240cc5e50d9a 0x147422c84671266 0x206407e48239806)) (q (w 0x33c40e6839b0cfe 0x183433f851d1806 0x81a07ec72d0cda 0x21bc17888db014a) (w 0x11ac204840b09f2 0x22fc60e8d0908de 0x248c36685530aa2 0x25146578bd30afa)))) (q (q (q (w 0x19240b189e119ce 0x3f44e7896713b6 0x1cb433f89dd06a2 0xcd2052c007018a) (w 0x131c35f82e10dc6 0xdac1c18d070eb6 0x33c405287370e32 0x19b4306867f0e62)) (q (w 0x29600380c50e5a 0x10ac204840b1a2d 0x248c1e386cd117e 0x25146578bd30afa) (w 0x58c4f08ce71a92 0x273c4b389db0c92 0x27741a889d501fa 0x1c062872d0cfe))) (q (q (w 0x58e05285250e2e 0x2e040e6c3370dc5 0x934683420799d6 0x15fc56585ee866b) (w 0xfb420f8923105e 0x81c2dc8335078e 0x11ae4ed80190737 0x155c26f805708ed)) (q (w 0x12442f0844b1702 0x19fc437845908d6 0x11ae4e7872d0cda 0xe6e4ed839b0025) (w 0x5cc1cb82831999 0x155c1f68139066e 0x27342d78ceb1702 0xe6c24885e108a2))))) (q (q (q (q (w 0x148c0b1846b001a 0x29438787170a4a 0x276c4b389dd06a2 0x19fc2f4817b139e) (w 0x31407e872d0cda 0xac442340a5800e 0x28343e7895082c7 0x58c51d897d13de)) (q (w 0x58c10142838406 0x4446d3416386a2 0x25442be8d4b1a5a 0xa0c2dc8163141a) (w 0x367a0b1c3510406 0x214c65b82b190ba 0x1b342a9816f10ce 0x36541a881630bca))) (q (q (w 0x1c336867f06e6 0x1c06280fd0e5a 0x2194158439b814a 0x213c52142b186a2) (w 0x58c2f282b1141a 0x19fc1b98d9506a2 0x31407e872d0cda 0xe6c01080a5000e)) (q (w 0xe7414c8a3882c7 0x155c54081450d32 0x1b8c20e8451104e 0x2a343b5833707f6) (w 0x1c3c10182830b72 0x28e2101cd9506a2 0xe7414c8a4d0d32 0x209c2ab8a81028a)))) (q (q (q (w 0xfec371841d08a2 0x1794546876b066e 0x1c3c6ca83510406 0x1cb4336867f02c6) (w 0x29400380c501fa 0x18dc00c8b3882c7 0x341c19a868d0026 0xdb41c185e50bb6)) (q (w 0x33c438c820704be 0x1cb4336867f0e62 0x19fc6ca42038e6e 0xa0e003872d0cda) (w 0xf94158c6bf1a0d 0x81c4fa849105ca 0xe6e20186388707 0x1fc44a5446b829e))) (q (q (w 0x2f3467c468d941e 0xf1c3cd8acb15a2 0x107419a882b105e 0x21f420180450032) (w 0x27cc5228a471302 0x1c8c1a8873712a6 0x10f428684768f9f 0x211e0098819810e)) (q (w 0x2342427ca4711d2 0xa642358955108e 0xd4461987cf109e 0x335c0a78d0e88d7) (w 0x1a3423589511472 0xe0c2dc85e10a9e 0x80c29185250cfe 0x5ec396866d0c1a)))))) (q (q (q (q (q (w 0x2940b1828306a2 0xe0e062800701fa 0xfb44518b5f1a0d 0x10744e685af105a) (w 0x81c1fd86c50922 0xe0c2f28ceb1702 0x19242f4828306a2 0x1cdc05280fd0cfe)) (q (w 0x18340b182030a46 0x1c062872d0cda 0x100c34c40a582f6 0x149421540fd829e) (w 0x80e225847682c7 0x2f72052c2330149 0x169454a42838dae 0x2e406d43838d62))) (q (q (w 0x1a363918a1e88d7 0x1a3e7c0a513a1 0x8cc07e484790ae 0x334438b839681fb) (w 0x213e09e81e30a82 0x1a3422986dd09d9 0x1f9c27785e70176 0x15bc2d38595183a)) (q (w 0x1cc4718239109e 0xd4432c8233055a 0x213e50e8a250d2e 0x147c21c84cf0fcd) (w 0x15cc2a08547091e 0x28844f3856f0b02 0x23244148cfc90bb 0x200c42e8747150a)))) (q (q (q (w 0x25d409e884f0912 0x1a5c1a886590f9e 0xf341e38cb71256 0x211c5128cdd07b2) (w 0x2945108233143a 0x1a642008c10909f 0x2fd4080817d17f2 0xf641e6807100da)) (q (w 0x5f6119857d19ba 0x33bc0c28be90e8d 0x122461d8c110222 0x213c504857d02fa) (w 0xf341ec80fd129a 0x289432c869719ba 0x28844f38975108e 0x287451487cf0466))) (q (q (w 0x19b434640fd814a 0x1f3c00380fd02fb 0x2ad400340fd814a 0x1c3e7817d01fa) (w 0x53c4a64007814a 0x1474411855081fb 0x12261a18c9482fb 0x278a16ec3c705b9)) (q (w 0x20ec448469993fe 0x2a1422747cf886e 0x1be03788ac9047 0x17ca1a5c34b083d) (w 0x176c2a8483b8b86 0x1b44334863e908f 0x2cdc4388728909f 0x2196414882b10bb))))) (q (q (q (q (w 0x217643a885d10ed 0x21c60a784030739 0x21de21981110a6d 0x18fc448cbb90c81) (w 0x16dc24a85b0913b 0x16de56588b68b63 0x181a456c22d1889 0x1dfc39848bf89fe)) (q (w 0x28ee3bc873093e3 0x2b4604581330339 0x1d5a572c59b0a8d 0x2cb429a4b378d56) (w 0x2ce602c8c9a8a6b 0x1d3a5afc117123d 0x2de61ea86971882 0x6725eecac3197d))) (q (q (w 0x2fd60968be98106 0x1bda619c7770e69 0x1fc2154c3b89f2 0xd5427c8c1c9883) (w 0x8f40b4819a988b 0x306c2fa407980f2 0x15c0ce4c1b8dea 0x20d421b4c95832e)) (q (w 0x2a1c3a748358f0e 0x18b264dc4f9150f 0x190265bc6af050a 0x18b21f7c63f07de) (w 0x182c3154cbf8c16 0x14742aa4cd18cc2 0x1b1419e86f099af 0x198430583ee99cf)))) (q (q (q (w 0x33f622b847499f3 0x72a68bc51d0a7d 0x10fc29f4d19833e 0x3526325861a9a5b) (w 0xbee1ec82fb083d 0x14c26aac5130c0d 0x182c38c4d598aba 0xece1d9880c9adb)) (q (w 0x15026b9c3d51339 0x6026bec53f007e 0x1dc43984ce399c6 0x365e11385f49aff) (w 0x6024ffc57d13fd 0x100c20e4d998466 0x14d629a8c589b37 0x17fa6cfc1910c05))) (q (q (w 0x11042a34da18a26 0x14643024da38276 0x369e38f8a009b4b 0x1b746d4c4530c7d) (w 0x36b636887669b57 0x2a5a6d7c71f1395 0x2ac5474db18a3a 0x36ce2ea876c951f)) (q (w 0x4c2104db58dae 0x110c23b4db7803a 0x36ee08b837a9b73 0x150a6dec30d0511) (w 0x1c6c4f94dbf887e 0x370e22b847a9b83 0x364a6e2cad913e5 0x1cdc5a24d939b16))))))) (q (q (q (q (q (q (w 0x2bd61d28af4968b 0x1d6a5b3cb671111 0x181a6e3c7370ee2 0x302c44445078a0e) (w 0x154c27185549b93 0x2d7611e8b5c9b97 0x266a6e6c67f10ad 0x19b43964dcf8742)) (q (w 0x14d608b85349ba3 0x374e2a084c10a85 0x1d2a073c0e70a81 0x117453f4dd59192) (w 0xf0c1df876e9baf 0x376e11185ee9bb3 0x2c426eec34f0839 0x1daa6efc4570cda))) (q (q (w 0x1cb21e1c3c3077e 0x199c3964de18ef2 0x379641888889bc7 0x151a6f3c6610e59) (w 0x1c8c4e54de98b32 0x19b46ce49f393e6 0x37ae12086069b3b 0x37b62a880630aa5)) (q (w 0x37be20182230839 0x190a6f8c51d1bd9 0x148c00c4df38546 0x2c442aa855709ba) (w 0x37d602c806108fa 0x1cb26fbc1710ab1 0x1aac3164df98f06 0x37f603085549bf7)))) (q (q (q (w 0x18f44cd8d731365 0x8ec3014dff874a 0x2b94312872c9c03 0x7343b54a939526) (w 0xaa403341cd8ece 0x380e28e8cf695cb 0x2c325f6c23117d9 0x381628e8b0d8262)) (q (w 0xe5a703c50108fd 0x11ea165c3930596 0x182c6f94e0988b6 0x1c3c6f64df388b6) (w 0x32a6654875e9c17 0x1802706c5d31a79 0x86c20c4e0f8a12 0x10fc2a34e118806))) (q (q (w 0x3e270ac1371c27 0x59c091836d0a4a 0x385e2e885fe81f3 0x36da70cc5210a81) (w 0x1c1a4fcc9f90032 0xc443604db78652 0x38762908dbe9c37 0x60270fc60b0c5d)) (q (w 0x172459e4e21844a 0x172c39e856c9c47 0x137426f876c9c4b 0x14fc38787569c4f) (w 0x11da714c4b9097a 0x115c3224e2b8116 0x38be1d18a3a9c5b 0x272a718c3a30e61))))) (q (q (q (q (w 0x1cb46d78a011b3a 0x38d66d78a011c67 0x1b026f5c5d91bd5 0x1de471a4e37861e) (w 0x37b26d7cdaf1402 0x1c944e54e358a46 0x38ee33787329c73 0x27aa71ec3a50e61)) (q (w 0x1d3a71fcdaf1796 0x1c8c6e24e4187aa 0x371628e8dbf0316 0x10042e382651579) (w 0x17b41bc8d870446 0x302c463841f082e 0x2184596882910ea 0x278c2be89ff175e))) (q (q (w 0x266c1d383511b8a 0x108c4fb8969090e 0x38e44f389eb091a 0xf544e583731b5e) (w 0x3ec2b78adc890f 0x147421f8dbf0a7e 0x24041198e3f13c6 0x27ac1ea848715ea)) (q (w 0x121e71c89e71b5e 0x37b426385db13f1 0x14fc1c781090c66 0x147421f8cf11b7e) (w 0x15f459089fe8213 0x2404119810913c6 0x121c4d941098c7a 0x279c39989eb0212)))) (q (q (q (w 0x38d2084cdaf1c72 0x4a44fc84210bb6 0x14fc6be89250872 0x2a1c2b78585160a) (w 0x38fc4f1851d19e2 0x2404119869707aa 0x27ac08489ef1bfe 0x38e44f387331b5e)) (q (w 0x26cc0628dce8843 0x37fc48082330842 0x27ac399810913de 0x38e44f38e331b5e) (w 0x292062c9cb1b3a 0x24041d38ccf0c16 0x24c048807d1336 0x1ccc4f9845708fa))) (q (q (w 0x13bc27c88dd1b3a 0x36bc4f589cb018a 0x2b62052ce3913ce 0x37d432140c58a4a) (w 0x4263368457199e 0x38cc05287711409 0x10863058108814b 0x19fc052885713f9)) (q (w 0x1cb2052c0a513fa 0x2c12243c77d0cfe 0x2a406f448d8262 0xfb464c45118a22) (w 0x1dcc0e445c78e6e 0x237621f84748393 0x240622885010cea 0x11da492c45308f9)))))) (q (q (q (q (q (w 0x5b42ab807f09ba 0x266e2e085ee92d3 0x345a4f1c1371609 0x2946d349e7887e) (w 0x148c2a940a59396 0x148c2ed85529397 0x27ce389862a93df 0x27de3178dbd0c55)) (q (w 0x49470e49f98e26 0x2af603f819a93fb 0x1ca256ec6671865 0x166c29f4b21915e) (w 0x166c3ba8a949867 0x369e33f87329b3b 0xa220d3c5d5034d 0xf5420c430b8616))) (q (q (w 0x36f604384769b5f 0x1dec24885050505 0x4c00e88548507 0x33ea6e2ca130032) (w 0x216c1f48cfb8812 0xd6e1b0835b05e2 0x155c2a9846102c5 0x9fc1b5839082c7)) (q (w 0xfc29e844a86c3 0x12d42ae848e9b9f 0x37fe2be8a889beb 0x32e2719c0410511) (w 0x88c4684cb98a06 0x8cc5ac4e35846a 0x6400e888e96b3 0x1e5a71cc9110026)))) (q (q (q (w 0x388a3cbc5210256 0x31d2711c58f0a46 0x6271fc70f0eea 0xbc2721c4ff0a12) (w 0x1d6c3ab830f0772 0x29440098d809c8b 0x3b41c3837094a3 0xb43ca8df4870f)) (q (w 0xde43a5837b0e92 0x211e29188469b03 0x1b8a5a8c3df16a1 0x25d26fac33909d6) (w 0x95c5ce4e478e4a 0x392615a895c973b 0xd44469808f12b9 0x2e34724408f86aa))) (q (q (w 0x107c4be882b0cf6 0x95c12c83db095a 0x1bdc25b80a0895b 0x1fdc3d988a90196) (w 0x28616d80050fea 0x25841ea8b291739 0x46a25bc63d05b7 0x1eac20f87b907aa)) (q (w 0xad43f980a1105a 0x254469895d09f2 0x1924256891b0486 0x9640cb8213096e) (w 0x3ec12b8009000a 0x23c034899302f6 0xad45b98b9c800b 0xe8c1d2896112ba))))) (q (q (q (q (w 0x23c002825704b2 0x264c3bb898b00d2 0xe8c16d40058ee2 0x260ca81990426) (w 0xd444ae83a50331 0x262c4c980050012 0x1607d87770ee2 0x16002877912f1)) (q (w 0x5ac004ce4712c9 0x46e39289648143 0x100c044884912b9 0x25d40b3896504aa) (w 0x88c25b86490236 0x1a412c877912f2 0xad6050893d00ae 0xad416dc7711325))) (q (q (w 0x23c3bb898a856b 0x2e7416d408f856a 0x100c1ce88131626 0x28449e825912ca) (w 0x9f44ae42b5828a 0x106420e8351078e 0x1ddc540898b104e 0x259412a8403073a)) (q (w 0x51412c816d02ce 0x25841d180a1127a 0x6741098009056a 0x23c15a89610746) (w 0x340a002c0fb000a 0x3a412a400986a2 0x28627780d8811f 0x1a5c6818c2d1a71)))) (q (q (q (w 0x19844ae897d06a2 0x34e213ec6490cde 0xad64be869714ea 0x8941ed88650831) (w 0x85c20c42db8b12 0x12de18d8180895b 0x61a3d5c60b0b15 0x1c7c4b247b380e6)) (q (w 0x1fd638b83948f73 0x4c00c801d04a9 0x263c3ba872c84ab 0x1c8c4c048658f72) (w 0x1ee44c7866d11a7 0x2602432c96510ca 0xe84391872f0cde 0x19e40034a7592ca))) (q (q (w 0x46c39883a311ee 0x25e453a895d0e5a 0xab41d6486590ca 0x2ca628e8dbe94eb) (w 0x2a2a5b9c71316f9 0x1ee44c74e478da2 0x1d72432c8650f73 0x75c2b78695078e)) (q (w 0x13e411a85f50dee 0x244ae4e4986aa 0x392e30584808013 0x219438f8771131d) (w 0xe84640486592ca 0x25943918981131f 0x261421080069c9b 0x1c8c4c0872512ea)))))))) (q (q (q (q (q (q (q (w 0x39344ae877912f2 0x278c4b84e4d92ca 0x192415a856f0afa 0x23dc1d18733191e) (w 0x1ddc4bc898b1c9a 0x25d443289930ef2 0x259439189810e4a 0x199c13e898a9c9b)) (q (w 0x1c8c4c08e4d0e5a 0x9f6432899312ca 0x2fca432c695197d 0x178c12a4e4d81f6) (w 0x1cba12ac9850bba 0x25ac3f745e38ef2 0x393e2be85308e5f 0x34e213ec27d0f71))) (q (q (w 0x2e72728c97d0d2e 0x394e13e89611626 0x25f469c86971315 0x3956324867b0d02) (w 0x395e13e8b9d12c1 0x266a72cc43f0a89 0x116c321499b843a 0x37344c54e5b8546)) (q (w 0x11fa72ecd0306a2 0x39863158e5f897a 0x2272731c4bd0c55 0xf1c59a4e658da2) (w 0x132c18886be9ccf 0x39a62bd8d348d7f 0x31341be800511ed 0x39ae13e896104ae)))) (q (q (q (w 0x1822736c0950329 0x13bc2f94e6f89ba 0x199c42b4e718b72 0x39963338e649ce7) (w 0xad273ac72312c9 0x15bc2d489930cf2 0x3ec08585411236 0x37344c5827d12c2)) (q (w 0x192408d89750a3a 0x258412b872d06fa 0x395c4c9877104fa 0x202c3f98e5c856b) (w 0x10844c042b5856a 0x196472ec65312fa 0x25d44c282ad056a 0xad66e6898b0236))) (q (q (w 0x115c63582c508f5 0xc402b808e9cef 0x46c4ba847b0aaa 0x10fc73b88d2811f) (w 0x46c4ba873312ca 0x150a469c2b512ba 0x46c4ba851d011e 0x1884375841c811f)) (q (w 0x204c5408881104e 0x24f420188710436 0x23c217843904aa 0x192c4c08457055e) (w 0x95c12c88d312fa 0x19244b28dcd1316 0x3942047c11b12ea 0x2e74405888511a6))))) (q (q (q (q (w 0x258439687711326 0x23c6e6898b04fa 0x19bc73a8980811f 0x23e15a895d011e) (w 0x23c47b87711c79 0x1fcc405837884ab 0x25741a883d31a06 0x95c586891b04aa)) (q (w 0x37344c5827d12c2 0x23dc08d89750a3a 0x264a12ac649011e 0x2215ac2551cae) (w 0xad440588851caa 0x37344c58e530fde 0x2612a89930c92 0x264c1e98b0d1235))) (q (q (w 0x258412b8e570702 0x46c4ba851d04fa 0x340c5da8e5c84ab 0x95440587f3056b) (w 0xe94002895d06a2 0x23dc004872d0e66 0x25844c28259011e 0x262c08d897504fa)) (q (w 0xd4415a40059b9a 0x25844c28259055a 0x262c08d897504fa 0x2640587f31b9a) (w 0x1de44c9879d12f1 0xe9447b81130ee2 0x9f44b0872d0e66 0x244ae800512e2)))) (q (q (q (w 0x26004895d0d0a 0x240028e6b12e1 0x9f46268960811f 0x16004800512e2) (w 0x1a5444086791a71 0x340c1e38d070fde 0x38f44ae835106f2 0x25846e6898b04ae)) (q (w 0x23c324800904fa 0x264a002c00511ee 0x9f44b08005173a 0x23c39640058012) (w 0x59c0624005800a 0x1600287b88013 0x386a047c59f1951 0x13046e740c58996))) (q (q (w 0x9563b98e468237 0x171a12bc4bb1c51 0x161c41142598ee6 0xad639b833484fb) (w 0xa0a19ac21f0911 0x1dec45d4283893a 0x12763448d108913 0x352a2e3c22d16e1)) (q (w 0x1dc415a46eb869a 0x113e254844e856b 0x28e23cec5870015 0x23ba3dcc6550cb6) (w 0x280a411c9ad0126 0x31ca45dc9ad0102 0x15ec24748d381d2 0x1afc0f148f78ae2)))))) (q (q (q (q (q (w 0x24f6139837c9237 0x2e0241ac0051069 0x1dec6d2495d8eea 0x2596289860492c3) (w 0x25c638e87211495 0x36324baca3d1869 0x25f62a08979827e 0x6e24c0c5230ab1)) (q (w 0x26161078211046e 0x123c4c5c5770a5d 0x264e0028795106a 0x2b0c2c38c050a5d) (w 0xc7c3544b0d950a 0x2dc60998be8863f 0x2e760b38123032d 0x12aa5f4c7610e31))) (q (q (w 0x1c945134c358e3a 0x30d4639c9df189b 0x1d363a68d489953 0x1812681ce6f0c05) (w 0xd2a688c50f0b42 0x18441b434b845e 0x15c02d8556906f 0x31c622b8c709a73)) (q (w 0x80a6a5c4411b79 0x1d5a101c00d00fa 0x15126c6c9cd0d6e 0x86c0c245458e26) (w 0x17ba6dec1511b4b 0x68a254c5f30952 0x1404d41a3800a 0x33a60028ce88137)))) (q (q (q (w 0x1e2a3c3c0050f0d 0x143ca478b800a 0x2fe60028bf88f2b 0x20023c9c0050f25) (w 0x144014801800a 0x30460028c109007 0x1e823c8c0050f21 0x1416f47a1800a)) (q (w 0x1f0600287c085bf 0x120a57cc00515f1 0x1434d4483800a 0x28460028a108d37) (w 0x33ba3ddc0050f75 0x146c04cef800a 0x3606220847a800b 0x7d26e7c6631c95))) (q (q (w 0x2f52071c0e301ca 0xc0438240e58226 0x1e1c3d24301861a 0x225270dc0770f4b) (w 0x28c400e80130032 0x1ac428587009c53 0x391e3ca848e9c7b 0x7fe0f081ff03c5)) (q (w 0x6e2536c25d14d9 0x6520dcc0f70ad6 0x2b02725c16d1a72 0x2b060b688371a72) (w 0x394617082e907e1 0x394e15184610c85 0x39562df85bb182d 0x376a6ddc3d31b75))))) (q (q (q (q (w 0x4d42a34e578afa 0x197c3204e5d8882 0x1904032863e9cd7 0x66c074819c9cdf) (w 0x1fb63f682ba9ceb 0x18b273bc43f0c55 0x1a7c57c4e798cf2 0x2d9e5b3861a8d3f)) (q (w 0x270a73dc0730575 0x38cc3154e7d800e 0x1846414e338c5a 0xfc07584289907) (w 0x4b409084289cff 0x1ca2740c243032a 0x1c7c4ed4cc5998a 0x166c28e8d7c9d07))) (q (q (w 0x3a1e39189da9d0b 0x3a261e483d11005 0xfda745c7211445 0xfde1c88395025e) (w 0x2be2746c26b19a9 0x1e2c0af4e8f87b2 0x1d63d2807482bf 0x30423c5c2330839)) (q (w 0x15dc3a347a58fbe 0x3a460b585568fbf 0x2be26fec0651bf9 0x1c945114e938d92) (w 0x3a2e7458a469447 0x2be274ac375083d 0x3a1c5234e97863a 0x1a46348868f07de)))) (q (q (q (w 0x1cb434887791461 0x284c24689348d23 0x12362b7857d0b0a 0x26a64d486850d21) (w 0x3a2a509cc890d21 0x107a523c6910cda 0x1a5c5444c8999da 0x2ddc73a882499db)) (q (w 0x255449a809100f2 0x8d4111822d11d6 0x2fac73e40798426 0x16b466f4825947a) (w 0x24d40be812f0486 0xf1c1ea83db1386 0x1dbc47583fb0836 0x33b460e85b909f2))) (q (q (w 0x20944888079091a 0x1a4c3b88a590d2e 0x128424b89890d1e 0x26a41a882ad0c92) (w 0x1a4433c8a3d0bd2 0x284c52387310a92 0x1e451d8a3080f3 0x10743e38dbc80f3)) (q (w 0x5ac587816282fb 0x1794511448d847e 0x34dc3b489db081a 0xbbc175868f0d26) (w 0x1e634880790e56 0xaf2175c59d14ed 0x39ea177c267068e 0x14543004497863a))))))) (q (q (q (q (q (q (w 0x304414b8bf88943 0x1a3e1a886f6852f 0x1d1a348c351082d 0x15cc672455d8aba) (w 0x1e52349c5ef0be6 0x1d223e3c14b02aa 0x16146234825879e 0x24463c2876691d7)) (q (w 0x1ca249ac13b16a5 0xbfc37b495593d2 0x26a611a8ddc9313 0x2fe24e1c05f0411) (w 0x3a0c52a49db8232 0x1dd4675407980f2 0x1ea63d4807693d3 0xae415e83170539))) (q (q (w 0xc5e03982bc8573 0xe02509cce91769 0x2d12511c26b07a6 0x1dec4b24a318eea) (w 0x19a4289847492cb 0x291e3348474947b 0x1d2213bc277056d 0xd446804a55879a)) (q (w 0x1a9e33486a694b3 0x2c3e13283d10701 0x19a5a2c6b70c61 0xd046084b77816a) (w 0x15dc60b43498692 0x19d43194beb8b0e 0x10146084c478d56 0xe41854cdf87fe)))) (q (q (q (w 0x1b44735430b8c62 0x197c3154ced8c16 0x36f635b82889a6f 0xbc269bc60b1a6d) (w 0x1e45cd42f180f2 0xf9e03c83e69737 0x2e1a1f4c07907d1 0x1e45c54b8780f2)) (q (w 0x333603c8ccc9717 0x62009c0790025 0x1e400e401980f2 0x72603c81c8803b) (w 0x391231bc0790c6d 0x1e40844ddd80f2 0x108603c84208213 0x390a1adc07906b5))) (q (q (w 0x1e45364e4380f2 0x29b6009889880f3 0x1d3a722c4011001 0x744374c7d98fa) (w 0x744334e6b8026 0x7400c887c9ceb 0x645364e7b8026 0x1abc3164a6d803a)) (q (w 0x2302357c67704f6 0x7442548c1885e 0x102c1784e7d8026 0x27d61b589f49d07) (w 0x1c441b58afb0edd 0x3a1e08988fe95f7 0x3a2e47a81131285 0x387a74cc0a30085))))) (q (q (q (q (w 0x6473a4e1f8cca 0xf444004e758026 0x2544f64e9b8792 0x3a76205876c93db) (w 0x2fbc479811711f9 0x8dc11e88ce97df 0x246412188d09d3f 0x14ca74fc4f91d3e)) (q (w 0xf9c5574ea18866 0x1ac0c24aaf8eea 0x484096889480d7 0x3a960d582f09d47) (w 0x1d9a753c40515f1 0xcb45c54ea989ca 0x142c71e87590e16 0x13e446d470b8d62))) (q (q (w 0x7400c801e9c7b 0x319447f4eab8026 0x3ab625e847898cb 0x23cc0938139111d) (w 0x2c2619e8b089d5f 0x3ac61e8827106f1 0x39aa73ec0191cf9 0x1b2437a4e6b8032)) (q (w 0x40408887949d67 0x17342eb8a6c9d6b 0x24e408689148baf 0x3ae633d87329d6f) (w 0x3aee31980c50085 0x3af6496810d1211 0x3afe284843d08ed 0x30da5f8cbf118b9)))) (q (q (q (w 0x5a45014ec184f6 0x1b543204ec382ca 0x3b1e2c889269d8b 0x33ee178885b19f5) (w 0x249a764c2251895 0x1adc1784ecb8bbe 0x30de61b82f09d9b 0x106a767c5491951)) (q (w 0x328c61b441b86aa 0xb641938b8b06c2 0x25433e836185aa 0x130c3604c3784fe) (w 0x3b4e317862d1da3 0x3b5609783e90731 0x22a276bcbf91ca9 0xad41584ed99062))) (q (q (w 0x9fc59983608563 0x3b6e39289d686c3 0x3b6a0c1c0690305 0x15f46254edb8e42) (w 0x1a7e34e869e9dbb 0x3b7e43781271245 0x3b862c885a10039 0x1bc24e1c0631385)) (q (w 0x14ca771c6f709a6 0x30c40c24ee58052 0xb3c16680dc9dcf 0xb3e1a2841c859b) (w 0x3332774c6e10edd 0x1b744ae4b97972e 0x3b1e2d08ec69dd7 0x3bb6356843b0c65)))))) (q (q (q (q (q (w 0x3bbe2e585d5124d 0x28ca765c5e71d95 0x1e47624ef19476 0x167c5364ef385e2) (w 0x136c2314ef58b1e 0x24da77bc47b08fe 0x37d43b74ef9848a 0x330c1694efb841e)) (q (w 0x8d46224cc384f6 0xaae19382aa988b 0x17d277ec2d905aa 0x300277fc23109f2) (w 0x2fe466f4c018812 0x3c0e28786089e03 0xb42700c5d91c01 0x1bd2782c25b04ba))) (q (q (w 0xd5420e4f0789f2 0x19f46f94f09846a 0x3c2e3cf84169be7 0x13e411a8acf1e11) (w 0x9d63d28274959f 0x1e962c7859f124d 0x3912786c3551875 0x168c5574e4587fa)) (q (w 0x3c3e1e381e2955f 0x3c462ef85e71cd5 0x2c761358b1d0a61 0x33aa789c67913a9) (w 0x3c5639b876909d2 0xd2278bc2310f65 0xae615c82bd0fca 0xbc278cc6790e59)))) (q (q (q (w 0x15fc49c4f1b817a 0x18ac6de862e9e3b 0x3c7e03f8a029b7b 0x3c8622182870c5d) (w 0x2cca791c0610c85 0x1b7c3204b33812a 0x110c1408e1e9e4b 0x73c04e809a9c3f)) (q (w 0x27658988aa8137 0x28e2793c03d0519 0x3c92794ca3f0ca2 0x2ea2792c2f100f2) (w 0x22c78f4ba98876 0x36a63698da89e3f 0x3cae442864f0c35 0x24b236dc6db0e01))) (q (q (w 0x10247414f2d844a 0xc4618881d88813 0x1bc2741c50301ad 0x374476d4f2f913e) (w 0x3cce3718a8a9e63 0x12ba642cc851a91 0x105a79ac073045e 0x3cc279bc9031052)) (q (w 0x1cec7664f318ee2 0x1ad42d587568e77 0x3ce603681849d9b 0x26fa79dcf191379) (w 0x5ec1d34f3d8e46 0x273625e89cc9e7f 0x1d7a7a0c2450c11 0x1cee1f3875b0e76))))) (q (q (q (q (w 0xfc2799cf151e65 0x27343ab4f438772 0x3d161a28e9a939b 0x3d1e0bd872516d9) (w 0x1824303859f0bad 0x3b3a7a4c23f0efe 0x1b1c7494f319e62 0x143405484cc9d27)) (q (w 0x3d2e35a843b0b56 0x6ea7a6c225169d 0x15ac29445698ad2 0x176c4c040f781ee) (w 0x15ae33a8eec8a53 0x69a4c0c66917c5 0x193c5a041a78eea 0x296632e8a589683))) (q (q (w 0x36a2175c23b05d5 0x17940e44be38cd2 0x20d621188348393 0x33ea03ac0a500e9) (w 0xe7c61b4cfb87d2 0x108e2118ba0986f 0x1a7a246c5d30919 0x1a2c749469f8d12)) (q (w 0x2e863258c848d17 0x2bea642c3ed15f9 0x1dfc6e84afb84be 0x3a4e0ab8ec89b53) (w 0x202a764c3a511fd 0x13043ab4eed9e56 0x3d3e30885329e57 0x1bc27a8c07f08f9)))) (q (q (q (w 0x13fc0094f5385fe 0x9345704f558a12 0x179c36e8cb8849b 0x261620589849eaf) (w 0x82a7acc653056d 0x175445f4f5b835a 0x8b411988f29ebb 0x116c1528c6a9ebf)) (q (w 0x1cc1178ee69ec3 0x3d8e391890c9dcf 0x264467d8ecb1d39 0x13e462d8f089d3b) (w 0x102c7744c5b846a 0x15843b64ecb8bce 0x1c2c38185af0652 0x96459b86ab0cea))) (q (q (w 0x1cdc64c8b8b0db2 0x20c0ca42598ee6 0x2cde05d8e828e17 0x182c33086dd1139) (w 0x3d9608b89229d07 0x394479983b90819 0x3da63be8de29ecf 0x3dae486810d1261)) (q (w 0x200a7b6c7231495 0x1c027b7c34d068a 0x32642898b8b0db2 0x1aac39b877304b2) (w 0x266432e89dc84b3 0x163c2e686029ee3 0x3dd622d84289ee7 0x15b27bbc1131b31))))))))) (q (q (q (q (q (q (q (q (w 0x2ba451641b38366 0x3de6326892e95d3 0xace12e82610565 0x6400e80130859) (w 0x281e5038f289ef7 0xdf2794c70d0eb5 0x3cba1d9c14b0766 0xa72797c659013a)) (q (w 0xc743d087e30092 0x6023f1c3c907a2 0x5442f98f7d94d2 0x1eb44004f7f8b82) (w 0x3e0601e85468f5b 0x61a7c1c449100e 0x26d454a431b8636 0x1e5467249b58e6e))) (q (q (w 0x3e161e48482952b 0x3d1620c8f450839 0x2df27c3c0bb041d 0x1e2a7c4c60b0cc6) (w 0x3e2e0c087cb105e 0x249a16fc2df080d 0xbc2203c5930b4a 0x19bc39643298652)) (q (w 0xa044034f8d8ee2 0xf5c4004f8f8c16 0xa430f4f918796 0xd0e1a1878a8c3f) (w 0x280a7c9c1291131 0xbd420f4f958252 0x29b217ac3d10702 0x109a12bcd0304ae)))) (q (q (q (w 0x11142518019003a 0x1ed443f4f978892 0x55479c4f998196 0x3a5674a82bc9e73) (w 0x148428f84a30851 0x114c22d84410872 0x19b423e847f0a82 0x2ce412e842a9f37)) (q (w 0x11a438985210c86 0x3e6c2a08547006a 0x384c4f24f9b8cda 0x6c400e4f9d8b36) (w 0x1e360ab878c9f3f 0x32447d0c6bb05e1 0x20c43fb8e949923 0x3e8e55b8ece9d2b))) (q (q (w 0xd601d803501ad 0x2943c387b70239 0x1ede38e8914823b 0x3e961a8835511ad) (w 0x627d3c0b501ad 0x38ea7d4c4b909be 0x27cc6df4fab874a 0x27ce355843f0cea)) (q (w 0x164c7d6c51f0a7d 0x3ec628f87189f5f 0x248a7d9c72510dd 0xb942064fb587a6) (w 0x102c6ee4fb785c2 0x39944c14fb98e6e 0x37241c04fbb84c2 0x3ef62e58dac9b93))))) (q (q (q (q (w 0x38a27dfc50108f9 0x23fa7e0c5930b4a 0x13fc2ff4fc38e3e 0x3f1e07481409f8b) (w 0x10aa549c59b1525 0x17547754fc98946 0x160e2c185f49dd7 0x75a03ac04900e9)) (q (w 0x11ea7e5c3510cba 0xd347224fcd88aa 0x160a1a6c41f0832 0x1c43e3458389ee) (w 0x33ce0388cf29f9f 0x293a7e8c07118a1 0xd1c20f4a5994b2 0x198c23f43d787ae))) (q (q (w 0x3f5609885469fa7 0x33927ebc7130c61 0x15d62f985ef0aea 0xd347c88401059d) (w 0x3e4612188da859f 0x10fc04a867d08fd 0x16de2db87289fb3 0x2ea2492c5031249)) (q (w 0x10fc23c4fdb8e26 0x19f41b04fdd8cfa 0x3144139861e86c3 0x3f7e33e8b7c8c3f) (w 0x3f8601380290c45 0x27f421f8f7508f5 0x3e2412d8f8f012a 0x647ed8cf69eeb)))) (q (q (q (w 0x3ebc23d84db08c6 0x33de21f80951fb2 0x3f6e4988651126d 0x25027f1c0130855) (w 0x334e4cb891f19a6 0x38fa7f2c13513f1 0x309a71fc7751f72 0x16c23a4c278a3e)) (q (w 0xf4c2564fb988fe 0x223e09f888e895b 0x3f9e280850b0025 0xc5a250c2470941) (w 0x251c34d431786a6 0x1c4c3388e5a928f 0x8b41e98e8c9cb7 0x3fae2e885509fd3))) (q (q (w 0x3fb622b86710c85 0x33027f7c51d0aa1 0x362c21346d38da6 0x3fc608981809983) (w 0x26627f9c66d0c7d 0x106420f840306a2 0x170c2f84ff58446 0x3fe620185c69fef)) (q (w 0xf6c116858518ad 0x315e1d183a5132e 0x272462b87791375 0xa5a62bc3a31242) (w 0x1ba426c42918522 0x1442e282bb0dce 0x2fe443580470096 0x14660887a10d3e)))))) (q (q (q (q (q (w 0x12c15d86e70649 0x1c94028815f008e 0x6fc3fc8291073a 0x294607874b0af2) (w 0x2a144138a81105a 0x9a4132882b171a 0x2c4c1bd810306f2 0x12e1a884171052)) (q (w 0x182c3168695181d 0x98c025892f1262 0x3cdc39583791a8a 0x1c8c4148a851626) (w 0x12e45e8351082e 0x12c028c779146d 0x3042025cc5702f6 0x1fe426b8291064a))) (q (q (w 0x9a45fc8265000a 0x56c0f781eb06f2 0x15e408e400582b2 0x2945fc8c1717d6) (w 0x79c3fc880082bf 0x1de449640b38166 0x2cc0df81f683cf 0x1d2c34e800502be)) (q (w 0x56c0ac8793181e 0x209c3ed882d014a 0x9a4132837b150a 0x105c4148b1306f2) (w 0x1fea002c21706a2 0x40c1ce82910342 0x99413481e7000a 0x1441bc837b1a8a)))) (q (q (q (w 0x2a045898a850096 0xd4420b88271052 0x315c45e817b014a 0x1e1c0ad839c800b) (w 0x1a943fc888d0522 0x303c3a584b5037e 0x209c5408103022a 0x2b4c132826b095a)) (q (w 0x85c5ea8d45042e 0x12e2568829150a 0x143bc87771465 0x143bc89a2800b) (w 0x37844d14005874a 0x282c6d883f480a3 0x2ce201894f022e 0x1c3c38981091df5))) (q (q (w 0xfd42f2816b152e 0x2c4c414841f0426 0x28cc1a880b306f6 0x22f43bb8de1129e) (w 0x79c20183fb18ae 0xe94395800500a2 0x151c7f2853e800b 0x143bc89d280a3)) (q (w 0x27745328ff4800b 0x27844a285850eee 0x1e8a059c8bd1246 0x21944984103917a) (w 0x98c54287230e9e 0x88c7fa8ad31052 0xe9408189190806 0x2c146294103917a))))) (q (q (q (q (w 0x100c1118bd501f6 0x4562b785851232 0xd4448f8ff91281 0x22f41d281150206) (w 0x24dc201804a8207 0x40c025c9ab12ae 0x40e45e83a5014a 0x30fc39184211499)) (q (w 0x1cac62b80b30206 0x3fa2081c005074a 0x24ec611815986a2 0x25420adc9af1486) (w 0x1d3a0afcd731ff2 0x20a434b81a1950a 0x24ba0dfccd3134a 0x4540df8d7302be))) (q (q (w 0xe8c081815b0096 0x2941d280b3117a 0x12a081c00518ae 0x3fe44a5404b917a) (w 0x456116835112de 0x334c4cf8bdd1051 0x15f45324115822a 0x45448c89291fea)) (q (w 0x2cc45e83a30096 0x1462b80a5074a 0x45c5ea404b8206 0x256c50c822d0806) (w 0x22f4081804b1276 0x315c1d280050166 0x12c4352404b8eee 0x100c10d817c8167)))) (q (q (q (w 0x1a5c32c86f08207 0x2f9c1388b74822b 0x194153415b87ba 0xdea0afc6410c7e) (w 0x1964311417d9012 0x79e3ba8206837f 0x3c41de81d30369 0x388c4e5875b03f6)) (q (w 0x388c0fd89ca836b 0x163c3018f31144e 0x7be76c86f283d7 0x163c2898f191399) (w 0x17fc0f581f78e72 0x7f463a41eb8b1e 0x7ee39c858f0c06 0x388c2b689771c7d))) (q (q (w 0x7ac38e873903f6 0x388c61a41eb8b1e 0x1ce4125875b03a6 0x17fc28a81eb0c06) (w 0x1ce40da41d38b1e 0x33aa0dac58f0c06 0x19743cf41eb8772 0xfc461b89a1083e)) (q (w 0x36341e3869503d6 0xd543ad8757139a 0x9140da8977144a 0x84c39c849503a6) (w 0x144c79884ef0c06 0x23a20e9c58f0bfe 0x31c42ff85150e36 0x17fc28a81d311c6))))))) (q (q (q (q (q (q (w 0x289a0e9cf310b1e 0x163c2ff81b503ee 0x27a0dac1d31e62 0x98438c409f8f5a) (w 0x86c46841d384be 0x3cc44dc41eb845e 0x7ee38e897683ef 0x3f120fec4510aa1)) (q (w 0x173c0fe42078b9e 0x9c62e788be83fb 0x39ec21386371479 0x6400e801314a2) (w 0xc9679887e6852f 0x15441eec7130c8d 0x12b6389855087e3 0x21bc258c72310f9))) (q (q (w 0x13662e78506896b 0x14da283c5c90369 0x1f3408881870052 0x15e643a8ac310fe) (w 0x18ca2e2c595184d 0x18fa373c43f0cfa 0x2a92374c6dd08ba 0x940c0472b87be)) (q (w 0x1247234025830a 0x1e1e6808a4e8093 0x1d723cfc5d113d1 0x198431f47a18e6e) (w 0x24446c47a38c16 0x1fe638b85508f5b 0x1fee214842b0aa1 0x161442a8821003d)))) (q (q (q (w 0x21ba00fc56f0afa 0x3cc44e848218e3e 0x200c44983c090cb 0x21ae330862e9007) (w 0x268245fc3d5082d 0x9843214937800e 0x25dc22b89e984ba 0x17842ed8a6c949f)) (q (w 0x11d46fe8cc0954b 0x378a5bac4570012 0x19cc4fb4be78f06 0xe9408484b493ef) (w 0x5c008801b04c2 0x97c17183f6984f 0x3bf2176c2ed04b6 0x257c34280951fda))) (q (q (w 0x19b425a43f79ae6 0x5c008801b156a 0x369c1fb898c986f 0x31e417688531132) (w 0x96c61b8995184e 0x4400d826104ba 0x198476943f7802e 0xb8c3a18d7312fe)) (q (w 0x309e4c6826104b6 0x25dc1d18f3105d9 0x1c8c43742ed87ee 0xfdc3908976986f) (w 0x314e4c88fbb07ef 0x3b421fbc3f71321 0xb8c317862d156a 0x23e263ac26104b6))))) (q (q (q (q (w 0x19bc59943f787ee 0x2adc4ca4b33874a 0x260c599884b184e 0xbb444c8c5307ee) (w 0x4400d88f91322 0x14740e942ed802e 0x17444ae41d38e6e 0x4400d882087ef)) (q (w 0x1dcc64c48f9802e 0x1684707495d8e6e 0x309e2018bd49667 0x314e0cb8e6d0751) (w 0xbb24edc10713b5 0x19d45be42ed91f2 0x2d4264cc26104b6 0x96c5804abb9576))) (q (q (w 0x2c0631686c104c2 0x2d463b68d790f09 0x98412d82e31601 0x2b1656285ec9603) (w 0x4438e81d310d9 0x4450180170036 0x31220e9c0170036 0x1ca444c88b904d6)) (q (w 0x19c44258649000e 0x1c74527866310a6 0x4400d871b1306 0x74c4b982ed002e) (w 0x5c00d80111406 0x1ca45cf88ae83a7 0x6c0088a030cae 0x74c4ca8697002e)))) (q (q (q (w 0x2e7c1e38396973f 0x3ec12d825f12c6 0x25ac1ba8bc0973f 0x2e7c39488af150a) (w 0x74c4ca86570d2e 0x5c00d80111406 0x215459481fa973f 0x5c008801b0226)) (q (w 0x2e4431841fb81f6 0xf1c4ca8261087e 0x215612d825f072e 0x25cc2be88c1175d) (w 0x1ca44578a8510aa 0x2c041cb8649078e 0x2e7c4bf81fb12c6 0x97c37280fb05da))) (q (q (w 0x74c4ca826104b6 0x5c00d80111406 0x215638d887c83f7 0x74c3728b010cc6) (w 0x5c00d80111406 0x27459048c192fe 0x258c38e800692ff 0xbb4307884b12fe)) (q (w 0x280c0fd88c10cae 0x25fe00b801b0022 0x3c3470d814910dd 0x6040c380471fc2) (w 0x22d43e688811146 0x8cc39488b9115e 0x195c34b82ed12da 0x74c4ca81fb1182)))))) (q (q (q (q (q (w 0x5c00d80111406 0x2c020e9c97f055a 0xb7425741fb8cf2 0x1c4136835119ba) (w 0x7ec429825b04be 0x4400d86e50e86 0xb760e98233002e 0xb54782809306d1)) (q (w 0x257c34283a106d3 0xb8c37282dd0caf 0x74c173825d04b6 0x9cc407874885bb) (w 0xb7444c810f07aa 0x1b943a181fb10a6 0x74c00b80110036 0x1b9433c8c7485bb))) (q (q (w 0x1a14554480f83a6 0x25fe003895f1183 0x1872554cab503a5 0x12bc3f7802f1102) (w 0x1c413683510fd6 0x214c0e986851096 0x5c008801b101e 0xb744ca8aa90466)) (q (w 0x341c4178cd885bb 0x18760ab80250f96 0x203e130825b1cf1 0x25fc1a8861d10dd) (w 0x8cc16e8695101e 0x5c008801b03a6 0x96c17186e50cae 0x18760e982e704ba)))) (q (q (q (w 0x214c30e86971329 0x5c008801b101e 0x187616e869503a6 0x26540fd869710a5) (w 0x5c008801b0dca 0xb8c1b4465783a6 0xb8e173825d04b6 0x203444287cb0c3d)) (q (w 0x43c119893d1016 0x187444c880f10a6 0x4400d82dd0d2a 0xb4a16ec1d3002e) (w 0xcf43e68cef10e6 0x10041fe88c91822 0x2e643a4815b17ca 0x261c4b6825d04b6))) (q (q (w 0x1a1417183a11132 0x265416e8cdd12be 0x74c0fd88530cae 0x44119886f0dca) (w 0x25ca0adc01b002e 0x3ec63381571dba 0xf6c4b1839712fe 0x21bc0ad83c707aa)) (q (w 0x97c372899503f6 0x6c11981d304b6 0x2aa20adc0170022 0x56c25881d30cda) (w 0x21bc00b80110036 0xbb400d80170022 0x1c9452784b082b7 0x5c008801b10de))))) (q (q (q (q (w 0x29ea0adc15b0c92 0x19846f041d38ba2 0x56c6f0897a83f7 0x2a8c08a415b8cda) (w 0x12d212fc3511782 0x5c008801b02b6 0xd54117841e82b7 0xb8e11787b285bb)) (q (w 0x440ad871f1405 0x6c43780170036 0x1fec0adc0170022 0x17942ac42e78ba2) (w 0x25240ad842b0852 0x8cc1118e39127e 0x126424f82e71c52 0xda62a4815b0926))) (q (q (w 0x2ad2258c5770e95 0x39c423b44b58d0a 0x1ca445b8acb0aa2 0x109c04984b51406) (w 0x3c24452842b0852 0xda420e83511096 0x124c24c82e71c52 0x11ea30ec15b093e)) (q (w 0x56c21484270126 0xd44425861d0c92 0xda4784841d114a 0x124c24c82e71c52) (w 0x2ad230ec15b093e 0x31ac158461f8c92 0xa3c17283bb10fa 0x38c41ce83710e46)))) (q (q (q (w 0x17940a2817310de 0x1dc438c85510aaa 0x10ac214842d0dca 0x209c540873702b6) (w 0x208450143718c3a 0x15f408e437186e2 0xb407185c70e96 0xde40bd8bd5009a)) (q (w 0x2a044378173073a 0x7e44148a851626 0xf5420c88270fb6 0x772016c145127e) (w 0x7d40978243033e 0x329c3ee8eab0b5a 0x5cc43f83c707b6 0x5142f78bbf127e))) (q (q (w 0x15442aa85b90bca 0x22944338e29003e 0x10a4213801f18b6 0xb9c71483690856) (w 0x127c24c837110ce 0xb200fc15b0926 0x15442aa85b90bca 0x10ac214801f1132)) (q (w 0x219c1738e2906d2 0x124c24f849906e2 0x17943fd401f82b6 0x100c49f815b005b) (w 0x1e4a00fc86f003e 0x333a071c1010222 0x29c0ec411d8cda 0x7d633c8b8683bb)))))))) (q (q (q (q (q (q (q (w 0xb9e27c83530ded 0x127c00f8fb30fcd 0xda60ad84930932 0x37b21b8c67b170d) (w 0x17246f6439d8b9e 0x187639e8fb08777 0x6d232bc1131631 0x398c5c347498eea)) (q (w 0xcc23c47b388ea 0x18ac18684bd0512 0x4d42a1480f970e 0x21ce3bc8e0090a7) (w 0x21f6528801306d1 0x22962848e43003a 0x180c68186090b96 0x1f47d3493f8ef2))) (q (q (w 0x1d3c3ea8cfe92bf 0x25ce1ed822512db 0x25fe33684531b25 0x107a4c3c23516dd) (w 0x27924cac34f043e 0x310c15e4a939526 0x2aa62c085f49547 0x189e02086270519)) (q (w 0x14fc6be843f0519 0x19e479385469603 0x1047c046278c4e 0x2dbe21f89f89643) (w 0x2c841468b010c4e 0xde46158184851b 0x2dbc6df462782ae 0x2dbe1a88f589603)))) (q (q (q (w 0x22fa5c8c3d515a5 0xf42a14b9f86a2 0x155a5d7c51d0082 0x22ba615c4e509d2) (w 0x3c8c6674c1f983e 0x169c2ca80129887 0x319e22e8c6e9893 0x321a635c5991e05)) (q (w 0x159c0dd4c6f8216 0x24ce290893298eb 0x321e22d807d08f1 0x17d42f784d109f9) (w 0x76c5c981e289fb 0xf6c114841e9727 0x329e2e489ca8453 0x141628287830bfd))) (q (q (w 0x28f2435c60b10d5 0x11044294cc188ae 0x334e37f847e90a7 0x18ba66cc5950a81) (w 0x10fc33c8dbf0e26 0x34062ce860099d7 0x340e290812b0a81 0x222c03684b31069)) (q (w 0x33cc0c381cf0a6e 0x4343e587d7165a 0x182c44887a28a6f 0xf40768428906b) (w 0x22c7e984629117 0x28ec51b4891801a 0x360a6a2c5e91afe 0x1de46e84d798ef6))))) (q (q (q (q (w 0x36365bd896c9b07 0x10726f1c33f0f15 0x30145d24e0199be 0x2e962be879d0bea) (w 0x3016248849b0b65 0x146a46ec67911b9 0x11440094e0f89ba 0x12ec53646378c6e)) (q (w 0x150271cc56109ba 0x14ac2b7858515de 0x37a62228de89c7f 0x315e3a18c571e31) (w 0x166c7a48f7304ad 0x2d0a12bc23f0efe 0x175c3014e478a26 0x315c098859d1bd2))) (q (q (w 0x175e12b89c9047e 0x1a3c5bd81a1113d 0x2d0c30184ef0b3a 0x26f434b86590bb2) (w 0x8fc12b89c90bae 0x28ec5598e47138a 0x13bc64f41a18e4e 0x175e39189b084af)) (q (w 0x1de46f38c57937e 0x12542d08a8e9bd3 0x182c2218b86951f 0x398e09681949c8f) (w 0x2a72061c3390185 0x8a219cc271031a 0x84c6c64e6d9832 0x39c612289210b12)))) (q (q (q (w 0x1de43988f471371 0x6342a94e798ba2 0x7dc4e68d450e1e 0x17fc3018de90e86) (w 0x16247364eab9cf2 0x3aac4e4869716f6 0x91446c892106aa 0x37a44de86030492)) (q (w 0x3aae4db89c51cf2 0x24845bd83551cd9 0x1a5c124824511b2 0x327a768cde9137a) (w 0x27144de869706aa 0x37a446c84ef0c92 0x15bc76886070e6a 0x14547558e79138a))) (q (q (w 0x3aac2b78ed10c0e 0x1cd64e48e79138a 0x39c41a882570c0d 0x1a5c39a8ab30cb2) (w 0x271473c87271392 0x15bc6f489bd136e 0xce46a242579d56 0x95c3a18ef503ee)) (q (w 0x367c54942579d56 0x100c78543398b36 0x914277894316f6 0x1cd630185ff047e) (w 0x24846c682171285 0x1cd42b7859d0342 0xd4419c89c90d2e 0x26f43938ab30cb2)))))) (q (q (q (q (q (w 0x26c44e28e791bd2 0x22620d0c73104ae 0x2f9c79e425782ce 0x5ec0d08a3b16da) (w 0x95e0b682568343 0x19120d0c7790341 0x12ec23f43398dba 0x2ace6e889be8e6b)) (q (w 0x2aca6a2c2010c0d 0x27243b889b10e46 0x5c40b787fa9567 0x340a04d9f82c6) (w 0x186461682ba9bd3 0x9b408884ae985b 0x39c62c48972895f 0x1a5c73cc64b0c31))) (q (q (w 0x328665083ee9d57 0x9b6136872f0fd5 0x3e5c397c6ad1a6d 0x115c71c84749da3) (w 0x3df42fa4ed3855e 0x3c0e38f89b09deb 0x17d2061c4eb0185 0x2a3453f45b78b6e)) (q (w 0x2fbc5fb8ab29e0b 0x16342c889b716f6 0x26ec0d08ab30ade 0x29b25f7cf03138e) (w 0x26ec25d8bef09fe 0x137c26d8f0497df 0x10fc38981f497ef 0x3fbc2d641f59b7e)))) (q (q (q (w 0x3c2e25d849b09b6 0x1544791c4571e79 0x29b44d885631e4f 0x17a45eb89b91e16) (w 0x271c559874317de 0x158e25d8e391e06 0x315a5ebc4310d15 0x13e45b14bef88ae)) (q (w 0x38e678189c696c7 0x3d1e3a18f0b9566 0x29b27a4c16f1131 0x3d664b186371f7e) (w 0x14bc298802f0845 0x2d760b58b5c9ee7 0x37aa7bec07f08ed 0x17440f34deb8a2a))) (q (q (w 0x11dc2618f2a83cf 0x22c620454f8a9e 0x1b5c2f08d709883 0x20422a8fdc9ae3) (w 0x3dce2dd8f729e57 0x2c8a592c43f1649 0x158c29f4b238a3a 0x37b4552843908ee)) (q (w 0x147422c8b2300ae 0x3e060b685549647 0x10a27c9c13b1f25 0x3fbc6f88a7b01d2) (w 0x3d260b88f489be3 0x3092311c2fd0c45 0x546f44c258b2a 0x14fc73f856c9bd3))))) (q (q (q (q (w 0x3ec639e81cc9cff 0x2c8c21c8f930a8d 0x135626a8af89647 0x3d1c49085851391) (w 0x26ec552856f1646 0x101474749c98ba2 0x8cc245878b083e 0xe0e3b983829647)) (q (w 0x1dac6ee83371701 0x37c45824ddd8e6e 0x3772747c51d1afa 0x15bc7474f478ee6) (w 0x2a3a4e4c9c912c6 0x2a3e122800f025a 0x3ece30586651d81 0x234c2aa80f103b5))) (q (q (w 0xe9448b40f18a4a 0x11a443541db935e 0x19e416282c90c86 0xc0c19448d38c16) (w 0x14940b943038772 0xca62e885511956 0x13327ddc50d12bd 0x1edc483430b8616)) (q (w 0x51c0a68f00899b 0x51c0a68bf89e03 0x10141ff87909f7f 0x2d562938b549fa7) (w 0xe5a5bfc52716fd 0x3f76142862d061e 0x32660ad8c991319 0x201e3178807084d)))) (q (q (q (w 0xa1c434c36910d1 0x56c4c64807900e 0x26362918bb682b7 0x296a548ca9119fd) (w 0x85c67f4bb78e3a 0x1b7430e80189fcb 0x49c09c88688c3b 0x3fd679889a09fd3)) (q (w 0x253a5a2c2851689 0x18aa7fdc8e5043e 0x218c49c4f979f2e 0x289a7feca1714be) (w 0x16546f44fff9e62 0x400628f85430a7e 0x116c21d8ead19a1 0x400e30586611672))) (q (q (w 0x40162c685991cf9 0x8a2447c12b111d 0x22441445007869e 0x21a4334847aa013) (w 0x11fa805c429084e 0x2fe2806c4390a16 0x198441a500f9e72 0xe4c1b68368906b)) (q (w 0x2582808c399050e 0x1c7c4a24961848e 0x40563ba8ddca027 0x405e2c68599124d) (w 0x3f02159c2b302b5 0x19947c74fc18b36 0x1d262e587488ccb 0x3e4a12dc25b1115))))))) (q (q (q (q (q (q (w 0x4dc447488b827a 0x3dd633e8f74911f 0xeea369c65f0da5 0x1dfc54943bb8a46) (w 0x2fde2f08bf69527 0x200a612c51f1849 0x178478246898d12 0x96633a82589007)) (q (w 0xa5a67bcf7519ed 0x9745ba42978946 0x25fe248897e84bb 0x3b9a5bac34f1e69) (w 0x8747bf4ee7869e 0xece07f83b29e0b 0x12ba736c3db1cd9 0x1c3c2a744af80e2))) (q (q (w 0x3cd67b383f28a9f 0x402a04dc2150135 0x290a10acdf31c3e 0x35e27b3ca4d0c9a) (w 0x19445264f758a26 0xf542968b949eff 0x3dfe7bf8a5c9f1f 0x3ef2397c43b0e5d)) (q (w 0xd2a7c9c77b0e7a 0xc9c320434b87b2 0x2d0a193c70d10b6 0x174480a485b8ef6) (w 0x6140a98eb49687 0xc240214fbd830e 0x12ec25c8b9303c6 0x12e634b86208613)))) (q (q (q (w 0x188633184430c5d 0x2b2630586631591 0x645c3845f0da5 0x24cc263851f0856) (w 0x117e30585470a86 0x180a369c0a91f75 0x38627ddc5d10eea 0x3cc450f4e198252)) (q (w 0x79a80cc5d1202b 0x124480c85ff0a1e 0x39ea80cd0150b46 0x168c2839019040e) (w 0x18ba80cc775202a 0x406e14084490a8a 0x3d6e2ef82371eb5 0x11f280ece311565))) (q (q (w 0x19fc6fc501f858a 0x1de46e88c769bf3 0x180c25d8606a043 0x409639189e0a047) (w 0x22c7315027949a 0x1fac17782909cc7 0x37aa177c3510cb2 0x19e46f04deb8ef2)) (q (w 0x2a8e1318aa2a053 0x18da810d02113c1 0x16442b6502b9666 0x1634696502d835a) (w 0x157c430502f8a3e 0x1b44650455f8f8e 0x10fc4074ca18eee 0x18aa407c60b1f12))))) (q (q (q (q (w 0x15d2756c43b1d5a 0x1eec5fc87951caa 0x5b40b388668aeb 0x147c2c68aaa8f2b) (w 0x40c62e188148f77 0x22c255ec16d1579 0x31da819c1670a4a 0x278452f83a31902)) (q (w 0x11f281bcd4d206b 0x98c3a6503988aa 0x1a5c1c98395078e 0x1b40298f388e9b) (w 0x14e0888eb50f8e 0x14c298855f1db9 0x120c3c5831d0642 0x8cc247881515f2))) (q (q (w 0x350a029c5bb0b7e 0x2cb443a88c70016 0x21d2005c2331586 0x14bc2538d43161a) (w 0x7dc61e82330016 0x2712005c9b71372 0x26fc21b81151ce6 0x228c38e89c70e42)) (q (w 0x1e2c2f7832310f2 0x20f440084831caa 0x3ce475a80e317f2 0x270441887cd05f6) (w 0x14bc00582331366 0x361c29881110202 0x26e40fb89b7187a 0xc8c08a8f728643)))) (q (q (q (w 0x271417d878b15f2 0x26fc3e58b83105e 0x2fe439084831e72 0x16ec72a89c7102a) (w 0x34bc38e85b90b7e 0x361c190887f1152 0x2c11989b31382 0x30f429881110202)) (q (w 0xc864db89b903ee 0x2b2c79c8ed71a5d 0xc8446488c70f9a 0x270429881010222) (w 0x7dc61e82331366 0xc8600589b71372 0x152c2478eb50301 0x361c02985bf0b76))) (q (q (w 0x231c17d8f391a5e 0x2cb441887cd10ea 0x2c19088611586 0x27044db81f7187a) (w 0x2e4dc82331366 0x14e0c08fcf030d 0x34520fbcdcd138d 0xc861a383d90d46)) (q (w 0x16ec2478ce51551 0x216a2a5c6930b7e 0x8842fa455f8a26 0x1dec6d0422189f2) (w 0x8a61aa82288b7f 0x1c5c389861d07dd 0x16145778e3f16ae 0x386444c83a70cda)))))) (q (q (q (q (q (w 0x26dc1568da31902 0x3c2c2c289210ade 0x18746c189ba8c3b 0x187678189c7137e) (w 0x3632349cd83138d 0x222a351c921045a 0x20f65ab8439190e 0x30b242dc45b14e1)) (q (w 0x11d41478069085e 0x1b74229864508fa 0x222c7cd859514da 0x2364336883d10b6) (w 0x1a5c32c84ef09f2 0x327c4db89c71e16 0x187434989bb0d46 0xd4478586970cb2))) (q (q (w 0x342a30ec9bf1e06 0x34fc78542938526 0x452351c6591102 0x1f2468588a3063e) (w 0x250c0398a111f7e 0x26cc2f4823b09f6 0x18741a88f0b0cb2 0x19b467e431f8426)) (q (w 0x14ac2be800a907b 0x250c08189b09117 0x1a44dc88fd0476 0xf341ec8e968207) (w 0x1f1c5488d0b1dce 0xd4427a822f091e 0x2264770893e918f 0x40c46388d9010e)))) (q (q (q (w 0x11d423f845b00d2 0x26e444589bb12fe 0x1a8c2178433107a 0x1b9430789b31382) (w 0x13bc336852b06a2 0x113c34b87df11fa 0x40e32c8f0b150a 0x226c426831f127d)) (q (w 0x2fac4dd88150ffe 0x15bc2be85770b0e 0x1fac37289b31382 0x45426986590fde) (w 0x39c44908103113e 0x271c30e869711fa 0xd4478589bf1e06 0x26fc7818692863f))) (q (q (w 0x115c2dc84ac8867 0x8cc0058d2f07de 0x1b1418f84331376 0x40c43a889f022a) (w 0x1a5c47e8e711242 0x19b429583511e16 0x26fc78189c70c3a 0x10bc5f8852e8017)) (q (w 0x15f427c87ad08fe 0x13bc00581a11376 0x271c30e866d1e16 0x327a005c9bf1e06) (w 0xd440d089bb0afa 0x40e78586970cb2 0x38020d0c2331a85 0xd4464f431f9422))))) (q (q (q (q (w 0x10ce78586970cb2 0x250a227ca1119bd 0x107c1ec844f10e6 0xd444d989c1083a) (w 0x84c49f444f8ade 0x26ec219856f089e 0x23f473889210342 0x20c43e68acb0206)) (q (w 0x2c37b88a9114e 0xd4478189c70c3a 0x3c2c34b86590dca 0x379467f400b8bae) (w 0x15f44e489b68207 0x111e22385468867 0x113e4cb800b1e75 0x14c2269c66f1bc1))) (q (q (w 0x1a146f0457781c6 0x37e44e2844f0b0f 0x3a0c62b444f8ef2 0x175e791884714da) (w 0x11d416484bd0c65 0x2fbc30ec43b1622 0x175e3428c790bae 0x3cf2349c2231bfd)) (q (w 0x147421c853f1da6 0x1eb66ef8f3c8d47 0x15f462d88d90126 0x2acc34286a3136e) (w 0x1fae201844f1376 0x3d2400f85250aa5 0x21360468d228fff 0x2bcc22c85e50ffd)))) (q (q (q (w 0x250c42687ff9e92 0x39b23f5c6850fd6 0x3c44db89210afa 0x204128801f0d46) (w 0x1ffc7918b11012a 0x1a5c342844f1376 0x158c55985d7137a 0x143446c8355097e)) (q (w 0x2343d642518fd6 0x2b2c0d0425184a2 0x18641d2888711fa 0x26ec31a864b1dfa) (w 0x12fe5598697089e 0x1c4c2b1caa50aa1 0x1b7442380128c33 0x12fc4df861907de))) (q (q (w 0x110402084ef136e 0x3c8c23d847d085e 0x113c4dd800d011a 0x9442eb89bd0d0a) (w 0x7c29285628083 0x1a1422b86191ca6 0x10612880411e7a 0x1060208dcd1389)) (q (w 0x113c4dd84331565 0x10602089b084a3 0xd444e28e731e79 0x376c43f8831083a) (w 0x88c020899704a2 0x250c201844f1376 0x9464d885b90bca 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,77682782190751096599945312),(3,8412530502476195242009),(4,127008022667411),(5,810710062112079913),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,968354193227153521),(18,1261025489527685125),(22,7932829622255714615428),(26,7674732831760427630725),(32,1121514516796219444),(36,2150158270771006118231380328521732),(37,77682782190751096734187673),(40,574473397349116151990498689177),(41,1012719580152844817852717539348),(53,10330320810210796642311),(55,10330559504839539302405),(58,1438954134037080383492),(60,1040433780048076967),(71,9445872500153832145056),(77,386578382959305066761281567924922548912145),(78,1878056573507805204),(79,262466260059102798556430442500),(80,6493907013966452818001),(82,67),(86,1153054011261821104),(89,13429734148748914237484),(96,131401304367238),(97,131402243891334),(98,138554573168781),(106,7047444454062500708488),(113,14942245541958624911366),(114,3136225748696426610713),(115,76170591758968490734878868),(120,66498853070556997402910860),(122,12081062043),(123,117661972979867),(124,968373436022988947),(126,7895918079571503816727),(129,1607847193405104160),(132,1121523315976626344),(138,111225787599531549271654441),(141,125359158239381),(142,9187519004479382159494),(143,126458199482454),(172,4169419077550594138141),(173,1966243),(175,8781695141208057561256),(177,8523395679379461947524),(186,117658348617879),(188,954848893111279751),(190,4612172457768705761300),(193,1261083213888143380),(208,12987070831176964505625),(209,2150128559605231334346751075393563),(211,139104395993295),(216,9224371956933029240979),(217,75566055071195379099197599),(218,1153060607929073883),(220,116010960257179),(223,107598567396306944564469796),(228,9335137987016877424799),(230,9445858997602965242062),(233,123709488275606),(235,544992733543399456),(237,9298280511169976664088),(238,56825896815999337094086801),(243,9335133491666540486862),(245,86871082541081),(247,11843318662559812943920),(250,76171514195260164309352596),(251,132503231725620),(253,136904701681889),(254,123709488251087),(255,67405731857672160349945996),(257,68916594074382001775976583),(259,1153045214430683343),(266,8523427179288086069384),(272,12987016787981905420305),(276,1441220607818833937),(294,1153060609606656188),(296,1121518917191630900),(298,139104396042430),(299,7932910683750807928884),(300,9335137994715539349666),(301,896314743211597958),(302,70126220901799928511389849),(303,4612194985665198784553),(310,32644834507252272698957829),(312,1153045214095073440),(314,262473513614020486333089488900),(315,49187358565167906820731697376048496644),(318,1878069770868924493),(321,9298244508218461790415),(324,810742502202318980),(325,1026915284316102788),(326,9187469457735447543973),(328,2150098843603716459575852614696964),(329,2109489455229936278211774883364871),(331,68010121102126211715170406),(334,10847144912193109417990),(339,95668787273862),(340,126455515512999),(341,126455716831366),(343,127008492937429),(344,9335174029560946065580),(345,15571148963),(346,139104932700348),(348,402913099930024543022337191212044221743110),(357,8597029514596345782420),(358,70427603671345663134802062),(359,122113314206249756458745885),(365,37783396429933295190646809),(366,1441214007192264721),(367,32038858770779428822024222),(369,1261030437329993745),(371,111225344855152483302187025),(373,8302003224201131188381),(374,1335320),(375,3300664114626700120078492523743904427856248840),(376,102266259734690),(378,11807303344999421444116),(381,14020966716625668907040),(384,8892402627796626940069),(385,105016045478050),(388,41874921398441836868142348497662836869),(389,4787215711312213236697871265726632),(392,71635791567149200395419796),(395,89464680084040120937947153),(396,86441664311034065799340054),(397,4464580457792821952520),(399,435607954788799593031473819598297850175513),(400,4612140932570307436576),(402,1139530566855147724),(403,75868876875959185482023074),(404,8302003215951438479494),(408,113260906135695),(410,175925014814737),(412,1044962121036120230),(417,11806353090425982754833),(420,14610330271413866733609),(421,1441220603255398417),(422,122113314206249756794478624),(429,72844459150362295791755409),(432,9335083926778918805640),(436,80273342496881),(440,623997044287571273169042440361),(443,227799103071321209012989624332),(449,139104395894989),(451,102266997989525),(461,2029358041783033126934),(462,1013428127752904839),(473,3209972179399069605907),(475,5030428807029197617490431284813844),(477,123709756727431),(480,13429788191944442740780),(481,140752388055195),(491,1441176622521909277),(494,1071983719068778662),(499,1139514621251829917),(500,851279847053607069),(503,9187550532977523703905),(504,8781690632659889864870),(505,138551150149788),(506,123159664394295),(507,139104194666711),(508,16107880560),(515,9335169515514951745656),(516,105014904504479),(525,309519165702405850142901272593),(528,1121523316177952936),(529,32040223973969267557703684),(530,139104395952316),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(538,10367538570177045381128),(539,1459221259950268420),(547,990909029768396933),(549,1026937276964839556),(551,136904298627124),(559,343044008941772124868016132336113016799364),(561,1035945575865442438),(565,62870636662092569238446220),(576,1071984270166999255),(577,1819512527466668073),(578,9150670546281929171064),(579,16980582641),(580,9335137992516583047316),(581,1441220604194979871),(582,69823768085953089964859545),(583,15053020595190753755202),(585,923326993851793540),(587,732891937652761055009616109585),(588,932334193106534532),(590,307042076661112988414421516332),(591,986377388634980484),(592,1013431976714281105),(593,119860593524899),(596,1585320401457225760),(597,14362288214),(598,124809469681862),(599,257522056684467054420552785925),(600,1711436583985127484),(602,16980582569),(603,4464580457792821968916),(604,13134644792563807584292),(614,136353804386328),(617,136904701649065),(618,2150158271677700482952799449350159),(620,9445746393866841620625),(638,871611341558262914637088686096),(642,9187564039927511089359),(643,1153060607929049303),(648,72845344589573134576918664),(660,120410953269398),(666,3394583752918306299933),(667,8701401335782853755795872046882841),(674,1022438075987951764),(677,8276094665860639745236720230613024),(678,29319919505397767626555414),(679,633901772900421572850433499272),(686,1711436585126060123),(687,132506251944089),(692,1004404982089474194),(693,132506520756388),(698,263407994123709836569747424195309331632810708187529220),(699,122416283436329225825755142),(700,13023815693936053395461),(705,12987016787980898795549),(707,16711950505),(709,132506655146199),(728,1135030266232471708),(731,4464580493531446640672),(735,132506252460252),(738,120410818732189),(739,68725986803741),(753,136904768757944),(774,15436906723),(782,8560320687229130711209),(783,16980582505),(784,1040457423171911813),(785,107598382910851808959635501),(787,215419702752330945951726510088),(795,981902929958592674),(796,2287643989510319243286),(797,4612194975766842515488),(798,136904768397465),(811,3136216737647471829014),(818,1040457422299537541),(836,37480722248663321169739820),(837,279808000370424893023302664236),(838,126458199195703),(839,13577312604388730732585),(840,1441214007326769193),(841,4612172460519766794271),(844,186931204554819),(845,307041168527758110209454997532),(847,309519165997544756919495245870),(848,1085494518689226902),(850,13429734148748914294828),(851,132506654916774),(852,1648378493358686254),(855,1085493419445690537),(862,1135039063399366860),(863,131957302001805),(864,1135039063399170220),(865,1135037413527748780),(870,14429708423),(871,623994324093810174514053849224),(873,7563885733583007129735),(877,77380144848956864553672879),(881,1080995317645164718),(883,1062975420436390052),(884,1044962122311327951),(885,563012082002665504),(894,139104395632813),(901,5903647236803349586053),(917,1387177408263856153),(919,132506655170765),(922,1044956623343747208),(925,77380587539282836839481501),(930,127008023158934),(932,16980386011),(934,3732411555168788437774706762621020),(963,1657456611449176112),(964,154487558414356),(965,1441205211233648665),(966,86867257270295),(967,3579060201952221798408),(968,1751958533056086060),(969,1823994134176776196),(970,9298127371192272715900),(971,959366236768223379),(972,229252201357332),(973,3449113),(974,1711436583582441549),(975,139103322169534),(976,139104060407996),(977,1121527164602982598),(978,9335169517714511872120),(980,15089616805076205092868),(981,132506655170775),(983,33852911673054519103692804),(984,3481873),(985,76171182117838041390825668),(986,3547409),(987,136349643104280),(988,1035953266741813289),(989,1013430326977274009),(990,120960574922900),(991,3252503),(992,212945636025492529259076435972),(995,15089828501747556081668),(997,3514649),(998,3547417),(999,1643868844672458756),(1000,3318043),(1001,3416349),(1002,3121473),(1003,3514653),(1004,3547421),(1005,3383583),(1006,3547423),(1007,1711436585126027349),(1008,3350821),(1009,262474118261465293877613486089),(1010,3252519),(1011,981902380337037398),(1012,936862535100989575),(1014,11474343214599618478088),(1016,31131869213120133549252633),(1017,3481897),(1018,950360688592978068),(1019,3547433),(1020,122060220711091),(1021,8191322731717166416004),(1022,2213825479221123923988),(1024,1819512527466643500),(1025,1153052360920654022),(1026,14499618272979467206722),(1027,4868352778273971378819967776604294),(1028,1391681011582730300),(1031,5111761501465298894218630794739880),(1032,563009331076177940),(1034,14942340130748496445506),(1035,614081130122138649675026276472),(1036,112713230590085),(1038,1117025213370474616),(1039,3350845),(1040,80273342496889),(1041,1116968032187777040),(1042,1711436585125765173),(1048,3547457),(1049,108312969494662),(1050,136905171460325),(1051,122060220457095),(1052,3252549),(1053,12986944721041146249247),(1054,1121523315238371524),(1055,21542936680),(1056,1445708812404367385),(1057,3318097),(1058,2287612455515962130452),(1059,14698602694),(1060,31434358922440823179313160),(1061,756685010740740136),(1062,1044949476517945477),(1063,132506655146182),(1065,117112082473093),(1066,1035908187637710969),(1067,16712081640),(1068,10330424401798990340103),(1069,1044962121102794887),(1070,13023964332519596982357),(1071,414377898989232148),(1073,68725181423645),(1074,16980295734),(1075,1134987379439861884),(1076,131951194325124),(1077,1121523316177797284),(1078,963850593599782998),(1079,80273342496822),(1080,1396146123605008409),(1083,12544240884268098854917),(1085,15034138720),(1086,8855419053362740609158),(1088,3416421),(1089,3449189),(1090,3481957),(1095,959366236432547864),(1096,567041223198826934165619024005),(1098,1008886589873487968),(1099,13540387581146570522690),(1100,810728206269186100),(1102,1121527164670107874),(1104,24764162152),(1105,3481969),(1106,1080987620258488526),(1109,1387164214124421140),(1110,1585320401457291293),(1112,123709488251030),(1113,1715930838636208164),(1117,9150242661430939549736),(1118,138548934582325),(1119,1441220604396478512),(1120,16711590057),(1125,107598382910851808959569961),(1129,9187519006127777194121),(1130,1387164214594281513),(1134,1121522215592526022),(1135,1085493419378909320),(1141,12987070831177568067609),(1144,118211594543263),(1147,123314344747336099095494722),(1148,1335417),(1152,1085493418707820751),(1153,1878056573977665577),(1160,76171551124783157739258078),(1165,594282856124500891624589729940),(1166,15436906596),(1170,1044962121035686024),(1171,1117012568181407864),(1177,117111143178387),(1178,1031445275242373253),(1179,68916667739741308687400985),(1182,1387164214124249093),(1183,1121528263711883424),(1187,59153161093694333277679636634717765660),(1188,689133764974657566),(1194,544992733677715488),(1198,139104396026044),(1199,7674566198024459092103),(1200,8892344075504718160017),(1202,1085491220154384544),(1204,7933032305682778628231),(1205,1878060425221546020),(1206,37783101313557161385992224),(1207,382835108606115869),(1208,16644882519),(1209,37783101313557160110825497),(1210,1026940575633997924),(1212,7859209291242790887558),(1214,66498779337645340180627590),(1216,132506654990502),(1218,4503234730089306948578664229519502),(1219,1441205211099373585),(1220,111225344837124888237309997),(1221,1531292598890307652),(1222,1139534965237276850),(1223,136904701288617),(1225,462804790350093481308189430282135533568004),(1226,1441184868859109393),(1229,12986944727638752878617),(1230,4612194980714644938793),(1236,1441205211233591313),(1242,140754468700333),(1249,8191250673024489439367),(1253,122060489285782),(1254,77380587633869427754893521),(1261,14647097636781151133702),(1265,990910129817165977),(1266,77380587588826834210037908),(1267,125908847091925),(1268,127558852591779),(1270,1085491218543354009),(1271,14698602646),(1272,139104932864184),(1273,1139543212245557396),(1274,9445872498502954016926),(1275,616566985794377865346520776836),(1276,70126147096801536703266948),(1277,1080989263015518262),(1278,125908376821907),(1279,1531292599292960835),(1281,1116972980930379896),(1283,1080990369707925609),(1288,983009019136208714960300400665),(1289,3300664114626740771555920539435111211285495812),(1297,11363649242107258052628),(1304,139103321890973),(1309,16711950520),(1310,1085494518890414276),(1315,1085494517749563588),(1319,127558852304982),(1320,1080983771162443888),(1322,208915598770235),(1323,127008492937366),(1324,1657456612388724777),(1328,1441184869798633501),(1329,1080990362527146038),(1330,176480005619772),(1331,176477790969876),(1332,2892057),(1333,828761848849604741),(1335,6383316631413488566420),(1337,563009333223923780),(1338,136351858229289),(1339,8302025743298779676831),(1340,3023205),(1341,122060220833942),(1342,1387155418501259289),(1343,118211594543302),(1344,3383607),(1345,1265545583842869270),(1346,3416445),(1347,37782916796576829731733536),(1348,4612172460519766851616),(1349,140754468847806),(1350,140753462083795),(1351,8301958157964865118341),(1353,9335174029560744943764),(1354,2292174757820739162940198124306436),(1355,118211594150041),(1356,6936791021115222950025),(1357,703187724824897537175839735820),(1358,123709488226454),(1359,117112082432133),(1360,117112082702469),(1361,408551646806557567329956446216),(1363,139104932954332),(1365,990909030104211609),(1366,262472003637517751443241058334),(1367,1139534412461129885),(1368,72845455256526777146785932),(1370,16980582632),(1371,16980582631),(1372,1008874494305812576),(1373,1391681010844213277),(1374,968375085693083783),(1375,111225640025578959729721392),(1376,999917325045055623),(1377,3416405),(1378,29319919527918515213860884),(1379,1062975421309026473),(1380,127008962699430),(1381,3514721),(1382,2892097),(1383,508960090515554321),(1384,828761847977156741),(1385,279256165802868768),(1386,1391646373744869408),(1387,15348127970173423058976),(1388,127008023134358),(1389,3449173),(1390,136905372786872),(1391,120960574963917),(1392,140754468831420),(1393,122060220317831),(1394,569512266319569475458969960583),(1395,139103322153148),(1396,8486529217774857560160),(1397,2629943),(1398,140754200436920),(1400,500954135271504611083693451522241779335200),(1402,16711491737),(1403,131951059410985),(1404,262470492037476332793191841836),(1405,8892330547111032938668),(1406,846777897163399315),(1407,959370087072440467),(1408,70126147105799939059515524),(1409,968383332164452484),(1410,120960709206164),(1411,9445872513898734067869),(1412,175934679687200),(1413,5866771764703841648776),(1415,1387137825308483604),(1416,127557107761288),(1417,3416373),(1418,9445872508950931939516),(1419,9445872508949925167261),(1420,2213847997219260776468),(1421,2793781),(1422,3726656680787848798228),(1423,382843355278901268),(1424,120960574595205),(1425,435582200996410978102041023924233163759641),(1426,1031445275242373267),(1427,117111746961555),(1428,125908511531156),(1429,29319845709414273399390228),(1430,3514709),(1431,702614874425565238),(1432,725165861937872926),(1433,1013431975707672733),(1434,1153060607593250925),(1435,7637672709877039988872),(1436,1044962122310688903),(1437,8301890605070100381838),(1438,9335052421375286984858),(1439,9445872500154973159629),(1440,13134545706772720951337),(1441,1139534415548571810),(1442,9335083949869669720237),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,169882935853116),(1447,34155880916661280966967316),(1448,9150666055327424430270),(1449,1031445275242299525),(1450,1017935026518900883),(1451,117111746961556),(1452,86871619936289),(1453,176475643224084),(1454,968361341327933585),(1455,6198808617041080418325),(1456,792359307813995982170555228192),(1457,106389641527148872808505361),(1458,208922041360444),(1459,32644834507252272699064356),(1460,2213857007717453111318),(1461,9187433413538822389784),(1462,1121498015665127448),(1463,10920981455021548027940),(1464,6789217058628868120709),(1465,1044961021927252132),(1466,3837107434709196111889),(1467,59847953106111429574983815),(1468,37783101295547712826540085),(1469,98966516506685),(1470,1044961022799683748),(1471,1017933924859789459),(1472,140754468847838),(1473,1121528813870366817),(1474,126458064961591),(1475,76171182117838041390874820),(1476,5192923331761425261497770068058322),(1477,1139514621721690274),(1478,3449129),(1479,279807093712985176152765308945),(1480,562984041838837792),(1481,623988277361513036796581281932),(1482,229256563753020),(1483,9445818455306821451935),(1484,563009331210453024),(1485,623994323909329235074650570885),(1486,7932928713543084351635),(1487,11806479219254102499369),(1488,34156213174254881670037540),(1489,208915598639157),(1490,14020088499304699371552),(1491,1139531116677685405),(1492,1139538264443338957),(1493,9335097462319832735908),(1494,1139534964633067667),(1495,118211795525765),(1496,1044949475913769093),(1497,89464348029142593159110694),(1498,10920981453922841731110),(1499,136355548889175),(1500,136904701436071),(1501,118211795779732),(1502,1441220603456757785),(1503,3579091739246321958944),(1504,1711436585461653564),(1505,14362771508),(1506,257522660298858163390787092488),(1507,1387177410411536409),(1508,1121489226686472340),(1509,563003285439946777),(1510,10330559509787811454981),(1511,169333179719700),(1512,563000536660877337),(1513,1080989263283986486),(1514,279256165802835988),(1515,18777597042974118830713716060860137516),(1516,2029313002488157380616),(1517,9445818464106941382829),(1518,1878069769794920477),(1519,127556503273553),(1520,563000534983114784),(1521,132506655146191),(1522,563009330606374944),(1523,136905372786913),(1524,1157556511042060466),(1526,12987016787982039588881),(1529,574473397570256365454703108116),(1530,6789122481387425898629),(1531,140751918473423),(1532,1787965337157812228),(1533,68725651185684),(1534,7047039075114281074713),(1535,2213825479221123923976),(1536,8191196629828961018006),(1537,118211795656837),(1538,1135030266232430748),(1539,175933739221024),(1540,1387155418031357977),(1541,3547445),(1542,229254349103124),(1543,208915598770229),(1544,1783483730447679532),(1545,137454927200319),(1546,563009333559468052),(1547,14610298737421724516418),(1548,1445724207111176252),(1549,279807698175895011507852148768),(1550,279807093712985204193264795680),(1551,207266331328604),(1552,1157562008733712484),(1553,141303955292272),(1554,9224371956382870790301),(1555,2213857015963857444884),(1556,29319587432472643843104788),(1557,131406069620886),(1559,828761849185280148),(1560,154485544845344),(1561,1139534415078768836),(1562,1753209),(1563,80273342496871),(1564,846777897163571333),(1565,111225344855152483302244369),(1566,16912449623),(1567,16913186940),(1568,950348592085876873),(1569,8560329705973257404567),(1570,4169450606599229636625),(1571,1139543212245418148),(1572,995412629462950021),(1573,3394583733124747935764),(1574,136353804124215),(1575,4612194984562465775648),(1576,10330415389651463372805),(1577,9150395796464063398036),(1578,118211594469535),(1579,15436513332),(1580,235299515310100),(1581,508960090381336593),(1582,1711436585461653596),(1583,136904768299161),(1584,562996686692261908),(1585,9445818464106941358256),(1586,702645110458204181),(1587,1040455223410835663),(1588,614087781132905173920030982280),(1589,9445818456958840709280),(1590,66497856833787026402869393),(1591,11363757328497979400217),(1592,127008694296791),(1593,16644751480),(1594,995397782834733202),(1595,138553901154359),(1596,16711983288),(1597,1878069771674361916),(1598,940890047122979238019804659749),(1599,5192920848324896149781944565596316),(1600,16711999672),(1601,828754151395762311),(1602,1139511872942481555),(1604,3579091739246187642912),(1605,9445818456959444705440),(1606,9445818456958974943392),(1607,136904701681848),(1608,344407298506296692558429452282793032933533),(1609,846777897163235461),(1610,828750302635262087),(1611,105014636109975),(1612,15369674915),(1613,309519165960682801665646264337),(1614,959382182505652377),(1616,9187564043776405520481),(1617,1022420481855627428),(1618,1022418282630906004),(1619,123709756727446),(1620,2031830),(1621,123709488152726),(1622,1080989263015518249),(1623,122609975345182),(1624,140754267127919),(1625,1044962121102721159),(1626,1445724207446794300),(1627,8892375604550803300525),(1628,8781650092015765151889),(1629,8855464055267173736489),(1630,1139534415078768788),(1631,1062977070912282788),(1632,1085494518890553540),(1633,70126147164342885991891080),(1634,544992733677617184),(1635,138548934582326),(1636,1004420928631373854),(1637,1135033560404377661),(1638,9445732860525622345887),(1639,8560329705973257404550),(1640,1121526065091354820),(1641,9482711951704604573832),(1642,270245117921886240),(1643,118211795796118),(1644,986405430476644500),(1645,16108011632),(1646,4612194980714644840480),(1647,1783483730783207455),(1648,127557107327109),(1649,27808430103891370167156756),(1650,123314603042287727034376258),(1651,13577880095875534782568),(1652,2150190453584585897409895756611588),(1653,1121522215592165524),(1654,132506655170726),(1655,14647012062339038109700),(1656,14430126287),(1657,10330361346456203501573),(1658,12986944727639021322271),(1659,76473118411317473239703705),(1660,1121527164602982497),(1661,6678505075586893078685),(1663,1441214007192395808),(1664,8302034749398522790045),(1665,120960574726291),(1666,7674638256169058181253),(1667,139104932954300),(1668,968373436358566035),(1669,257506036793998641153001570312),(1670,139104932839614),(1671,31132127499066211769253910),(1672,77380144799411770892746909),(1673,1085495066833854599),(1675,120960709206212),(1676,85839452097665674579779604),(1677,990910129817165981),(1678,1117018059497611305),(1679,1531277205727518788),(1680,12986944727088862855199),(1681,1044949476517675141),(1682,10330559504839942021139),(1683,990909030104211589),(1684,1080994217999442092),(1685,9150589481488167305336),(1686,125908847075538),(1687,12987070831177568526368),(1688,86865646895151),(1689,9150589481488032718968),(1690,12987016787981905797152),(1691,1085497268072390852),(1692,122060220211335),(1693,968383331761438748),(1694,122060220391559),(1696,9150553421901131186296),(1697,12987070831176964505632),(1698,77379554490082915784056983),(1699,15385147569556574478372),(1700,13134590746619634556964),(1701,959381083127947397),(1702,16912449657),(1703,1878069771674361948),(1704,15385147569556373119061),(1705,138553901154425),(1706,1153054010859307168),(1707,1130504673687797908),(1708,1531276106215890964),(1709,76171551124778208997392574),(1710,29319587319862861882433561),(1711,968387732626989206),(1712,29319919473846178935898120),(1713,70126220933327874010955926),(1714,277330608654923736974124138512),(1715,1134960438653132854),(1716,1040449725516660871),(1717,1878069770600489028),(1718,1126026915805282482),(1719,139104395968702),(1720,139104395911375),(1721,563012082606710825),(1722,1135029716073283614),(1723,1139542110049312935),(1724,8892375605650248040624),(1725,208915598762076),(1726,120960574963845),(1727,16980582584),(1728,1044952224826982533),(1729,16711999713),(1730,9482671416008819392678),(1731,208915598639163),(1732,9482671416008282644646),(1733,127557309087877),(1735,2292179711696774801765023678332960),(1736,72544109475047531231707272),(1737,8560316187478465282246),(1738,131956831289399),(1739,12986944727638283100185),(1740,1261061223655587860),(1741,1441182120549810207),(1742,139104060448981),(1743,8523395679379462021252),(1744,1153054010859307228),(1745,120960574529669),(1746,1261024939771871240),(1747,16712081592),(1748,139104932913377),(1749,127558852821199),(1750,1153058959735447774),(1751,1441220604396478496),(1752,118211795476633),(1753,1153052361591742654),(1754,1153054010859184318),(1755,77380144857966262831538351),(1756,1031438677165801605),(1757,169330495365149),(1758,626467786025566774630070681732),(1759,125908377288852),(1760,15436030019),(1761,1044962121572974728),(1762,981901280825409620),(1763,139104932823228),(1764,1607818055877165076),(1765,118211594543254),(1766,2040049),(1767,130857387729111),(1768,17181909223),(1769,117112082899092),(1770,237502900961340),(1771,127008023134415),(1772,130856783405211),(1774,1153060607727730850),(1775,1121523315238346888),(1776,16712007905),(1777,11806353090425982885913),(1779,140754200355045),(1780,810733705035423879),(1781,136904298455185),(1782,122060220809351),(1783,1441205210763886623),(1784,8191322759755786788996),(1785,127008962322567),(1786,131957436235919),(1787,8191322758108935348359),(1788,16712081633),(1789,9335137996365948010660),(1790,118211594215559),(1793,139102651064525),(1794,1139528917520195737),(1795,1085495067438252168),(1796,1044962120297414791),(1797,138003609215111),(1798,123709487833223),(1799,8855446084306689687696),(1800,1441184869798633497),(1801,125908847075476),(1802,1031445275242569881),(1803,1153045214430683344),(1804,120960574529683),(1805,19948751844240868136501252),(1806,125908376780947),(1807,127008962322565),(1808,1261023840260243476),(1809,1139534415481462938),(1810,1013430877135978650),(1811,140751515803838),(1812,1008926177124515936),(1813,936857587298803845),(1814,1071984270166909094),(1815,136904298635417),(1816,140754199945369),(1817,71335183677961894102401192),(1818,86871083065377),(1819,1135039063399170237),(1820,16644472884),(1821,136904701313193),(1822,648580475258544182),(1823,64383048216109430539526196),(1824,1711436585126035509),(1825,123709689569415),(1826,1819512527802261548),(1827,76171182117839141103829125),(1828,7464798320405253631385951831597073),(1829,8191322730618124664967),(1830,574473397570256378651057291349),(1831,1531292599292960788),(1832,103915929854108),(1834,119687567288493311217205314),(1835,12987070831177568526367),(1836,1031445275242807444),(1837,127007754363015),(1838,120960574496901),(1839,1067480668794552456),(1840,8560320698774472654984),(1841,720662262310944901),(1842,136905372786914),(1843,1153060607592603709),(1844,12987016787981436035104),(1845,119860593524790),(1846,4612172457767900258321),(1847,1071984270166999175),(1848,37783101313553311820128281),(1849,16712081639),(1850,1135026966690889852),(1851,1062977070778040533),(1852,13134590746619634556996),(1853,1035947774888738918),(1854,981897982156013608),(1855,41542878107970445532528149560772698246),(1856,492749102924242514252317917318),(1857,136904701681871),(1858,1139534415213011077),(1859,684593876228808725),(1860,1842030525804879918),(1861,6641539518845151330325),(1862,3726512548007251353632),(1863,999920077985456290),(1864,999917328065093785),(1865,27808503967441503322841108),(1866,1072087508048020365558646218760),(1868,59243416400319521383055493),(1869,1819512527668027438),(1870,5192910948732926531045456912556152),(1871,48664909452135469047595036),(1872,1531279404347588613),(1873,8264848494286016135264),(1874,6420241645857945133211),(1875,2150158270771006118244577152696351),(1876,1153058958460182727),(1877,13134644792563942072388),(1878,8560320698774472671368),(1879,6678405983748827086872),(1880,169331569106989),(1881,111225344837137533896097839),(1882,15089819494548301324294),(1883,9150287705672744869909),(1884,136904567095465),(1885,5111761501465224958596606862622853),(1886,8264843990133075779605),(1887,1013422629388877957),(1888,9335097462319832473769),(1889,9150301217023463555192),(1890,8892375605650314879142),(1891,9150598491985956544632),(1892,1121498023382663192),(1893,137452846440607),(1894,9445872513899338244253),(1895,2031703),(1896,72846304058987637320040653),(1898,55617266207344130883035289),(1900,3023169),(1901,1884247),(1902,37782510914131023553019924),(1903,6678392464703473762332),(1904,1013431426018943123),(1905,13577312604388730724400),(1906,1531270603892400133),(1908,1126021966526398639),(1909,139103724904655),(1910,11400574282943886073892),(1911,1117016417612955768),(1912,1121528260959535200),(1913,596757225156504618829234905250),(1914,29319845686869884097708052),(1915,8560325195776425787526),(1916,8855450553817697746972),(1917,619042563678369192688057835670),(1919,12987016787981905371153),(1920,262463237929012188375112933380),(1922,3579060207449779937300),(1923,111225344864159682556985361),(1924,1441214009675595793),(1926,13577312604388730871825),(1927,8117288054694178029629),(1928,122609238007862),(1929,136904834842678),(1930,140754468593854),(1931,10330613552982870097937),(1932,17181909221),(1933,6862963503626974257287),(1934,9150287688079015387221),(1935,1116976830026424440),(1936,1044961022799421573),(1938,70126220951326327857029282),(1939,8191322758107726536756),(1940,1153060608063275196),(1941,8449568166842706763911),(1942,1008892084880678937),(1943,279807698323486957053413761044),(1944,2072663),(1945,9445872508401847091374),(1946,77380107928423477990899868),(1947,3726521559055132393513),(1948,10330568516987066195975),(1951,101716906541081),(1952,9445746396615687774361),(1953,860291444757594268),(1954,122113314206249756928679968),(1955,1139543211775852706),(1957,1139536613564719249),(1958,279804976469289213681194967060),(1959,12544276920213017632788),(1960,1044949476048052359),(1961,111225344864159680141066285),(1962,123709689569413),(1963,1040445326664917137),(1964,596757224676839743213026738228),(1965,8080529675635695755414),(1966,140752589545632),(1967,85772108308513),(1968,1121523316177625223),(1969,126454038192152),(1970,702608274738290709),(1971,9298194966416557285481),(1972,139104932995303),(1973,8486204919017993052181),(1974,136354877866039),(1975,1842034377115516977),(1976,1080956277666684982),(1978,1085495069049102512),(1979,10330613577174004998166),(1980,8412417925680926089244),(1981,124809201172684),(1982,936857587298803847),(1983,9298240003512342618217),(1984,968389381894381703),(1985,8560320698775479427205),(1986,14905446626656480796713),(1987,67103020796430335752716433),(1988,127008962683044),(1989,29318738738110273448755220),(1990,139104932913321),(1991,15385147554161062486037),(1992,725165861937528848),(1993,132506655138011),(1994,74961259836229473207877752),(1995,71335183677961896652873934),(1996,106690655276233193636855816),(1997,9187519001181854236820),(1998,9445872508401511735444),(1999,75566055071188231870718099),(2000,9335119967121145446562),(2001,16980435031),(2002,92368641335345),(2003,62870046294216368882516103),(2004,1076480171736342663),(2005,136904701190297),(2006,120960977641668),(2007,139102919499972),(2008,9445813956108596502734),(2009,1139537714687090857),(2010,85766001049653),(2011,12819210398),(2012,127557309071495),(2013,1139534415548571808),(2014,1012719580079057849254460727304),(2015,14647012049144898576388),(2016,1139532216055480416),(2017,10201538584),(2018,1153045214564942031),(2019,6641530511650326749316),(2020,65894242622850078675615876),(2021,544997681345667104),(2022,1044948926157881479),(2024,10330415394599735599109),(2025,1751958533391613983),(2026,990909029164490905),(2027,1062975420302393508),(2028,1031441426616230041),(2029,8855473069064907989020),(2030,70126147164347284642439316),(2031,1031448573777354916),(2032,13134568226422339477509),(2033,65894242622850079749456006),(2034,11806425146920106450973),(2035,132505782591621),(2036,1080963426908545158),(2037,123709488251078),(2038,1040455773166313638),(2039,122060220833990),(2040,10330559516384881221654),(2041,1121527164602958022),(2042,139102583586856),(2043,106389051208812818512216095),(2044,563003283426500637),(2045,1008893187614048289),(2046,9298276022415904407605),(2047,139104865665144),(2048,8080633278769633886343),(2049,1121523316177870983),(2050,8302030245798761267240),(2051,1441220602986995729),(2052,311734209167718168039075802347846675767449),(2053,8523125425466923597956),(2054,1085495067840979080),(2055,8052809885368284702762095066890244),(2056,69217939977471082215030897),(2057,10604191774),(2058,139103657705574),(2059,9150598491986426708088),(2060,1139537164662710374),(2061,70126147137343278460076165),(2062,1153058404073177140),(2063,8560226107787792687271),(2064,138555177050236),(2065,1153045214564819104),(2066,16912449639),(2067,16913318012),(2068,16711983329),(2069,557140121105158535093331165341),(2070,75566165760667020611018909),(2071,125909182669013),(2072,1002763471934474052088797610015),(2073,123709487784083),(2074,1135006622168350840),(2075,138550613057660),(2076,1044949476651892871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24622c80911d01 0x108462b44338aae 0x142c69144bf8082 0x310422c86371132) (w 0x154c2ab89cb0a4a 0xd3c687456392c6 0x145c22b88d9137e 0x22c0a2847f08f6)) (q (w 0x113c4dd822304ae 0x26c40b589430806 0x2c4e2867f0ac6 0x1044cb84bf137a) (w 0x148c793444f84a2 0x22c227843d1eb2 0x19fc2b182571362 0x12fc4de800b138a))) (q (q (w 0x9461288041132e 0x31e20fbc72703ed 0x271400589bd074e 0x944020899703ee) (w 0x1061d387328017 0x7de29f828d16e5 0x1c4c4fc803316f9 0x2e0058bc284a3)) (q (w 0x402212bc67310ad 0x2e1c3d9830d097a 0x1c62146c86b19a2 0x1f7a227c0f701ea) (w 0x12fe449848f0d4a 0x305a2b1c0a71561 0x16146cb45d79422 0x19ce2638b868c33)))) (q (q (q (w 0x1eca33fc6b91f2d 0x110c331860b08ae 0x1a96096870a8d47 0x203a35cc5e514f5) (w 0xa3c564470b8cc6 0x176411d8d008f5b 0x1fae24d8fb08f67 0x18da005c00b1c71)) (q (w 0x136c3f344a38946 0x322a407c4bd0fff 0x197c0af48738baa 0x287a0afc6d10c16) (w 0x19423d488784aa 0xeec1ce80189117 0x182c32f8cb6873b 0x197e39e876a8777))) (q (q (w 0x254244cc57f1431 0x2cfa44dc0071336 0x1c9450e48a78f02 0x23665e5800a918f) (w 0x35a247ec5e11a55 0x1fac528492182da 0x3784303866d0a12 0x1faa4a1c2710ba2)) (q (w 0x4ec54f49638bb6 0x265e55d8c6e92ff 0x40b24cdce0d10d1 0x5bc53d45cd8b9a) (w 0x368c4788c489363 0x147469e89b110d2 0x176c0d88b0291e3 0x3df443441b18e7a))))) (q (q (q (q (w 0x21a24d8c00908ae 0x26ce731819500fe 0x4dc3dec5990f79 0x2e7455e8868936f) (w 0xcc23b49b995a2 0x115423a48339066 0x26f638d8a489377 0x173c1038fef0b69)) (q (w 0x81e248849b08a2 0x28f208fc71d023d 0x17246d045b588a6 0x27063348a4e937f) (w 0x245a4e2c71d143d 0x161449449c7a06e 0x1c7450d49298afa 0x2f2c7ef89ce9393))) (q (q (w 0x3b044f08de113a6 0x3b24330860b04f6 0x272e64783a10016 0x21ac31684450d81) (w 0x1b0251ec6610c16 0xb2473b86291cbe 0x27845e589cf147a 0x182c6f08ab513a6)) (q (w 0xe840058ec90cc2 0x379c3bb89cb191e 0x272e1448a3c8c53 0x28f63148f3f191d) (w 0x25b426382131725 0x38cc34a80c50d82 0xc42527c00b07aa 0xc3e537862d061e)))) (q (q (q (w 0x8dc64485c11289 0x3ec527830f0426 0x15f44318b491246 0xf544e889cf089e) (w 0x27741a889e10016 0x19fc73543119332 0x125421f8b868cff 0x3e0a33fc60b0cfe)) (q (w 0x38cc4e586c1098e 0x3a0c3b083110cfe 0x182c1f786291bce 0x274c51e88ff0cc2) (w 0x379c3bc8de70eee 0x33fc29b882e8623 0x19fe66389230a6f 0x78417881af06d1))) (q (q (w 0x31414284c72006 0x10bc668886b170e 0x15f4727852f01f6 0xfa4330860b1e42) (w 0x152c75a8052835f 0x2b0c3e688751e72 0x1b7c33f81af10c2 0x274c1f782330afa)) (q (w 0x182c30789cf03f6 0x27644b380a50cc2 0x27444f086291332 0x323c188837316da) (w 0x117c66841af93ba 0x3e2421f8f21071e 0x7ee64786610c16 0x1ddc1888967035e)))))) (q (q (q (q (q (w 0x1f5460741af9bce 0x10840d74311917e 0x6be3308ab50c52 0x23fa22fc8d91d91) (w 0x7bc20f46299796 0x19fe1e48a7c83df 0x334245fcb7f0039 0x3e0c5cd8449098e)) (q (w 0x35b2224c6610c16 0x285246cc73d0a4e 0x272e4898a5d1796 0x28244838e711255) (w 0x28da51eca251342 0x172c32f4a4fa042 0x29b619e8be48cbf 0x278471d83a108bd))) (q (q (w 0x117e3378ab513a6 0x13e423e809311b5 0x377c7354a6f89de 0x147467882c5108e) (w 0x1cb471d8d8908ae 0x3c144a24a718cde 0x15047d480fb0b8a 0x396c322847d08f6)) (q (w 0x38641b482a30102 0x15bc2c289231b46 0x2c622e2ca6f150e 0x2a1a3c6cf110f1a) (w 0x39fc2b7811b17be 0x1cf424a80fb0f1a 0xe0413987c68237 0x42c3e68c0b0302)))) (q (q (q (w 0x2a1c49188c919ca 0x15042b785951c82 0x2764052855b0236 0xf544ea86970466) (w 0x10e439a853e8237 0x326a08dc11b1cd6 0x24c29f88db0ade 0x1a5c119811b08d2)) (q (w 0x7ba08dc3d513aa 0x1b1427788db06aa 0xfbc735884d19c2 0x1c4c290851f0856) (w 0x171422d84530236 0x1a5c1ea8a7113a2 0x8cc0058f8d13c2 0x317c71d88ff0742))) (q (q (w 0x56c4e9845f139e 0x27740d789d50cde 0x1f545de411b89a6 0x9ce66389231782) (w 0xda222fc26b12d5 0x31721b4cda31c32 0x19641b4856f1166 0x6bc4ea86971332)) (q (w 0x302c07f88aa8b8b 0x232c1a4888917f2 0x13bc038842f0dee 0x1f442d82b908f6) (w 0x227c2e2804508b6 0x117c46d89230fde 0x26745c783df079e 0x2764052863504d6))))) (q (q (q (q (w 0x275434b89990cb2 0x6fa15cc66d035e 0x13bc217868f14f2 0x236c03e885b08f6) (w 0x6fe22d8659171e 0x36ac2a085951cd5 0xd265ab87150e2e 0xe5c13181bf0b89)) (q (w 0xf1c663813d0692 0xae4005823319ba 0x1a5c3a1811b1332 0x19b40d789d513ba) (w 0x3e6c28f8e42837f 0x4f42ce83690a82 0x274c1d3835104e6 0x6bc4ea8743037e))) (q (q (w 0x5ec08d899913ba 0x9ce55b89e0837f 0x35cc13941bf837e 0x275408d899913ba) (w 0x6fe0df8b6d035e 0x35cc139cab513c1 0x27540bd8b6d1332 0x277408d866d035e)) (q (w 0x155c3898c428573 0xd2622e85cf18ce 0x7c73880f11245 0x362c34b8057098a) (w 0x2784735847d107a 0xd242fd85f70bf2 0x6bc4ea8da918e2 0x15542a8866d1332)))) (q (q (q (w 0x4246e8871308ae 0x274c00383a681e3 0x274415c88ff01e2 0x6bc4ee811b1332) (w 0x30f2078c1bf139e 0x2a2215ccf31182a 0x1b414943498b76 0x339457c87c71d6a)) (q (w 0x13dc27882b90692 0x33742578c1d079a 0x23fc1a882330642 0x1a5c32c89d9014a) (w 0xa4e7988c3d0afa 0xae60bd8d7316d9 0x274a190c373074d 0x30f415c82931b06))) (q (q (w 0x6fc4e780f11e62 0x26644ee81af13aa 0x24aa078cc810236 0x23245d1411b9e62) (w 0x6fe1ea8902835f 0x152c20f88251edd 0x302c56588291192 0xf54119880d1626)) (q (w 0x14e029854a8527 0xaf215cc6951e5d 0x33fc20e8bb50fc6 0x196413588290fde) (w 0xd44746434986a2 0x1d603a82bc879f 0x2a15ec09d0691 0x42c7a6445d800e))))))) (q (q (q (q (q (q (w 0x1c4c56c445f87a6 0x13163938ab8895f 0x216c44a84411761 0x16842c880128a97) (w 0x21604282d28b8b 0x256a078ce7301e1 0x31246be45f78f1e 0x17ee5e5845c8bf3)) (q (w 0x452347c72501e1 0x1e7457c473586a2 0xdb409583968f1b 0x151c09f83a68f8f) (w 0x1cc68547e39cba 0x4c6248446904b 0x19147d4847c888f 0x1a3c483484d88f6))) (q (q (w 0x2a145b28b049167 0x10645ea882901f6 0x367a481c3d50446 0x100c481496b8bca) (w 0x23cc2fc896b11ea 0x241428e8dd701e2 0x233419e80848bf3 0x23244188229083e)) (q (w 0x2ee448586971c82 0x25ac2a88665175e 0x8b47fc88f50bca 0x241c28e85f90b0a) (w 0xf5448282ed01e2 0x39cc4898ab503b6 0xe84005866f074a 0x2422042c68f055a)))) (q (q (q (w 0xe9404281db9bc2 0x286a042ce3b0cde 0x3eac45945f98d1e 0x15f47c689168ccb) (w 0x76e33781db010a 0x14bc21780931b85 0x2b6c20c8235119a 0x19bc46488c31062)) (q (w 0x76c1ea84d31212 0x21433288c10016 0x2c0ed83d50e96 0x32fc48549039182) (w 0x25aa537c6950d2e 0x3c346e188cd010e 0x1994337842f0c2a 0x100c47a852f05da))) (q (q (w 0x231445188c315b6 0xde41318a6f1c82 0x328448981af1816 0x2141ea890307f6) (w 0x19bc269890901e2 0x1856460800b03b6 0x130c36082f304e9 0x242c305886b0c5a)) (q (w 0x302c1bc82630c2a 0x10041fe8ca1035e 0x134c484890307f6 0x1d0c1ea8b490232) (w 0x2c042866f055a 0x76c48780f11182 0x21425a8916810b 0x5b443440859f56))))) (q (q (q (q (w 0x76e6c18908835f 0x97e3b686c504bd 0x293a13ac6dd1b65 0x25044ab8d731b52) (w 0x255a25ac5d912a2 0x97e4a8894104be 0x294473e8d7312e9 0xf5412f823f2046)) (q (w 0x2c25a8d0d149e 0x379c13a84031c62 0x3c43bc865f1ce6 0x1a94060425f87f6) (w 0x5ac4b5820f001a 0x82c580844e84eb 0xc2444844d39cc6 0x402c2218e470156))) (q (q (w 0x3a8c269818f02ca 0x182c3308c8f023a 0x5a47ad8e288157 0x2cc413a80ab2006) (w 0x20d400287630ec2 0x26745158c8f1d06 0x253c4d1837307aa 0x1ddc5198771149e)) (q (w 0x2ae1d18c80800b 0x374400281658016 0x3c41fd825f0806 0x160ed82ed010a) (w 0x85c1e98ad511a9 0x35cc55b8a4e82d3 0x268c7398a331456 0x97e64083a30016)))) (q (q (q (w 0x97c39284211435 0x97e04281db01e2 0xf1c1e98ef9011d 0x92457b8414811f) (w 0x36ec49742758426 0x7c1924309941a 0x167c0098019003a 0x46c0b488c6803f)) (q (w 0x92425a8fa51fea 0x27342e886091e82 0x379c7b4801f1bba 0x3c43a1877f203a) (w 0x7e3a487371dd6 0x2c4c304882904e9 0x167c0478379139a 0x26ac51f8a5104d6))) (q (q (w 0x3bac39b8749003e 0x1dfc7b48de7203a 0x250c512401f8e86 0x20a413a87790e4a) (w 0xf5451f88d51626 0xbb400f8a4f1ce6 0x97c0788005010a 0x97c3bc8de703b6)) (q (w 0x23c73989aa811f 0x6bc0b1408f810a 0xe8c5f38ef08237 0x76c12f808f0016) (w 0x17145af899e811f 0x1364301884b200a 0x3ec2e890331c96 0x302c392837b1342)))))) (q (q (q (q (q (w 0x2e644648fa50426 0x1a5c1ea8bc10622 0x38c40058de7134a 0xc220b4c0f10ef2) (w 0x17447478603048a 0x1d2c2b78725143a 0x26744148b13150a 0x2c1ea8169173e)) (q (w 0x23c3bc8de71c62 0xbb4078801f149e 0x76c12f8085000a 0x4944908426800b) (w 0x14745828d171afa 0x19b431e828c803f 0x3a0c21f808f8c16 0x46c0b3816282d3))) (q (q (w 0x1c4c0c785548237 0x6be08484571bbe 0x2d9a0edc16b1abd 0x1c54147839704c6) (w 0x114c6d586dd0c8a 0x9d628f8cd884bf 0x32ca146c4531ead 0x177c5c143099672)) (q (w 0x198431e88b2864b 0x25ba1bdc68f143a 0x3d6c105892b0426 0x10ec22187e71292) (w 0x1d94227808f1412 0x1d8c3b08e8302d2 0x1d0c51283511ba2 0x182c04289a11166)))) (q (q (q (w 0x2c0028a1d19f2 0x23e347894d06f6 0x98c31686950621 0xd4420182231722) (w 0x2c7328a25011e 0x2874305866106f6 0x214078868f1342 0x35cc0b2408f800a)) (q (w 0x268404788b302d3 0xe8c56e4311810a 0x10561358b9086f7 0xc44512837b0016) (w 0x22cc00284030446 0x3c404289a1011e 0x1c2426e87e68623 0x2e0c19286d118c6))) (q (q (w 0x1479b833d0eee 0x253404289a1011e 0xc461ea86670622 0x199c00283fb1941) (w 0xc941888164864b 0x5a451243119166 0x22cc04289a10622 0x31f46a3408f811e)) (q (w 0x5a62be8697150a 0x23e0788725011d 0xc466b9842112a1 0x23a192c6971349) (w 0x31521bdc0850842 0x21408484570e26 0xc4404744b5811e 0x255c0b280851282))))) (q (q (q (q (w 0x12d447a4311896a 0xdec48543118622 0x21447d83511e6e 0x283225ac00b07aa) (w 0x2f042b7857d003e 0x2a1425a837b0e96 0x2c1ea84191052 0x3c4201808f05da)) (q (w 0x7e00283110446 0xdee3898d850aa1 0x42422b8dd1051e 0x23ec1a886390cda) (w 0x100c04780850156 0x14188822301e2 0x12bc084401f803e 0x21400f81450157))) (q (q (w 0x15f43a7401f811e 0x18b450a8a850d2a 0x106413184491052 0x1d8c1ea8b910236) (w 0x33e46f3863d0016 0x1d0c176860b0cc2 0xc4411180f10806 0x23c00f8913000a)) (q (w 0x28fc20a8164811f 0x7c48989ab011e 0x21418884030446 0x7e6e6800501e2) (w 0x7c047cc211ba1 0x30fa0b2c0850842 0x23c330801f156a 0x3772047c01f02ca)))) (q (q (q (w 0x8b461441658ee2 0x10562d4892a8623 0x39d456985611e1d 0x137420182230076) (w 0x362c4ad804b1b86 0x62c0c781af0aa2 0x1c4c3ca816b031a 0x115c0558c8104d6)) (q (w 0x30fc00581091ba2 0x1c9c48b89af206a 0x7c0788085000a 0x19b455a866d011e) (w 0x2e4205820c800b 0x33ec1f481dc803f 0xee09381a9003e 0x7c0ec80a719f5))) (q (q (w 0x21ac1c583c4810b 0x1f9c7ee843b05e2 0x1d9446c80f701de 0x19b45f486df0ec2) (w 0x13941b6860b12ee 0x182c790886d023a 0x38c722408f8cda 0x21fc418878b1656)) (q (w 0x28940d083510dd6 0x11ec0af84ef085e 0x116c59c8f610612 0x182c67c808f008a) (w 0x288400382330afa 0x2943478a091342 0x37444c7800501e2 0x2adc61f866d0e66)))))))) (q (q (q (q (q (q (q (w 0x378450d40458016 0x3d546c5408f8cda 0x114392808e81df 0xa3c31c404581e2) (w 0x1d8c519864506a2 0x253c201821b1ce6 0x19b400289a30bca 0x1c4c2a880ab028a)) (q (w 0x23e22b80f10212 0x33c44238ddf1cf9 0x21fc3e6818500d2 0x26bc4cf82331a5e) (w 0x152455b8005000e 0x16e405581450842 0x263c08487130aa2 0x378404740f788ae))) (q (q (w 0x37444c7804501ee 0x3f2022c00b0cda 0x390c7f1408f82ae 0x28a207bc50909fe) (w 0x28aa07eca4f0bee 0x1d3c19281151136 0x20bc54288a31596 0x3e9420f8829105a)) (q (w 0x28943c789568213 0x7ac07e81091466 0x3041cb820f078e 0xcc36287650ec6) (w 0x94c23f889d00d2 0x4c2d28ce10976 0x201c2268453088e 0x5ec215811d02ee)))) (q (q (q (w 0x19b46e8898f000a 0x147c38987170ade 0x14e429d85210a3a 0x2ce423d40c182b6) (w 0x4c7e440fd88b6 0x3f43bb80c08213 0x19b46e887130a72 0x150c15989788183)) (q (w 0x57e1598428822b 0x144c7868f126d 0x28cc34b897282ef 0x28ac0c2c92d1ce6) (w 0x16540bb8a4f1346 0x10fc0af801d0b26 0x115c22d81150872 0x19b44c7800508a6))) (q (q (w 0x4560608aa10ade 0x164c2ca8185149d 0x2ae20c2c56f000a 0x18d43938c050e86) (w 0x10fc5158185003a 0x24cc21c898f1346 0x97c1e3896c8317 0x28cc1a886970cb2)) (q (w 0x268c336812b1ce6 0x10fc5158a4f131e 0xa34472418d9266 0x63410d822f129e) (w 0x15bc002818b0b52 0x10fc5158185003a 0x24cc21c898f1346 0x55c0558a1a8317))))) (q (q (q (q (w 0x33c400e418d828a 0x1c4d082af0ac2 0x10fc21c898f000a 0x3c40c587251266) (w 0x37f46c4418b8182 0x21a40fd80071342 0x263c0028e730ee2 0x63e550866d1ba2)) (q (w 0x304347866d13d2 0x1146c1818b022a 0x140c71441af8016 0x4f413a85a70a96) (w 0x894117892d11ca 0x7ae609863883bb 0x286c386828f02ae 0xabc57b863f0c8a))) (q (q (w 0x1374281850109be 0x1407884bb0032 0x62106c9a30cda 0x11f421c80590672) (w 0x836336820d08ea 0x164c0c281fb1455 0x268c44a81dd041a 0x4544f4818b035e)) (q (w 0x263c00280c11542 0x360c022800b0cda 0x1e6c0ab817e8183 0x401c055882b1436) (w 0x11f4472806900ae 0x19b400280f110b6 0x146a08ac45b1346 0x337451941858eee)))) (q (q (q (w 0xf6c08a81851a26 0x2ae422d89a30cda 0x3ec09e8a2b125a 0x2a842a0843f084e) (w 0x126c24a851f1f5a 0x340c6e886350e4e 0x3c208ac98f12f6 0x21320c2c005031a)) (q (w 0x620c5c05700c2 0x1c4c29f84390dba 0x19b408a86430c8a 0x2bdc38681ea831b) (w 0x140426e89250c7e 0x2c4423d80191f52 0x634147805908fa 0x6144d1866d01e2))) (q (q (w 0x2a8208ac115131e 0x45408e88950e26 0x1f8a08acd03131e 0x9d400c41858882) (w 0x4f45ab854b0a06 0x894117892d11ca 0x1444a845b022a 0x19b439981851a06)) (q (w 0x3ea431f4115931e 0x15042a387130a3e 0x143478006831b 0x268428e818e800f) (w 0xe3c7c480070d1e 0x340c399898f031a 0x5da003c66d13d2 0x237423e80570156)))))) (q (q (q (q (q (w 0x454336898f000e 0x1c216811c800f 0x19b439981851a06 0x116c0af4007931e) (w 0x3046818185000e 0x19b439980451b06 0x1fd2003c00b131e 0x116693813f1642)) (q (w 0x92a055c3db1255 0x181c27680b7017e 0x35c18280ae817f 0x6443e40af81ba) (w 0x168477085910183 0x30600e80c0822b 0x287208ec14f1b49 0x17845c041778d1e))) (q (q (w 0x6408441858dba 0x6363478a088213 0x63e40084011bc5 0x3020d7c1491b31) (w 0x2f520eec5970b56 0x169406041eb8792 0x211c06041fb8b26 0x234c23e86fb09be)) (q (w 0x115c2108dcf0c3a 0x8366f38c8f0cda 0x23c0c6811319c5 0x2ee41098d910472) (w 0x15bc2d88cc3061e 0x3b41b7856d1e4a 0x10fc46c8527089e 0x2adc1b880c1085e)))) (q (q (q (w 0x1d8c3b08dab041a 0x854336860b113a 0x3c46f383a711a6 0x5ec647800706e6) (w 0x33420c6c15b000a 0x234c0c6843b1cbe 0xdcc002817b074e 0x636647866d000e)) (q (w 0x379c3368cd319a1 0x1c1b983a711a6 0x836647800502f6 0x85623286fb0f45) (w 0x3bcc129c36f117d 0xc2423e815f0036 0x387c357820d042a 0x1cbc5f183a711a6))) (q (q (w 0x182c6478de7031a 0x14003837302f6 0x2dec5b4418d8cda 0x1a3c514894d1256) (w 0x3440668209011e 0x3cc13a83f30626 0x11f46c880f501da 0xb0c03c8be9108e)) (q (w 0x1d8c14782bf058a 0xdcc7f98643199e 0x2adc00280f1000e 0x546e8866d0e66) (w 0x1caa03cce730a4e 0x24ac5bd86971012 0xdcc5148a25143a 0x3362b7808f8d1e))))) (q (q (q (q (w 0x3d4076856d04ea 0x22743b08be90ec6 0x2adc002800706e6 0x4a413a40d18a4e) (w 0x1e422b80d081e7 0x2adc2258e730d7a 0x3c6e8866d031a 0x2d52007c01d04a6)) (q (w 0x1ccc29f8543070e 0x282203cc5270cda 0x1461f868f1796 0x370a068cab7000e) (w 0x8363368fed058a 0x834068c0d107e9 0x140bd80f1074e 0x1e4106c00706e6))) (q (q (w 0x1ccc00e8253001e 0x344078400f8cda 0x1e422b884680f3 0x634106844b0026) (w 0x23a068c66d0e66 0x2adc00280070df6 0x14fc4bf856f113a 0x4c220847f0a3e)) (q (w 0x115c22d815f011a 0xe9c0078dd1031a 0x19b4399800706e6 0x836068800502f6) (w 0xa8c1628d812015 0x34410689e90c86 0x140bd800f074e 0x19b4399800706e6)))) (q (q (q (w 0x38a2007c66d1b56 0x211c6e240d1908e 0x1f340c1847a841b 0x17b4562887f085e) (w 0x15f44238e748307 0x34410681130306 0x5142dc84ef09ba 0x115c56c85511b26)) (q (w 0x2adc002800700f2 0x3c389818d0cda 0x11f416283a68307 0x5ec27484dd0c8a) (w 0x1ccc002800706e6 0x83622b85510cda 0x115c10688471ef5 0xa8c322420d8e26))) (q (q (w 0x140bd8763074e 0x1ccc6e8800706e6 0x23a10ac45b0cda 0x14003856f0b2a) (w 0x12e4512425f956e 0x202c442868f143a 0x97c2a080fb06fa 0x364406782d304c6)) (q (w 0xa8c040847d00ce 0x1ccc3898e73074e 0x116c0c6820d0cda 0x140bd9001085e) (w 0x1c1b98f7b0306 0x3342a040cf801e 0x11f432281410df6 0x5d402b8061184a))))))) (q (q (q (q (q (q (w 0x3422d8215019e 0x1c1b9817b002a 0x1c4c3868ab7000a 0x60c1068dd10cda) (w 0x1860078f7b031a 0x2adc002808f000d 0x1a3c2c2892a811f 0x3cc066c5f9011e)) (q (w 0x97c29f8d7d084e 0x9847bd80611ce6 0x3c0c1820d0e26 0xf5420d4061831a) (w 0x1a3c50e88e30466 0xfec1fa8007000a 0x11f449284dd0ede 0xe9c36e8645058a))) (q (q (w 0xdcc0bd83690ade 0x1c3400280f1000e 0x634106866d0e66 0x3c0c1806108a6) (w 0xe9c1518338819f 0xdcc002817b019e 0x114c3368733000e 0x140480f40cf80c2)) (q (w 0x2892079c4531302 0x5ec1d380f30d1e 0x1ccc0038373000a 0x184007820d0cda) (w 0x63410680cc80c3 0x3c03080cf0dca 0x1843478a2880c3 0x3e55b800f041a)))) (q (q (q (w 0x377c162837b1fd9 0x37443998c3f08ae 0x10455b800f0cda 0x1c1b9800502f6) (w 0x12ec41e40418cda 0x377a030c4391a2e 0x2fa2066cfed058a 0x57c2908dd301da)) (q (w 0x3744162808d0c86 0x1e421c80fd07de 0x19b40078e3b019a 0xd5434b81ee819f) (w 0x238c512823307aa 0x13bc285850d0d1e 0x1e421c80cf08fe 0x1c1f786c5019a))) (q (q (w 0x104007866d000a 0x39cc04740419c76 0x23e29f856f0b4e 0x3c0c6843900c2) (w 0x15441628d8480c3 0x1e4067c4571bbe 0x3c336871300c2 0x5da030cdd11c76)) (q (w 0x38ec03080cd0082 0x3c41fa800f031a 0x1040668e3a8083 0x33c0074041801e) (w 0x19b43998dd10e26 0x10e404740618082 0x104389806100f2 0x3202007c00f031a))))) (q (q (q (q (w 0x3c0038373074e 0x166c1800502f6 0x1e78b8a691dfd 0x3e08583df1021) (w 0x23fa020cedb13a1 0x732030c90d0e46 0x3d7408a40799d52 0x30aa047c779127e)) (q (w 0x79c1fb8bf71a8a 0x137c63f40cd8ba2 0x1fac0e687670922 0x3c61d0800a819f) (w 0x154a079c64b16f1 0x1caa08ac52502de 0x57e2c483df169a 0x5de0608e432071))) (q (q (w 0x2dba0c1c42f1cf1 0x34580418d8532 0x150c620863d1dee 0x27f421f8679000a) (w 0x164c73f854083df 0x1c8c4cc420d8e72 0x148c2ee81b2842b 0x1439189a68367)) (q (w 0x9864e1846284bf 0x1faa161c51d03f9 0x2e02162c0050b96 0xc162f08a7f09ca) (w 0x2d5a184c4bb1cb9 0x30e4005430f8262 0xc962f38f868627 0x76a19cc70f0a85)))) (q (q (q (w 0x19a471641db88a2 0xdc6228896886df 0xdee67284f90f51 0x3dd2028c43f00a1) (w 0x1c7c4d643878cd2 0x4f4005425f84be 0xe2e2e78504827b 0x80e12582030651)) (q (w 0x1da21d0c50f114d 0x2e5a1d3c6d91b6e 0x8544d343ef8bca 0xfce3a6800a842b) (w 0x2fe212fc25f1331 0x5540a58e550046 0x6040c388eb1536 0x31643e288750fae))) (q (q (w 0x2a0a5c10b0f32 0x2b0c727412f825e 0x8440e8820e82ab 0x13dc34e8a8683a3) (w 0xdb61b6800a87eb 0xb5a20dca310015 0x1e4a16bc2d3071e 0x73c0a981490046)) (q (w 0x1f641a68181030e 0x108611288310f9a 0x111e2c483db1ba9 0xd141da81e905bd) (w 0x10845de84191c42 0x72c3e688310dd6 0x7a61ed82250fb2 0x16246ea87d9039d)))))) (q (q (q (q (q (w 0x9e613c800a8843 0x2a1d1c3a30015 0xe5400543918722 0x1126535800a872b) (w 0x2a1c9c3930015 0xe5c0054137826e 0xe661cc800a872f 0x2a0a0c3730281)) (q (w 0x49c00541398272 0x48e091800a824f 0x2a095c12b0015 0xe3400541338266) (w 0x4fe09f800a871b 0x2a1c7c38f0015 0x2a64005439f873e 0xe161c2800a889f))) (q (q (w 0x2a1c4c3890015 0xf8c005436b86d6 0xf961f2800a87c7 0x2a13fc27f0015) (w 0xa1c0054285850a 0xeae1b983aa850f 0xa221d4c3730751 0xfb4005428986e6)) (q (w 0xfae1f5800a87db 0x2a232caab0015 0xfa40054495960e 0x3d61b980f487d3) (w 0x2a257c63d0015 0x327400544b59926 0x134e617800a8973 0x2a26ccb8b0015)))) (q (q (q (w 0x329400544e99946 0x1426684800a8a0b 0x2a28dc6fd0015 0x2a8400541c98392) (w 0x14ee6bb800a8a4f 0x2a2a5cd1b0015 0x3e4005456d9c2a 0x173e718800a81f3)) (q (w 0x27e22ecc7970015 0x300c00545dd86e6 0x17b64f1800a8bcf 0x2a1adc35b0015) (w 0x2dc400545f792fa 0x180e4bc800a8bf3 0x3a2a304c3731ca1 0x27d4005461586e6))) (q (q (w 0x18f657d800a8c3b 0x2a325ceaf0015 0x2bf4005465f99f6 0x199676a800a8cc3) (w 0x36f2333cedf0015 0x3214005466d86e6 0x1a3e74e800a8cdf 0x3cd234ecf210015)) (q (w 0x96400546a586e6 0x1abe1b98f4284b3 0x2a165c2cb0015 0xdcc4fb436186c2) (w 0x1bee1b98fc68d7b 0x2a37ec37318a5 0x24cc005472b9a06 0x1d3657f800a8e73))))) (q (q (q (q (w 0xc2a3b0c8070015 0xdcc800430b86e6 0x1dfe447800a8eef 0x37a23cacfe90015) (w 0x4044005479786e6 0x1ea65a2800a8f47 0x2a3ddc7bb0015 0x355c00547e3a06e)) (q (w 0x1c2e1b9870a900f 0x9420fbc37303ed 0x1fd4005425186e6 0x20264e3800a8feb) (w 0x2a405c9b90015 0xdcc58047c78f8e 0x20d64db800a9023 0x2a1ddc3bb0015))) (q (q (w 0xec005416982d2 0x216042800a8077 0x142022c0450015 0x38bc005405186e6) (w 0x2e16b800a86e7 0xb5e50b8005141d 0x302310c60b0c41 0x1faa41ec5950b4e)) (q (w 0x1e4a0ddc1bb0ad2 0x19c449245698292 0xf6c4b6484b8126 0x24540028060909b) (w 0x1394557820290b7 0xcdc24884ff04e2 0x1e7c0f380cd07ee 0x21960ad88650407)))) (q (q (q (w 0x4052346c0050d19 0x80c81080050e46 0x3c648108a9310ca 0x80e0ad80050ef2) (w 0xfdc36e87a51685 0x2b8435284d88f4b 0x5dc23b844b0c4a 0x1744194800d1a72)) (q (w 0x13fc24880cd0a0e 0x1dd455781e709ca 0x1e7c1fb833702b6 0x56c7ff87a5019b) (w 0x80c52f87751f3a 0x1f46a58a028407 0xf6c112863a8653 0x24e45c3867d135a))) (q (q (w 0x15bc2ce871314b6 0x10fc7098dbf03ea 0x1ef4101874310b6 0xb343fa85268897) (w 0x114c23f810b0d0e 0x352c01a8039039e 0xd606b80af0132 0x11da01cccff1359)) (q (w 0x212c2738a4b0306 0x24e45208a5b006a 0xd411488ee806b 0x20c43ec88830072) (w 0x405c3a788c91186 0x1a5c3de86010ade 0x8941ed8a5b1482 0x20a411440359272))))))))) (q (q (q (q (q (q (q (q (w 0x23bc49c83db18f6 0x20a470889de8133 0x25c451340af98f6 0x25641ed80ae81af) (w 0x216c01a80990482 0x29043de8eef14b6 0xd610189390896 0x29040498cb50071)) (q (w 0x8941ed8a410132 0x145404c40399272 0x290442d8039006a 0xd61018a5b0896) (w 0x23bc63d882905b9 0x1ef4777859d0942 0x1b745d08a4a8073 0xb2c34340998d8a))) (q (q (w 0x15402e81770c8e 0x1154131809909da 0x1c4c07b8019072e 0x15041b482750e2e) (w 0xe41e383d50e56 0x167425088ef06aa 0x3bbc42d815b006a 0x112c52086970f7a)) (q (w 0x1c6201ac20314b6 0x2b9201cc73f06d6 0x21a405f80b70dc2 0x11c401c81b70bb2) (w 0x92c220853908ce 0x13fc3038fc50b3a 0x1f443440398baa 0x2a342728d4b08ee)))) (q (q (q (w 0x92c01c85430e72 0x161c00281750642 0x181c161872d0e62 0x17547e2859d09fe) (w 0x1de43de82c50182 0x17634b884c8073 0x39b204cc8e711ae 0x2f12057c6971f4a)) (q (w 0x2bc4d28a391976 0x25ca05fc2130132 0x2fc4cc817597a6 0x24c47d28bc4817f) (w 0x84c05f8923123e 0x5de39189dc817f 0x11dc03480bf19b5 0x2a343b584e507f6))) (q (q (w 0x161c00285430672 0x13fc303872d0c92 0x17547e2859d0ade 0x1de43de82c50182) (w 0xd3c14c8824817f 0x29244ee88ed02ae 0x239a0c1ca251356 0x20b4755892f0452)) (q (w 0xaec3f787f31102 0x174498424b8532 0x26446742cb9472 0x92c0ba89228133) (w 0x5d61658af700e6 0x5d44d280af123d 0x2fc21781830132 0x1430680391bd6))))) (q (q (q (q (w 0xb0c39686490b0e 0x84c7e2859d0ade 0x3042ea84ff0c0e 0xe63de8779058a) (w 0x42c057cb5b19fd 0xe401a40bf87be 0xd6101885b0896 0x28f201cc4ff1149)) (q (w 0x3b6c50e8a250d2e 0xd42c3800502eb 0x2a8c02141838406 0x5bc04c849300e6) (w 0x15bc2c3815b1bd6 0x17442ff84c90982 0x1d0c10380c10072 0x2660a28779058a))) (q (q (w 0x2ef466384031231 0xd443a18cff083a 0x1d2c1ed892e840f 0x81c4148a8518ba) (w 0x17fc2b783510132 0x1de416280390ba2 0x1466d8de10c92 0x3fac458846f042a)) (q (w 0x1744067870f1c16 0x143a18de10306 0x80c01a87790b0e 0x17440ba409990b6) (w 0xd404c82130c0e 0xe42c380050406 0x2ba04cc779058a 0x100c42440cf87aa)))) (q (q (q (w 0x252c57b829900e6 0x267c16b89cf11c2 0x1cd43ef8bd682eb 0x2947898bd31d56) (w 0x33fc1e687230307 0x2a1441688a90696 0x1fbc3f987f71102 0x81e03986490576)) (q (w 0x2c445487b50191 0x99c57c818309ea 0x3aac6a487df0862 0x3c4c0528881150a) (w 0x5fa058cbd313b2 0x3c0467480c98202 0x2c441487c50696 0xa5403980a507fe))) (q (q (w 0x19245e9826d13b2 0x2c20c1c2991e26 0x10744148a8514aa 0xa545e989450306) (w 0x2c603982070532 0x2c446d87f111a1 0x295406482ee8163 0x20ac5428b8d0f36)) (q (w 0x53c20e86391052 0x254c34b80730806 0x291451c89d711d2 0x2c605280050162) (w 0xa6403987ed10e1 0x29244ee895711da 0x19240028af70162 0x37843248175042a)))))) (q (q (q (q (q (w 0x23c10982470476 0x216c00285870132 0x197a04cc203006a 0x277a058c3e918da) (w 0x20c422340c98e46 0xdac1f1839682eb 0x80e284899a8307 0x6da103caeb10e1)) (q (w 0x31c43f541b78ace 0x17443038d550072 0x11d422d8760842b 0x92e39c860b0cc6) (w 0x180c3b087131b7d 0x1ce423a847f00b6 0x150c0628fd680b7 0x280c143813f0086))) (q (q (w 0x37b43fd40438e72 0x14747428cbd01d2 0x26c2133c1d30ba2 0x3a42136c4571c56) (w 0x325c3b742958bca 0x36ac36e867107e2 0x1544389870f0aae 0x7c1f442bb88ae)) (q (w 0x16041fa401f810a 0xb2e02b8cd6810b 0x280c22c82cd88ee 0x297c5a5812b0bce) (w 0x14f45138e030976 0x23f2177ca2711fa 0x289c28e82ef1ba6 0x12ec49343699272)))) (q (q (q (w 0x368c7ca43e38ac2 0x14741f1853e8863 0x33c21f1c47b08a2 0x1abc71344418a3a) (w 0x17fc4da86b5124e 0x1dd45738d9d0e92 0x4d609a8b52888f 0x124a225c5d10b7d)) (q (w 0x2b7a238cda30252 0x1b9406044c98a3a 0x260c7474297852e 0x2f3a273cc710b92) (w 0x139c14b44f59626 0x139e28e8adf0586 0x397409282ed0851 0x35f437d44ff82f6))) (q (q (w 0x329c25185548a0f 0x128e0fe839d02e6 0x7228ac4c90a3a 0x13240748a9d194e) (w 0x139c2f38c368a73 0x35f40a0453d9c1a 0x147429c85150a7a 0x37e40c48c688a2b)) (q (w 0x21a42138cd713da 0x279c28e839d09fe 0x49472e84c90c6a 0x626273817b05da) (w 0x128c434851305d5 0x14546d18129073a 0x1504264851d0312 0x7f406041898a3a))))) (q (q (q (q (w 0x6242cc858d0a3a 0x405c38d829683fb 0x16640fe8df90586 0x18da0c4c1890b1a) (w 0x1d9a0fec58f0b3e 0x30f214bc73d0bb6 0x19d431542c39e62 0x124a175c43b0d5a)) (q (w 0x224a090c12d0242 0x2f240f742ed903e 0x84c116892b0262 0x3ec057439d92ee) (w 0x2bd451289a103de 0x28244bb839d1b9a 0xf4c20a8a28873b 0x3734512441587aa))) (q (q (w 0x3ec5048415015e 0x19e421f81f71342 0xcc77b44a39412 0x128c4088ceb001a) (w 0x282421f8679000a 0x140422a88dc8947 0x1d44263801903ea 0xa1c396862b10da)) (q (w 0x33ac2a387130a3e 0x10fc39c86791b7e 0x30645b041f59412 0x15bc3a88a290156) (w 0x1c4c39686950a7e 0x31e41c78b7d0c66 0x4dc4958907044a 0x10fc33c81f5027a)))) (q (q (q (w 0x10540be40ab9412 0x1d44514856f0d2a 0x1cb45be87130a7e 0x19e4504843f0c66) (w 0x1ddc25d87fe82fb 0xb2477b847f08f6 0x7d6399800515ea 0x89450d859d1255)) (q (w 0x128e50484a30466 0x11fc1ce85fd1435 0x7d425189070326 0x10fc399872d082a) (w 0x64e07d817d1412 0x11fc23d880f0c55 0x3eb429f82c90e26 0x3ec0be819303ee))) (q (q (w 0x5f6504843f0e66 0x7d425181ef120d 0x25dc0be8ceb0a8e 0x26820beca09087e) (w 0x1ccc0be80f10156 0x19f413f86328157 0x19d47f3847e82fb 0x7d634689d08327)) (q (w 0xc0c38141f7944e 0x3e3c6b543039516 0x7da1cec57d17f6 0x4c46df4415986a) (w 0x147433c8ca88947 0x310421f847f0993 0x297a273c9fd1932 0x13fe4d68a5b189e))))))) (q (q (q (q (q (q (w 0x16ca28ac22d015d 0xf7c28a45398976 0x28d449c8a5b0a2b 0x19e433a89ad14be) (w 0x14e470980fb00a2 0x27f428f84e701ee 0x12f4360453d9932 0x2bd4563827b103a)) (q (w 0x147c389843f1fbe 0x29944c3454389ce 0x23bc1ea89ad0b0f 0x42452f8a350a06) (w 0x3f545ab81ef0ade 0x3dc21f853d0262 0x27f428f8c9909ce 0x4a29ec5430a3a))) (q (q (w 0x1c2c08f454389b6 0x12ec084850109b6 0x27f428f84e70a3a 0xd0475945bf8a7a) (w 0x17261ef87988683 0x16fc0288663023d 0x422028c53d0a3a 0x2b1c23d84bd09b6)) (q (w 0x147c389843f0cfa 0x139c4fe8c991882 0x17745d485428a7b 0x292a2a1c71308f6) (w 0x13242a145bf8192 0x139c620843f00a2 0x14f44fe851f1932 0xa640ae863880a3)))) (q (q (q (w 0xfec20489df12b2 0x16a449c822b0ede 0x292c51a81f70f52 0x26b452d88ef06a6) (w 0x11ec331811f1222 0x137c28184db09ba 0x12ec0f781090a02 0x14f4028856d026e)) (q (w 0x147462084e701ee 0x326438787130a3e 0x302028c9fd087e 0x40bc2cc8e430fd2) (w 0x21a403f8d2d087e 0x3de028885313fa 0x14e20aec6631c11 0x155c23b81fb0ac2))) (q (q (w 0x1fc0b6845906e2 0x1fc0ae811f03df 0x214c4fe886901ee 0x10fc02884a31a5a) (w 0x13263c287ea86e3 0x3f6429c856115ea 0x1fc0ae867d19ee 0x27f443480f703de)) (q (w 0x1442518d2d10a6 0x170456b44e7887e 0x297c4ac85c90432 0x12c10cca351272) (w 0x3ec0c882090fd6 0x31e4264420983ee 0x3042b085670412 0x136c031805f03f6))))) (q (q (q (q (w 0x5742b78dbf0972 0x21a407b81ef00fe 0x10fc251885313fa 0x34b425d84ef06e2) (w 0x145452f420980a2 0x296c51a81fb09b7 0x261229ec9ad1272 0x26a154c2a905d2)) (q (w 0x1f64451834107a6 0x17042f8887f10f2 0x19a04dc22b14a6 0x26c4ac8ec30552) (w 0x140c26e84e111de 0x26b429e849b099e 0x28d452d8a4b1272 0x82423d86490cf2))) (q (q (w 0x3ec25c80a509de 0x1fc0ae856f1b7e 0x3dc0f7837103ee 0x34b442989fd10d2) (w 0x139c21f80510946 0x19e422a853c80cf 0x139c033847f08ee 0x21a403f80f706e2)) (q (w 0x128c21f84b913fa 0x34b46df80fb10a6 0x1fc214406780a2 0x1af204dc47f08ea) (w 0x280c216847b012a 0x12e44fe8c990852 0x19d40288853087e 0x98402540f780ce)))) (q (q (q (w 0x128c39687330322 0x159c2b0815d1b7e 0x140425d80190b26 0x32644fe88530136) (w 0x11ec22c80511a5a 0x10fc033867500fe 0x64413082188097 0x171a0c8c1f701f6)) (q (w 0x66c127821107f6 0x297c49c8a350322 0x1164031805f0096 0x11ec2b085670b26) (w 0x3dc03f801902ba 0x15bc6df84a30972 0x144c69684bb09de 0x19d404d85010a2e))) (q (q (w 0x10fc4fe805110a6 0x47a025c0671932 0x1fc0ae847b08b2 0x10fc02580670cea) (w 0x16cc04a866c8097 0x10a424f842d08f6 0x26c25d85130096 0x34b442980670cea)) (q (w 0x27f402884b90946 0x3e5a025c43f1932 0x1462d98f7b0d56 0x24ac5148b4b120d) (w 0x1be437f876680cf 0x89c1ef862680ff 0x245452f893913be 0x1b9c13182c918f2)))))) (q (q (q (q (q (w 0x1fe034804b00fe 0x26e29580ab144d 0x26c03f8dcd1469 0x182c08f85130cea) (w 0x1bec07685570e32 0x36fc0188141012e 0x147c2b085930aca 0x144c28b850100a2)) (q (w 0x10fc23d84750976 0x35b203fc6750096 0x147c2b28dbf04b6 0x3e2439785b30137) (w 0x24c2055cc0508c6 0x1c6c48640ed8e36 0x12c0c8cb4b01ef 0x380c7d780508337))) (q (q (w 0x7be4808675087e 0x115c076819b1aa6 0x34dc08f40ed8bd2 0x1c7407680670d56) (w 0x19e03f804b087e 0x1fa076c59b1391 0x2ae03380ed0156 0x10fc3f385b5023d)) (q (w 0x2ac2cc871d205e 0xc41288dbe8157 0xa22076c43f011a 0x1c6c516419b858e) (w 0x2ac0c484570413 0x24e2033c07f00ce 0x1cb448a8a5f001e 0x11fc31986950dfe)))) (q (q (q (w 0x12c21f8031007a 0x32646f88b290cea 0x98c4cb400f9652 0x7bc2b085b30ad6) (w 0x297c49c8a350312 0x7bc0078dcd122a 0x3e033804b0312 0x2ae248872f08c5)) (q (w 0x1c1446486951c81 0xa2463782c71816 0x11b407684e50602 0x19d421f8ef708c6) (w 0x2454007807f0ade 0x297c13189390096 0x26c02841ef80ce 0x19d40f78453202e))) (q (q (w 0x3c033807f0156 0xc040cd87048137 0x207401e84e51dee 0x27cc35584071f46) (w 0x19d421f809b1f5e 0x3c0338a2700fe 0x1c2434a8a6c807b 0x301427282250ef6)) (q (w 0x3bdc2318a5f08da 0xf47c48c470c66 0x12c21f89151272 0x3c033807f0cea) (w 0x1aac3be8700807b 0x11b42728df9180a 0xf40028ef708c6 0x19d421f807f001e))))) (q (q (q (q (w 0xbac46f85b2801f 0x27cc40887130102 0x343cb87771b7e 0x19d4025843f001e) (w 0x14847c18140801f 0x3c29f85470e26 0x3e33a804b087e 0xbac0408e070031)) (q (w 0x1c4c28f85dd0856 0x326429f89351c32 0xf60078675087e 0x177421585011e55) (w 0x10fc64c85210212 0x14044dd40678cea 0x2154501407f8032 0xb0457686450137))) (q (q (w 0x1be437f80970592 0x11d45be862b0a2e 0x4a4214842d08f6 0x12c64c80671b7e) (w 0xf42d3859500fe 0x19e21f8675001e 0x165403380ed0325 0x19d421f800f007a)) (q (w 0x1fc34e8498801f 0x36fc13a87130212 0x19d464c813d16ae 0xf621f800f0e72) (w 0x11d429f851300a1 0x10a424984990856 0x3c39c86751932 0x3ee201ec03d087e)))) (q (q (q (w 0x149a028c07f0a16 0xf2033c69d0e26 0x3c033843f00a2 0x37b4654403d8cea) (w 0x326433a8067093e 0x3c29f85610e72 0x14601e851f087e 0x18ca03fc71b13ad)) (q (w 0x1cb439986ff071e 0x19c24f8fb900a2 0x147c6df87391932 0x10fc33a800f007a) (w 0x148428f8108801f 0x1463918a2c807b 0x25c2033c71d13a1 0x1c8451340979f12))) (q (q (w 0xa646768a4a8157 0x1b6c26c40ed851e 0xe43d941938ea6 0x28d449c8959205e) (w 0x3c11982250436 0x38720cdc04b122a 0x33c52f41298252 0x14fc07d88bb0b52)) (q (w 0x1c4c0948dbf12fe 0x66c0078a5b087e 0xca42c388ee819f 0x11cc33e846f135a) (w 0x28d452f8b8707aa 0x15bc2ce85a70b52 0x4a4067800f087e 0x33c4f38ca8819f)))))))) (q (q (q (q (q (q (w 0x5f471b844e819f 0x32c20f7c00f087e 0x13e462d8c1b07f6 0x26b4194835111de) (w 0x7bc324847308de 0x1c4c51a8b870f0a 0x15bc2ce85a90e2e 0x151c6df833916ae)) (q (w 0x10fc067813d0252 0x33e0cd800f14b6 0xf4c67f82dd1045 0x42c0c387cb105e) (w 0x33c49c80690336 0x3c52d804b122a 0xf1c0ab8bfe8253 0xd5445d87c713be))) (q (q (w 0x26b4411808d04fe 0x12c48a800f14b6 0x3bfa0f7c0690336 0x2b2c17180cb0386) (w 0x20b4417879b0f62 0x70e27c83511056 0x7140e08f991dfd 0x1ec406541c189f2)) (q (w 0x61c00387c9038e 0x13e40e182dd0382 0x160c2ba40cb86a2 0xab41d6874c8383) (w 0x61c79c81c08387 0x20bc3cd8acb19e6 0x70c1e38cff1056 0x21c03e8a0301c2)))) (q (q (q (w 0x14ac0f780cb11de 0x1a40cd8a531402 0x12c48a80cf1272 0x32e094800f14b6) (w 0x11442038b4b14bd 0x3a451382ef0aae 0x245421f88bb0e72 0x279c06789390096)) (q (w 0x32c5138b290062 0x372c20384da81c3 0x296c21f873901d2 0x279c0678939001e) (w 0x289c59480fb0a3a 0x34e2070c0e10196 0xc4070886906d2 0x32c5138b2913ce))) (q (q (w 0x33c0258915001e 0xa6421a817e8197 0xd4c4ef80e182ae 0x1f4525864911de) (w 0x22ec434824b00b6 0x326407d80310282 0x12c48a8a5b087e 0xe406780690336)) (q (w 0x624513800f205e 0x12c01a80cb146a 0xd60658a35001e 0x1e6441483551779) (w 0x2454085800f14b6 0x30cc52f83df0096 0x1ce406789390a42 0x32c51a843f006a))))) (q (q (q (q (w 0x3a4057882281d3 0x42c007819b14b6 0x297c1ef804b122a 0x33c49c85211866) (w 0x28d421f80350e72 0x4ac43440358196 0x32e0078b290bce 0x166c80b84550085)) (q (w 0x3c817803908ee 0x2cea021c035087e 0xfec20189590482 0xa64039863911de) (w 0xd444ef80e102ae 0x3ec4d6806300be 0x192433e8a4b0856 0x92c6968e13008a))) (q (q (w 0x1ce4513805b08ee 0x40bc0c480390086 0x3c52d843f1932 0xd40cd804b122a) (w 0x277c4f38c4c808b 0x17e331897080b7 0x36ac31581fb0ce5 0x1c84525860b0cc6)) (q (w 0x18e007805b087e 0x34f40a2839b12b1 0x277c17782990aae 0x11640ae89391496) (w 0x289c59480cb027a 0x245421f835100c6 0x28d401a819b0096 0x16c0078a5b008a)))) (q (q (q (w 0xd8426386ce808b 0x1144d6867d02fa 0xd4007843f00b6 0x4fc4458a02808b) (w 0xc1c1cb87c70016 0x2e26386c11c6e 0x4fc02dcfcd1405 0x1d5420383970f8e)) (q (w 0x3f7c38a800b019f 0x10fc33e827f02fa 0x24e2005c035001e 0x38dc1cb813d12e6) (w 0x296c21f80cf14be 0xd40258915001e 0x1a5400589ad0ade 0x1ce402d400b898e))) (q (q (w 0xa1c14286c1080e 0xd4007843f0016 0xe145be400b898e 0x2ca4055405b8e2a) (w 0x18cc305838f1496 0x10fc02d800b0c56 0x1542005c05f008a 0x32c22c813d06d2)) (q (w 0x2c5138b290a3a 0x12c48a8043146a 0x1141c780968017 0x10e00589e7144e) (w 0x11600589e701ad 0x11e475684df0079 0x198c3b0845b1cde 0x1484007843f1932)))))) (q (q (w 0x10c72c8545008a 0x2e0058035087e 0xc2c35a869509fd 0x1a5422384fe8087) (w 0x10c44348b210c62 0x10c01e845509c6 0x34b470987130a42 0x19f423b800b0336)) (q (w 0x28d4817803908fe 0xf621f8035001e 0x166c49c80bf14bd 0x19f44d6803d0b3a) (w 0x28d4817803908fe 0x24540078a5b087e 0x2c01a819b0096 0x7b))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2040039),(3,34155733486817281222803473),(4,127008022667411),(5,1117018615964434484),(7,16175112405),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,4503096072946298853675777553211444),(18,1261025489527685125),(22,7932829622255714615428),(26,1117018615964573816),(28,131956496613585),(29,549694344842077496786124152884),(30,1117018615964434528),(32,15436791862),(36,2150158270771006118231380328521732),(37,15369674905),(40,126458870366263),(41,3925312291963820732886496538083328540830539796),(46,37783101282031962719256605),(48,15436283928),(49,1117018615964434519),(51,14362288182),(53,10330320810210796642311),(55,10330559504839539302405),(58,49183545333495303771220688615141146628),(60,9445858997602965242055),(63,15436030006),(66,4612194978516762591264),(71,1121528263711391901),(72,64987105338097116107686033),(76,75264487735110467010592888),(77,1117019161224069252),(78,1878056573507805204),(79,262466260059102798556430442500),(80,6493907013966452818001),(82,67),(86,1153054011261821104),(87,4169234405775810756628),(88,4462560964904438174258791158259764),(89,13429734148748914237484),(96,131956026753228),(97,131402243891334),(98,138554573168781),(100,16643981415),(101,1031442526463115316),(102,76473413563732299668422808),(104,8265109732205153271904),(106,7047444454062500708488),(113,14942245541958624911366),(114,3136225748696426610713),(115,76170591758968490734878868),(118,74962293178140825892495399),(119,1044958823239434373),(120,136901614182452),(121,37783101291044113199169589),(122,12013756469),(123,126454038732824),(124,968358592548855860),(126,1044962122311172231),(129,1607847193405104160),(132,981900731069595794),(138,122060220391571),(141,72544072572557129944342660),(142,1261038134314082312),(143,15436791929),(144,7563894739682481840262),(145,84122639949876),(147,86321663205428),(149,117107988783156),(151,86321931657268),(153,84122639835188),(154,1031445275242340485),(155,117108257234996),(156,86321663090740),(158,117108525670452),(159,117107988668468),(165,170158797699022537960076779590949470969881),(170,1878069770600488980),(172,4169419077550594138141),(173,1966243),(175,562996686222499865),(177,8523395679379461947524),(178,1139547609822363810),(180,69289741610123846512237058394652581940),(186,176480005562397),(187,16107044967),(188,954848893111279751),(193,842263300809064500),(194,1153060608331669711),(196,15101255893),(197,8560329701575210754183),(198,10920981455022487576612),(199,8194885793540530644027615652159513),(200,69518843001056065634082845),(201,42041724011790268927789950927698673716),(205,1117018615964434465),(208,12987070831176964505625),(209,2150128559605231334346751075393563),(211,139104395993295),(215,10330613560679451492371),(216,66499000721092221556990084),(217,9224362949183750496415),(218,1153060607929073883),(219,995397782834741403),(220,116010960257179),(221,77380107928421827247038610),(223,1878069770868662313),(228,9335137987015602331700),(230,9445858997602965242062),(232,67102393467518591308046478),(233,123709488275606),(235,544992733543399456),(237,118211392823449),(238,1139542661952815261),(243,9335133491666540486862),(244,8782592877547060166862236746457108),(245,279255616047022100),(250,16711860310),(251,14362280022),(254,9335065932723656384674),(255,67405731857672160349945996),(257,72543851180072261376835636),(259,1445685719506083865),(260,126458870571104),(262,626464763342024317485643481222),(266,140752589611168),(272,12987016787981905420305),(276,1441220607818833937),(294,1153060609606656188),(297,1017926779175133331),(298,139104396042430),(299,16712081637),(300,9335137994715539193908),(302,70126220901799928511389849),(303,1376296),(307,1139534415213011106),(310,8855477605105967595673),(312,1153045214095073440),(313,136904767930422),(314,120410818715796),(315,49187358565167906820731697376048496644),(316,95119098552372),(318,1878069770868924493),(319,125905424130100),(321,9298244508218461790415),(322,125905692565556),(323,125905155432500),(324,774711505958502453),(325,1026915284316102788),(326,127007485845649),(328,2150098843603716459575852614696964),(329,51343966918199925836484718848123510809),(330,118210788843673),(331,140753462059223),(334,10847144912193109417990),(339,95668787273862),(341,126455716831366),(343,127008492937429),(344,9335174029560946065580),(345,15571148963),(346,139104932700348),(348,586817734834412952495115804692),(349,127008492937423),(350,2292174759332302144223770981957652),(353,1015895),(354,1153058409912475867),(357,968391031161692295),(358,7933059332778235560071),(359,122113314206249756458745885),(363,116556286443604),(365,37783396429933295190646809),(367,32038858770779428822024222),(371,111225344855152483302187025),(374,2990397),(376,102266259734690),(378,11807303344999421444116),(381,14020966716625668907040),(385,633901773564607956040912707746),(386,1153060607257886927),(388,959381633353588869),(391,117111746961561),(392,3579051200253008257044),(393,846777896961876020),(395,89464680084040120937947153),(396,86441664311034065799340054),(397,4464580457792821952520),(399,435607954788799593031473819598297850175513),(400,101716101103669),(402,7637807818416556523665),(403,75868876875959185482023074),(408,113260906135695),(410,175925014814737),(417,11806353090425982754833),(420,8437762201608271202776146350776352),(421,1441220603255398417),(422,122113314206249756794478624),(429,72844311508854062303027252),(437,12550823988),(438,12013690932),(439,1085498367583903910),(441,136904298405940),(443,227799103071321209012989624332),(445,18777495616067495222806115129147572228),(449,139104395894989),(451,132506655137968),(452,98417364869172),(453,9187564039927376830671),(454,103916265185332),(456,846777896962129972),(457,846777896961998900),(458,828760198978109492),(459,846774597487591476),(460,846777896022474804),(462,1878069770600489013),(463,101716168220724),(464,1139543211977195725),(465,136901614051380),(467,9445858998153123594415),(468,136351858360373),(469,136351858229301),(473,3209972179399069605907),(475,5030428807029197617490431284813844),(477,1085494519158644788),(480,13429788191944442740780),(481,140752388055195),(487,4169419057209629024288),(491,1441176622521909277),(494,1071983719068778662),(497,5030612053289390184435375859105912),(498,139100906020916),(499,1139514621251829917),(500,851275997957562420),(501,139100905906228),(502,139100905775156),(503,9445818451458530754719),(504,8781690632659889864870),(505,3732404118460760474107254697328692),(506,37783101264017566625923104),(507,139104194666711),(508,16107880560),(515,9335169515514951745656),(516,105014904504479),(522,1753174),(525,139103321694260),(528,37782068079683264107937804),(529,32040223973969267557703684),(530,139104395952316),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(536,74961518342852483327508600),(537,67103315818233075869073553),(539,1459221259950268420),(544,14430150863),(548,828757449729155124),(549,132506252443863),(558,8412152194057900466201),(559,4169419053360532922393),(562,990909030103982132),(565,62870636662092569238446220),(568,66498779315106999467942022),(576,1071984270166999255),(577,1819512527466668073),(578,9150670546281929171064),(579,16980582641),(580,9335137992516583047316),(581,1441220604194979871),(582,69823768085953089964859545),(583,15053020595190753755202),(586,9445872513898733871156),(587,732891937652761055009616109585),(590,307042076661112988414421516332),(592,1013431976714281105),(596,1585320401457225760),(597,14362288214),(598,124809469681862),(599,136904768167988),(600,1711436583985127484),(602,846777894210412596),(603,4464580457792821968916),(604,959382182505422900),(607,555403963680349886941672969790262272868396),(610,1121519460839899232),(612,76171477301772567384408283),(614,136353804386328),(617,828760199582089268),(618,2150158271677700482952799449350159),(620,1139514621251829812),(628,1022420481855488052),(634,229256563433492),(638,871611341558262914637088686096),(642,1022418281489924148),(643,544758000333796956032067608629),(644,968361341596360756),(648,72845344589573134576918664),(650,37783101263996123733008404),(653,139104395567156),(659,117112082309172),(660,120410953269398),(666,3394583752918306299933),(667,2292159901028925901828540640501785),(668,9298167940976811319452),(669,1139542110049198132),(677,990910129816969268),(678,29319919505397767626555414),(679,633901772900421572850433499272),(686,1711436585126060123),(687,132506251944089),(689,72845455256526777952116878),(692,122406174453910658544091140),(693,132506520756388),(699,122416283436329225825755142),(700,13023815693936053395461),(705,12987016787980898795549),(707,4612122918172804587537),(709,132506655146199),(728,1135030266232471708),(731,4464580493531446640672),(735,16644882552),(738,1013431426018943109),(739,68725986803741),(740,1878069767647240212),(742,9224385467181551575197),(743,140754199715892),(747,381133865048022566926482073413704879431705),(753,136904768757944),(755,118211795263540),(758,990910129816936500),(763,66498779337645338905329716),(764,6789122479187865673780),(765,68913383840948738905677849),(769,7859209280796557885492),(772,103915594154037),(774,15436906723),(778,5829855721168379822101),(780,12987070831176628543513),(782,9445872498502819627060),(783,16980582505),(784,127008962281605),(785,107598382910851808959635501),(788,5608373201693143646261),(795,981902929958592674),(796,2287643989510319243286),(797,4612194975766842515488),(798,8892330547110898663476),(805,5608481308422950846488),(811,3136216737647471829014),(815,6420241645857945133108),(816,846777895552704564),(818,55617007907890002828402740),(819,5497733288886905765916),(823,1139511871331786804),(831,1387155418434150425),(836,37480722248663321169739820),(837,279808000370424893023302664236),(838,136903559659575),(839,5192910948732926490505913306120244),(840,1441214007326769193),(841,4612172460519766794271),(844,186931204554819),(845,307041168527758110209454997532),(846,1044961022799028276),(847,309519165997544756919495245870),(848,1085494518689226902),(849,9298240004069145632901),(851,132506654916774),(852,1648378493358686254),(855,860291444220592181),(860,118211795476630),(863,131957302001805),(865,1135037413527748780),(870,14429708423),(873,7563885733583007129735),(881,1080995317645164718),(884,1044962122311327951),(885,563012082002665504),(893,5756068781163868618805),(894,9150305720623023947829),(919,132506655170765),(922,13577366650333441073193),(924,117111142899764),(925,77380587539282836839481501),(930,127008023158934),(932,16980386011),(959,959348643239198744),(963,1657456611449176112),(964,154487558414356),(965,1441205211233648665),(966,517249969057418876661654349337364661649452),(967,3579060201952221798408),(968,1751958533056086060),(969,1823994134176776196),(970,1080950232232017972),(972,229252201357332),(973,3449113),(974,1711436583582441549),(975,139103322169534),(976,139104060407996),(977,69217939977452939333476404),(980,9335083949869669654580),(981,132506655170775),(982,127008962699303),(983,33852911673054519103692804),(987,136349643104280),(988,1035953266741813289),(989,1013430326977044532),(991,3252503),(992,212945636025492529259076435972),(995,959370085729984564),(997,3514649),(998,3547417),(999,1643868844672458756),(1000,3318043),(1001,3416349),(1002,3121473),(1003,3514653),(1005,3383583),(1006,3547423),(1007,1711436585126027349),(1008,3350821),(1009,138548733771828),(1010,3252519),(1018,950360687451996212),(1019,3547433),(1020,122060220711091),(1022,2213825479221123923988),(1024,1819512527466643500),(1025,1153052360920654022),(1026,14499618272979467206722),(1027,1130504672546816052),(1028,138546787024920),(1029,8855405530466277859380),(1034,14942340130748496445506),(1035,614081130122138649675026276472),(1036,112713230590085),(1038,1117025213370474616),(1040,80273342496889),(1041,1116968032187777040),(1048,3547457),(1049,7674737338108901113989),(1050,1013427027905290292),(1051,122060220457095),(1052,3252549),(1053,12986944721041146249247),(1054,1080985420899664029),(1055,21542936680),(1056,1445708812404367385),(1057,3318097),(1058,2287612455515962130452),(1059,14698602694),(1062,37783101313557160110850077),(1063,132506655146182),(1066,1035908187637710969),(1067,16712081640),(1068,10330424401798990340103),(1070,13023964332519596982357),(1071,414377898989232148),(1073,68725181423645),(1075,1134987379439861884),(1076,131951194325124),(1079,80273342496822),(1080,1396146123605008409),(1081,1153054010859184288),(1083,12544240884268098854917),(1085,15034138720),(1088,3416421),(1091,9335137986467725099094),(1098,1008886589873487968),(1099,13540387581146570522690),(1100,9298113844446847803421),(1104,24764162152),(1105,3481969),(1109,1387164214124421140),(1110,1585320401457291293),(1118,138548934582325),(1125,107598382910851808959569961),(1130,1387164214594281513),(1144,8855437072709656502429),(1147,123314344747336099095494722),(1148,1335417),(1150,1117015317564457080),(1165,594282856124500891624589729940),(1166,15436906596),(1168,1040449725516685447),(1171,1117012568181407864),(1172,954848891298914397),(1182,1387164214124249093),(1187,59153161093694333277679636634717765660),(1194,544992733677715488),(1198,139104396026044),(1199,7674566198024459092103),(1200,8892344075504718160017),(1201,1153053461439013079),(1202,1085491220154384544),(1206,37783101313557161385992224),(1207,382835108606115869),(1208,16644882519),(1216,132506654990502),(1220,111225344837124888237309997),(1221,1531292598890307652),(1222,1139534965237276850),(1225,462804790350093481308189430282135533568004),(1226,1441184868859109393),(1236,1441205211233591313),(1241,72541452842130601743122578),(1246,131956831363184),(1247,9445818456959310586071),(1248,132506654629974),(1250,126458199482470),(1252,123159664599136),(1253,76171182027723709994508341),(1261,14647097636781151133702),(1266,77380587588826834210037908),(1267,125908847091925),(1271,14698602646),(1272,139104932864184),(1277,1080989263015518262),(1279,1531292599292960835),(1281,1116972980930379896),(1283,1080990369707925609),(1288,983009019136208714960300400665),(1289,3300664114626740771555920539435111211285495812),(1297,11363649242107258052628),(1309,16711950520),(1315,1085494517749563588),(1319,138555176222816),(1323,127008492937366),(1324,1657456612388724777),(1328,1441184869798633501),(1329,1080990362527146038),(1330,176480005619772),(1331,176477790969876),(1332,2892057),(1337,563009333223923780),(1338,136351858229289),(1339,8302025743298779676831),(1341,122060220833942),(1342,1387155418501259289),(1344,3383607),(1345,1265545583842869270),(1346,3416445),(1348,4612172460519766851616),(1350,140753462083795),(1351,8301958157964865118341),(1353,9335174029560744943764),(1354,2292174757820739162940198124306436),(1355,118211594150041),(1363,139104932954332),(1366,262472003637517751443241058334),(1370,16980582632),(1375,111225640025578959729721392),(1376,999917325045055623),(1377,3416405),(1380,127008962699430),(1381,3514721),(1382,2892097),(1383,508960090515554321),(1392,140754468831420),(1393,122060220317831),(1395,139103322153148),(1396,8486529217774857560160),(1400,500954135271504611083693451522241779335200),(1403,131951059410985),(1404,262470492037476332793191841836),(1409,968383332164452484),(1410,120960709206164),(1412,175934679687200),(1413,5866771764703841648776),(1415,1387137825308483604),(1416,127557107761288),(1417,3416373),(1418,9445872508950931939516),(1419,9445872508949925167261),(1420,2213847997219260776468),(1421,2793781),(1422,3726656680787848798228),(1423,382843355278901268),(1425,435582200996410978102041023924233163759641),(1426,1031445275242373267),(1427,117111746961555),(1428,125908511531156),(1430,3514709),(1431,702614874425565238),(1433,1013431975707672733),(1434,1153060607593250925),(1435,7637672709877039988872),(1438,9335052421375286984858),(1440,13134545706772720951337),(1441,1139534415548571810),(1443,209460992057364),(1444,563000534983155732),(1445,563003283292266521),(1446,169882935853116),(1447,34155880916661280966967316),(1448,9150666055327424430270),(1450,1017935026518900883),(1451,117111746961556),(1452,86871619936289),(1453,176475643224084),(1454,968361341327933585),(1457,106389641527148872808505361),(1461,9187433413538822389784),(1462,1121498015665127448),(1466,3837107434709196111889),(1467,59847953106111429574983815),(1474,126458064961591),(1475,76171182117838041390874820),(1476,5192923331761425261497770068058322),(1478,3449129),(1482,229256563753020),(1487,11806479219254102499369),(1490,14020088499304699371552),(1491,1139531116677685405),(1492,1139538264443338957),(1493,9335097462319832735908),(1494,1139534964633067667),(1497,89464348029142593159110694),(1498,10920981453922841731110),(1499,136355548889175),(1501,118211795779732),(1502,1441220603456757785),(1503,3579091739246321958944),(1507,1387177410411536409),(1509,563003285439946777),(1510,10330559509787811454981),(1511,169333179719700),(1512,563000536660877337),(1513,1080989263283986486),(1514,279256165802835988),(1516,2029313002488157380616),(1517,9445818464106941382829),(1518,1878069769794920477),(1519,127556503273553),(1520,563000534983114784),(1521,132506655146191),(1526,12987016787982039588881),(1529,574473397570256365454703108116),(1530,6789122481387425898629),(1531,140751918473423),(1532,1787965337157812228),(1533,68725651185684),(1534,7047039075114281074713),(1536,8191196629828961018006),(1539,175933739221024),(1540,1387155418031357977),(1541,3547445),(1542,229254349103124),(1544,1783483730447679532),(1547,14610298737421724516418),(1549,279807698175895011507852148768),(1550,279807093712985204193264795680),(1551,207266331328604),(1553,141303955292272),(1555,2213857015963857444884),(1557,131406069620886),(1560,154485544845344),(1562,1753209),(1565,111225344855152483302244369),(1567,16913186940),(1568,950348592085876873),(1570,4169450606599229636625),(1572,995412629462950021),(1573,3394583733124747935764),(1576,10330415389651463372805),(1580,235299515310100),(1581,508960090381336593),(1584,562996686692261908),(1585,9445818464106941358256),(1586,702645110458204181),(1587,1040455223410835663),(1589,9445818456958840709280),(1591,11363757328497979400217),(1592,127008694296791),(1593,16644751480),(1594,995397782834733202),(1595,138553901154359),(1596,16711983288),(1597,1878069771674361916),(1601,828754151395762311),(1604,3579091739246187642912),(1606,9445818456958974943392),(1608,344407298506296692558429452282793032933533),(1610,828750302635262087),(1612,15369674915),(1619,123709756727446),(1620,2031830),(1621,123709488152726),(1622,1080989263015518249),(1623,122609975345182),(1626,1445724207446794300),(1628,8781650092015765151889),(1632,1085494518890553540),(1634,544992733677617184),(1635,138548934582326),(1636,1004420928631373854),(1637,1135033560404377661),(1638,9445732860525622345887),(1642,270245117921886240),(1645,16108011632),(1646,4612194980714644840480),(1647,1783483730783207455),(1650,123314603042287727034376258),(1651,13577880095875534782568),(1652,2150190453584585897409895756611588),(1655,14647012062339038109700),(1656,14430126287),(1658,12986944727639021322271),(1663,1441214007192395808),(1664,8302034749398522790045),(1666,7674638256169058181253),(1667,139104932954300),(1672,77380144799411770892746909),(1673,1085495066833854599),(1675,120960709206212),(1676,85839452097665674579779604),(1678,1117018059497611305),(1679,1531277205727518788),(1680,12986944727088862855199),(1682,10330559504839942021139),(1684,1080994217999442092),(1687,12987070831177568526368),(1688,86865646895151),(1689,9150589481488032718968),(1690,12987016787981905797152),(1693,968383331761438748),(1696,9150553421901131186296),(1697,12987070831176964505632),(1700,13134590746619634556964),(1702,16912449657),(1703,1878069771674361948),(1704,15385147569556373119061),(1705,138553901154425),(1708,1531276106215890964),(1709,76171551124778208997392574),(1710,29319587319862861882433561),(1712,29319919473846178935898120),(1713,70126220933327874010955926),(1714,277330608654923736974124138512),(1715,1134960438653132854),(1717,1878069770600489028),(1719,139104395968702),(1720,139104395911375),(1721,563012082606710825),(1722,1135029716073283614),(1724,8892375605650248040624),(1725,208915598762076),(1726,120960574963845),(1727,16980582584),(1731,208915598639163),(1733,127557309087877),(1735,2292179711696774801765023678332960),(1738,131956831289399),(1740,1261061223655587860),(1741,1441182120549810207),(1744,1153054010859307228),(1745,120960574529669),(1747,16712081592),(1749,127558852821199),(1750,1153058959735447774),(1751,1441220604396478496),(1752,118211795476633),(1754,1153054010859184318),(1756,1031438677165801605),(1757,169330495365149),(1760,15436030019),(1763,139104932823228),(1764,1607818055877165076),(1766,2040049),(1767,130857387729111),(1769,117112082899092),(1770,237502900961340),(1772,130856783405211),(1774,1153060607727730850),(1776,16712007905),(1783,1441205210763886623),(1784,8191322759755786788996),(1785,127008962322567),(1786,131957436235919),(1787,8191322758108935348359),(1789,9335137996365948010660),(1793,139102651064525),(1794,1139528917520195737),(1798,123709487833223),(1799,8855446084306689687696),(1803,1153045214430683344),(1805,19948751844240868136501252),(1807,127008962322565),(1808,1261023840260243476),(1809,1139534415481462938),(1810,1013430877135978650),(1812,1008926177124515936),(1818,86871083065377),(1819,1135039063399170237),(1822,648580475258544182),(1823,64383048216109430539526196),(1824,1711436585126035509),(1826,1819512527802261548),(1828,7464798320405253631385951831597073),(1829,8191322730618124664967),(1830,574473397570256378651057291349),(1834,119687567288493311217205314),(1835,12987070831177568526367),(1836,1031445275242807444),(1838,120960574496901),(1840,8560320698774472654984),(1843,1153060607592603709),(1844,12987016787981436035104),(1845,119860593524790),(1848,37783101313553311820128281),(1853,1035947774888738918),(1859,684593876228808725),(1860,1842030525804879918),(1862,3726512548007251353632),(1863,999920077985456290),(1865,27808503967441503322841108),(1866,1072087508048020365558646218760),(1868,59243416400319521383055493),(1869,1819512527668027438),(1871,48664909452135469047595036),(1872,1531279404347588613),(1874,6420241645857945133211),(1875,2150158270771006118244577152696351),(1878,8560320698774472671368),(1880,169331569106989),(1883,9150287705672744869909),(1884,136904567095465),(1885,5111761501465224958596606862622853),(1886,8264843990133075779605),(1887,1013422629388877957),(1890,8892375605650314879142),(1891,9150598491985956544632),(1893,137452846440607),(1894,9445872513899338244253),(1895,2031703),(1896,72846304058987637320040653),(1900,3023169),(1901,1884247),(1902,37782510914131023553019924),(1905,13577312604388730724400),(1906,1531270603892400133),(1908,1126021966526398639),(1909,139103724904655),(1910,11400574282943886073892),(1914,29319845686869884097708052),(1917,619042563678369192688057835670),(1919,12987016787981905371153),(1923,111225344864159682556985361),(1924,1441214009675595793),(1926,13577312604388730871825),(1930,140754468593854),(1932,17181909221),(1933,6862963503626974257287),(1934,9150287688079015387221),(1935,1116976830026424440),(1938,70126220951326327857029282),(1940,1153060608063275196),(1942,1008892084880678937),(1944,2072663),(1945,9445872508401847091374),(1948,10330568516987066195975),(1954,122113314206249756928679968),(1955,1139543211775852706),(1957,1139536613564719249),(1959,12544276920213017632788),(1960,1044949476048052359),(1961,111225344864159680141066285),(1965,8080529675635695755414),(1967,85772108308513),(1969,126454038192152),(1970,702608274738290709),(1971,9298194966416557285481),(1973,8486204919017993052181),(1974,136354877866039),(1975,1842034377115516977),(1976,1080956277666684982),(1979,10330613577174004998166),(1980,8412417925680926089244),(1983,9298240003512342618217),(1984,968389381894381703),(1986,14905446626656480796713),(1988,127008962683044),(1989,29318738738110273448755220),(1992,725165861937528848),(1993,132506655138011),(1999,75566055071188231870718099),(2000,9335119967121145446562),(2003,62870046294216368882516103),(2009,1139537714687090857),(2010,85766001049653),(2011,12819210398),(2013,1139534415548571808),(2014,1012719580079057849254460727304),(2015,14647012049144898576388),(2016,1139532216055480416),(2017,10201538584),(2021,544997681345667104),(2024,10330415394599735599109),(2025,1751958533391613983),(2029,8855473069064907989020),(2032,13134568226422339477509),(2034,11806425146920106450973),(2035,132505782591621),(2037,123709488251078),(2039,122060220833990),(2040,10330559516384881221654),(2043,106389051208812818512216095),(2044,563003283426500637),(2045,1008893187614048289),(2046,9298276022415904407605),(2047,139104865665144),(2051,1441220602986995729),(2053,8523125425466923597956),(2054,1085495067840979080),(2055,8052809885368284702762095066890244),(2057,10604191774),(2060,1139537164662710374),(2061,70126147137343278460076165),(2064,138555177050236),(2066,16912449639),(2067,16913318012),(2068,16711983329),(2069,557140121105158535093331165341),(2072,1002763471934474052088797610015),(2073,123709487784083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e4d6810b0a29 0x11623b88470a71 0x14e2021c04314bd 0x115c23f83e30992) (w 0x17a401a800f087e 0x52a02dc67d007a 0x16c022405f87ea 0x10fc021805f144e)) (q (w 0x2454500800f14b6 0xd40cd8a530096 0x297c01e85e90016 0x25c2021c1bd0ade) (w 0x10fc33e8b870c16 0x1e6c8074045801e 0x43c07f882b1caa 0xd440578cff1912))) (q (q (w 0x26b45008a5307ea 0x169c2208a27008a 0x24540218939107a 0x3c52d819b0096) (w 0x15bc0058a5f007a 0x10e0058a5f07aa 0x1e145a886df1999 0x16e42e089590812)) (q (w 0x11652f85e91512 0x7fc1e3829306f1 0x294c50084091ab6 0x16e48a8a5f0bd2) (w 0x1e3c2a6806d1529 0x256202fc1510b82 0x1c3c1d9805f00b6 0x4ec80d8e59135a)))) (q (q (q (w 0x24e459288690042 0x116c02285850ae6 0x3ab42658695089a 0x2e1c3158263061a) (w 0x326430586631f12 0x66c5298a01087e 0x297c0078a5b006a 0x10c4f38a270016)) (q (w 0x25c40258915007a 0xd602189e7144e 0xd44f38441080d 0xd40318a26806b) (w 0xf63bd8db4806b 0x17fa021c33d01b1 0x5ac21940458072 0x17e0f48dd480b7))) (q (q (w 0x14c425381110845 0xe9c1f340638a5e 0x25e28586b1162e 0x2ae31b86d71005) (w 0x201205fc0fb072d 0x1e9c2f986ef09ae 0x3f842b8807706f6 0x12dc18d8531008e)) (q (w 0x228c45788811586 0x22dc5658e69116a 0x46449e40778e52 0x35e17f8622819f) (w 0x36612285d112c9 0x1de40ea82c50089 0x3a4a047c099011e 0x3861618589021a))))) (q (q (q (q (w 0x17443ba87490089 0x3a62cf8b14808b 0x43649380051cf5 0x32a2087c72305ad) (w 0x1d6a094c7250d1a 0x4ee39b8f330c12 0x1d6a0a0c16d15c5 0x33fa0a5c7591a52)) (q (w 0x546489891707aa 0x22ba0aec16b18e5 0x359c4e7417d873a 0x24a444c893a82ff) (w 0x70659789ce8337 0x18d40028f1d05ad 0x71638f89ce8387 0x16ba0e3c4571fd5))) (q (q (w 0x97a0eac4910936 0x12f423b41e985b2 0x1c541c941ef8986 0x7fe13f825e83f7) (w 0x866091836d0729 0x8ae80589c110d1 0x59e0b3816d1405 0x274c4a2822111b5)) (q (w 0x88675c825e82db 0x1d5a120c71f13a5 0x1c8c4e9424b9712 0xf7c2c2874e84a3) (w 0x98616a825e84b7 0x8ae2a480090455 0x12b213fc139072d 0x318a149c58b08ae)))) (q (q (q (w 0xdba154c7691612 0x17943b342c18daa 0x83431b42c78e6e 0x83622c851d1c06) (w 0x78e0f189610f29 0x2d644a7821b1211 0x8b411189188593 0x3d7c796890885ab)) (q (w 0xb7671a8ffa85b3 0xb8e466823311c9 0xba611782351211 0xbae4ac821b1229) (w 0xbbe49c82251229 0x21ba074c78101d1 0x2ea46d58f2504a6 0x3dc43058fb31be6))) (q (q (w 0x259c3248a6313f6 0x93639b824c8603 0x1dc29680d70d35 0x273c5f685ef115a) (w 0x22dc70188811596 0x29422e8729115e 0x274c2a4874313b2 0xad44ef89d50f3e)) (q (w 0x22b44a34077878e 0x22bc45b88811596 0x23fc2f689cf0e52 0x27743a189d900ee) (w 0x131c34a879f13a6 0x277c35a89d513f6 0x1bc203bc3c7056a 0x16e43b786c51142)))))) (q (q (q (q (q (w 0x1a5435a89fb00ee 0x104439b83ff080a 0x277c1fd89dd081e 0xc0203bc3c7056a) (w 0x298c4fd8f711c3e 0x2be43628f5281af 0x17bc2dc85bd0ede 0x13c427b8acb1146)) (q (w 0x1ca42db88b7116a 0x1cdc4ec80a5056b 0x274c06b89dd0ade 0x1d744ef87750ee6) (w 0xf1c39b8d0715c2 0x176c2f080c08603 0x1bc4362876f060f 0x1dc39488b51146))) (q (q (w 0x103c06b80670e6e 0x1a541fd840313ba 0x2be4672883a80ef 0xc2e11183d11d12) (w 0x2b2c18580770601 0x1ca42bd8571116e 0x1014052840f056a 0x88c39b89d907fe)) (q (w 0x1e7c4e980d713ba 0x1de20183fb00ce 0xc062d585971cd5 0x280a194c77b1c2d) (w 0x109c4348dcd11f2 0xd066e688688673 0xb0c4e084870135 0x97a04dc86710d2)))) (q (q (q (w 0x15bc21243538d06 0x42600e810886c3 0x26a01cc5130071 0x1d040d9409b8036) (w 0xb163bc82c48367 0x1b4a171c2e905c5 0x124476842e98472 0xaee2f082ba86d3)) (q (w 0xb0a0e6c0050399 0x3c12c43719a5e 0x46e0ad811a84b3 0x356a1bcc21b1b35) (w 0x6c01d437b800a 0xe160028b508077 0x26200fc239003d 0x8e405840998e4e))) (q (q (w 0xc0e3b983028163 0x3e2a0c9c7550325 0x444772438f8466 0xeb61ef85348737) (w 0x97a1d2c3a504bd 0xd7412f43b38d02 0xd7e1af825e86bb 0x97a13cc27904bd)) (q (w 0x1a1412f43e38cf6 0x104633b825e87eb 0x97a212c67d04bd 0x19c412f44278cd6) (w 0xd8e1b1825e8867 0x97a1acc35904bd 0x24c12f435786ae 0x25604a825e8127))))) (q (q (q (q (w 0x97a044c08904bd 0x20412f407b80f6 0xa7e14f825e8103 0x97a150c2a104bd) (w 0x9ec12f42a38546 0xa06140825e84f7 0x97a046c08d04bd 0xe7c12f42bf857e)) (q (w 0x3c6078825e873f 0x97a168c2d104bd 0xab4153425f85a6 0xa2e156828a854f) (w 0xd92144c2ad0511 0xab41b342d3855a 0xc86156832086cb 0x2fa156c2ad0751))) (q (q (w 0x15cc67a40bf84c6 0x5f60be872886cf 0x18ac317830d0511 0xc361d287328513) (w 0xa9a1d2c09508f5 0xd04501432f865e 0xacc214863e8683 0xace21688690da2)) (q (w 0x215a1d4c8210681 0x109c15943b38766 0x330442a42b390d2 0xce61a0833910d2) (w 0x154a214c23303ad 0xf6c02f442d8e2e 0x294c49c8eb7086b 0x1b7c1c24447922a)))) (q (q (q (w 0x3b2c32f444d8816 0x113e09c8449100e 0x118e2008c311f79 0xdda236c4110e09) (w 0x29121bbc0270046 0xbc2239ca53000a 0x3fda1afc35f06b2 0x1494016447989e2)) (q (w 0x26447ff8a970d9a 0x2d6c1a6402d94be 0x22c0b58b0a869b 0xb47ff8939025a) (w 0x3aea016ca5f0afe 0x11f2096c2810886 0x135223fc09506a6 0x348442285f30632))) (q (q (w 0x13c475341f983f2 0x1f0c3ed85f303f2 0x6043e6887f1a42 0x16242234181843a) (w 0x11aa0fcc9391402 0x15406d431986ae 0x3fc1be405581be 0x179c39c889481b7)) (q (w 0x111e6248da286fb 0x4f45ab82751c51 0x211c2ca81b084eb 0x1e820d8c441088e) (w 0x14028446b83ba 0x73461587668923 0x274a0e6c5e502d6 0x94451644938922))))))) (q (q (q (q (q (q (w 0x12662498a3484a3 0x72a24dc4bb0ebd 0x19120d1c2170346 0x11da22dc45b0546) (w 0x380c21c853f0a72 0x110428e88471c52 0x115c3068b54893f 0x32c7e0836d01ce)) (q (w 0x11642fb8b030c06 0x14744bd8527093e 0x11a4068449f8882 0xb2a068c4410872) (w 0x3441be82cb88b2 0x89466e40d1893e 0x3c4399422587b6 0xd8c16e437d87ea))) (q (q (w 0x7a4155826085bb 0x6ac78d83408557 0x6a6105820f0352 0x28ca105c65b1765) (w 0x28b45748651001e 0x1c04181849a86c7 0x1b442ed8e290d62 0x61439b897b1b5a)) (q (w 0x136425d83a68607 0x1cdc358824d0eae 0x28b43348302849b 0xc0e51b89c90e36) (w 0xe9e2ed85971bb9 0x26e00880170135 0x11a61a986d108b5 0x164178827903d1)))) (q (q (q (w 0x3c7b34059853e 0x109c1508ec48937 0x3edc1dc814a893f 0x36e41d4414b881a) (w 0xee62928ac11882 0x4c00c801d0671 0x3774251c59f0b1e 0x26c0c2c185094f)) (q (w 0x52a256c5d10e86 0x2fdc19b87370772 0xfdc25184eb060a 0x7f465582010ba2) (w 0x1e7c3a1809b008a 0x7fc319409b842a 0xcac16941fd8822 0x35e45ed832685a7))) (q (q (w 0x16416843058da2 0x16342e5860480b3 0x6400983a8864f 0x5c1d44013803a) (w 0x4a00cc01b0022 0x9ec316401d8baa 0x2241d4427b8d6e 0xee67b7848e8657)) (q (w 0x23fa247c2f71311 0xcac0f444bd8466 0x19940c1835900b2 0xe7c10c8411025e) (w 0x1dcc181432b83fe 0x406449844c3946e 0x319429844c7949a 0x132e38b83968993))))) (q (q (q (q (w 0x30226ac71f00fd 0x15406e80a9016e 0x2de1ab82f080ab 0x136e123823b11a1) (w 0x4a1d0c3a10025 0x128c3af44dd8d62 0x137e3bd8d710d66 0x4c17883bf1c45)) (q (w 0x35c407484df0db2 0x1032074c79f07ee 0xa5c71286d90786 0x17443bd85230b22) (w 0x1cf429185cc877f 0x4400b83388787 0x25c00940118036 0x1cdc3b98d71074e))) (q (q (w 0x27bc09080c0802f 0x76c366816b0dfa 0x27bc009401b8032 0x20ea04bc1db02d6) (w 0xee420f412189e2 0x3d1420283ff0616 0x20c47348121102a 0x2b2c69080a51172)) (q (w 0x38f437a430b916e 0xb7c77d83450472 0x19fc7f882f5028a 0x79447f8e870466) (w 0xd54783433987f6 0x23fc5e589e0874f 0x386c19a8c10881b 0xe6c692814d1f7e)))) (q (q (q (w 0x44c17a867f014a 0x26e3ba809a89bf 0xc2a270c03914ed 0xc9400944e38446) (w 0x3a6211ec23d1eb6 0x109409643258886 0x13260e084c8825b 0x4c2ed861d1319)) (q (w 0x1dcc12c824d0c1a 0x37da0e4c1c91ae2 0xe6438b879508b2 0x1aec00944e58722) (w 0x3b8c3c686f689cf 0x1c7c4ee44eb8fbe 0x1644055801289ff 0x1dec6d080110b42))) (q (q (w 0x193450e40118ba2 0x6479889c504b2 0x5e426585588157 0xaaa0bcc45902e2) (w 0x30a032c26100ca 0xcc4320864308c2 0xcc63ba84ac8187 0x2541d284430455)) (q (w 0x2b2415184570866 0xacc1408620874b 0x4c1788523175a 0x182c2198ba904f6) (w 0x12b656482a10546 0x12b46a68bcb0481 0x182c6d583a51f86 0x2c4406044cb8866)))))) (q (q (q (q (q (w 0x25442382bb0a27 0x324228ac4570866 0x1c54794875d0eca 0xf9c39b86430c8a) (w 0x148628a8fc28a2f 0x12040f4861719cd 0x36c38982630a66 0x11c0a287c10ab2)) (q (w 0x32bc18d84b700d2 0x27542718233019e 0x10cc4ec89dd13a6 0x44c05284570a92) (w 0x22bc56188b91816 0x1c7c39488b51146 0x36c38f89fa81b7 0x1c9c26583ab0a42))) (q (q (w 0x30d426a80190a2a 0x14940c5842a81b7 0x115c0e38cab01de 0x10cc61a80ef98e2) (w 0x36e06d801909aa 0x4c63182dd0551 0x35c43b98297058e 0x70453342a98e6e)) (q (w 0x274c00b82a91eca 0x109c38f801913c2 0x70626a80db0da2 0x97411588471fcd) (w 0xdbc2348427012a 0x162c38984570da2 0x1c7c31489d28457 0x135406d822b0382)))) (q (q (q (w 0x143c00941c1986a 0x36b438683050dd2 0xaa67c9877b0ba2 0x36c21381c1186a) (w 0x3ba06dc01909aa 0x36ac25641c18866 0x10a163c4330c16 0x1bbc37880c309de)) (q (w 0x1e5434a86bf0162 0x1b7c0ee82a30f42 0x12046d586430d8a 0x24c1f684570866) (w 0x3f8454a4043858e 0x32bc34a85f31a4a 0x15c42ac87a10b72 0x14c40a280470ade))) (q (q (w 0x2944ec84b70636 0x22e43e689d30466 0x2b2c45788811586 0x11aa023c729116e) (w 0x186c32286950dba 0x7ec1cb8263057e 0x1c54389804701f6 0xfb416389d50086)) (q (w 0x228c72484c911b6 0x22d456188811596 0x35c39488af116e 0x6439b89d311fe) (w 0x115c21980db13ba 0x10e4f084d50a2a 0x18bc34a842f14e5 0x11e30581ff0c5a))))) (q (q (q (q (w 0x27ec5e98c1f0e51 0x1d0c4e9817f008e 0x36c26a80430866 0x93414b80128087) (w 0x10a023cd710ee6 0x199a061c4d50456 0x199a06bc3930626 0x35c15f83970272)) (q (w 0xfec16d892307d2 0x217469785b906f6 0xa84386871513aa 0x11a41b7858b0f56) (w 0x274c47f823302fe 0x1b4402389e10186 0x36c26a80190086 0x29c1ae80de8087))) (q (q (w 0xa8c15940c38472 0x10a06bcac90c42 0x94c15940438e3e 0x188424f8dab05e2) (w 0x182c1dd81ff0e5e 0x30d206dc469084e 0x1dd425340438086 0x1dd40c241fb8ba2)) (q (w 0x5c45bb41858ba2 0x1ee23082a300f6 0x6426a81c10085 0x702021c1c5186a) (w 0xd5c19d41c58032 0x1b7c150840b0172 0x33147c28954849b 0x1974185872884a7)))) (q (q (q (w 0x10c4de82b38446 0x8dc00d42db93b2 0x1c9c00dc9451246 0x22e46058dbb05b6) (w 0xb76021865d0e52 0x1e2c16f86c90671 0x32bc4918b0f0cfe 0x275c74388ff128a)) (q (w 0xb741a889d90e6e 0x1f3460588a31b76 0x1ca445c88b51062 0x26f416d80430cba) (w 0x794164831e85b7 0x47c16d820885bb 0x22bc1ce89e085b7 0x10c4ee865d0e52))) (q (q (w 0xb6e38f820905b6 0x254a182c1070a61 0x3ec201819702d6 0x40645268bcf173e) (w 0xab46dd8931048a 0x65e524872713ae 0x24345e38dbb098d 0x22e44188c0b032e)) (q (w 0x1c6c524865d0e52 0x47e08f82db0086 0x65e3ba827103cd 0x1c9c6dd82b30035) (w 0x197439488b91816 0x6e4e989d90086 0xa54009881902d9 0x115c42382bb0236)))))))) (q (q (q (q (q (q (q (w 0x1bc434a87a082db 0x7720f3c3850d8a 0x79e1c281e70dba 0x1d8c37883e71669) (w 0x6a138c6c50dbe 0xacc021401b8e3e 0xfec0f342b393b2 0x2464214878b078e)) (q (w 0x22d4451883111ea 0x1ca445c8c0b1b76 0x5147bb88fe83cf 0x30047d0875c85b7) (w 0xa3411c81dd0026 0x2e9c1f38e4911b6 0x22d445188b71596 0x248c22687370e52))) (q (q (w 0x36ec3e681e705b6 0x79e39488b91816 0x373c18e8bb512a1 0x19fc17a827105be) (w 0x185448c85ab0f16 0x176c00988f50592 0x640f385e10bca 0x228c3fb8831023e)) (q (w 0x36ec1a889d9116a 0x197439488b91816 0x6c20680430036 0x2c3c16e401b8566) (w 0x6c4e941e786a2 0x7743ae401b8e3e 0x6e00d84fe84e3 0x1e4c17a8cdf04a5)))) (q (q (q (w 0x1c44188c0b17f2 0xc6c45c8147029a 0x1c610e8729096e 0xab44918bf511b5) (w 0x20c467f89950426 0x1c9c39488631172 0x51e6a683d50cba 0x3be4ea866301dd)) (q (w 0x51e38f81470085 0x1c7c156848d1289 0x1c9c198811b028e 0x6c2e8811f0032) (w 0x399c37841478086 0x20c445183510d22 0xfec39488b9116a 0xfdc3cf84a30d8a))) (q (q (w 0x6c08f87751dd6 0x6e4f080430cba 0x22e46058a7d11fd 0x10c32e83d50e52) (w 0x13fc38f81470036 0x182c3318ba88037 0x6e00d8c34823f 0x88c7e580770839)) (q (w 0x197439488b91062 0x5ac52b407786a2 0x274c03b8945195e 0x1f8c26a871f0086) (w 0x1c7c69840778036 0x1b1437882ff0d36 0x10741fd83b10ede 0x20c41a882c919fe))))) (q (q (q (q (w 0x1ca445a88a31172 0xbb41f041478cba 0x1b1437882ff0782 0x10741fd83b10ede) (w 0x5361a88cff1cd2 0xfb427282630319 0xb6453a890d11fe 0x117403042538466)) (q (w 0x51c129814d0c1e 0x20c403b85490e4e 0x228c52c88b90fee 0x1ca445b8acb116a) (w 0x1cdc00d80430cba 0x185c0c68f6a828f 0xad468f8d5905be 0x1b8c18a8af90d12))) (q (q (w 0x1bc434a875d03aa 0xf2c1fd876f0d8a 0xf5c20e84d1078e 0x160c34c85b719fe) (w 0x6f42bf822d115a 0x20c41a88077028e 0x22bc56188b90fee 0x228c52c88b71596)) (q (w 0x10c32e8729116a 0x251a0a3c2090e6e 0x1bc422e890b0646 0x15bc3d086950d6a) (w 0x2b2c45788810bde 0x22d44518a59116e 0xd4420e83b1078e 0x1ca445c883119fe)))) (q (q (q (w 0x3b8c27d414d8cba 0xbf417f8851062e 0x253c16e8a11091e 0x1f341a889eb1212) (w 0x33fc45a88a30fee 0x1ca445c88310592 0x22b40a6418d8cba 0xc1c16484a5031a)) (q (w 0x6c0a385b90bca 0x22dc56580770a92 0x1ca445a88a314b2 0x347a0a3c0430cba) (w 0xbfc24e83c10f9e 0x53655f86f109e2 0x35d40eacd210bad 0x53436286c70eda))) (q (q (w 0x2f343078e6907f6 0x117411984290f16 0x245c5268a050f0a 0x228c52c8147146e) (w 0x20c43e68ac31596 0x22e445788b7116a 0x6c39383510e52 0x1dc021865d0a92)) (q (w 0x39a409081d4828f 0x21a45818df6829b 0xec420282b483ab 0x22e4418841d07f6) (w 0x1d415b42538e52 0x242c4798617020a 0x4c017811f08ba 0x2ab42ad8d1f1ab2)))))) (q (q (q (q (q (w 0x7742f7869904a6 0x1bc434a875d0ade 0xe1427886c50dba 0x10741e383fb15e2) (w 0x1dc2a48cff1cd2 0x1fdc4188351028e 0x29644578ac31172 0x2b2c45a88a31c92)) (q (w 0x10c32e8729116e 0x302017c7370036 0x112443482e9051a 0x11342848ba70cbe) (w 0xb2416c82e314ea 0x64393802f00eb 0x51c03b801b0086 0x1aa40528896805f))) (q (q (w 0x1e8434a86f10646 0x2964278856f0ae2 0x228c578841d0bde 0x22d41e388311596) (w 0x1ca47e588b9116e 0x129432e83510592 0xbc2dc85e5060e 0x51c31a80770086)) (q (w 0x3af4298402f8e6e 0x1a543ae856f03ba 0xe1436286dd0de2 0x228c4578ac30e6e) (w 0xfec67f83c7116a 0x22e44188351083a 0x632082c65d0e52 0x28bc2f28307094a)))) (q (q (q (w 0x63403a8104831b 0x1dc02180190e4e 0x3534017801b028e 0x3484202869e805f) (w 0xadc05f8d5880eb 0x1d455682df063a 0x1dac38887470e3e 0xf1c1fd85b909a2)) (q (w 0x33fc20e85ef0b6e 0xd442a486eb174a 0x2b2c45c87f71062 0x35ec56189ff116e) (w 0x1ca44578a851b0e 0x1e1403ac57d0cba 0x1d0c021801b0e4e 0x4044c94077805e))) (q (q (w 0x1c7c2be816c817f 0x197439488b71596 0x12f426a802f0086 0x32ba03bc71f00ee) (w 0x1d438f81018446 0x1dc3a187270f0a 0xbe01780430036 0x90203ac01903a9)) (q (w 0x61426a402f805e 0x3f9449140778fc6 0x1b746ec4105998e 0x78c0ec85c518ea) (w 0x51e051800d0ba2 0x1c3c39e8c670025 0x1b7c06a876e82db 0x20c051814707d2))))) (q (q (q (q (w 0x5b409990330ba2 0x1a5c07740d5951e 0x265424583d909d6 0x20c454288a3066a) (w 0x1ca445c88af116a 0x1dc4ec80a50cba 0x135400c804306a2 0x236c00d802f043e)) (q (w 0x79400d801901aa 0xbc2e884d50236 0x248c0ba810481ab 0x91406a40ef8e86) (w 0xbc021807701de 0x26ca06ac0190036 0x20c46d40ef825e 0x392c0ca900710d2))) (q (q (w 0x318445c80fb1062 0x3bc66389230e52 0x3544a2823f02d6 0x197400c80770e86) (w 0xbc81985d10086 0x337a03bc71f0036 0x284467f841d07b2 0xe5206ac3510436)) (q (w 0xea4018803314ea 0x1804260847700ae 0x32ac29280390026 0x71c63882bb0ff2) (w 0x10c39384d508ae 0x1dc01785d10036 0xce3ca87a28063 0x35202bc0771f85)))) (q (q (q (w 0x22e441887cd1b82 0xb7a06ac65d0e52 0xf6406a84db092e 0x84c67f841d079a) (w 0x1ca445c87f71062 0x106c57b89e10cba 0x278206ac9d9048e 0xd4420e83fb0f3e)) (q (w 0x1ca445c88310426 0x10c01780310cba 0x33fc38d8cca81df 0x197439488b91062) (w 0x6c06a80ef0e86 0xbc02b80310426 0x29d41c940d58086 0xf1c0a284b701f6))) (q (q (w 0x115c67f85570ff2 0x174400d872701aa 0x20c4018821300ee 0x197402b87291172) (w 0x6e38f8043005e 0xbe14380870649 0x46c423843d0181 0xc622b82bb04da)) (q (w 0x13fa02bc71700e9 0x1c7c38e89d10036 0x3a540368bf88037 0x1e2c0388cdf01fe) (w 0x1f341198fd11062 0x10a41e887291172 0x1c62c08d3480db 0x1de1fb8c2b03f5))))))) (q (q (q (q (q (q (w 0xa9a00dc01b139d 0x198c30580fd0dbe 0x30621d8dcf1592 0xde200dc71f0035) (w 0x6b400f40d586a2 0x22ac21b40ef8bbe 0x5844ed80030a66 0x2940f8804f0952)) (q (w 0x22e460588390f7e 0x22dc56588af1586 0x22ac2bd8436809f 0xc08383050a66) (w 0x22bc56188b91816 0x35bc1498a4c8007 0x1340f985b901fb 0xfec027879319d2))) (q (q (w 0x276405288b90fba 0x414e404d8586 0x1f944ec8801009a 0x28dc12a8a2c8003) (w 0x12a421b8532809b 0xadc2dc826906ea 0x6c00080fd0416 0x2b0c45c87f707f6)) (q (w 0x20e400181a5115e 0x22dc5658d2119be 0x88c0eb83d30e52 0x101440087d10086) (w 0x30fa000c9d907fe 0x9545214003910e 0x10c32d801b0f72 0x13c3d584d4809f)))) (q (q (q (w 0x1c6c02680030002 0x616183fb0036 0xf8207ecd6f0035 0x88c56581d7115a) (w 0x6c3948303116e 0x2ae0e480aa81ff 0x95407e85b901fe 0x6c00c88090ee6)) (q (w 0xfec7e9881b0002 0x75a000c3ff13b2 0x335207fc4c30446 0x3fc32a804d0446) (w 0x10c00d83d104ca 0x17bc1e38360809b 0x22dc1118acb03ae 0x6c3b987290606))) (q (q (w 0x95407e85b90156 0x64000804d1012 0x1b2000c3fb0036 0x10c00d84c3014a) (w 0xc3d5807e809b 0x6c0268655009e 0x13602182c313b2 0x274a036c95d13c1)) (q (w 0x107c1e3806d08ba 0x6c39488b91062 0x13410d80430586 0x9643d58a4c80db) (w 0x1b432a804f0006 0x10c00c8001009a 0x616183fb0036 0x27444f08caf1add))))) (q (q (q (q (w 0xb0c1fd801b0007 0x1eac4ea40018002 0x2f82027c07f009b 0x196c027406d87aa) (w 0x10c00d817d009f 0x2ae4e98c350002 0x2e9472b83672061 0x2a14565880113fe)) (q (w 0x22bc45b83d91586 0x3f6111872903ae 0x3f2026c04d13ad 0x6c1ff8405009e) (w 0x135207ec9d90086 0x6c47f816b0d42 0x9da07fccaf128a 0xb7c25f831d0fc2))) (q (q (w 0x183c1ec8ba509a2 0x8cc5e68d431a5e 0x1f344ec85fb0852 0x22dc56588b90fee) (w 0x2a146c38ac313fe 0x3fc2be8729115e 0x1524021801b0dca 0x13c00080ab01fa)) (q (w 0x274c03380430036 0x35ac059874e8003 0x16a027c57d150a 0x243447489310bca) (w 0x1c7c000405b92a6 0x1db4368807e8003 0x6c000877b0ba2 0x1c7c38e89d107f6)))) (q (q (q (w 0x107411180028003 0xea2001c01b0986 0x8f428880b50106 0x5ac1ad803b041e) (w 0x40425e88db128a 0x248c4e989a90446 0x84c00183d507b6 0x22e4418841d082e)) (q (w 0x6c02180190e52 0xe38f871d0002 0x33a203fc4091289 0x27545d9805b019e) (w 0x36b43af856f060a 0x1cdc3b9895d0d66 0x1fdc4ec801b0032 0xf1c4578ac31816))) (q (q (w 0x20c420b83c9014a 0x402187291172 0x88c03f89e10a36 0x643c589a9045a) (w 0x22e4418841d0036 0x32bc00080430e52 0x20c420e84c30446 0x400d87291172)) (q (w 0x12ec2b1405b8006 0xb8405885ad040a 0x251409780ef003e 0x12f408088db00fe) (w 0x248c4e989a90446 0x105c10983d507b6 0x1ca445c8831083a 0x1d0c00d80430032)))))) (q (q (q (q (q (w 0x1c7c001800100b6 0x404a001c71d0956 0x1dcc111801907de 0x1e2c40484ab0036) (w 0x105c1ec83d10986 0x1ca445c8831083a 0xbcc38e80010036 0x3a44f040038006)) (q (w 0xe8200fc417078e 0x17443bd81a7036a 0x6441f801e80b7 0x19c00180010036) (w 0x1dac39e8012803f 0x1fe2e8877b007a 0x4a041c3c3077d 0x344403f8083191a))) (q (q (w 0x107420b8213198e 0x6c3bd88b91062 0x7c39485d10e86 0x1c7c03380010006) (w 0x1954026801a8003 0x10c00080038cb6 0x4bc5ae400180ce 0x638f8000803f)) (q (w 0x13c2098ba509f9 0x20043c88843111a 0x136542857d1b0e 0x248c46d801f1289) (w 0x13f41168223097a 0xe7413e84831086 0x27642be804d1b0e 0x2a141a3833f069e)))) (q (q (q (w 0x1ca445b8acb115e 0x1360df8a2a803f 0x257402386d909b1 0x1e4c07181ae809f) (w 0x2b4009407f814a 0xcf43b98d71052e 0x278400d86d10002 0x20e38f806709aa)) (q (w 0x1b94021801f00cd 0x1c7c04180010036 0x19c02180030482 0xcf41c340038e3e) (w 0x135400d80030002 0x3fba000c71f139e 0x56c7018307041a 0x6e38d8d3a8007))) (q (q (w 0x2d2c4f3883d1fb5 0x4a00fcf7f140e 0x35c47a380438b26 0x640fd40838706) (w 0x2c0c59386368157 0x6422084470362 0x13541578000815b 0x2d2c7bc89308163)) (q (w 0x109c15440b3815a 0x64400d40b58032 0x2c8a00dc0ad1aa6 0xd9c1a880710242) (w 0x33e00c826680e3 0x4a071ce03122d 0x2c42f085db061e 0x68a074cfc30002))))) (q (q (q (q (w 0x101443a87d708f2 0xf542e3879918b2 0x148426a40fd8b0a 0x41628a84d481ff) (w 0x4c1a980952019 0x405885e10bb6 0x11d422b80f6828f 0x51c1a984390a16)) (q (w 0x176c009800101fe 0xea207fc0b10bc2 0x2484004826d0612 0x4c26a84390a3a) (w 0x405885e10bb6 0x56e22b8a46828f 0x10e40a3850b09aa 0x2c42f085db0026))) (q (q (w 0x16145ca41478002 0x3a40a888f31052 0x51c07183d51c06 0x17842ed801301fe) (w 0x3da071c0010162 0x4c21c850b02b6 0x405885e10bb6 0xb22071c14701c6)) (q (w 0x407182d5061e 0x176c00985e50ba2 0xb32071c0b10bc2 0x4f43bf8b030a72) (w 0x10e46e987390a7e 0x147407185e71c06 0x176c00985d10002 0x38e00c80b10bc2)))) (q (q (q (w 0x12dc0a2874509a9 0x17bc2b7854701f6 0x16e439488b71596 0x176c009843901c6) (w 0x3a600080b10bc2 0x12ec2a084710df5 0x11ec23a818b011a 0x10e428e84570e8a)) (q (w 0x2cc23a40f78032 0x7c285800f0936 0x10e4074864901ee 0x176c00980011c06) (w 0x38c0bd80b10bc2 0x1d1400d85548167 0x151c07d84b7028a 0x22dc56585ef0ade))) (q (q (w 0x5ec2dc851d0e52 0x4c21c8e0301c6 0x405885e10bb6 0x182c35182888037) (w 0x380c0718cad003e 0x17842ed80130872 0x7e32480010162 0x142c007815b0f71)) (q (w 0x2cc21c801b003e 0x17842ed80130002 0x1434166400f8162 0x169c0568b5708e2) (w 0x87448c88d10872 0x4c2f282270462 0x6e00c85e10bb6 0x14e458182cd0751))))))))) (q (q (q (q (q (q (q (q (w 0x374c29f8739027a 0x3c2f38e030872 0x428e80e30036 0x17842ed80130ba2) (w 0x3da007c0190162 0x41426a801b8866 0x2c42f085db0026 0x56c104401f8002)) (q (w 0x174400784390a16 0x2c42f085db0026 0x13d200fc01f0002 0x380c51b8b2901f6) (w 0x28dc39488af009a 0x176c00980011c06 0x2c42e8800f0bc2 0x28ac1b48a32809b))) (q (q (w 0x13432d865d06c6 0x176c00985d10002 0x7c00780b10bc2 0x7c13a80d0803f) (w 0x2c42e885e1001e 0x3b641d3400f8002 0x137c7f8401f9e12 0x20c43e68c0b1586)) (q (w 0x17cc6b0887f10ea 0x61a026c2330226 0x3efc561879b0736 0x3d141c788291056) (w 0x7ac40a8c170772 0xdfa058c1130466 0x20a47df8b1304de 0x2be4744841f0ffa)))) (q (q (q (w 0x13c46728c170772 0x3912059c2330226 0x1f34605807f05ea 0x1fc7a240e39062) (w 0x6a2074c8310f9a 0x6405180a70812 0x3de0028d948147 0x2ad207fc9dd14b6)) (q (w 0x51e4ef810587ea 0x2a44188c0701bd 0x23bc43f82390a1a 0x54656785f31046) (w 0x77c06f81ab016d 0x8e428680a90186 0x135c00f882311de 0x133c278892702a2))) (q (q (w 0x2b0c1cd401f8032 0xe3c231882919de 0x305c1dc8af91e8a 0x15ec2b888f7102a) (w 0x3941e8811303d6 0x2e9c00f40a98466 0x1362e1804c803f 0x2a4278801f12b2)) (q (w 0x8cc2b780e5078e 0xe6c677401f94a6 0x1f3456181871fe2 0x304437a88a9113e) (w 0x8cc08983d1081e 0x2c7a05bc3fd0802 0x1e4c0c38029004e 0x20340a481530f96))))) (q (q (q (q (w 0x2dc53e8657069a 0xd32013c2330226 0x3394014c8151d12 0x1dbc362802709e2) (w 0x100420189590bca 0x294c39b801f07f6 0x15c40898233020a 0x7e0a380a50af6)) (q (w 0x41448a85151ed9 0xc3200fc147003e 0x7c07f402787ea 0x5a00fc019002e) (w 0x2a0c6cc40178032 0x37e29283a8816f 0x51467785590042 0x145c14782a3016e))) (q (q (w 0x17945d3844d124e 0xf44608804d12b2 0x3940f584cf09e2 0x115c48a81130152) (w 0x15bc3918a4b0a2a 0x294c00f86490bd2 0x6400b8a5b1402 0xa447b404d93be)) (q (w 0x3352014c57b0ae2 0x18cc1aa83c704c6 0x1ad421d88ef0f42 0x39652d8a411e96) (w 0x54c5968ea10f25 0x195c1a6880d0292 0x33ba07fc11314fa 0x1f346058ff1127a)))) (q (q (q (w 0x3d3c37941478226 0x30440a388611152 0x39407f83d1081e 0xa426784f1124e) (w 0x24543b781130d8a 0x256401685e5174e 0x1d0c2b7840307fa 0x296c5008a530c92)) (q (w 0x1344ef83fb0e6e 0x1bca014c017003e 0x2a430984f10d96 0x228c48a8a411812) (w 0x20b428a82c71626 0x1c8c20e8a4b1052 0x2804529801f0802 0x5c52d8029068a))) (q (q (w 0x144a014c9df0032 0x5740488ba703b6 0x208c477891512b2 0xa411a82330446) (w 0x6400f8649002e 0x23f200fc01f0c3e 0xa600c8f470706 0x13600f8a170ade)) (q (w 0x13400f8003142d 0x1aac236401f820a 0x42c1e98c26809b 0x2a601480028123) (w 0x24841a040e5942e 0x39207fc51d024a 0x7c2b789390afe 0x642f2816481cb)))))) (q (q (q (q (q (w 0x5942ed84dc820b 0x49600c8d71154e 0x1aec35741478ade 0x371c3b883070276) (w 0x640028aa702ca 0x7c2b781470277 0x49409d401f81ca 0x10c45ab892681cb)) (q (w 0x14742428cf10362 0x285c2b781258032 0x297c2c289390afa 0x309c4ef413b803e) (w 0x249c5ab80fb0293 0x14741118cf10362 0x179447841518032 0x24e409d815112b2))) (q (q (w 0x15f42c283d5142e 0xc1a09dc01f14be 0x3a3c68b815b8872 0x5fa0aec0190ade) (w 0x1c8c4e741618e46 0x5742be82d702db 0x5d60028c7682bb 0x44c32b85690699)) (q (w 0x409a0bec65702a6 0x7c0ae8185800a 0x7e09d83b30276 0x25646a087450b7d) (w 0x285c49c8da302a2 0x37245a0413b87aa 0x3734183415184d6 0x5767478d170872)))) (q (q (q (w 0xc8463c418b8032 0x28546b98a0d031b 0x4ec0bd818b1b9a 0x15bc00f857d0b0a) (w 0x24c4098890c8317 0x242c098892e8323 0x111412b83068263 0x3ec0c881510262)) (q (w 0x3a3c68b8b05085e 0x4c600c800507aa 0x62c098816105ad 0x1d0c2be85850276) (w 0x2a2098c01f0ade 0x2a60988a5f0ade 0xf240c0814f13bd 0x25645208b4f07a2))) (q (q (w 0x294c47e85e5023e 0x296c08982331402 0x53c15e413b8b72 0x2d3c1e883c90302) (w 0x292c2bd813a8303 0x4c452f80a9142e 0x8cc0c0413b803e 0x3d44c641818226)) (q (w 0x1ba40098523167a 0x3d63058663023e 0x249c0ef86bb1d49 0x113411c828d0d7e) (w 0x256447787a1174e 0x2d3c0c08b75078e 0x17a407a8a4104d6 0x44c1198a0114a6))))) (q (q (q (q (w 0x15ec00c8a5b1496 0x2a450b857f1272 0x7c2b7813114be 0x3a6c3fe41818276) (w 0x2054058840503e2 0x62e08982330b86 0xf9c26b82b90f41 0x3d42268aad1482)) (q (w 0x296c5008a530a92 0x6040c5801912b2 0x280452985e90276 0x24e4089857b0ae2) (w 0x297c0548a170afe 0xd44525856f0262 0x3d209dc01f14b6 0x2b24199873b0ec6))) (q (q (w 0x296c09d8d1d1b9e 0x285c525857f1272 0x7c0988a5f0152 0x24e400b80190ade) (w 0x297c0548a170afe 0x24e209dc0c90262 0x2a450b857f002e 0x2902054c13114be)) (q (w 0xf4c2178151006a 0x292c52f8e051272 0x35f429f80fb01fe 0x15bc50b851d0a82) (w 0x4ec48a8131003e 0x23bc44f8f0c81ff 0x246c46582431102 0x296c32c860f0d2a)))) (q (q (q (w 0xd4474683c70f42 0x3d20a8c22314b6 0x3d6520811f11fa 0x256411b816b1365) (w 0x7c07d852d02a2 0x3d407f857f1272 0x297c09d89150012 0xd2208fc56f0262)) (q (w 0x88c1a888291bde 0x3d4529809d02a3 0x256204eca5b1496 0x15bc08f809d005a) (w 0x24540988a5f003e 0xb652580ff0276 0xb200bc01714bd 0x1fdc509402d8152))) (q (q (w 0x3a3444483d10792 0xb2054c3511682 0x1a2c15c402d8192 0xf1c1e883c90eba) (w 0xc1a07fc351169e 0x1cdc0b287711d9a 0x88c746411f8032 0x47c1e389531472)) (q (w 0xd445268dc7020a 0x24c42b780051492 0xc16b80050afe 0x140988a4d003e) (w 0x4c45268147005a 0x3522082c02d000a 0x2834111826b0206 0x47c34a8cc9078e))))))) (q (q (q (q (q (q (w 0x285455381651b8e 0x3ec58281038032 0x3ec5828a1901ca 0xb4098801f0ade) (w 0x57450c413b820a 0x47c12541478032 0x40c28e87370ee2 0x290a081c56f028e)) (q (w 0x345c1168b4f087e 0x297450c893b117a 0x40c07281030ade 0x4c400f856f0276) (w 0x582081c105005a 0x1b1c37a413b8a56 0x2a44ed85eb182e 0x227c5da87870536))) (q (q (w 0x2d0444488810fee 0x464083857b0ae2 0x194c1a880a50a5a 0x47c39189d48153) (w 0x4ec2b780a9028f 0x3940cd40a982ee 0x14ac2b780a901cb 0x59408080fe8153)) (q (w 0x1c8c81280a50e6e 0x2a42bd85710ade 0xffc05940ff8032 0x2c627880b1080a) (w 0x15bc07f81470275 0x9ac77683808167 0x47c34a83c7147e 0x2cc52e8aa71b8e)))) (q (q (q (w 0x14ac07280a90ade 0x4c400f856f0206 0xb46e68105005a 0xb63c189be803f) (w 0xb4009850f0651 0xe42ff402d8716 0x2a63bc82c50ba2 0x2a2059c01f0925)) (q (w 0xb62b780b3005a 0xb451a8189142d 0x8ec27040a9803e 0xb451a856f0786) (w 0x4402240b3803e 0xb42b7801f146a 0x297c1ea814881cb 0x2cc4ac82eb01ca))) (q (q (w 0xb448a80a90226 0x180465380388153 0x2ce12285d302d6 0x7c51a80d90151) (w 0x28d206cc02d0ade 0x396016801f0ba2 0x292c0ce808b0235 0x277c5e7872301f6)) (q (w 0x26544148b13055a 0x297c1ea84a111de 0x36405989591f76 0x28d4054824501ca) (w 0x22e2b7801f005a 0x277c39181c11495 0x7c0168a350116 0x36ec50b408b8032))))) (q (q (q (q (w 0x2ce28385408153 0x33c3cf8bfd142d 0x2cc0e940cf87a6 0x297c2c48a170a3a) (w 0x15bc48a82ef019e 0x22c49c801f146a 0x645a140b3805a 0x36bc65a8a4081b3)) (q (w 0x277c09a82170806 0x74c6d8816712b2 0x36452f8589142e 0xf4c059844b14b6) (w 0xb451a808b1272 0x283a00fc56f003e 0x532016ca4d0afa 0x2d1c12d408b9596))) (q (q (w 0x42c01a8a410d2e 0x5bc2ac40b387be 0x165400940d98a4a 0x169c00940e58b4e) (w 0x6409284410362 0x1f141bb8c5081ff 0x42c1e98c0d02fa 0x2cc0018a5e8203)) (q (w 0x294c00f8101142e 0x296c48a82331402 0x1c8c00d8a4a8167 0x6422081b10026) (w 0x15e40a980e28037 0x13e477f8ef510fe 0x38e089823318b6 0x13bc061831905e1)))) (q (q (q (w 0x35042fa80a31802 0x8e42f280210af2 0x54c07440a38032 0x2ab46ac8c4b10c2) (w 0x39a42f785f509e2 0x1fa074c1130466 0x1f347a28ff102a6 0x8cc074887f1062)) (q (w 0x30446778c4a81d3 0x5f41fe840107a2 0x15240f280a301d2 0x23bc08982331402) (w 0x7c5298a5b01c6 0x44c0718823076e 0x2cc49c801b142e 0x24541198a53003e))) (q (q (w 0x2c200dca3514b6 0x8cc73485f51a42 0x6e00d89de8147 0xa66b884070051) (w 0x297c2f785b90105 0x1f143e685c910fe 0x23f2041c019003e 0x5140348a7b201a)) (q (w 0x8cc0418e21030e 0x217c50b40838216 0x42c1e9801f0106 0x24e2058c3530107) (w 0x5a059c0b101fe 0x2cc50b80179796 0x245400d80b11272 0x35cc52f401b946a)))))) (q (q (q (q (q (w 0x296c01a80031482 0x117c29b40b18036 0xcdc1b240b387a6 0x2cdc10780dd014e) (w 0x18dc05d850309da 0x6411c89271a66 0x3d2c58e8a408177 0x3745d380ba81bb)) (q (w 0x3fc40c3814500d2 0x44c00388ef0f12 0x296c11980b31272 0x2f2c52f801b003e) (w 0x28d448a80b1142e 0x1f3460581e680d3 0x2564051887f1062 0x2c450b811300d2))) (q (q (w 0x2804529801f14b6 0x1a600d8a35122a 0x2d3463740a38052 0x9ac0518a5f07be) (w 0x7c49c80351482 0x1a2051c01b122a 0x288a051c0a301fe 0x19d452085311636)) (q (w 0x1a400d801f0106 0x28c50b8113146a 0x5c49c401b922a 0x1a40518a170036) (w 0x4b200bca35122a 0x64178401b811a 0x20e00c83e880d3 0x1222051c01909b1)))) (q (q (q (w 0x640b140b18032 0x2ee00c835a8167 0x37c206ec0190cbd 0x6420440e38032) (w 0x3fe00c8c4081d3 0x64a080c0192055 0x6458141038032 0x46e00c832a820b)) (q (w 0x16208fc01906bd 0x6422740598032 0x4b600c82c6824b 0x36a023c019008d) (w 0x6403b40db8032 0x3be00c80ee80ef 0x5a00cc019009d 0x24e448a82ef019e))) (q (q (w 0x6240e280cc809f 0x16e00b805b002e 0xed401584b3013d 0x1f5c20c81cb039e) (w 0x31641aa83451052 0x1bac4b783ad17ba 0x297c1e98a5314b6 0x1162d180448057)) (q (w 0x297a04fc42f01e5 0x44c00f805b17f6 0x245400b8189142e 0x285c0af891480b7) (w 0x297c49c80170312 0xaec763404f809e 0x174c47784a10b7e 0xf5405782eb045e))))) (q (q (q (q (w 0x62450b811314be 0x13c02d8915002e 0x13c00b804514b6 0x4600b804f0022) (w 0x1a5c53087d51c81 0xc6d88a5f12b2 0x296c00f80351482 0x84200bc01107a6)) (q (w 0x1dbc0e58df5033e 0xfec3eb816b0bca 0x2f5440689590e6e 0x45c6dd8c270056) (w 0x4400f8017142e 0x28d44ef83d3045a 0x145400840179272 0x12c58980a88057))) (q (q (w 0x56467f8a411052 0x5c01583d3045a 0x296c49c8011146a 0x4404d8ffc802f) (w 0x97200bc0170312 0x1a9c4238713103a 0xd63348457109e 0x4400b80458b7e)) (q (w 0x1404228847e802f 0x13e19783f08097 0x2ed2015c02b0b7d 0x20ac1e48291171a) (w 0xd446f788d51d62 0x54458989df00b7 0x27407a8119020e 0x18d45298a0103ba)))) (q (q (q (w 0x256451a802b14b6 0x249c1878a17052a 0x16fc15d8457108e 0x18ea00bc011002e) (w 0x88c00b8a5f07aa 0x7c51a829512b2 0x296c2df84570022 0x174401840178056)) (q (w 0x4400b8c710072 0x442df80350b7e 0x282c5e88a368023 0xcdc100814a802f) (w 0x65c3cf83f700ee 0x56c29f402b8e6e 0xc6056883d1fde 0x1de1fa8ab502e9))) (q (q (w 0x18cc2dc828101c5 0x390437686950be2 0x20a443a88c9083e 0x1dc5e787991816) (w 0x279c07d883d117a 0x110455a8b29087e 0xc204ec23307ea 0x24c2018c51d0882)) (q (w 0x42c5dd892f013e 0x27403b8b4901f6 0x2ad401888bd000a 0x27c485407787ea) (w 0x2fec07d8b291776 0x1403b890d122e 0x1ae203bc3f5156a 0x42c58c894f028a)))))))) (q (q (q (q (q (q (w 0x24b416c89090122 0x378401888bd00ee 0x2e1203bc3f5156a 0x2ad40028c771796) (w 0x378400b807707ea 0x3d8c03b83f5156a 0x5e008801f000a 0x17c203bc3f504e5)) (q (w 0xb7c07e81ed09ee 0x107c0e58345076a 0x316441488750fae 0x248c08585c70b92) (w 0xf544ec8031014a 0xc603b82330dd6 0x2f2c018816d141d 0x37844e98077000a))) (q (q (w 0x7c00b88ff07ea 0x440028cdb0022 0x2c1441e892e802f 0x35cc05780fb0216) (w 0x11040c28cdb07aa 0x2832018cd7f000a 0x272c8138d730bf6 0x15241908d7f0062)) (q (w 0xc60c68233000a 0x141908a3b04a1 0xc846bf40318062 0x6344858d73122e) (w 0x4400b80311226 0x3fc21d8e60802f 0x2a5c04b87130a4a 0xf545328dee8063)))) (q (q (q (w 0x275c526895306a2 0x88c03640779492 0xd44391894513c2 0x1dc433c803100ee) (w 0x5dc00280271e32 0x1dc4018849900ee 0x1478c86792052 0x7c0088017004e)) (q (w 0x41c08c805a803f 0x254c0a88b131156 0x283c0e684c513ae 0xc39b87710136) (w 0x292451c8d73149a 0xc60528005148a 0x88c1e7405b8e46 0xc047db8f1480db))) (q (q (w 0xf1c7da8dc70562 0x1dc40e6894500da 0x27546b989e10e6e 0x274a036c02700b6) (w 0x27546b98a4f0136 0x5dc013806d00b6 0x5c013801f0062 0x373400840178022)) (q (w 0x5e6548011802e 0x7da00fc23100d5 0x1476d40278e42 0x3b6c00881f68063) (w 0x4a008c017000a 0x2041d440178a06 0x227c61d405b811a 0x8601083a880d7))))) (q (q (q (q (w 0x30d2036c0b900d1 0x460088077801e 0x2742040c00f120d 0x3c50d4091801e) (w 0x10e2d28042812f 0x15200bc50d002d 0x5c68283a900fa 0x31ac193801280ab)) (q (w 0x92428c877b10e6 0x27638e80908137 0x27e00880f10441 0x116433c82cb08f5) (w 0x2a6008843f0196 0x2e00880770015 0x2a600581f50152 0x2a2056ce370c59))) (q (q (w 0x2e00580051db6 0xe7c054cfc31229 0x13bc18840af8022 0x48c02689050c96) (w 0x16416883a90a76 0xf9407d803f06b2 0x13a4282842f0146 0x2c3558dfb03fa)) (q (w 0xfe008841103fe 0x47c64181b3049d 0x98415580131a26 0x2542b5806503d2) (w 0x10440ff804b074a 0xaaa025c0110236 0x12a026c3a90112 0x17a4005811b0b62)))) (q (q (q (w 0x2bc01f80a90022 0x34c707403f882a 0x19441b847d1622 0x202c02681e904c2) (w 0x8641d28425012a 0x2bc2f4801103fe 0xfe0548415007e 0x12e1d481051f01)) (q (w 0x432026c7ab1ed9 0xaec0608457108e 0x277c02cc7231496 0xfe03b8a27007e) (w 0xfa032ca850961 0x13a4726403f9d9e 0x36c7b640898732 0x289a04ac01114b6))) (q (q (w 0x661618a5f0032 0x440058a170afa 0x22600880888153 0x2be05e81d10725) (w 0x3a41d48d410c7a 0x224142828701ba 0x25642dc800b142e 0x161a044c0110cc2)) (q (w 0x2f646398089078e 0x8cc2f780ed00e6 0x277c0bd8a750152 0x1e72039c03f00ee) (w 0x34844098d65150a 0x2260d0823310e2 0x2ec11c803b102d 0x1cc477808912b2)))))) (q (q (w 0x17bc27785b909a2 0x2a407682330342 0x2540058a1714a6 0x19d44ef80a5007e) (w 0x1ce008807714b6 0x1fc6c382fb031d 0x20c43e68a8510b2 0x8cc43f88750af2)) (w 0x2c50b80730113 0x296c04a80a914a6 0x6401f807713be 0x66008807714b6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1736825),(1,139104328802517),(2,2040039),(3,34155733486817281222803473),(4,127008022667411),(5,1876181),(7,1761401),(8,53),(9,14631420108),(11,14631444625),(12,1117018612206272609),(13,9298240002964197515304),(14,123710025187532),(15,10330613544186575724551),(16,9798991877),(18,1261025489527685125),(19,14362280039),(20,9335169526510202298488),(21,77380587588827933923090647),(22,9298194957618987671645),(23,8449315932274064138292),(24,2039895),(25,594280436796959989838715428916),(26,9150670555078156558456),(28,15101280465),(29,67101286662874168533590068),(30,132506252337342),(31,136354810568728),(32,15436791862),(33,139103053717710),(34,1117025213168689272),(35,1139543212849553460),(36,2150158270771006118231380328521732),(37,968389378874425476),(38,9150670553978644660279),(39,589329282357246507198218027049),(40,126458870366263),(41,3925312291963820732886496538083328540830539796),(42,72543592750015393731592337),(43,72543740499618814370136196),(44,9150616503080158945321),(45,9799016488),(46,37783101282031962719256605),(47,2535581006945266016903332001685524),(48,15436283928),(49,6896281738756436541406337120714777),(50,1878069770197835836),(51,14362288182),(52,12483674284),(53,125732454690528033398718481),(54,837764099362398351),(55,10330559504839539302405),(56,479170744280093760136798083879964793626649),(58,72543740499635856800366724),(59,121),(60,9445858997602965242055),(61,8523364123394603802664),(63,1002816060207582233216747094020),(64,83571004588056),(65,103915527053364),(66,4612194978516762591264),(68,7160000107138974307237975921336345),(69,583971066908357633179257087531747725533209),(70,9195003944),(71,616566683526024984234288152696),(72,8120877110),(73,9731907624),(75,123153423269974),(76,9187559537977351930004),(77,1085491219549855889),(78,991286),(79,16711983144),(80,6493907013966452818001),(81,139100905914420),(82,67),(85,139103322169550),(86,623994323909329235074046468260),(87,302202314804241868532085225895797049057332),(88,1139543211977121940),(89,1040453574142902404),(90,1085494518890553384),(91,29318738769638769375232020),(95,3791296842547965798876687812871258140286435332),(97,62870525909568882736169000),(98,138554573168781),(100,16643981415),(104,8265109736050221908020),(106,11806425144171327381529),(107,8523427204576987725864),(108,999917328065093779),(110,783720903834050612),(111,118211661054084),(112,391859900516638745),(114,121510330744989),(115,76170591758968490734878868),(116,12819202207),(119,8080390062947131596852),(120,136901613223976),(123,136905304703031),(124,968358592548855860),(128,68010268689594547740868765),(129,626470506219318860588716105780),(130,118210855846020),(132,119860929085644),(135,116556286296119),(138,122060220391571),(142,1261038134314082312),(144,12987016787981033013279),(146,62568700305553945506390068),(147,86321663205428),(148,1753143),(149,117107988783156),(150,1139537714687434792),(151,86321931657268),(153,84122639835188),(155,117108257234996),(156,86321663090740),(158,117108525670452),(159,117107988668468),(160,122060220342407),(170,1878069770600488980),(179,9150553418602596302968),(180,69289741610123846512237058394652581940),(188,36890438126039602803993132999839375412),(191,1135023660840230966),(193,842263300809064500),(196,15101255893),(208,12987070831176964505625),(219,995397782834741403),(220,116010960257179),(221,77380107928421827247038610),(225,8523350610944776216669),(226,127008694263848),(227,127008694264018),(238,1139542661952815261),(247,130305886830728),(251,14362280022),(252,74959156884873877102927957),(255,125905154768936),(257,72543851180072261376835636),(259,1445685719506083865),(266,140752589611168),(274,4612194980713369673753),(276,1441220607818833937),(277,1085494518218956840),(294,1040427731861512232),(303,8560081975006121230376),(310,8855477605105967595673),(312,76473782543655816842936477),(313,136904767930422),(316,95118829191208),(317,9335097462319832473640),(318,1878069770868924493),(319,6936777502618954014772),(321,9298244508218461790415),(322,125905692565556),(323,125905155432500),(325,1026915284114505769),(326,127007485845649),(329,132506655113431),(335,96218475716648),(336,127005338427432),(337,127004801294376),(339,95668719894569),(343,127008492937429),(349,15503909071),(351,101716034101288),(352,1085494518219137190),(353,1015895),(359,122113314206249756458745885),(361,797231701709414441),(363,116556286443604),(364,123155772538913),(366,3568500385237318224431173835748942943757787161),(367,32038858770779428822024222),(371,111225344855152483302187025),(372,923325345322639495),(375,1116978479696379937),(417,11806353090425982754833),(421,1441220603255398417),(427,97318524297256),(437,12550823988),(438,12013690932),(439,1085498367583903910),(440,12986944728738264948768),(441,136904298405940),(444,1441182120549802009),(446,16710533160),(452,98417364869172),(454,103916265185332),(456,846777896962129972),(457,846777896961998900),(459,846774597487591476),(460,846777896022474804),(465,136901614051380),(467,13577312605488242499601),(468,9798992004),(476,279806488733480985624857493553),(481,1013430327111311517),(494,1071983719068778662),(497,136904835899432),(498,139100906020916),(501,139100905906228),(502,139100905775156),(505,3732404118460760474107254697328692),(507,139104194666711),(508,16107880560),(528,37782068079683264107937804),(529,32040223973969267557703684),(530,15638241320),(534,122060220555414),(537,15638257704),(538,309519165886873293076939612180),(544,14430150863),(557,1071984270166253608),(558,8412152194057900466201),(562,990909030103982132),(564,132506654400552),(569,8053940326),(576,1071984270166999255),(578,9150670546281929171064),(579,16980582641),(584,136904230830135),(586,9445872513898733871156),(588,15033368672),(599,136904768167988),(602,846777894210412596),(604,959382182505422900),(614,136353804386328),(617,828760199582089268),(618,1884281),(626,4868328015240543219399930512908340),(627,1139541012484047021),(628,1022420481855488052),(644,968361341596360756),(650,1080990918591586344),(659,117112082309172),(660,120410953269398),(677,990910129816969268),(679,633901772900421572850433499272),(686,1711436585126060123),(687,132506251944089),(699,122416283436329225825755142),(700,13023815693936053395461),(709,132506655146199),(743,140754199715892),(753,136904768757944),(755,118211795263540),(758,990910129816936500),(764,6789122479187865673780),(774,15436906723),(780,12987070831176628543513),(796,2287643989510319243286),(816,846777895552704564),(823,1139511871331786804),(839,5192910948732926490505913306120244),(841,4612172460519766794271),(845,307041168527758110209454997532),(846,1044961022799028276),(865,1135037413527748780),(870,14429708423),(885,563012082002665504),(922,13577366650333441073193),(964,154487558414356),(970,1080950232232017972),(973,3449113),(977,69217939977452939333476404),(980,9335083949869669654580),(982,127008962699303),(983,33852911673054519103692804),(987,136349643104280),(989,1013430326977044532),(995,959370085729984564),(997,3514649),(998,3547417),(1001,3416349),(1009,138548733771828),(1018,950360687451996212),(1022,2213825479221123923988),(1024,1819512527466643500),(1028,138546787024920),(1029,8855405530466277859380),(1035,614081130122138649675026276472),(1036,112713230590085),(1041,1116968032187777040),(1048,3547457),(1049,7674737338108901113989),(1050,1013427027905290292),(1056,1445708812404367385),(1058,2287612455515962130452),(1059,14698602694),(1062,37783101313557160110850077),(1080,1396146123605008409),(1083,12544240884268098854917),(1085,15034138720),(1088,3416421),(1105,3481969),(1166,15436906596),(1199,7674566198024459092103),(1201,1153053461439013079),(1206,37783101313557161385992224),(1216,132506654990502),(1221,1531292598890307652),(1266,77380587588826834210037908),(1272,139104932864184),(1309,16711950520),(1323,127008492937366),(1332,2892057),(1338,136351858229289),(1344,3383607),(1346,3416445),(1350,140753462083795),(1353,9335174029560744943764),(1366,262472003637517751443241058334),(1377,3416405),(1381,3514721),(1382,2892097),(1395,139103322153148),(1433,1013431975707672733),(1450,1017935026518900883),(1457,106389641527148872808505361),(1461,9187433413538822389784),(1462,1121498015665127448),(1491,1139531116677685405),(1493,9335097462319832735908),(1499,136355548889175),(1502,1441220603456757785),(1503,3579091739246321958944),(1513,1080989263283986486),(1519,127556503273553),(1521,132506655146191),(1529,574473397570256365454703108116),(1544,1783483730447679532),(1549,279807698175895011507852148768),(1550,279807093712985204193264795680),(1553,141303955292272),(1570,4169450606599229636625),(1581,508960090381336593),(1586,702645110458204181),(1592,127008694296791),(1596,16711983288),(1597,1878069771674361916),(1604,3579091739246187642912),(1610,828750302635262087),(1620,2031830),(1628,8781650092015765151889),(1635,138548934582326),(1637,1135033560404377661),(1645,16108011632),(1646,4612194980714644840480),(1655,14647012062339038109700),(1663,1441214007192395808),(1664,8302034749398522790045),(1676,85839452097665674579779604),(1678,1117018059497611305),(1680,12986944727088862855199),(1682,10330559504839942021139),(1689,9150589481488032718968),(1696,9150553421901131186296),(1697,12987070831176964505632),(1700,13134590746619634556964),(1703,1878069771674361948),(1704,15385147569556373119061),(1710,29319587319862861882433561),(1713,70126220933327874010955926),(1717,1878069770600489028),(1727,16980582584),(1731,208915598639163),(1733,127557309087877),(1735,2292179711696774801765023678332960),(1740,1261061223655587860),(1747,16712081592),(1752,118211795476633),(1766,2040049),(1783,1441205210763886623),(1798,123709487833223),(1808,1261023840260243476),(1823,64383048216109430539526196),(1838,120960574496901),(1844,12987016787981436035104),(1848,37783101313553311820128281),(1871,48664909452135469047595036),(1878,8560320698774472671368),(1883,9150287705672744869909),(1885,5111761501465224958596606862622853),(1887,1013422629388877957),(1901,1884247),(1902,37782510914131023553019924),(1908,1126021966526398639),(1914,29319845686869884097708052),(1919,12987016787981905371153),(1924,1441214009675595793),(1932,17181909221),(1935,1116976830026424440),(1948,10330568516987066195975),(1960,1044949476048052359),(1969,126454038192152),(1973,8486204919017993052181),(1974,136354877866039),(1992,725165861937528848),(1999,75566055071188231870718099),(2003,62870046294216368882516103),(2011,12819210398),(2044,563003283426500637),(2064,138555177050236),(2068,16711983329),(2073,123709487784083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752224 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x285c070804d144d 0x6449c8a5b0016 0x6603b89df007e 0x1c54389827f00e9) (w 0x97a026c0110a12 0xcf41aa828f1046 0x53c2018845016e 0x3ba400940738466)) (q (w 0x1cdc5d380e901ba 0x4b47b640958022 0x15f41618a5f144e 0x252054c00b142e) (w 0x17940268bab04f6 0xb0c52f8a2707da 0x1562026c01103fe 0x2fcc386871300f2))) (q (q (w 0x1e2406b8d99028a 0x7fc37285e50a12 0x3b7203cc011084a 0x1e1403c8a2702ae) (w 0x1cc4ac804d0e86 0x1b940058a170bd2 0x2a4119842503fe 0xa7c12f40798022)) (q (w 0x23bc1d4806906ae 0x316c34e827b00b6 0xe5c201871506da 0x297c02683ed12b2) (w 0x7fc0c184250dca 0x16b40f0404d8022 0x10ec06289630376 0xdb4317862d01ae)))) (q (q (q (w 0x109400583970e2a 0x25600881ff0306 0x170c2de84231ad5 0x10645df80851052) (w 0x100c5138095078e 0x17a430789590e4a 0x285c3a186e514a6 0x2b41cb40858016)) (q (w 0x41438b87131d5a 0x1794284807500b6 0x4400d842503fe 0x1d0c3c280851952) (w 0x1e407d8111009a 0x2c50b85e90152 0x277c00c82330dca 0x1c6200dc077007e))) (q (q (w 0x136008869d01be 0x10b402687130aa5 0x179452f8737084a 0x2f7a026c2c3144e) (w 0x350477a808d0886 0x84202dc425028a 0xf940dc80e9017a 0x5e403a83eb0146)) (q (w 0x16c0268015001a 0xb0c52f8a270bca 0x15fc0bd8eb703fe 0x440058a171272) (w 0x15fc0398959086a 0x8cc00d89391d6e 0x5ec05281ff084a 0x294c0058a17007e))))) (q (q (q (q (w 0x64372807713be 0x34cc03a401b8022 0x44317869d0876 0x18e43d68a4a809b) (w 0x289c0a784030e46 0x37202dc3510466 0xa1438b80e9015e 0x17940b884e500ea)) (q (w 0xcc006805b12b2 0x289c1f68a750cde 0x1b944ef82c314be 0xfc0bd801b0032) (w 0x16a006c01100ee 0x1f2c045405b8e4a 0x16c4ef4073843a 0x1dc01f801b0032))) (q (q (w 0x374196868e80f3 0x8e4174895f014e 0x198427788ef102e 0x1e140d08eff0066) (w 0x294c2f4808914ea 0x6c00c86e513be 0x15f43a1803f02f6 0x25640058a17001a)) (q (w 0xce008807700f2 0x1c9427880651559 0x350c7348c891052 0x8cc1a8808919fe) (w 0x15f403c8033078e 0x2c50b80a5001a 0x6c00c89df14a6 0x282006c077007e)))) (q (q (q (w 0x1dbc05c8c1d065a 0x18c407480690d2a 0x12d401b86490f52 0xdac03a804d0886) (w 0x13a41c8871706da 0x297c39b86e50732 0x441618a270bca 0xe4c00a80568067)) (q (w 0x5600886e50f46 0x3ac1e2806d0421 0x350400a83890286 0xcc142828701d2) (w 0x297c39b89390afe 0x285c1618a270bca 0x346200ac0110016 0x20a40a282110fa6))) (q (q (w 0x33fc3fe80e90172 0x541e383eb0146 0x89c53a83510bca 0x16c4ac800711de) (w 0x3475b89390afe 0x277c00c801b02f6 0xb0c5138a5f007e 0x4403b800b142e)) (q (w 0x562bf8434800f 0x3adc0528a53000e 0x2c50b800d1272 0x1dc00c803f02f6) (w 0x1c33c84ae800f 0x1c00280610022 0x32542fc83a8801b 0x66008812f0486)))))) (q (q (q (q (q (w 0x277200dcdcd000d 0x6e00d800701ee 0xce393800b021d 0xa1c22180871d75) (w 0x142436683a90f2a 0xba01bc0110cf2 0x20bc06a402f8022 0x3dac00a403f80e6)) (q (w 0xfc4a980371262 0xb40448eff11d2 0x1c8c2398771149a 0x3c6463c80f10066) (w 0x1b9439380050016 0xea200ac01102f6 0x372016c07d010e 0x29c22a8cb9065a))) (q (q (w 0xb41748fa70026 0xb600882390076 0xb43ca802f0751 0x4411c803b00aa) (w 0x29400a8128805b 0x56006801b000e 0x9ca017c09f000d 0xce00380150cf2)) (q (w 0x107416e8d8705bd 0x1b2441887cd150a 0x68460d887f10ea 0x194c1a8817b0bd2) (w 0xee119857d0dd6 0x20bc0388a6905b9 0xd440bd85e900e6 0xfe119857d0dd6)))) (q (q (q (w 0x218407d87cd00a5 0x16ec016806301de 0x1b9430783710b72 0x4427884ef0afa) (w 0x3ce405f8530805b 0x21d42bc87cd1586 0xdc4e8802d10fe 0x1d0c11986e50c1e)) (q (w 0x236c27b84f10afa 0x144eb803b09f2 0xcc01f8945000e 0x2c4e789d9005e) (w 0x54052801b001a 0x3194663805e800f 0x1d0c2be80071246 0x6c0bd80a50066))) (q (q (w 0x2c00a89cf13b2 0x450b4007801a 0x560088392801b 0xe6200dc011072d) (w 0x4409e402d8022 0xce008812a805f 0xe3201bc0110265 0x4409f403b8022)) (q (w 0x136008836c807f 0x1192029c01107d9 0x4424a40558022 0x16e0088b6a80af) (w 0x20a02fc01116d9 0x4425c40618022 0x19600884d280c7 0x1a6a036c0110145))))) (q (q (q (q (w 0x4422e40718022 0x1d6008854a80e7 0x173a03cc01101f1 0x442f3407d8022) (w 0x21600885268107 0x372043c0110bd9 0x4425740898022 0x2360088e3e8117)) (q (w 0x1f8a04ac01107e5 0x443fa409f8022 0x28e00888088143 0x1f1a053c0111015) (w 0x4441a40a98022 0x2be0088168815b 0x49a05bc0110f75 0x441b940b98022))) (q (q (w 0x2f600883a28177 0x4da05fc011025d 0x4409c40c18022 0x32e0088102818b) (w 0x3c2066c0110405 0x4413c40cf8022 0x35e008837c81a7 0x34206dc0110249)) (q (w 0x4402340d18022 0x4600880ee808f 0x28b400280011469 0x37639180070016) (w 0x28d2062c0c50751 0x7147b640df812e 0x38600380df00ee 0x2c0708001144d)))) (q (q (q (w 0x1c248800b8e4a 0x2c1f180cf0bc6 0x33e10380d48017 0xf0c06d8b330025) (w 0x174408a83a90476 0x1dc02c40db9c1a 0x372005c1290016 0x277a005c00b2052)) (q (w 0x2c4e980912052 0x102003c549000e 0x1c03389df000a 0xc44ef40078016) (w 0xef414580a88017 0x21c03c81b705ca 0x2f8c0094031800e 0xcc01f83a88083))) (q (q (w 0xfe15082c08067 0x3d8a02cc0b90189 0xdc0cc407980e6 0xde08a810508de) (w 0x21e2c2808d11e5 0xa9c00d82e10515 0x102046cf510196 0x151c389851f0872)) (q (w 0x362c046404180aa 0x114c5f185010e2a 0x1c02080431302 0x284032828a8083) (w 0x1c72e85410e2e 0x15603389de8087 0x2472032c1670165 0xa452d4067800e))))))) (q (q (q (q (q (q (w 0x18d426a402983ee 0x39403a408d8192 0x39c0268b5480eb 0x24601983a90a82) (w 0x2861e683fd0831 0x2ab44c586110ab9 0x2a613e8a851586 0x2a2059c4010685)) (q (w 0x21fc2f781a109e6 0x15dc677801f0f9a 0x20042be8ac310ee 0x8cc05080b31822) (w 0x33bc00f40a98696 0x2a43e2806f00fe 0x28405988011822 0x1eba00fc2330696))) (q (q (w 0xbe4063802309a2 0x2ef40c386190bde 0x21040fc87c510ea 0x3adc17781550842) (w 0x24e42c483db02f6 0x30c0444023801a 0x1be0498017049a 0x292a049c00f1951)) (q (w 0x2454513808d0456 0x23428a8a4a8153 0x24c0548915144e 0x1d622080748153) (w 0x39a059c093144e 0x115c24288470066 0x2cc28e86d1008e 0x24c5258a27016a)))) (q (q (q (w 0xafc00d4033811a 0x18400ac059002a 0xfc234836f0e2a 0x23452586d10b16) (w 0xcc0118093144e 0x1b4406f804714be 0x289c0468a4b016a 0x5200dc0a90126)) (q (w 0x120422d86450e2a 0x14a200ac43308ae 0x3e7c00982a302e6 0x1a406986bb04be) (w 0xd144118071075e 0xde478482f7067a 0x6f40bd8a530832 0x115c52d80a90466))) (q (q (w 0x1d8c3ae86df0866 0x6c36e81dd00ae 0x297c02980150e6e 0x100c0468a4b144e) (w 0xce04989df12b2 0x34840908e690091 0x21c408e8d25004a 0x20bc540879b1596)) (q (w 0x53c01988271056 0x277c52980a512b2 0x296c119808d05ae 0x2a405980930036) (w 0x2245d384e6804b 0x1b7c0ee875d004a 0x1cdc02980150dba 0x289c0468a4b14be))))) (q (q (q (q (w 0x21d200ac01b0126 0xde2012ce6904fa 0xce11980a10772 0x170c0198d4f1051) (w 0x15f434b86930b7a 0x1a5c00f8c448067 0x164008401f8afa 0x7a008c06f00f6)) (q (w 0x444778eff159a 0x15f4012803312b2 0x290452980a5002a 0xb5c5138a4b13be) (w 0x6c52d8233011a 0x1c05480b30126 0x560e280de8023 0x289c0468a4b0022))) (q (q (w 0xa8c01040118126 0x5140a98d6300fe 0x1e242f280d91c42 0x21041678d5d12b2) (w 0xb5c06f8eb70afe 0x115c00181c50866 0x23452589df14a6 0x24e400d8a5b144e)) (q (w 0x5ec049801105de 0x6e0498a5f0152 0x25642f282af0045 0x6c00a89391ff2) (w 0x277c51380a90022 0x1c9404680931496 0x4606b809313be 0x35241e382630059)))) (q (q (q (w 0x5634b888118f6 0x3e2a4800f0051 0x6e06086690081 0x445128907143e) (w 0x1edc00d8a4a803f 0x1c8c00f871d176e 0x6e00880a3001e 0x308c243807d1225)) (q (w 0x6c02a401f8146 0x3e051801f001e 0x3450a805b1b4d 0x6c03a8ca88037) (w 0x20c3068090803f 0x289c01a851d090a 0x6c3a1871f14b6 0x20448a4021800e))) (q (q (w 0x3c00f87250042 0x2744ef400f8036 0xc4025400f801e 0x147403a80831b62) (w 0x373466d401f8022 0x3402007c00f000a 0x2dc0568039003a 0xb4c276401d848a)) (q (w 0x18c36184670e0e 0x1b5c1418a8d1f6e 0x1dec04d855f007a 0x2b400985d50072) (w 0x2c40038011016e 0x1dc05d8a5b0182 0x37342664021801e 0x3c01089130312)))))) (q (q (q (q (q (w 0x1c94039400f8036 0x1c008800f0037 0x4400380728043 0x373401089de8047) (w 0x3c011854907f2 0x3734519400f80ee 0x3e03b800f146a 0x3734010c1891951)) (q (w 0x6240944023801e 0x3e007802313ba 0x3c0068dcd1429 0x8e000810e801f) (w 0x3600680bb1209 0x242c479808700b9 0x7c06882d90146 0x147437280750006))) (q (q (w 0x25b2001c0070022 0x325400c8213198e 0x21417383a911b6 0x5438b804d113e) (w 0x28c2b78697012a 0x146bf804313ae 0x277c02f86590182 0x21ec09489d511fe)) (q (w 0x1dc00380110006 0x4400d8003801e 0x1451c4015800e 0x4468e86590ca6) (w 0x8c4e74019800e 0x1eda001c0030037 0x2794060803b13e2 0x1c051877515ce)))) (q (q (q (w 0x1dc0c48026803f 0xa344ac40238006 0x33fc114821711de 0x4c1ed8c7b1052) (w 0x7452089391496 0x4405b80bb015a 0x14486401d800e 0x7c011801d122a)) (q (w 0x1b9403b818903ee 0xc0068003001e 0x1c03980968007 0x36001871d0022) (w 0xc03980150015 0x12640038011001a 0xec573400b801a 0x8481089f11526))) (q (q (w 0x36005800f0dca 0x24aa00ac0210015 0x287404c8225005e 0x440c4817b0dca) (w 0x8944ea401d800e 0x7200fc0070022 0xc00a80051db6 0x6c007800d0016)) (q (w 0x1c03980de8007 0x14ac001400b8022 0x40228914801b 0x14c138400f801a) (w 0x20a200ac0a30e6e 0x441a88def1aa2 0xa94036401b8006 0x13043b1875d0c8e))))) (q (q (q (q (w 0x12c13687130a9e 0x206400b80650752 0x40048f1f03de 0xaec22b88470026) (w 0x13a00bc00d0e6e 0x1b142dc876f0282 0x5c47783a716c6 0x5439b89390386)) (q (w 0x4c0f7801b0146 0x228c56588471e3e 0x20bc22b80090576 0x1c8c6f78a4b105a) (w 0x289c48a89df1482 0x440008a5b06a2 0x3db2004c007001a 0x25642f2816b14ae))) (q (q (w 0x24544ef800f0012 0x260068001144e 0x193c52d80351495 0x2c48a80090032) (w 0x451a8a41144e 0x1c94003800d0022 0x26006800113be 0x42e882931ed9)) (q (w 0x1b74015400b801a 0x297c3ba83f70156 0x3400380090002 0xaec75f8108801f) (w 0x3db40e3845718e2 0x40cc0a08f1f0752 0x4e00680010ba2 0x71c22b86c507b9)))) (q (q (q (w 0xa644518a4b0e6a 0x354067882d051e 0x40058a5b1482 0x56003800d0022) (w 0x33401c81011065 0x383408a80db0476 0x24e400a89590786 0x4c48a8a751ce2)) (q (w 0x2c52d800f0d2e 0x242e88a4113be 0x3400880030002 0x33740084001800e) (w 0x60008ca88013 0x2e0b580370aad 0x2922007cdcd0001 0x1c8c4a980138036))) (q (q (w 0x140058d7f013e 0x14400080bd0116 0x2e0008005001e 0x90c057806b11b5) (w 0xd444268923017e 0x274c4ee8bd302fe 0x27c32480670016 0x22c05382131afe)) (q (w 0x3c00080bd000a 0x1c00680110006 0x363c4268e9e8017 0x84c4ab83510d2e) (w 0xe00180110afa 0x1400187230025 0x400280510002 0x13e47c889228007)))))))) (q (q (q (w 0x5fc1a88d8f109a 0xc4e989dd17a6 0x2c2dc85e500ce 0x192404f80a70426) (w 0x1405e808b1afe 0x34008800f0002 0x1403c4003800e 0x14400380110a92)) (q (w 0x1cc47f400b800a 0x36008800713a6 0xc006800b0001 0x332c00440038a92) (w 0x7c49140099492 0x24391805f13ba 0x23c10a821300ce 0x14007802b2042))) (q (w 0x17443bc80bb0e4e 0x1c00080031476 0x9a003c1290007 0x275c00080030e4e) (w 0x8005000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h32 h44 h58 h59 h64 h91 h100 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z756,Z4097,Z756,Z756⟩,(R u32 Z1558 32),(R Z2483 u108 108)⟩,⟨⟨(R u100 Z177 100),Z3776,(R u100 Z177 100),(R u100 Z177 100)⟩,Z925,(R u37 Z1873 37),Z2691⟩,⟨⟨Z463,Z3926,Z463,Z463⟩,(R u85 Z1103 85),(R u100 Z2043 100),Z2906⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4003,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),Z2343,Z3304⟩⟩,⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨Z786,Z4127,Z786,Z786⟩,Z1659,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z272 u5 5),Z3828,(R Z272 u5 5),(R Z272 u5 5)⟩,Z969,(R u101 Z1901 101),Z2770⟩,⟨⟨Z486,Z3944,Z486,Z486⟩,(R u21 Z1143 21),(R u121 Z2100 121),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z621,Z4024,Z621,Z621⟩,Z1435,Z2370,Z3340⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z812,Z4145,Z812,Z812⟩,(R u100 Z1753 100),(R Z2642 u123 123)⟩,⟨⟨(R Z349 u69 69),Z3875,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1018,(R u101 Z1936 101),Z2803⟩,⟨⟨Z506,Z3963,Z506,Z506⟩,Z1189,(R (R Z2166 u108 108) u122 122),(R u121 Z3150 121)⟩,⟨⟨Z688,Z4044,Z688,Z688⟩,(R u85 Z1490 85),Z2389,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 (R u65 Z875 65) 85),Z1811,Z2675⟩,⟨⟨Z406,Z3907,Z406,Z406⟩,(R u85 Z1060 85),(R u101 Z1988 101),(R u127 Z2852 127)⟩,⟨⟨Z536,Z3983,Z536,Z536⟩,Z1224,(R u101 Z2304 101),(R u127 Z3239 127)⟩,⟨⟨Z722,(R Z4063 u91 91),Z722,Z722⟩,Z1525,(R u127 Z2425 127),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z772,Z4114,Z772,Z772⟩,(R u127 Z1595 127),(R Z2487 u108 108)⟩,⟨⟨Z181,Z3783,Z181,Z181⟩,Z930,(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z470,Z3931,Z470,Z470⟩,(R u85 Z1107 85),(R u100 Z2048 100),Z2910⟩,⟨⟨Z593,Z4008,Z593,Z593⟩,Z1322,Z2348,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z791 32),Z4131,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u101 (R u65 Z1698 65) 101),Z2586⟩,⟨⟨Z288,Z3832,Z288,Z288⟩,(R Z984 u91 91),(R u37 Z1907 37),Z2778⟩,⟨⟨Z492,Z3950,Z492,Z492⟩,(R u85 Z1157 85),Z2112,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z645,Z4029,Z645,Z645⟩,(R (R Z1442 u91 91) u96 96),Z2374,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z821,Z4150,Z821,Z821⟩,Z1758,Z2647⟩,⟨⟨Z378,Z3879,Z378,Z378⟩,Z1029,(R u101 Z1940 101),Z2813⟩,⟨⟨Z515,Z3968,Z515,Z515⟩,Z1195,Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z693,Z4048,Z693,Z693⟩,(R u32 Z1501 32),Z2409,Z3436⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,Z897,(R u100 Z1848 100),(R u100 Z2679 100)⟩,⟨⟨(R u65 Z434 65),Z3911,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1066 85),(R u101 Z1998 101),Z2871⟩,⟨⟨Z543,Z3989,Z543,Z543⟩,(R Z1232 u96 96),(R u101 Z2317 101),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z736,Z4084,Z736,Z736⟩,Z1543,Z2435,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,Z4118,Z776,Z776⟩,(R u32 Z1609 32),Z2553⟩,⟨⟨(R u100 Z185 100),Z3816,(R u100 Z185 100),(R u100 Z185 100)⟩,Z941,(R u101 Z1889 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z474,Z3935,Z474,Z474⟩,(R u85 Z1112 85),Z2053,(R u121 Z2941 121)⟩,⟨⟨Z603,Z4012,Z603,Z603⟩,(R Z1336 u122 122),Z2359,Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z795,Z4136,Z795,Z795⟩,Z1729,(R Z2592 u122 122)⟩,⟨⟨Z309,Z3860,Z309,Z309⟩,Z1001,(R u37 Z1911 37),Z2793⟩,⟨⟨Z498,Z3954,Z498,Z498⟩,(R u85 Z1167 85),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z651,(R Z4034 u91 91),Z651,Z651⟩,(R u21 Z1449 21),Z2378,Z3395⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z828 u96 96),Z4155,(R Z828 u96 96),(R Z828 u96 96)⟩,(R u100 Z1796 100),Z2652⟩,⟨⟨Z394,Z3897,Z394,Z394⟩,Z1037,(R u37 Z1960 37),(R u127 Z2837 127)⟩,⟨⟨Z519,Z3973,Z519,Z519⟩,(R u32 Z1200 32),(R (R Z2217 u108 108) u123 123),Z3198⟩,⟨⟨Z698,(R Z4055 u91 91),Z698,Z698⟩,(R u32 Z1511 32),(R u127 Z2414 127),Z3447⟩⟩,⟨⟨⟨Z155,Z3757,Z155,Z155⟩,Z901,(R u100 Z1860 100),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z443 65),Z3916,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,(R Z2881 u64 64)⟩,⟨⟨Z556,Z3995,Z556,Z556⟩,(R Z1282 u91 91),Z2330,(R u127 Z3291 127)⟩,⟨⟨Z743,Z4088,Z743,Z743⟩,(R Z1547 u96 96),(R Z2459 u64 64),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z781,Z4122,Z781,Z781⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,Z945,(R u101 Z1894 101),Z2765⟩,⟨⟨Z479,Z3940,Z479,Z479⟩,(R u21 Z1131 21),Z2057,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z615 u108 108),(R Z4018 u91 91),(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1340 u122 122),Z2366,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z805,Z4141,Z805,Z805⟩,(R u100 Z1749 100),Z2630⟩,⟨⟨Z334,Z3864,Z334,Z334⟩,(R Z1013 u28 28),(R u101 Z1932 101),Z2798⟩,⟨⟨Z502,Z3958,Z502,Z502⟩,(R u85 Z1171 85),Z2148,(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),Z4040,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1475 85),Z2382,Z3415⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4159,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u100 Z1800 100),Z2660⟩,⟨⟨Z402,Z3901,Z402,Z402⟩,Z1041,Z1983,(R u127 Z2841 127)⟩,⟨⟨Z524,Z3978,Z524,Z524⟩,Z1215,(R Z2222 u123 123),(R Z3206 u122 122)⟩,⟨⟨Z718,(R Z4059 u91 91),Z718,Z718⟩,(R u32 Z1515 32),(R u127 Z2418 127),Z3458⟩⟩,⟨⟨⟨Z172,Z3761,Z172,Z172⟩,Z920,(R u100 Z1867 100),(R u100 Z2687 100)⟩,⟨⟨Z455,Z3921,Z455,Z455⟩,(R u21 Z1079 21),Z2031,Z2888⟩,⟨⟨(R Z563 u91 91),Z3999,(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2339,(R u127 Z3296 127)⟩,⟨⟨Z749,Z4092,Z749,Z749⟩,(R Z1552 u96 96),Z2469,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z761,Z4098,Z761,Z761⟩,(R u32 Z1559 32),(R Z2484 u108 108)⟩,⟨⟨Z178,Z3778,Z178,Z178⟩,Z926,(R u37 Z1874 37),(R u100 Z2692 100)⟩,⟨⟨Z465,Z3927,Z465,Z465⟩,(R u85 Z1104 85),(R u100 Z2044 100),Z2907⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4004,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1315,Z2344,Z3307⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z787 32),Z4128,(R u32 Z787 32),(R u32 Z787 32)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58)⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,Z972,(R u101 (R Z1904 u69 69) 101),Z2771⟩,⟨⟨Z488,(R Z3945 u91 91),Z488,Z488⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z622,Z4025,Z622,Z622⟩,Z1436,Z2371,Z3341⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨Z814,Z4146,Z814,Z814⟩,(R u100 Z1754 100),(R Z2644 u123 123)⟩,⟨⟨(R Z352 u69 69),Z3876,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1020,(R u101 Z1937 101),Z2804⟩,⟨⟨Z507,Z3964,Z507,Z507⟩,(R u32 Z1190 32),(R (R Z2167 u108 108) u122 122),Z3158⟩,⟨⟨Z689,Z4045,Z689,Z689⟩,(R u85 Z1493 85),Z2391,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,Z883,Z1817,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z408 1),Z3908,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1061 85),(R u101 Z1995 101),Z2855⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,Z1227,(R u101 Z2307 101),(R u127 Z3245 127)⟩,⟨⟨Z723,Z4081,Z723,Z723⟩,Z1532,Z2426,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z773,Z4115,Z773,Z773⟩,(R u127 Z1599 127),(R u121 Z2516 121)⟩,⟨⟨(R u100 Z182 100),Z3784,(R u100 Z182 100),(R u100 Z182 100)⟩,Z932,(R u37 Z1880 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z471,Z3932,Z471,Z471⟩,(R u85 Z1108 85),(R u100 Z2049 100),Z2911⟩,⟨⟨Z594,Z4009,Z594,Z594⟩,Z1325,Z2354,Z3319⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z792,Z4133,Z792,Z792⟩,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122)⟩,⟨⟨Z291,Z3854,Z291,Z291⟩,(R Z988 u91 91),(R u37 Z1908 37),Z2790⟩,⟨⟨Z495,Z3951,Z495,Z495⟩,(R u85 Z1158 85),Z2117,Z3096⟩,⟨⟨Z647,Z4030,Z647,Z647⟩,(R (R Z1443 u91 91) u96 96),Z2375,Z3375⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z824 u96 96),Z4151,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1763,Z2648⟩,⟨⟨Z379,Z3881,Z379,Z379⟩,Z1030,(R u101 Z1941 101),Z2816⟩,⟨⟨Z516,Z3970,Z516,Z516⟩,(R u32 Z1196 32),Z2188,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z694,(R Z4051 u91 91),Z694,Z694⟩,(R u32 Z1503 32),(R u127 Z2411 127),Z3437⟩⟩,⟨⟨⟨Z146,Z3752,Z146,Z146⟩,Z898,(R u100 Z1850 100),Z2680⟩,⟨⟨(R u65 Z437 65),Z3913,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z2872⟩,⟨⟨Z545,Z3990,Z545,Z545⟩,(R u121 Z1268 121),(R u101 Z2320 101),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z737,Z4085,Z737,Z737⟩,Z1544,Z2450,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z777,Z4119,Z777,Z777⟩,(R u32 Z1620 32),Z2554⟩,⟨⟨(R u100 Z186 100),Z3817,(R u100 Z186 100),(R u100 Z186 100)⟩,Z942,(R u101 Z1890 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z475,Z3936,Z475,Z475⟩,Z1128,(R u100 Z2054 100),(R u121 Z2942 121)⟩,⟨⟨Z605,Z4013,Z605,Z605⟩,(R Z1337 u122 122),Z2361,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z796 32),Z4137,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1732,(R Z2593 u122 122)⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,Z1008,(R u37 Z1912 37),Z2794⟩,⟨⟨Z499,Z3955,Z499,Z499⟩,(R u85 Z1168 85),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z660,Z4036,Z660,Z660⟩,(R u21 Z1455 21),Z2379,Z3397⟩⟩,⟨⟨⟨Z113,Z3692,Z113,Z113⟩,⟨(R Z829 u96 96),Z4156,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u100 Z1797 100),Z2654⟩,⟨⟨Z399,Z3898,Z399,Z399⟩,Z1038,(R u37 Z1961 37),Z2838⟩,⟨⟨Z520,Z3974,Z520,Z520⟩,Z1201,(R (R Z2219 u108 108) u123 123),Z3200⟩,⟨⟨Z700,(R Z4056 u91 91),Z700,Z700⟩,(R u32 Z1512 32),Z2415,Z3452⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,Z903,(R u100 Z1863 100),Z2684⟩,⟨⟨(R u65 Z446 65),Z3918,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1076,Z2020,(R Z2883 u64 64)⟩,⟨⟨(R Z559 u91 91),Z3996,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1288,Z2332,(R u127 Z3292 127)⟩,⟨⟨Z746,Z4089,Z746,Z746⟩,(R Z1548 u96 96),(R (R Z2460 u44 44) u64 64),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z783 32),Z4124,(R u32 Z783 32),(R u32 Z783 32)⟩,(R (R u32 Z1630 32) u64 64),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z261,Z3824,Z261,Z261⟩,Z946,(R u101 Z1895 101),Z2766⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,(R u21 Z1132 21),Z2061,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R Z616 u108 108),Z4020,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1358,Z2367,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z807,Z4142,Z807,Z807⟩,(R u100 Z1750 100),Z2636⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,(R Z1014 u28 28),(R u101 Z1933 101),Z2799⟩,⟨⟨Z503,Z3959,Z503,Z503⟩,Z1180,Z2150,(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),Z4041,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1478 85),Z2383,Z3417⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3710,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4162,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u100 Z1801 100),Z2662⟩,⟨⟨Z403,(R Z3902 u91 91),Z403,Z403⟩,(R u21 Z1045 21),(R u101 Z1985 101),Z2842⟩,⟨⟨Z529,Z3979,Z529,Z529⟩,Z1218,Z2276,(R Z3207 u122 122)⟩,⟨⟨Z719,(R Z4060 u91 91),Z719,Z719⟩,(R u32 Z1516 32),(R u127 Z2420 127),Z3460⟩⟩,⟨⟨⟨Z173,Z3762,Z173,Z173⟩,Z922,(R (R u100 Z1868 100) u108 108),Z2688⟩,⟨⟨Z459,Z3922,Z459,Z459⟩,(R u21 Z1080 21),(R Z2033 u36 36),Z2893⟩,⟨⟨Z565,Z4000,Z565,Z565⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2340,(R u127 Z3298 127)⟩,⟨⟨Z751,Z4094,Z751,Z751⟩,Z1553,Z2471,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z764,Z4099,Z764,Z764⟩,(R u32 Z1561 32),Z2485⟩,⟨⟨Z179,Z3780,Z179,Z179⟩,Z927,(R u37 Z1875 37),(R u100 Z2693 100)⟩,⟨⟨Z466,Z3929,Z466,Z466⟩,(R u85 Z1105 85),Z2045,Z2908⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4006,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1316,Z2345,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u32 Z789 32),Z4129,(R u32 Z789 32),(R u32 Z789 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2579⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,Z981,Z1905,Z2776⟩,⟨⟨Z489,Z3947,Z489,Z489⟩,Z1154,(R u121 Z2106 121),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z643 u5 5),Z4026,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1440,Z2372,Z3351⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z816,Z4148,Z816,Z816⟩,Z1755,(R Z2645 u123 123)⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,Z1023,(R u101 Z1938 101),Z2806⟩,⟨⟨Z512,(R Z3965 u91 91),Z512,Z512⟩,(R u32 Z1191 32),(R Z2168 u122 122),Z3178⟩,⟨⟨Z690,Z4046,Z690,Z690⟩,Z1496,(R Z2405 u63 63),Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R u65 Z130 65),(R u65 Z130 65)⟩,Z894,(R u100 Z1845 100),Z2677⟩,⟨⟨(R u1 Z411 1),Z3909,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1062 85),(R u101 Z1996 101),Z2859⟩,⟨⟨Z539,(R Z3985 u91 91),Z539,Z539⟩,(R Z1229 u96 96),(R u101 Z2310 101),(R u127 Z3246 127)⟩,⟨⟨Z724,Z4082,Z724,Z724⟩,Z1533,(R u127 Z2427 127),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z774,Z4116,Z774,Z774⟩,(R (R Z1600 u91 91) u96 96),Z2537⟩,⟨⟨(R u100 Z183 100),Z3810,(R u100 Z183 100),(R u100 Z183 100)⟩,Z933,(R u37 Z1882 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z472,Z3933,Z472,Z472⟩,(R u85 Z1109 85),(R u100 Z2050 100),(R u121 Z2939 121)⟩,⟨⟨Z597,Z4010,Z597,Z597⟩,Z1326,Z2356,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u32 Z793 32),Z4134,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122)⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,Z989,(R u37 Z1909 37),Z2791⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,(R u85 Z1159 85),Z2135,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z648,Z4031,Z648,Z648⟩,(R (R Z1445 u91 91) u96 96),Z2376,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z826 u96 96),Z4152,(R Z826 u96 96),(R Z826 u96 96)⟩,Z1765,Z2649⟩,⟨⟨Z383,Z3895,Z383,Z383⟩,Z1033,Z1957,(R Z2830 u63 63)⟩,⟨⟨Z517,Z3971,Z517,Z517⟩,(R u32 Z1197 32),(R (R Z2192 u41 41) u44 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z695,(R Z4052 u91 91),Z695,Z695⟩,(R u32 Z1504 32),Z2412,Z3439⟩⟩,⟨⟨⟨Z149,Z3755,Z149,Z149⟩,Z899,(R u100 Z1851 100),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z440 65),Z3914,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1069 85),Z2009,Z2875⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,(R u121 Z1271 121),Z2325,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨Z740,Z4086,Z740,Z740⟩,Z1545,(R (R Z2456 u44 44) u64 64),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z779,Z4120,Z779,Z779⟩,(R u32 (R Z1627 u28 28) 32),Z2557⟩,⟨⟨(R u100 Z187 100),Z3818,(R u100 Z187 100),(R u100 Z187 100)⟩,Z943,(R u101 Z1891 101),Z2753⟩,⟨⟨Z476,Z3937,Z476,Z476⟩,Z1129,(R u100 Z2055 100),(R u121 Z2943 121)⟩,⟨⟨(R Z613 u108 108),Z4014,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1338 u122 122),Z2362,Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z797 32),Z4138,(R u32 Z797 32),(R u32 Z797 32)⟩,(R Z1734 u36 36),Z2594⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,(R Z1010 u28 28),(R u37 Z1913 37),Z2796⟩,⟨⟨Z500,Z3956,Z500,Z500⟩,(R u85 Z1169 85),(R (R Z2142 u41 41) u58 58),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R Z665 u69 69),Z4037,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u21 Z1461 21),Z2380,Z3399⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z830,Z4157,Z830,Z830⟩,(R u100 Z1798 100),Z2656⟩,⟨⟨Z400,Z3899,Z400,Z400⟩,Z1039,(R u37 Z1962 37),Z2839⟩,⟨⟨Z521,Z3976,Z521,Z521⟩,(R u32 Z1202 32),(R (R Z2220 u108 108) u123 123),Z3204⟩,⟨⟨Z710,(R Z4057 u91 91),Z710,Z710⟩,(R u32 Z1513 32),(R u127 Z2416 127),Z3454⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3759,(R Z163 u36 36),(R Z163 u36 36)⟩,Z906,(R (R u100 Z1865 100) u108 108),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z449 65),Z3919,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1077 21),Z2021,(R Z2884 u64 64)⟩,⟨⟨(R Z561 u91 91),Z3997,(R Z561 u91 91),(R Z561 u91 91)⟩,Z1305,Z2333,(R u127 Z3293 127)⟩,⟨⟨Z747,Z4090,Z747,Z747⟩,(R Z1549 u96 96),(R (R Z2461 u44 44) u64 64),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z784,Z4125,Z784,Z784⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2564 u49 49)⟩,⟨⟨Z262,Z3825,Z262,Z262⟩,Z962,(R u101 Z1896 101),Z2767⟩,⟨⟨Z481,Z3942,Z481,Z481⟩,(R u21 Z1140 21),(R u121 Z2093 121),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R Z617 u108 108),Z4021,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1362 u25 25) u28 28),Z2368,Z3337⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z808,Z4143,Z808,Z808⟩,(R u100 Z1751 100),Z2639⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,(R Z1015 u28 28),(R u101 Z1934 101),Z2800⟩,⟨⟨Z504,Z3961,Z504,Z504⟩,Z1182,Z2161,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z671,Z4042,Z671,Z671⟩,(R u85 Z1481 85),Z2386,Z3424⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4163,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1808,Z2665⟩,⟨⟨Z404,Z3904,Z404,Z404⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R u127 Z2849 127)⟩,⟨⟨Z531,Z3981,Z531,Z531⟩,Z1220,(R u37 Z2278 37),(R Z3209 u122 122)⟩,⟨⟨Z720,(R Z4061 u91 91),Z720,Z720⟩,Z1518,Z2421,Z3467⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3763,(R u100 Z174 100),(R u100 Z174 100)⟩,Z923,(R (R u100 Z1869 100) u108 108),(R u100 Z2689 100)⟩,⟨⟨Z460,Z3923,Z460,Z460⟩,(R u21 Z1081 21),(R Z2034 u36 36),Z2894⟩,⟨⟨Z567,Z4001,Z567,Z567⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2341,Z3301⟩,⟨⟨Z753,Z4095,Z753,Z753⟩,(R u32 Z1554 32),Z2475,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3564,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z767,Z4100,Z767,Z767⟩,(R Z1579 u63 63),(R Z2486 u108 108)⟩,⟨⟨(R u100 Z180 100),Z3782,(R u100 Z180 100),(R u100 Z180 100)⟩,Z929,(R u37 Z1878 37),Z2695⟩,⟨⟨Z469,Z3930,Z469,Z469⟩,(R u85 Z1106 85),Z2046,Z2909⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4007,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1317,Z2346,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z790,Z4130,Z790,Z790⟩,(R u101 (R u65 Z1692 65) 101),Z2583⟩,⟨⟨Z287,Z3831,Z287,Z287⟩,(R Z983 u91 91),(R u37 Z1906 37),Z2777⟩,⟨⟨Z491,Z3948,Z491,Z491⟩,(R u85 Z1156 85),(R u121 Z2109 121),Z3052⟩,⟨⟨(R Z644 u5 5),Z4027,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1441 u91 91) u96 96),Z2373,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3668,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z818,Z4149,Z818,Z818⟩,Z1756,(R Z2646 u123 123)⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,Z1027,(R u101 Z1939 101),Z2812⟩,⟨⟨Z513,Z3967,Z513,Z513⟩,(R u32 Z1193 32),(R (R Z2169 u108 108) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z691,Z4047,Z691,Z691⟩,Z1500,(R Z2408 u63 63),Z3434⟩⟩,⟨⟨⟨Z139,Z3747,Z139,Z139⟩,Z896,(R u100 Z1847 100),Z2678⟩,⟨⟨(R u1 Z417 1),Z3910,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1065 85),(R u101 Z1997 101),Z2860⟩,⟨⟨Z542,(R Z3986 u91 91),Z542,Z542⟩,(R Z1230 u96 96),(R u101 Z2311 101),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z735,Z4083,Z735,Z735⟩,Z1536,(R u127 Z2428 127),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,Z4117,Z775,Z775⟩,(R u32 Z1608 32),Z2541⟩,⟨⟨Z184,Z3811,Z184,Z184⟩,Z936,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z473,Z3934,Z473,Z473⟩,(R u85 Z1111 85),Z2051,(R u121 Z2940 121)⟩,⟨⟨Z599,Z4011,Z599,Z599⟩,Z1328,Z2358,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u32 Z794 32),Z4135,(R u32 Z794 32),(R u32 Z794 32)⟩,Z1712,(R Z2591 u122 122)⟩,⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,Z995,(R u37 Z1910 37),Z2792⟩,⟨⟨Z497,Z3953,Z497,Z497⟩,(R u85 Z1166 85),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z650,Z4032,Z650,Z650⟩,Z1447,Z2377,Z3380⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z827 u96 96),Z4154,(R Z827 u96 96),(R Z827 u96 96)⟩,(R Z1787 u36 36),Z2651⟩,⟨⟨Z389,Z3896,Z389,Z389⟩,Z1035,Z1958,(R Z2832 u63 63)⟩,⟨⟨Z518,Z3972,Z518,Z518⟩,(R u32 Z1199 32),Z2207,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z697,(R Z4054 u91 91),Z697,Z697⟩,Z1507,Z2413,Z3446⟩⟩,⟨⟨⟨Z152,Z3756,Z152,Z152⟩,Z900,(R u100 Z1854 100),Z2682⟩,⟨⟨(R u65 Z441 65),Z3915,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1073 85),Z2011,(R Z2880 u64 64)⟩,⟨⟨Z551,Z3992,Z551,Z551⟩,(R u121 Z1280 121),Z2329,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z742,Z4087,Z742,Z742⟩,Z1546,(R (R Z2458 u44 44) u64 64),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z780 32),Z4121,(R u32 Z780 32),(R u32 Z780 32)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2560⟩,⟨⟨Z188,Z3820,Z188,Z188⟩,Z944,(R u101 Z1892 101),Z2764⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,(R u21 Z1130 21),(R u100 Z2056 100),(R u121 Z2944 121)⟩,⟨⟨(R Z614 u108 108),Z4017,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1339 u122 122),Z2365,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z804,Z4139,Z804,Z804⟩,(R Z1735 u36 36),(R Z2617 u49 49)⟩,⟨⟨Z333,Z3863,Z333,Z333⟩,(R Z1011 u28 28),(R u37 Z1915 37),Z2797⟩,⟨⟨Z501,Z3957,Z501,Z501⟩,(R u85 Z1170 85),(R (R Z2143 u44 44) u58 58),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z668 u69 69),Z4039,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1470 u25 25) u61 61),Z2381,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4158,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u100 Z1799 100),Z2658⟩,⟨⟨Z401,Z3900,Z401,Z401⟩,Z1040,(R u37 Z1972 37),(R u127 Z2840 127)⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,Z1214,(R (R Z2221 u108 108) u123 123),(R Z3205 u122 122)⟩,⟨⟨Z715,(R Z4058 u91 91),Z715,Z715⟩,(R u32 Z1514 32),Z2417,Z3456⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,(R Z164 u36 36),(R Z164 u36 36)⟩,Z908,(R (R u100 Z1866 100) u108 108),Z2686⟩,⟨⟨(R u65 Z450 65),Z3920,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1078 21),Z2025,(R Z2885 u64 64)⟩,⟨⟨(R Z562 u91 91),Z3998,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R Z1309 u25 25) u28 28),Z2335,(R u127 Z3295 127)⟩,⟨⟨Z748,Z4091,Z748,Z748⟩,(R Z1550 u96 96),Z2464,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3604,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u32 Z785 32),Z4126,(R u32 Z785 32),(R u32 Z785 32)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z270 u5 5),Z3827,(R Z270 u5 5),(R Z270 u5 5)⟩,Z968,(R u101 Z1898 101),Z2768⟩,⟨⟨Z484,Z3943,Z484,Z484⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z618,Z4023,Z618,Z618⟩,Z1434,Z2369,Z3339⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z810,Z4144,Z810,Z810⟩,(R u100 Z1752 100),(R Z2641 u123 123)⟩,⟨⟨Z344,Z3874,Z344,Z344⟩,Z1017,(R u101 Z1935 101),Z2802⟩,⟨⟨Z505,Z3962,Z505,Z505⟩,(R u32 Z1187 32),(R (R Z2164 u108 108) u122 122),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z678,Z4043,Z678,Z678⟩,(R u85 Z1487 85),Z2387,Z3425⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4165,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1810,Z2674⟩,⟨⟨Z405,Z3905,Z405,Z405⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R u127 Z2850 127)⟩,⟨⟨Z534,Z3982,Z534,Z534⟩,Z1221,(R u37 Z2291 37),(R Z3210 u122 122)⟩,⟨⟨Z721,(R Z4062 u91 91),Z721,Z721⟩,Z1519,(R u127 Z2424 127),Z3491⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3764,(R u100 Z176 100),(R u100 Z176 100)⟩,Z924,(R (R u100 Z1870 100) u108 108),(R u100 Z2690 100)⟩,⟨⟨Z462,(R Z3924 u91 91),Z462,Z462⟩,(R u21 Z1085 21),(R u100 Z2042 100),Z2899⟩,⟨⟨(R Z586 u28 28),Z4002,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1313 u25 25) u58 58),Z2342,Z3302⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,(R u32 Z1556 32),(R Z2482 u108 108),Z3522⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
