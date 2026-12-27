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
private def s2570439 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1532067) (lf 14967087323) (lf 3424565)) (node (lf 918828892453707908) (lf 828761849185206420) (lf 140752589668572) (lf 126453501706256)) (node (lf 10268893319) (lf 1597507) (lf 1925347) (lf 14362001443)) (node (lf 794649) (lf 8707854109071898083468) (lf 140754200363192) (lf 126458065109076))) (node (node (lf 10000343173) (lf 11879702695) (lf 123709890978005) (lf 3424597)) (node (lf 936845489248239752) (lf 12416622745) (lf 1892455) (lf 126454038577176)) (node (lf 101715094446217) (lf 125907840311429) (lf 130307497500845) (lf 16912769148)) (node (lf 125905692598437) (lf 62128917192783) (lf 1153060609606779068) (lf 15033262176))) (node (node (lf 11208351879) (lf 3288670225) (lf 9298167940976811344076) (lf 3441009)) (node (lf 46732801187861) (lf 4094124085) (lf 66528037642343) (lf 125354795368476)) (node (lf 121506572230797) (lf 15638077639) (lf 13577312605488510992464) (lf 116560312827956)) (node (lf 11745435815) (lf 15101206673) (lf 137454927200446) (lf 16107044971))) (node (node (lf 92918464454789) (lf 12148170899) (lf 15101321375) (lf 3473789)) (node (lf 117110136348821) (lf 851282596235411612) (lf 15638257833) (lf 125354929586206)) (node (lf 253981) (lf 1794243) (lf 2056403) (lf 15301640259)) (node (lf 92919941079177) (lf 121510330785941) (lf 3416479) (lf 92919941079177)))) (node (node (node (lf 1597573) (lf 11879686309) (lf 16846151899) (lf 3408193)) (node (lf 113810124972175) (lf 12416606375) (lf 15504023779) (lf 85772107743256)) (node (lf 118208171532435) (lf 1728707) (lf 68727060930637) (lf 15301640227)) (node (lf 319523) (lf 7449862223) (lf 2056379) (lf 136353669906516))) (node (node (lf 11074117765) (lf 12819226791) (lf 121510733455517) (lf 3359063)) (node (lf 14161191059) (lf 16711622809) (lf 128108608413863) (lf 136349643374616)) (node (lf 828746454143238280) (lf 14430101703) (lf 9298240007368015970476) (lf 116559507521576)) (node (lf 99517413499013) (lf 16174948559) (lf 17249034463) (lf 138553498501216))) (node (node (lf 13356032135) (lf 132503030849705) (lf 53332690034775) (lf 3375481)) (node (lf 117108257235091) (lf 8389107765) (lf 62129454227497) (lf 131951865233436)) (node (lf 990895282651873428) (lf 114362498449544) (lf 141303419363565) (lf 126455917625396)) (node (lf 127004935774343) (lf 14430150867) (lf 17249018097) (lf 16912449643))) (node (node (lf 11342520453) (lf 33538661720085) (lf 14967038159) (lf 83572547584016)) (node (lf 7822230220957885309074) (lf 4228341791) (lf 16712016101) (lf 131951999451166)) (node (lf 6509813785) (lf 6241787981) (lf 1728691) (lf 1925187)) (node (lf 8560118009301034123428) (lf 117112082825364) (lf 3383707) (lf 8560118009301034123428)))) (node (node (node (lf 1335443) (lf 12684992677) (lf 9224371956933029675162) (lf 3178821)) (node (lf 927837190414786694) (lf 12013854871) (lf 1603340847951945764) (lf 92369177608216)) (node (lf 14429708439) (lf 11953940561512599404548) (lf 139104396091621) (lf 1925155)) (node (lf 1859747) (lf 14966972615) (lf 208915598770236) (lf 126458199326806))) (node (node (lf 13221798021) (lf 16040583343) (lf 123709890928797) (lf 3514795)) (node (lf 14161240211) (lf 1116994424494424216) (lf 1071984270166999206) (lf 10940022812)) (node (lf 102815008792731) (lf 14430036103) (lf 132507192058063) (lf 126455112319016)) (node (lf 6641602578041397330052) (lf 132505178595473) (lf 17248805055) (lf 131956697071716))) (node (node (lf 9739988966106397196292) (lf 132503030833297) (lf 123710025195735) (lf 3473785)) (node (lf 86321931657349) (lf 68723570810909) (lf 136904835916005) (lf 10940039198)) (node (lf 87421577519247) (lf 127557309071496) (lf 141303419314353) (lf 136351522422836)) (node (lf 8486285992611741450374) (lf 14430134419) (lf 141304224751841) (lf 138555109113976))) (node (node (lf 11342651529) (lf 1387141674136010772) (lf 8265145767599913156766) (lf 10939924496)) (node (lf 1237015) (lf 12819325087) (lf 136905372803241) (lf 11275624488)) (node (lf 1946361873) (lf 14832771277) (lf 843863) (lf 16107724912)) (node (lf 8560118009301034107016) (lf 122609976631495) (lf 3408169) (lf 8560118009301034107016)))) (node (node (node (lf 1409359877) (lf 15906349229) (lf 53332555767837) (lf 3293515)) (node (lf 936828446616682632) (lf 101167016493206) (lf 1062977070778040484) (lf 116558433779736)) (node (lf 1677893641) (lf 15369674949) (lf 139104396091565) (lf 16107462768)) (node (lf 55528894341157) (lf 14966972559) (lf 141304224768221) (lf 136353804124246))) (node (node (lf 9597689991) (lf 3288719401) (lf 139103053717709) (lf 3506533)) (node (lf 46732801122323) (lf 16845873339) (lf 1908841) (lf 13087506460)) (node (lf 981886983952621714) (lf 127008023044231) (lf 16040911023) (lf 136350717116456)) (node (lf 1368103) (lf 132506252353741) (lf 140754267521246) (lf 15772467302))) (node (node (lf 92919001325703) (lf 1080961229026295952) (lf 15101321431) (lf 3375485)) (node (lf 117108257235077) (lf 103915996946589) (lf 16175145191) (lf 13087522846)) (node (lf 999903581552459926) (lf 1794253) (lf 9445818464107209818288) (lf 14362001475)) (node (lf 10920940892388331929636) (lf 51132995510293) (lf 3162371) (lf 10920940892388331929636))) (node (node (lf 95118293082253) (lf 101716973625493) (lf 1585320401457348688) (lf 116557896908816)) (node (lf 118207768879251) (lf 12819226783) (lf 893035) (lf 1335363)) (node (lf 6509797393) (lf 13758931085) (lf 17181909224) (lf 16913031292)) (node (lf 1532077) (lf 122060220809366) (lf 3244331) (lf 1532077))))) (node (node (node (node (lf 1106053) (lf 1925307) (lf 14832853203) (lf 3473717)) (node (lf 87420906365063) (lf 846776247694688404) (lf 1153045214564942032) (lf 15771762704)) (node (lf 118207768879239) (lf 565315) (lf 2056427) (lf 14362632278)) (node (lf 794641) (lf 1695823) (lf 2072827) (lf 14227955796))) (node (node (lf 11074084997) (lf 12819243183) (lf 139103322218715) (lf 3473749)) (node (lf 10134659219) (lf 16711622837) (lf 128108608643271) (lf 10201423896)) (node (lf 828746454143238280) (lf 125908377182341) (lf 139104127393965) (lf 98967321215016)) (node (lf 99517145063557) (lf 62128917192721) (lf 1139548160517701820) (lf 15772418144))) (node (node (lf 13355835527) (lf 7583703081) (lf 9298167940976811278492) (lf 3457393)) (node (lf 46732801122309) (lf 8389107771) (lf 62129454243881) (lf 126454307012636)) (node (lf 121506572181645) (lf 14027382921) (lf 13577312605488510992432) (lf 117659824472116)) (node (lf 127005338443943) (lf 16174948497) (lf 17249050873) (lf 16108052592))) (node (node (lf 9731907717) (lf 1532083) (lf 14967070935) (lf 3506557)) (node (lf 117110136283269) (lf 1135011022429913260) (lf 136905372803301) (lf 126454441230366)) (node (lf 6509813789) (lf 1053962173398220994) (lf 2056371) (lf 15302418532)) (node (lf 128104447402149) (lf 117112149942421) (lf 3449251) (lf 128104447402149)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 14967070875) (lf 3440961)) (node (lf 113811198713999) (lf 12819308711) (lf 8634112179769926238370) (lf 86871619387416)) (node (lf 14429642899) (lf 1859779) (lf 68727060930605) (lf 15302156388)) (node (lf 1351843) (lf 14027448519) (lf 16846119099) (lf 138552693194836))) (node (node (lf 13221601413) (lf 11745419407) (lf 139103053766813) (lf 3211615)) (node (lf 10403111059) (lf 101716973658265) (lf 127008828350631) (lf 138548666662936)) (node (lf 101165338640520) (lf 15503843527) (lf 9298226494919463764140) (lf 117659019165736)) (node (lf 125906229502117) (lf 14027448465) (lf 17249034431) (lf 126459138850916))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 53332690001999) (lf 3408249)) (node (lf 99516339626131) (lf 8389107757) (lf 66527500738601) (lf 136349911810076)) (node (lf 990895282651873420) (lf 1044949476048404616) (lf 132507192107217) (lf 12080472116)) (node (lf 11745419399) (lf 14698586323) (lf 17249018081) (lf 16913358972))) (node (node (lf 92919001391241) (lf 169328817643556) (lf 122609976598687) (lf 85771570872336)) (node (lf 7822230218758660702340) (lf 4228243487) (lf 136904835899561) (lf 136350046027806)) (node (lf 253969) (lf 7315529805) (lf 137454121795762) (lf 1597547)) (node (lf 8560081976655523119240) (lf 120960574849172) (lf 3178761) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 11611185293) (lf 1810525) (lf 3293509)) (node (lf 927837191354318991) (lf 12819161239) (lf 1603338648727093284) (lf 98966247473176)) (node (lf 14429642887) (lf 14295867589) (lf 132507057823949) (lf 1335403)) (node (lf 1351717) (lf 16040714439) (lf 208915598639164) (lf 14362173526))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 139103322218701) (lf 3391845)) (node (lf 7748434236364146507923) (lf 1531963) (lf 1044962122311188646) (lf 92369446043676)) (node (lf 120407194837147) (lf 15503777927) (lf 16175194319) (lf 11275165736)) (node (lf 8412526040113757855906) (lf 15101206733) (lf 16846282943) (lf 136354743648356))) (node (node (lf 84122371432583) (lf 132503030800529) (lf 15101321435) (lf 3539321)) (node (lf 99516339658901) (lf 103916399665309) (lf 15638257893) (lf 92369580261406)) (node (lf 122608365592719) (lf 12175328519692063703106) (lf 9445818464107210014928) (lf 138550545711156)) (node (lf 1384489) (lf 14698569875) (lf 141304224686305) (lf 1384489))) (node (node (lf 6198790635083801870468) (lf 1387141674136010772) (lf 1843297) (lf 92368640737296)) (node (lf 47830836387863) (lf 12819226783) (lf 16175145129) (lf 12080021539)) (node (lf 237593) (lf 15906513101) (lf 2039929) (lf 16643981379)) (node (lf 10994736881380318609442) (lf 118211661586583) (lf 3457321) (lf 10994736881380318609442)))) (node (node (node (lf 2483200005) (lf 15906218125) (lf 68725987057693) (lf 3211601)) (node (lf 7674638247921714299016) (lf 104465954029718) (lf 1044961022799544484) (lf 117657945423896)) (node (lf 1261021641035644936) (lf 14295801989) (lf 132507057627309) (lf 16643981347)) (node (lf 55528894275589) (lf 16040714383) (lf 141304224653533) (lf 138552827412566))) (node (node (lf 10134560903) (lf 7583703087) (lf 121510330736797) (lf 3539301)) (node (lf 29139004497941) (lf 12819325083) (lf 62129454243941) (lf 116558702215196)) (node (lf 1286173) (lf 8486466157489704943750) (lf 16040714415) (lf 138549740404776)) (node (lf 56628003282983) (lf 123709085556881) (lf 140754267521214) (lf 131956831289446))) (node (node (lf 10268778631) (lf 1080961228892078224) (lf 123710025162911) (lf 3391869)) (node (lf 117110136316053) (lf 139100905971885) (lf 132506789404841) (lf 116558836432926)) (node (lf 999903581552459918) (lf 1695939) (lf 9445818464106941382832) (lf 14362894422)) (node (lf 10920940888539839889416) (lf 186923151433796) (lf 3187075) (lf 10920940888539839889416))) (node (node (lf 112710479126669) (lf 103915996881045) (lf 141302345474257) (lf 117657408552976)) (node (lf 87421443301511) (lf 516157) (lf 909419) (lf 1597603)) (node (lf 794653) (lf 15906611405) (lf 140754200363192) (lf 117661971955796)) (node (lf 1925293) (lf 118211594469526) (lf 3309867) (lf 1925293))))) (node (node (node (node (lf 1204357) (lf 1053944579064430754) (lf 16846135515) (lf 3506485)) (node (lf 113809185431687) (lf 846777897163456660) (lf 140752589668560) (lf 136349106503696)) (node (lf 14429659287) (lf 1614019) (lf 1941613) (lf 15033172003)) (node (lf 1335331) (lf 6376005711) (lf 16980599003) (lf 15772319828))) (node (node (lf 13221568645) (lf 11879702671) (lf 123709890977949) (lf 3490133)) (node (lf 10403094675) (lf 12416524441) (lf 131407277777095) (lf 15771828248)) (node (lf 84122707067016) (lf 8412670172895966150788) (lf 9298240007368016167084) (lf 11274838056)) (node (lf 125906229469349) (lf 12396644407632502292496) (lf 1153060608667254972) (lf 131956428636256))) (node (node (lf 11208417415) (lf 7583703057) (lf 9298154428528259072156) (lf 3482023)) (node (lf 86321931657363) (lf 4094074925) (lf 66527500754985) (lf 10469859356)) (node (lf 846763051944411276) (lf 15637995657) (lf 13577312605488242360368) (lf 123157382692916)) (node (lf 11342766215) (lf 132506252353681) (lf 17249050865) (lf 16643981419))) (node (node (lf 92919001325701) (lf 1466515) (lf 122610245099679) (lf 3539325)) (node (lf 6641530511650192507012) (lf 1135011022429847708) (lf 16175145189) (lf 10604077086)) (node (lf 2080579601) (lf 1679437) (lf 1859795) (lf 15435874371)) (node (lf 101716168319113) (lf 120960574963908) (lf 3514795) (lf 101716168319113)))) (node (node (node (lf 1335431) (lf 11879686285) (lf 14698569883) (lf 3522881)) (node (lf 113810124955783) (lf 12819308695) (lf 1876069) (lf 10200834072)) (node (lf 10671546503) (lf 1613893) (lf 68726792429645) (lf 15435874339)) (node (lf 1368227) (lf 14966989007) (lf 2072701) (lf 123159664394326))) (node (node (lf 11074183301) (lf 16040452263) (lf 123709890928845) (lf 3318163)) (node (lf 12013723795) (lf 136901614280857) (lf 131407143297191) (lf 86871887822876)) (node (lf 101165338624136) (lf 13893165191) (lf 1957999) (lf 123156577386536)) (node (lf 125905692565637) (lf 132506252353743) (lf 17248936159) (lf 15301697636))) (node (node (lf 1122313) (lf 97318390276241) (lf 53332690001951) (lf 3424633)) (node (lf 117108525670547) (lf 8389107741) (lf 66528037642281) (lf 138548935098396)) (node (lf 990895282651824268) (lf 127556637982856) (lf 132507192074417) (lf 15772057652)) (node (lf 15503581351) (lf 14295916691) (lf 17248952545) (lf 136355548954736))) (node (node (lf 10268844169) (lf 169328817643540) (lf 14967038111) (lf 86871082516496)) (node (lf 7822230220957683957892) (lf 12819325087) (lf 15638241449) (lf 138549069316126)) (node (lf 6509813777) (lf 7315497029) (lf 991335) (lf 1925315)) (node (lf 8560118005452542083208) (lf 1761367) (lf 3490073) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 15906218149) (lf 68725718605909) (lf 3162443)) (node (lf 927837191354310790) (lf 104465954128038) (lf 130307766132933) (lf 10201096216)) (node (lf 7895918115861830975622) (lf 15369609413) (lf 132507057823917) (lf 1925283)) (node (lf 29140078370853) (lf 13893165199) (lf 1711436585126035516) (lf 15772336214))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 123709890863261) (lf 3424613)) (node (lf 1220629) (lf 12819341499) (lf 1071984270166769830) (lf 98966515908636)) (node (lf 120407060603027) (lf 127008023109831) (lf 16175194287) (lf 15771959336)) (node (lf 8412490009117514285188) (lf 16174948557) (lf 16846151871) (lf 138553766936676))) (node (node (lf 92918464454791) (lf 797232803100295312) (lf 123710025195679) (lf 3187075)) (node (lf 117108525703317) (lf 139100906021045) (lf 128108608659625) (lf 98966650126366)) (node (lf 855771350710796430) (lf 1695949) (lf 9445818464107210014896) (lf 14227767363)) (node (lf 57727649128485) (lf 8043744303020015894674) (lf 141303956250849) (lf 57727649128485))) (node (node (lf 86321394720901) (lf 99517816152213) (lf 6510338129) (lf 98965710602256)) (node (lf 87421443301523) (lf 1564847) (lf 16712016041) (lf 12080930868)) (node (lf 6509797401) (lf 14832738501) (lf 25233924200) (lf 16644595832)) (node (lf 1433773) (lf 122609976533143) (lf 3522857) (lf 1433773)))) (node (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 68725718556749) (lf 3375445)) (node (lf 936845489248256140) (lf 104465551376534) (lf 1062975421309026468) (lf 123155503644696)) (node (lf 84122774184073) (lf 15369543813) (lf 139104127590605) (lf 16644333688)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 1153060609606910172) (lf 125359358771296))) (node (node (lf 11208302727) (lf 3288703017) (lf 139103053717661) (lf 3178861)) (node (lf 46731190542357) (lf 9224227824150620029082) (lf 66527500755045) (lf 117658213859356)) (node (lf 103914386186389) (lf 15637995717) (lf 8855513644349823500462) (lf 12080144436)) (node (lf 56627600613383) (lf 132505178579089) (lf 140754267390142) (lf 136354877866086))) (node (node (lf 11342520455) (lf 1482931) (lf 15101321423) (lf 3416479)) (node (lf 99516339626117) (lf 139100905971869) (lf 16712016103) (lf 117658348077086)) (node (lf 999903581552427150) (lf 1794255) (lf 9445818463007429755056) (lf 15033172035)) (node (lf 10920940892388331929608) (lf 186923151433748) (lf 3227907) (lf 10920940892388331929608))) (node (node (lf 112710479093893) (lf 846777897163571364) (lf 1153045214564942032) (lf 123154966773776)) (node (lf 10671562903) (lf 499761) (lf 1941739) (lf 14227767331)) (node (lf 204817) (lf 14832738445) (lf 17181909176) (lf 123159530176596)) (node (lf 1532079) (lf 122060220711062) (lf 3375413) (lf 1532079))))) (node (node (node (node (lf 1335429) (lf 1417261) (lf 14832853147) (lf 3522869)) (node (lf 96217938927759) (lf 12819308723) (lf 140752589652176) (lf 138548129792016)) (node (lf 10671546515) (lf 1630403) (lf 68727060930661) (lf 15033720928)) (node (lf 303139) (lf 7449747535) (lf 2056411) (lf 131955623329876))) (node (node (lf 10000375941) (lf 16040468655) (lf 139103053766869) (lf 3539285)) (node (lf 12013707411) (lf 16711622825) (lf 131407277777063) (lf 131951596797976)) (node (lf 101165338640532) (lf 1630279) (lf 8855504637150434525356) (lf 13087604776)) (node (lf 125905424130181) (lf 15101206735) (lf 17249034479) (lf 136354475212896))) (node (node (lf 13355901063) (lf 97318524493969) (lf 1826911) (lf 3252619)) (node (lf 99516071190675) (lf 4094074909) (lf 66528037642341) (lf 15771861020)) (node (lf 990878240020267148) (lf 127557309087940) (lf 13577312604388730732592) (lf 125356405981236)) (node (lf 15503532199) (lf 8855446076609906966672) (lf 17249050849) (lf 16644923512))) (node (node (lf 10268778629) (lf 1482805) (lf 14967070879) (lf 3383707)) (node (lf 7822122132367603810436) (lf 1564735) (lf 132506789388457) (lf 15771877406)) (node (lf 253977) (lf 5436448837) (lf 1859763) (lf 15436636262)) (node (lf 6789194545579406164104) (lf 120960574963860) (lf 3547567) (lf 6789194545579406164104)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 16846119067) (lf 3547567)) (node (lf 113811198828687) (lf 12416508055) (lf 1603340847951945796) (lf 10939990040)) (node (lf 118208171532423) (lf 11953868503918561476612) (lf 110016382146554406048989228) (lf 15436374118)) (node (lf 1466531) (lf 16040730831) (lf 208915598770268) (lf 125358687682646))) (node (node (lf 13221666949) (lf 12819226767) (lf 139103322218709) (lf 3408225)) (node (lf 14161207443) (lf 136901614182553) (lf 1071984270166999238) (lf 10469269532)) (node (lf 87421711769747) (lf 15503909063) (lf 16175194343) (lf 125355600674856)) (node (lf 125906229436549) (lf 123709085573265) (lf 17248936127) (lf 15772450916))) (node (node (lf 22541666230281) (lf 132503030833321) (lf 12913153249393756454942) (lf 3449251)) (node (lf 117110136283283) (lf 68723570810925) (lf 132506789404901) (lf 10603487262)) (node (lf 1302559) (lf 127557309087880) (lf 141303419347153) (lf 131953475846196)) (node (lf 15503515783) (lf 14698602707) (lf 141304224751857) (lf 138554572243056))) (node (node (lf 11342585993) (lf 169328347742228) (lf 14966972575) (lf 9663963152)) (node (lf 7822230220957885309060) (lf 1564859) (lf 16712081641) (lf 11274616867)) (node (lf 794655) (lf 14027432133) (lf 991319) (lf 16107044931)) (node (lf 8560118009301034123400) (lf 1540282755446259734) (lf 3227943) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 12684992653) (lf 68725987057749) (lf 3195211)) (node (lf 792713258540826760) (lf 104465954128022) (lf 1062977070778040516) (lf 13087473688)) (node (lf 1253401) (lf 13758931077) (lf 139104396091597) (lf 16107044899)) (node (lf 55528894308389) (lf 16040845519) (lf 1711436585126035516) (lf 131955757547606))) (node (node (lf 2617319431) (lf 1450033) (lf 139103322218653) (lf 3457381)) (node (lf 29138736029715) (lf 12685107355) (lf 1071983720075411622) (lf 10469531676)) (node (lf 120409073885339) (lf 118211393151111) (lf 16040911055) (lf 131952670539816)) (node (lf 8412526040113556504708) (lf 14027432081) (lf 16040845503) (lf 15435915366))) (node (node (lf 9731907719) (lf 1080961229026328744) (lf 123710025162959) (lf 3219847)) (node (lf 99516071190661) (lf 139100906021021) (lf 136905372803303) (lf 10603749406)) (node (lf 999886538786652302) (lf 1679555) (lf 8892402629997261095088) (lf 14228676692)) (node (lf 10920688686960707141640) (lf 1744981) (lf 1157563659344281824) (lf 10920688686960707141640))) (node (node (lf 95117487743109) (lf 103916265447589) (lf 6510321745) (lf 13087408144)) (node (lf 10268893331) (lf 1564831) (lf 9150666052579048063144) (lf 1597475)) (node (lf 237585) (lf 15906480325) (lf 141303956185273) (lf 16912449603)) (node (lf 1417379) (lf 122060220809414) (lf 3162411) (lf 1417379)))) (node (node (node (lf 9463472261) (lf 4228243495) (lf 68725718556701) (lf 3391829)) (node (lf 936845489248256136) (lf 12416622761) (lf 1062977070777794724) (lf 125354526933016)) (node (lf 101715094462601) (lf 125908377247941) (lf 139104127590573) (lf 16912449571)) (node (lf 95119098552453) (lf 1712209) (lf 1153060609606910140) (lf 126458870415456))) (node (node (lf 13355786375) (lf 7583703085) (lf 139103053652125) (lf 3408241)) (node (lf 46732801155093) (lf 1548349) (lf 57731273498665) (lf 123155772080156)) (node (lf 103914386186381) (lf 13356277897) (lf 1974385) (lf 13087703092)) (node (lf 10847144907794593103878) (lf 16175079633) (lf 140753462083774) (lf 138553901154406))) (node (node (lf 84122371432581) (lf 12550840499) (lf 123710025097375) (lf 3441021)) (node (lf 117108525670533) (lf 139100905906333) (lf 136904835915945) (lf 123155906297886)) (node (lf 2080612369) (lf 1925327) (lf 2056419) (lf 15033983072)) (node (lf 10920940892388331913224) (lf 186922681532436) (lf 3252619) (lf 10920940892388331913224))) (node (node (lf 112711552966797) (lf 846777897163571348) (lf 123709958095056) (lf 125353990062096)) (node (lf 118208171548823) (lf 175926021685296) (lf 1958123) (lf 14228414548)) (node (lf 6509764625) (lf 15906480269) (lf 16712007864) (lf 125358553464916)) (node (lf 1925295) (lf 999917328870719638) (lf 3391797) (lf 1925295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3740d482d90509 0x1f5612e82968fa7 0x1f5e06e81a30509 0x1f6610882130289) (w 0x18d42f1865f0b1d 0x18ce32e86328fb7 0x2fc13647dd8c7e 0x1f8623483f68fbf)) (q (w 0x196a333c6670c51 0x8cc04847e38cba 0x1f9e2b384b08fcb 0x4e23f4c5610b71) (w 0x1fae0a3814d056e 0x1fb622f845506c5 0xf9c01780cd0029 0x15841f347ef87ca))) (q (q (w 0x16723f9c59d0fe3 0x3fc1fc47f58b06 0x4bc06581448fef 0x3d407d80148ff3) (w 0x115c19483fc8ff7 0x38c18d83e88ffb 0x20063f1863e8fff 0xb1c401c0bb04d9)) (q (w 0x201e2e187f4900b 0x1ce2404c5830b41 0x15e2405c2ab055a 0x203e26e880d8b86) (w 0x20463cf87a90f4e 0x12a409c64f0c01 0xbdc14d48158662 0x206627a8580902f)))) (q (q (q (w 0x187a40dc2f7052d 0x13b424b481d8cba 0x20860e384b2903f 0x1a6c3488823865e) (w 0x17fc13748258d42 0x138441248278bc2 0xfea412c6a10d22 0x193c3104829865e)) (q (w 0x20b618983e49057 0x202c39182af0ea1 0x20be2c1859e9017 0x11b4418c33107f9) (w 0x20d622c88309067 0x1e7241bc5c71011 0x13bc2c04839897a 0x20f60ce82049077))) (q (q (w 0x20fe35a80db0d75 0x121a420c31307d5 0x13d42bf4843877e 0x17ec3168618908b) (w 0xa6230cc1f306a6 0xcc400a4847838a 0x212e0ce82849093 0x1682426c3c907cd)) (q (w 0x11b43fb484f85ba 0x34c06a87408fef 0x10f41f3483f907e 0x10a421d836290a3) (w 0x215612e827e90a7 0x215e15082a50e45 0x21661a6836f069d 0x17fa42dc2090409))))) (q (q (q (q (w 0x1dd400a485d8cba 0x145c2d247758e3a 0x1812430c43f10bf 0x219631288638c62) (w 0x21a61ef886784de 0xfaa435c33107f5 0xc4c21d886d819a 0x1a9c263869e90df)) (q (w 0x21ce132801490e3 0x9fa43ac1c70969 0xbbc102487785ba 0x21ee283869e90f3) (w 0x2122318c6310c49 0x6340f64849860e 0x14142d2487d8316 0x2206327864c90ff))) (q (q (w 0x1144418460b8c16 0x220e2b482989063 0x7ca442c5850821 0x118424245fb8bf6) (w 0x13840e481ee910f 0x213e21b884e9113 0x71c19988730531 0xf4c09a841090e7)) (q (w 0x1464127855c826b 0x1b4436c80149117 0x3fc08180f90db3 0x1d6c3fd86dc911b) (w 0xa623fdc88d0e06 0x21da446c18d031e 0x204c32f487784ba 0x164c447c26d1027)))) (q (q (q (w 0x2ec20d82d11123 0x1fbe42987ee9127 0x165a429c8130b25 0x106c2c948958a0e) (w 0x2266202856a912f 0x10ec18980df07d5 0xf2c1e68363002a 0x10ec42047ef8fde)) (q (w 0x227603681249137 0xb2444fc85304d5 0xaa415186929143 0x16662cc856a9147) (w 0x141428384990d3d 0x17fc32e85f0914b 0x132413581d90bff 0x9aa32ec1970486))) (q (q (w 0x34409648a79026 0x22ae18c849a9153 0x22b60c981970d3e 0xfac06f817b0d11) (w 0x15aa457c3130872 0x214c355458b8b16 0x2d4209843904e6 0x227a458c3e907ca)) (q (w 0x1aaa44fc2d10836 0x22b444f48b38b86 0x15fa44fc8af0d56 0x227c34848af8546) (w 0x227e349857f054e 0x227c00a83cd1161 0xa9c34882c7115a 0x1240c683070626)))))) (q (q (q (q (q (w 0x15aa44fc6930afe 0x22b62c382898512 0x22bc44f83630796 0xcac2bf87ef0d12) (w 0x12a4024818d060e 0x1a2a44fc6a50956 0x160c2dc48b182de 0x17e432385dc916b)) (q (w 0x125c43d48b78002 0x126c10a852890f7 0xb6c10248b9892e 0x158c2e048bb85aa) (w 0x178432d8592917b 0x20f641e8280917f 0x9aa460c3231171 0x97414048c38592))) (q (q (w 0x231e28e8496918b 0x812464c07b0131 0x124a465c2d705be 0x187c1ed48cd832e) (w 0x32c00a461f8bc2 0x1a2412e827f01ba 0xb2416686931146 0x98c2b548cf857e)) (q (w 0x21ee282887a91a3 0x19641ed830d0b1e 0xd4230ec4170c3a 0x564097801500c6) (w 0x19a4344868b05ee 0xe8c0bd816f061a 0x188423c83db073e 0x197c2f085e30c5e)))) (q (q (q (w 0x3c446785930cb6 0x18742f4862907de 0x11e620b8327060e 0xc4426484750a8d) (w 0xd4c30a85db0c22 0x90c2c3836306ca 0x71c17b86910b82 0x21ec34a86a30d4a)) (q (w 0xf6c1ee830d003a 0x17842f1863f0c42 0x12a4183865b0cbe 0x1a9c19584ab095a) (w 0x227c34c86ab082e 0x113434584490896 0x22b200ec32f0d36 0x15fc00a836307a6))) (q (q (w 0x21ec34f8031062a 0x742c788a50a0e 0xc1c355841708f2 0x12ac2548049031a) (w 0x1a6c353832b0d4a 0x7644f8699065e 0x1324188c19703b1 0x1126131820486cb)) (q (w 0x762e485c30039 0x112e34988a30fa9 0xd940c9849b0d3d 0xf6c186844b04d6) (w 0x178c2f886010c42 0x90c32d865f0bc2 0x71c46786910b26 0x17a431483ef01e2))))) (q (q (q (q (w 0x170c355861d0b62 0x1240dc818d060e 0x7422384ab0952 0x1724353832f0d36) (w 0x76193889f0d32 0x1a6400e84171165 0x16142b5401d913e 0x106406083dc889b)) (q (w 0x11e6254857888eb 0xb243ef401d803a 0x18942f286050bc3 0x2fc20b83dd0bc7) (w 0x1806164826c8bd3 0xf7431285e50c0a 0x83c2a945e5817e 0x154c29586118ab6))) (q (q (w 0x18562c482048a57 0x1ad230ec50b0b21 0x20ac32f4621817a 0x198c31883dc8c4b) (w 0x177400046298b26 0xb2444845dd8bbe 0x18be09881588bbf 0x9f22c5c3cf0b15)) (q (w 0x179c2fa465984ba 0x196e0e182048beb 0x181a331c0bf04dd 0x22dc0f945e78bce) (w 0x227e15188c490f7 0x8122fcc5f903e5 0x20f2169c2d905a6 0x20f628185630572)))) (q (q (q (w 0x1f3a321c6450c85 0xd92452c5c30b92 0x18cc2f843658486 0x22ce016827e915b) (w 0x188245bc21104fd 0xa8c32c4621817e 0x234e15187d4919f 0x17c246ac51f0931)) (q (w 0x2413c197104e 0x22ba000c5db0bb2 0x19142f945d98952 0x760c0801c8bb7) (w 0x18522f9c5e70cc5 0x61c33146158a06 0x235e09983628cc7 0xfe246cc5830b75))) (q (q (w 0xc8c24d48db8792 0x237e164859091bb 0x1fba470c2f70b81 0x1fbe024818d060e) (w 0x17b62f6886304d9 0xfaa431c2510139 0x9942b548e38646 0x4bc05948e5879a)) (q (w 0x17c04c48e7819a 0x23ae154857e91d3 0x224200ec4a9003a 0x163a476c2d10182) (w 0xabc2bf48ef8a0e 0x23ce115809691e3 0xb8a474c07511d1 0xbbc2e042b7856e))))))) (q (q (q (q (q (q (w 0x8ac04842e38b12 0xaa4254857e8123 0x23de164865c91eb 0x228a47cc2ad0afd) (w 0x104c24148fb822e 0x178e2f183de91fb 0xb24447c88f0b21 0x240628388ff817e)) (q (w 0x15ea2f1c0bf0bc5 0xe5446b49038546 0xc1c3f6815d02b2 0x235e22d847e8fdb) (w 0x241624d83770931 0xd8c2908315092d 0xb8c2e082050b0e 0x12ac2548307031a))) (q (q (w 0x11e42e587a3095a 0xb8e0e6832b003a 0x14840d8802306a1 0xc5424d849706e6) (w 0x3cc36f846706c6 0x12a4183818d0f1a 0x1a740e987a30956 0x1e74171832b11ea)) (q (w 0x170c3d4874511ee 0x172c0dc85c90f4a 0x15fa079c01d08f2 0x16a407983f10512) (w 0x1e7425584a905c6 0x170c3d4874511ee 0x172c0dc85c90f4a 0x15fa079c01d08f2)))) (q (q (q (w 0x22bc25480f30516 0x1fbc3be40f38952 0xa2605d80bf0d7e 0xbdc1f8c1670dbd) (w 0x11e42e588f50d3a 0x1e8c14447ef803a 0x119c1714289803a 0x1e8c183831506c6)) (q (w 0xcac00e84790b96 0x148412b80a085c7 0x22e424b807b076e 0x17b408d804d05c6) (w 0x5f436f86bf0cfa 0x1e74144816702e6 0x12a40dc82c911ee 0x170c3d487a30956))) (q (q (w 0x1a742e487a503a6 0x7423c85cb11ea 0x1fbc07981cd0656 0x3cc2ec874481e7) (w 0x3ce00e84790b96 0x1cb208dc3c907d1 0x23b2079c0f3038e 0x172c0794289883e)) (q (w 0x1642079c01d08f2 0x18d424742e38a0e 0x164423cc65f0c9e 0x183c303826e8957) (w 0x18a22f6c6650bb3 0xdcc2aa4607883e 0x8ac04a47ef8ab6 0x440068114915f))))) (q (q (q (q (w 0x241e20f83dc91eb 0x27a484c08f02b5 0x1224259490b810e 0x452487c4d1121b) (w 0x532488c0050006 0x14e4102491380f2 0x245e22b83f6922b 0x22ce12e88b3119d)) (q (w 0x24661e7845107ed 0x42c48dc3d107f5 0x247e0858774923b 0x15fa490c4610b79) (w 0x2f4303492389d2 0x97c0da827c924b 0x12414c492783f2 0x12242584929808e))) (q (q (w 0x24b626e857e9257 0x742320c64f0c81 0x220c14b892f8452 0xf409549318ad2) (w 0xa5c494892e9267 0x24be08283fb0532 0x121a138c2d104e1 0x165249ac4330766)) (q (w 0x193c31a45958c4a 0x193e27787c28c6b 0x24bc49bc1051119 0x88408081d0925f) (w 0x24e614a8297031a 0xa6249dc0671151 0x12a608283fb0952 0x49a31bc6450c6d)))) (q (q (q (w 0x15fa322c12b0042 0x73414a493d89a2 0x4c609882bc927f 0x250601080230509) (w 0x216a4a1c5110b3d 0xfc259485b8446 0x251e06d83e8928b 0x20062c788010a8d)) (q (w 0x252625b855f0b75 0xff24a5c373090d 0x133c259494d88b2 0x132c3d8494f8912) (w 0x73c14c4951899a 0x2556043815c92a7 0x21e24abc083013d 0x6bc140487985ea))) (q (q (w 0x256e116829492b3 0x25762c182f50b76 0x9743ea82290531 0x2586199834e92bf) (w 0x193245bc8b70501 0x11641fc46418c82 0x1836307860c8c9b 0xe72307c8790fa9)) (q (w 0x257445d49638112 0x10404b496584ba 0x11414a4967807a 0x241e060890692d3) (w 0x18524b5c489095d 0x25b62df85bd0a6a 0x25be3df82cd0d85 0x25c612e80fd1035)))))) (q (q (q (q (q (w 0x6d24b9c55f0939 0x1f924bac0290426 0x10445747e58736 0x2460208090915f) (w 0xcea4bac18b12e9 0x13fc29e433b860e 0x122e185848a8a7b 0xc921eac30907a9)) (q (w 0x6340e84325860a 0x149e27e852683a3 0x1492294c4fd0a51 0x62c0da452589fa) (w 0x6c60c581b0836b 0x6ca0dbc18b036d 0xa844b841b38316 0x216e0c5885a92e3))) (q (q (w 0x143a4bbc5d51075 0x6240df450f89f2 0xc3e181830e837f 0x2222087c10f1065) (w 0xa8c459483380ba 0x22ce15388449113 0x21ca493c201124d 0x17dc0f94873860e)) (q (w 0xd4e30b835283e7 0xd4a0f9c65503e5 0x191c2f743538cae 0x17de31686128bdf) (w 0x52309c76d0029 0xc2400a435b86b6 0xc1618280148613 0x5230bc6f70029)))) (q (q (q (w 0xc0400a462d8ed6 0xc1e18380148603 0x52185c30b0029 0xd8400a435786ae) (w 0x191e393801486c3 0x5232ac7630029 0x1de400a46578eae 0x1c9e3b880148def)) (q (w 0x523abc75b0029 0x1a5c00a475b8ece 0x1d7e3af80148d2f 0x5239fc73f0029) (w 0x1ae400a46778cee 0x4e0098362802b 0xd8a35cc6fb06c5 0x3c1b140098012))) (q (q (w 0xd8e38a86b8801f 0x122a309c7150c25 0x61430b448b8322 0x18b6389862c8c2f) (w 0xc2a180c6f90601 0x1bc4323430b8322 0x195638586548c8f 0x1bda32bc6ff0cad)) (q (w 0x1c6439346b98e42 0x1bee38187568def 0x1a5a38ac70f0eb5 0x1c1c3af46978d1e) (w 0x1cfe37a873e8e4f 0x52338c6710ced 0x65c13740158d62 0x1d5e0cb826a8cef))))) (q (q (q (q (w 0xefc272831906a1 0x22dc01181b48eb7 0x21743ab475f8502 0x3c00987748ec7) (w 0xd423b3c7c70012 0x1dae27283bf063a 0x1db608080f70609 0x1dc608080f70ee9)) (q (w 0x141c3bcc8a70b21 0x11740074979832e 0x8642d0497b88a6 0x15844bfc52712fb) (w 0x1fcc1f383eb06ee 0x8240db4981885e 0x724270883303da 0x22dc172827e9067))) (q (q (w 0xa5a4c1c5630b12 0x364323498590f2 0x13cc1a749878192 0x68c1404989877e) (w 0x131c3a3498b84ba 0x131c3c3498d8e9e 0x131c3dd498f8efe 0xb3435a4991897a)) (q (w 0x71418449938592 0x25fc2ce49959106 0x265e1d6847c92ff 0x26661f2837712fd) (w 0x7b414a82ef10b5 0x14bc26d87e703de 0x1f8c171499b838e 0x40407b873e933b)))) (q (q (q (w 0x26860e384b0933f 0x259c14c49a38a5e 0x97c016827c934b 0x25d40a64927924e) (w 0x2f41ee49a7850a 0x6ec0de887a9353 0x21ee2c185bc8377 0x249e12f892704fd)) (q (w 0x150a098c25f0261 0x76227dc4f909f6 0x2ca4d5c189030e 0x4bc13083d10212) (w 0x176c32840b38196 0x15d2084c9ab0aea 0x11b443d46418c82 0x26be2318766935b))) (q (q (w 0xfe24d8c0e107cd 0x26ce1e4846d0222 0x16824dac32d0691 0xca43f049b786f6) (w 0x20b621c882c9373 0x26ee03a80630141 0xf724abc05712ad 0x1c224dec5a30826)) (q (w 0x1b0a4dfc1870922 0x141c24749c1865e 0x270e18187610eee 0x271627c85910f91) (w 0x1efa4e3c7e311dd 0x255c3ba49c98ada 0x44c48f49579376 0x26c61e489b0923f)))))))) (q (q (q (q (q (q (q (w 0xa0a4ddc30307b5 0xbdc43d49cb84ba 0xfda4e7c5c5139b 0x171445a49d1865e) (w 0x27560c9849093a7 0x163a4ebc5830b81 0x61c0ed49d989f2 0xb0c2c949db8312)) (q (w 0x1436286858e8587 0x160c17b846d0b79 0x277e23686ec93bb 0x156a187c367061d) (w 0xcbc257455b8a5e 0x278e29784d913c3 0x16724f2c2f70dd9 0x12424f3c5830a0a))) (q (q (w 0x1241fe49e989f2 0x27b6018830493d7 0x24009800f0ca9 0x170429785d693df) (w 0xf2441449f18b7a 0x27d629784b493e7 0x15d24f6c18b13d9 0x44414e460b8c16)) (q (w 0xfa41ba844293ef 0x27ee29988b493f3 0xb6e16d8519105d 0xc1a4fec5c51011) (w 0xdac2c749ff8026 0x1e428c821c86d7 0x170414983fe843b 0x280e2b687909403)))) (q (q (q (w 0xb6a502c52f0961 0x3c37d4a078b8a 0x28263ca80130012 0x12ba505c0950135) (w 0xcbc29783ff0aca 0x157c2e04a0d89b2 0x27d450684af0526 0xfea507c32f0a5e)) (q (w 0x16f2508c3310226 0x160c2e282db10f2 0x10fc215876685b7 0x283e26c8a0e9427) (w 0x1fbe26c852f0fdd 0x1d9a4e8c3c913a1 0x249a50ac3a9076a 0x17242bc42b98572))) (q (q (w 0x28662c1856a942f 0x12c250dc00f13d9 0x11b436d4a1d8abe 0x2886088881a943f) (w 0x21ea511c5c3105d 0x140c2dc4a258b86 0x63c0c5827c944f 0x289e27f8a269453)) (q (w 0x28ae1ff85650965 0x187a516c33907f5 0x18cc247461f882e 0xca419889fe945f) (w 0xa0c4ba814493ff 0x4c00786f69463 0x16b425a4a338f86 0xc1a51ac32f13a2))))) (q (q (q (q (w 0xf243ff4a37819e 0xedc18b83509473 0x28f619783fc9477 0xd3251fc057069d) (w 0x28ea520c859064a 0x21641e34a3b80c6 0x14042454a43869e 0xd3c01283468917)) (q (w 0x291e1928346948b 0x24c2524c0cf07d1 0x15f2525c3f3111a 0x8c429e4a4d8546) (w 0x294643d88b5149f 0x288a529c9b71445 0x44c1fe4a558a4e 0xf441844a578662))) (q (q (w 0x296e12e8a2094b3 0x532295c5330a55 0x10e43fa4a5d80f6 0x21c04e4a5f8a2e) (w 0xbcc49f4a618496 0x384169827e94c7 0x299e4dd875494cb 0x7e04f801f0139)) (q (w 0x13cc19781c713e9 0x29a623183f6813b 0x29ae29784d9095d 0x12c24d1c4db1345) (w 0x29be2578a6d81e6 0x6d2538c0ab0271 0x34c13f41b58632 0x29d61d3848494e7)))) (q (q (q (w 0x15f253bc53d0b75 0x172c2be4a798ba2 0xdf40a1808094f7 0x26404f820d004e) (w 0x2061c8833a804f 0x50e03380d70259 0x1672106c42f07d5 0x12544bf4a7d8a22)) (q (w 0x251601e894494ff 0x2a0614c803d0251 0xb2428384790b2d 0x2a0e08283f888f3) (w 0x2a1639784c70e6d 0xfea543c05f0259 0x1602544c1051106 0x129429e4a8b8b92))) (q (q (w 0xe8c2a34a8d8726 0x2a4602d8308951f 0x2a4e02980fb0255 0x2a56093803b0259) (w 0x12c20dac31b0369 0x126200ec4af003a 0x122424b4a978912 0x88404b4a9989a2)) (q (w 0x8c44ad4a9b810e 0x2a761e483fa92b7 0x191a0dac1b507d5 0x243a54fc0e3019e) (w 0x25a44694aa1839e 0x1140e8496984ba 0x2a961e483e49547 0x16fc2de895b0c29)))))) (q (q (q (q (q (w 0xc641f24aa790f2 0x2aae1df855c9553 0x1242556c0dd12b1 0xefc2424aaf8976) (w 0x2ace244856a9563 0xf9a55ac2c912f1 0x15f255bc3e5005e 0x1944544ab98b86)) (q (w 0x26ee20b89ba9153 0x1d6255dc3bf08f9 0xc6c1f54abd8ade 0xc643b04abf81be) (w 0x2b0e1e284829583 0x14dc562c32b095d 0x2b262658492958f 0x1faa565c52f0b71))) (q (q (w 0x11742df4acd80fa 0x241804acf8a66 0x3041364ad18026 0xc0c0cb8ac895a7) (w 0x2b5610a81b09593 0xfa256bc0710251 0x15b43b24ad98632 0x2b7623085be95b7)) (q (w 0x168a56fc8290ec9 0x29145234ae1887a 0x2b8e2c1884e948f 0x2332422c2af1089) (w 0x13a43b04ae58606 0xf6c311863715ca 0x1682311c4b90606 0x20da572c5830b86)))) (q (q (q (w 0xebc2424ae7886e 0x2bae2f3863a95d3 0x2bb61fc839107f5 0x285a577c2ad04fd) (w 0x1ac0914af189de 0x2bd626e857895e7 0x2bde1f3837507d1 0x9aa4fcc9f907cd)) (q (w 0x172c2bc4af995d6 0x2bf626b857895f7 0xfe257fc4d10af1 0xff2580c3f7008e) (w 0xf245804337866e 0x2c162f385e09607 0xfea583c5d50af1 0x2ad439e4b09808a))) (q (q (w 0x2fc1ef4b0b8e4a 0x12542bc4b0d8606 0x16f2106c7f3041a 0x9b224ac5b9149e) (w 0xf244164a4f816a 0x2c4606a8850961f 0xea41a84b138792 0x2c5e199834c962b)) (q (w 0x1ada58cc5611601 0x11fa58dc0d505a2 0xc541a44b1d8766 0xc641f54b1f8766) (w 0x3a591c0db1643 0x11f2418c7fd1062 0xf341f34b2588b2 0x1da40078ad0964f))))) (q (q (q (q (w 0x2ca6111855895a3 0x1daa19bc103066d 0x2c7c418476b80ce 0x20c602d81030662) (w 0x2b6258fc21b0a51 0x117c23f4b2b879a 0x22162288884965b 0x2b42597c45d15a1)) (q (w 0x1672598c45108ae 0xdbc1b983e50ac2 0x2cd603383489667 0x15f259bc32f0969) (w 0xb2c30e4b39855a 0x187606483008597 0x15f259dc4df0afd 0xb242cb4b3d855e))) (q (q (w 0x2cfe2b887648b2f 0xc045a0c3d11051 0x47e033805b023e 0x15e230ec0d90c39) (w 0x2d162e78b4389de 0x2d1e1de807b0141 0xea42728319068d 0x64c24f4b498652)) (q (w 0x2d36195834e9697 0xff402d838d0691 0x16c0924b4f8206 0x7260e481ec96a3) (w 0x2a925a9c0db1099 0xcbc56d4b558632 0x23ac3b98b57869a 0xf444148ada96b3)))) (q (q (q (w 0x4145ac805b0602 0xfe25acc8eb0ee6 0x2b445988b5b879e 0x2d640338b5695a3) (w 0xfe2598c8eb0ee6 0x125a5abc3cf08c6 0x97414c4b598aca 0x126c56a849696bb)) (q (w 0x1dca5afc56515ab 0x2d8e1548b618ade 0x2af25b2cb310eb2 0x71c0f64b319662) (w 0x2cae0648b2a96cf 0x1dca5b4c05b0255 0x2cc65b28b310afe 0x1d62540c1011501))) (q (q (w 0x13a45984b658ae2 0x2cc42698ada96d7 0x1d92598cb6b0ee6 0x17142ce4b6b89a6) (w 0x15fa5b6c5830a22 0x137459f4b6f8972 0x2b6a5b8c57f167f 0x2dc45b04b73838e)) (q (w 0x2a2e26b8a8a96c3 0x15d25b0cb6316c1 0x2b243198b638c96 0x1dcc3928b718996) (w 0xa8415482a50e7a 0x2d8408d875896eb 0x187401f812a96ef 0x4141e483fb16ee))))))) (q (q (q (q (q (q (w 0x1d845b0875916ea 0x12f456f461d9662 0x2dde40e8b6295bf 0x18cc0388ac90e49) (w 0x21dc39e85750c96 0x2d43bb86b70252 0x299c1ef89bb0832 0x4141818adf16ee)) (q (w 0x1ada56fc75516ea 0x1ddc28285a31196 0x26ec24784130832 0x1be440e863314ce) (w 0x2d8c3aa83030ed2 0x1d940e387249377 0x26ec533c4bd0996 0x15a444182970452))) (q (q (w 0x2dd40828adf0ac2 0x2d843ac861d1377 0x1ada56fcb310ec2 0x4a431180d10832) (w 0x13d418083450e4a 0x1cf42bf83fb0092 0xa5c469856904ca 0x295a311c1050536)) (q (w 0x211435bc1d10b62 0x15fc2be822909ba 0x2b7c3b987550c46 0x1d64598876116ea) (w 0x16c42be422996c2 0x8a444183f916c7 0x2dd408287550c46 0x2b7c3b98b310ec2)))) (q (q (q (w 0x8a630e8b610eb2 0xaa41148a7b0eb9 0x414197894c8c3b 0x15b43ac876515bf) (w 0x1dcc114875d0ade 0x65c57c42298c3a 0x187639282c91592 0x1fd257cc42f07c9)) (q (w 0x71c14c4b318b8e 0x2dde06d828096c3 0x2de6012802f0251 0x2dee01e803f1511) (w 0x2df648e833d11d5 0x1d925bfc3190451 0x15bc2b6875913e6 0x213458d873c9703))) (q (q (w 0x2cfc3ac4b1b96a6 0xb8c2c784131636 0x18dc330857f0a0e 0x1dcc2bf84b91386) (w 0x2dfc3b0858d1702 0xa841528b0a9637 0x2c2e5bf87611636 0xa9439e861d0ee5)) (q (w 0x15fa30ec2a10552 0x2dc43b98b1b89de 0x2cfe30e8b0b0ede 0x2b6a5a9c4f10afd) (w 0x8dc17f4b7189b6 0x2dcc14d81e905ce 0x183431984930326 0xc0c2ba86530c96))))) (q (q (q (q (w 0x20842b382989703 0x12f43b2831b10e6 0x1dcc5b88b8114ce 0x1be459f872516a6) (w 0x1874585876f0452 0x36c45b860e9617 0x2c2c39e825d167f 0x2c2e30e87690df2)) (q (w 0xb3439e883f10a9 0x2c2c15f83d70592 0x2dfc3b0461d8c3a 0xb24527461d8c3a) (w 0xddc2298b2e907f 0x160c2e387f50b7a 0x1fd410c8879085e 0x1be421785c7106e))) (q (q (w 0x18743bb82290ed2 0xa945b9829a906f 0xc643b08ac90e4a 0x15d432586330452) (w 0xbdc0b786d690ab 0x1b5e41b875d10aa 0x1cf412e82a1167d 0x1b5e3b486f90dae)) (q (w 0x1dcc3b4c2a91571 0x187630e87770dae 0x1c942b388730965 0x12f426582990eca) (w 0xc6418d876114ce 0x8a437c857f0ee6 0x2b0236bc61d0972 0xa943b987250996)))) (q (q (q (w 0x8a430e86d70552 0x187418d876c8c3b 0x295a30ec2290df2 0x2df4311830116c6) (w 0x2de430e87550eba 0x49a311c229020a 0x18c41ef86d7816a 0x2b4418a89c30c72)) (q (w 0x29e44bb87fd0ede 0x8a418181050c46 0x188e5b2861d0eaa 0x1d9231cc4e911d5) (w 0x188e5b78623125a 0x188c3b9832f1579 0x15bc5a08758906f 0x20dc25981cf0602))) (q (q (w 0x8a437c876d0912 0x8a418e86230ee6 0x188c2b68772906f 0x270e038812a90ab) (w 0x188c3b9883715b5 0x20dc42a8b6a906f 0x26ec4a6875c906f 0x1d643b28105065e)) (q (w 0x1dcc30e856f0ada 0x188e41b87610c46 0x11744fd475d96ea 0x1d9408f8124906f) (w 0x1db42b7856d0eb2 0x2d411486f9063a 0x192c40e830307be 0x188c15487730aea)))))) (q (q (q (q (q (w 0x1d743b0861d0eaa 0x84e10981b0823f 0x253c48e81cf0601 0x1d94266876f065e) (w 0x132c3b0831d098a 0x1dcc1528725023e 0x2af411486230552 0x47e31182a90ee6)) (q (w 0x9fa114c2f70539 0x6944624301853e 0xb741414303853e 0x138403481ec85bb) (w 0x1e3c2b887aa8c3b 0xd541d6852a8c47 0x4c32b452b8b9a 0x1be63c2800f0012))) (q (q (w 0xb4c098c2f10261 0x94412582050c2a 0x31c06b86568e4b 0xfe419c8a588eab) (w 0x1ec0a3475d87fa 0xc40d84761886a 0x1db615388188ecb 0x258a3b7c4891041)) (q (w 0x5bc33648558756 0x60445848c58306 0x3c00986969163 0x22124a7c6a50012) (w 0x3a442c423079e 0x23624b1c3a70766 0xad410249bb90f2 0x16842ce821913f7)))) (q (q (q (w 0x1f0c0048a3294b3 0x299e01081e69467 0xf3c5344abd805a 0x2b06168889694d3) (w 0x7aa564c0d7116d 0x186030819f049a 0x1dba0f5c10507f9 0xe6c29e476f89aa)) (q (w 0x61c4614ad18466 0x19bc03586ee9187 0x230a56dc2450486 0x1bcc37781d70bfe) (w 0x61c0c482ad055e 0x1c5c0268adb0dae 0x4942e1871f0b92 0x172c38245ff816a))) (q (q (w 0x3f40b786ce8daf 0x2b6e08287008d9f 0x17fc2e586cf0e09 0x60453d87048bff) (w 0x90c4d546cf8546 0x2cbe2b8870c9617 0x2af259fc1730d5d 0xa8c53d4abd8416)) (q (w 0x24a44ca8a4a96a7 0xff41fc875d018e 0x183c2d888b71592 0x1c440c2810511a6) (w 0x1b3c34682a304ba 0x137459746cf949a 0xa8c2bf86cf0e02 0x141c3ed89be8d9f))))) (q (q (q (q (w 0x4141fd47db8e12 0x12a6254892e965f 0x211a5b1c05b0c2d 0x15b438648478226) (w 0x1c6a5b5c1cf16cb 0x2d925b7c6cf0ade 0x90c38b8b7189b2 0x15d432985f51356)) (q (w 0x4225b9c71b0972 0x1b3c5b941098486 0x2dd622c81ea96e7 0x2dcc37784e116c9) (w 0x2b6a5b9c6cf0e36 0x15d438d4b798ade 0x18cc28289be96fb 0x31c06b861696ff))) (q (q (w 0x2e0e0e38b649703 0x1c6c14f825d0532 0x840f64b858d9e 0x67443c4b878346) (w 0x2e1c30b803b03da 0x2dcc38881850526 0xa525c4c0a3053e 0x9745c28b891706)) (q (w 0x2e1614f86cf0e36 0xa64085898b0c2d 0x97414f8847170a 0x1c6c5b787011706) (w 0xefc2ab48478d9e 0x24ae0e6892a970b 0x1c025c4c56d0e35 0x1c24244856f13c6)))) (q (q (q (w 0x1c5c262870d0996 0x1c6c42386ef099a 0xf1404f4b8b8d9e 0x1c6c5b58b80971b) (w 0xa8412e82990d9e 0x17d40ed804d0246 0x1b3c38d85750ca6 0x1bbc5c581870312)) (q (w 0x1c6c5bc82a1108e 0x12244f14b6b8d9e 0x90c38b8b6516f3 0x211c37786cf0e36) (w 0x2e3e1e083509703 0x6042498705061a 0x2dbc3808b810e12 0x2dac346804f0cde))) (q (q (w 0x18cc4d581db009a 0x15d4329864b0bea 0x1b3c38d81870312 0x2e2c42386ef16e6) (w 0x19be2668b0a809f 0x2400780130c2d 0x1c160d588d48d9f 0x2362423c3c915b1)) (q (w 0x19bc38b48d58a5e 0x2c2e58586ee96d7 0x2dbe2e0856107fd 0xf725b9c5cb0af5) (w 0xe5c0074b81882e 0x1c2428389be9717 0x1bcc42e88c29723 0x141c38b4b93809e))))))))) (q (q (q (q (q (q (q (q (w 0x13c45cac709137e 0x1bca5cbc4b909d6 0x2e425ccc04f1186 0x2e525c8c709098e) (w 0x15e25cac4db09aa 0x1b5e25c81810dae 0x26ac1218af10e2d 0x125a36bc6d71737)) (q (w 0x14bc5374b9d86e6 0x2e86153857e973f 0x149a5d1c2bf10fd 0x1a325d2c37f0436) (w 0x61c331826f0bfe 0x29e22ffc04f0de6 0x10f43574ba78552 0x2ea615f82c70b42))) (q (q (w 0x1bca5d5c43d0b41 0x121a5d4c04f1752 0x131c4df4bad871a 0x2dfc5114baf8e12) (w 0xd9415f871f0be2 0x1c24377865d11ee 0x62425c84d109be 0x2a2c38b804f0de6)) (q (w 0x15c4386856f0e36 0x23de2b7871b0afe 0x230c30185db0dad 0xaa4346804f0de6) (w 0x1c6c47b82a70dde 0x2bfc38446d78ade 0x13c37981890cba 0xa9c37785710e1a)))) (q (q (q (w 0x1b5c38f85c311ee 0xf7232ec56f0e36 0x104c05f866310ca 0xafc5d485a10dfa) (w 0x1c7c2c185c30cba 0x1a3402786f30dae 0x15bc38d88f70552 0x1b5e26b8a168cbb)) (q (w 0x15c4386865d0e2e 0x2e7a32ec56f0e36 0x13a43ed48f789ae 0x1abc209843d0e3e) (w 0x1bcc05a80bb07ce 0xf245788717009e 0x9bc25c865d0e02 0x13c37981870af2))) (q (q (w 0x1f6e5cc871f0b86 0x1f6c30185db1735 0xcbc147890e8fb7 0x15fc384870d13e6) (w 0x1f6c25c84c90986 0x2bc438b865d0e02 0x243e5d086ee8fb7 0x16b45374a8b8fb6)) (q (w 0x2e645758b9696ff 0x2a2c3b685c30e3e 0x2cf23edc7db0dde 0x2a2e3ed868d0b86) (w 0x26ac2ed860304d5 0x2a2c3778243058e 0x1bcc0c38b110d5e 0xf245788717009e))))) (q (q (q (q (w 0x1f6c346865d0e02 0x2e6438f4a8b8972 0x2e5c5854b9b9516 0x17c45cd86030c6e) (w 0x12e457887171726 0x1a344758a8b0e3e 0xc7430b47db8fb6 0xcbc550891d069a)) (q (w 0x12e4261804d0e1a 0xd944d581d70e12 0x1bcc0c381890486 0x1c5c32e8701009e) (w 0x75e30185db15e2 0x75c37784f5121e 0x1f6c2ff86fc83af 0x198c37945ff83ae))) (q (q (w 0x75c3ed86fd009e 0x18cc27489be8fb7 0xafc51185f10a0a 0x1bbc121826b1356) (w 0x2bc438b8187167a 0x12e40eb804f0de6 0x17c63ed868d0bfe 0x1bcc2f888c30e3d)) (q (w 0x15e20ebc1d7009e 0x1b3a0ebc1d70bfe 0x122441145f18e22 0xd32367c70d0bff) (w 0x2d023edc31d00ce 0xf3c5c548c381f2 0x251441483fd10b2 0x1f6c46186170206)))) (q (q (q (w 0x1c44244832f095e 0x2e2230bc65d0e02 0x185c5b247db83ae 0x1bba30bc1d70e36) (w 0x624026807103b6 0x197456d4189830e 0xf3c1c685f083b7 0x21640ed882907fa)) (q (w 0xcbc2fa8189069e 0x2d8a0c4c65d0e02 0x124c186834d00ce 0xcbc46181890c76) (w 0x1c2426387db0e1a 0x197438081870c2e 0x2df20edc1d70e36 0x76c38b461783ae))) (q (q (w 0x29641b885f083b7 0x118c30882f508d2 0x14bc46a89bb0b72 0x6142b6870d0b06) (w 0x1c040eb871b0e22 0x1bf20edc1db0cba 0x9ac33182bf1756 0x17c602786f3030e)) (q (w 0x1c5c28c852f1375 0x1c440c28505175e 0x24aa3edc1d70e36 0x1f6c465890f8a72) (w 0x10f43edc59d0b42 0x15b43868711030a 0x160c2f886030c6e 0x76c34681d70e36)))))) (q (q (q (q (q (w 0x1c440c287da9357 0xf74209856d0e1a 0x1bf402786f3017e 0x18dc30286311356) (w 0x1c6c2c185f10c06 0x6160ed868d03ae 0x132c38b809d0ddd 0x1c6c32e8701098e)) (q (w 0x61459f45f183ae 0x185a0c2c1db0d1a 0x6120edc85d0c96 0x424377461789c2) (w 0x12e40eb871b0c2e 0x1c6c5b281850e2e 0xf14242410983ae 0x75c5b8871a8c2f))) (q (q (w 0x42638f8109030a 0x17c40c2cb790e11 0x1c042ba856d0e1a 0x192c0eb871b0cba) (w 0x1c460848b9910ba 0x1bbc2b684b90d9d 0x192c3378b910aea 0x180c42e85db0c6e)) (q (w 0x1c5c32e87011732 0x75c38d81090e22 0xa945c188828213 0x1c040eb871b020a) (w 0x12e441145db8cba 0x2174386864b0aea 0x176c34686630ada 0x1bcc2b283c90dfa)))) (q (q (q (w 0x1c6c32e8701009e 0x17fc38445db83ae 0x192c2ba84b90be2 0x198c2b6885d0e1a) (w 0x75c38d865d0e02 0x28d22f8c04f0de6 0x1c6c2ba86638972 0x1974380810903ae)) (q (w 0x1c0433181088cdf 0x2e5451a46638cba 0x1abc33188510e3e 0x18cc13780b50176) (w 0x19bc329864b0bce 0x1c040848187038e 0x13c37985db0cba 0x1c6c5b285f10dfa))) (q (q (w 0x2e0c14d45f183ae 0x41415283f90b62 0x1c042ed85f10d1a 0x4240eb871b0cba) (w 0x132c0c287168213 0x1bbc32e8701099a 0x1c6c2b6870d0212 0x76e0ed818583ae)) (q (w 0x1c340c48b7116d5 0x15d432985f50ada 0x1bbc0eb871b030a 0x46434641898212) (w 0x61c0ed826f0312 0x15d432985f513b6 0x1bcc0eb871b030a 0x13e08486ef009e))))) (q (q (q (q (w 0x2c7a084c11f0d29 0xa8c4b4411986fe 0x6165868108823f 0x1d520c3c5c511a9) (w 0xa7c4c5418981b6 0x76e1b88b3283af 0x260a1bfc4d50bfd 0x160c52945db8b06)) (q (w 0xd7e1af852a8be3 0x96a295c0031065 0x3ba12cc25903ea 0x17c2074c0e9000a) (w 0x17429540ef8b86 0xda61b4850c84b7 0x29021b5c41d06d5 0x1eaa286c34d005e))) (q (q (w 0x1a12295c4c50996 0x1dd22f8c73900de 0x246a2ffc73900ba 0xde40a5465d8146) (w 0x22344ca437986ea 0x286a331c91d07f6 0x2e940a6466f8026 0x9ba34ac5a50d1b)) (q (w 0x171c45a419b8336 0x1b3e2e68ac28d5f 0x9ca377c2a70af5 0x104c15f83dd10ca) (w 0x121a379c59d0b3e 0x2bac24946fd8782 0x1ef2380c26f0927 0x1c362b787098ae2)))) (q (q (q (w 0x185a388c7af13dd 0xaac539471788b2 0x2c00180ec8e37 0xd4c315844e81db) (w 0x18ae0718a36889f 0xf3c1ff471f87ce 0x1f6e06b8a868eab 0x15aa411c5390969)) (q (w 0x14e42e048338b4e 0x19b40bc86ac91ab 0x58c0b6866a82f3 0x13fc48a417982f2) (w 0x120248dc4b7122b 0x10d42414969975a 0x97418049838772 0x242617c89088603))) (q (q (w 0x524117821713f5 0x85e0ac8157028e 0xff24c5c04513d5 0x24624cac03b007e) (w 0xebc00449ab865e 0x171c4e649bf8776 0x6ee02781ba93b7 0x1772000c04f0001)) (q (w 0x13c2fd45dd809e 0x17e602785f88bf7 0x18620f9c04f03e5 0x1004238404f809e) (w 0x27ae2758ba08c33 0x27be02c81c503dd 0x27ee06280d10ee9 0x24b250dc7e70531))))))) (q (q (q (q (q (q (w 0x13542584a238552 0x155a51ac489038e 0x17aa2abc2150412 0x3c39340018002) (w 0x17ae3d180130012 0x28de28b83b50aa5 0x290621f842b129d 0xfe2529c45d129d)) (q (w 0x1572539c3d10216 0xdc41a44a878a22 0x2bdc55b80211517 0x5c43564aa18626) (w 0x63432d416582ca 0x196e150895e82e3 0xb82561c10511b5 0x196256dc1f503fa))) (q (q (w 0x7042244b0b853e 0x2562224c29b052e 0x17024acc0d70542 0xb1c5694b0d90f2) (w 0xc6c06c83ea95a7 0xfac0108348963f 0x17643294b338636 0x2cf626784b08bb3)) (q (w 0xa6259fc0d30d49 0x28c0964b41820a 0x142c0274b638256 0xa5455182968a17) (w 0x2d9606c812c9547 0x2b863e58ae10d8d 0x27864f0856f0f29 0x125a5b5c4ff0a02)))) (q (q (q (w 0x13f40fd84990eca 0x34409147658a02 0x24ce022893296e3 0x7ec26c84e104ad) (w 0x3240944b7d83fe 0xf142a94b8381f2 0x13fc00e87a30baa 0x4aa5c4c50109fa)) (q (w 0x2dac3e34b8b820a 0x7ec12a82571712 0x294183425583fe 0x15bc3e340a5805e) (w 0x34406283069713 0x11645134b91824a 0x9565be8254944f 0x268628084ff1341))) (q (q (w 0x2be259fcb3f0d8d 0xf2455b4b938792 0x220e44183f8972b 0x95612a8b7d1341) (w 0x1c45bec0fd0255 0x2e662b687b8972f 0x3f414d4b9b84aa 0xb245704b9f854a)) (q (w 0x13f428182bf058e 0x2e9623685c095c3 0x13fc28184590b81 0x2eae12e82949753) (w 0x1bba5d2cba50dcd 0x6043524bad8b86 0x2e6c3e388f1175f 0x1e8c2e586ee91e3))))) (q (q (q (q (w 0x23c65cd87c711e2 0x9f414080d305c9 0x2ece036834e9763 0x1425dac2c904e5) (w 0x285c3e340018002 0x7ec47882571736 0x15b43e3405183fe 0x95c29f864f11e3)) (q (w 0x1ee40ff81fb03a6 0x2cfa0ffc05104aa 0x13d43e3425582f6 0x1440ff87351736) (w 0x7fe20a858e80a3 0xbdc490430f861e 0x248607f83fc8b1f 0x2c220ecc1bb03b1))) (q (q (w 0x60412a4b098092 0x2cfe154857c84ab 0x15e42e581810f45 0x13d45cdc8eb0d4a) (w 0x193e3278b9a976f 0x2a4c49d8b630c25 0x1a0c37386c700da 0x1a940c1816f02f6)) (q (w 0x29ec3d14a938302 0x10dc2ce4a939526 0xb825dcc4fd0a06 0x6043d18bb90546) (w 0x13f410181fb105e 0x7ee5cd8a930aee 0x1ebc55a82a30e99 0x2edc39a81fb0f96)))) (q (q (q (w 0x2e6c2748a930c9e 0x7ec15486a483f7 0x80e47881fb9526 0x239a0f9c1f30c79) (w 0x18f61e68265020e 0x11fa101c2030f71 0x90c2a3464f8782 0x23c612182fe91cf)) (q (w 0x2382549c1fb1711 0x140c0b386e708c2 0x2ebc35287a309fe 0x2e2614f87d48d4b) (w 0x2daa513c5c7144d 0x16e25b5c20309c2 0x2440ae4b9b8bae 0x19144ca8612975f))) (q (q (w 0x238a4cac6a50256 0xcfc24f48e381be 0xf142ac4bb7868a 0x9043e186830b9a) (w 0x14427e84ff0486 0x41453989949773 0x265622c86a50542 0x1f1c5dc860b05fd)) (q (w 0x2e625dcc2c903f6 0xfe42b482a516c2 0x7ec3e38459020a 0x26543a68bb90e6a) (w 0x1f2c5d482e70d4a 0x1e8c5498795144e 0x289e5c287c2932b 0x14427e84ff099a)))))) (q (q (q (q (q (w 0x12e43d181fb0f8e 0x13045134b85932a 0x1f1c02884fd09fe 0x265425c87a303f6) (w 0x2e144d0873480a3 0x265425c80510f72 0x1e8e0328b7080a3 0xf402f80b30c25)) (q (w 0x48c37386c70d06 0x5bc0bd818304aa 0xa8414c80510d4a 0x1e54352810504ba) (w 0x5bc5d240b39526 0x2a4c3ca84ff0a06 0x4a212ac05105ce 0x133c3b2461381b2))) (q (q (w 0x9ac0cb87af0406 0xbfc12187c30bce 0x9542ba86530c1a 0x7ec3e380b30e9a) (w 0x293c57942038e6a 0x194c0c185e70d06 0x1e5408280510aea 0xa940fd87c71526)) (q (w 0x2cc3a682030d4a 0x60c44e86828407 0x1d32028c0510d4a 0x140c4de40b38166) (w 0x1443c280b509fa 0x207416487cb057e 0x80c57085750c96 0x4140fd87c70166)))) (q (q (q (w 0x14654987950d4a 0x1ee2059c04302ad 0x13fc39a84c513c2 0x1f1c02884b90a02) (w 0x2dac3e3405183f6 0x1772028c05103f6 0xe142a241fb8186 0x11844ed42038712)) (q (w 0xe162e3887a84ab 0x574020822b03a1 0x13f611482f70713 0x13f227fc2290d59) (w 0x118436744fd88c2 0xbdc2e685be8a03 0x151629784610a07 0x9ca2eec4f911bd))) (q (q (w 0x2b8a0ccc2c50332 0x1a7434486ab0b8e 0x25c436f46838d26 0xa640c6860e8d4b) (w 0x1b1e02882a104ba 0x1b9e26c83bf068d 0x22dc0e780c70e4d 0x97436382991592)) (q (w 0xd1a363c79f0542 0xa8443b473589b2 0xa8414c474d81a6 0x13ee12184fa8ecb) (w 0x77a3c2c1cf0965 0x1aaa00cc0190036 0x9743b2401b8542 0x1ebe26c89f48f2b))))) (q (q (q (q (w 0x1ee60ca82c504e5 0x25aa3e1c51f0939 0x7623e3c4cf0a5e 0x17e20ecc2c50582) (w 0x7422fcc2e905d6 0xe6c2e047cb8082 0xa4109487782ba 0x63414a4213893a)) (q (w 0x14bc2dd4995831e 0x12242978b3c9343 0x1a96352869c937b 0x1aba4edc55f092d) (w 0x133c24b49e18a72 0x293e28f81b0944f 0x812513c489144d 0x144460420580a2))) (q (q (w 0x232e02888ca9183 0x22e2169c05105a5 0x1443f648b980a2 0x216e028885a8fdb) (w 0x22ea43cc05110f1 0x1444b248bb80a2 0x183e028860e92cb 0x266a4c2c0511309)) (q (w 0x144004499b80a2 0x3e028800e8013 0x25ea009c0510025 0x14416d497b80a2) (w 0x29960288a6485b7 0x2a9a4ffc05113fd 0x1444184a9380a2 0x29660288a589063)))) (q (q (q (w 0x1c924ddc0511375 0x1444b1472580a2 0x26fe02889be92c7 0x19ba10bc051042d) (w 0x144586466f80a2 0x5c60288170954f 0x1f22028c0510891 0x26f4387444993b2)) (q (w 0x27660c6870b0e32 0x1cfa352c6a50e89 0x25c43564ae18012 0x2bce00986b895c7) (w 0xecc1d389630012 0x4c0078714961b 0x136c4fa4b3d8012 0x4c0078ae093eb))) (q (q (w 0x63c0c5828095c3 0x3f417b805096d7 0x206c2b185bc970b 0x191a5ccc0fd05ee) (w 0xca5d2c0090026 0x3c5794ba980ea 0xb343594af38012 0x1a7405f87449773)) (q (w 0x262603889889777 0x19aa5dec5351175 0x3043494bbf82fa 0x149a310c6210d12) (w 0x5342d1807900f6 0x235617c88d48a4f 0xbd443c82d31095 0x2f060b586689097)))))))) (q (q (q (q (q (q (q (w 0x20223b2c1c50ec9 0x29625e1c5c71196 0x2f162c185bd05ea 0x3443934bc78b8e) (w 0x6945854bc9818a 0xbcc17682049797 0x23641cb847085db 0x21e4028447190f6)) (q (w 0x2f360ce8b0a80a3 0x232c2d8808702a9 0x29da0a4c149042e 0x2e642b181c708de) (w 0x55617b881b102e 0x1a2406580dd0d2d 0x29de12e8764842f 0x79a5ccc5230b45))) (q (q (w 0x3c5d24bcf8076 0x2f460438098974b 0x20825e9c25d16c1 0x2f562708b610ace) (w 0x208638a84e11041 0x20825ebc2bd0409 0x18bc10248218616 0x21cc5ea4bd985da)) (q (w 0x2f6e10a820497ab 0x16525eec437178d 0x1656483841f05a2 0x62c37a889f0e39) (w 0x4340838774920f 0x2f862b8874897bf 0x2f8e36580bd0d51 0x2f825f2c5710e29)))) (q (q (q (w 0xc025b9cb7309be 0x212c14a81c105a6 0xbd414a4be784ba 0x1d425f4c2d30382) (w 0xca5b9c56f16e6 0x1a4a08cc49f0232 0x82c43c4beb8302 0x2fbe14a81e717db)) (q (w 0x2fc65f781c70e19 0x183a5f9cbd30e19 0x75c5f18bf58ee2 0x2f8e05a825d116e) (w 0x122c2b580af0611 0x47c14a81c717ef 0x68c2ed860f10f2 0x2f9c5f1889f116e))) (q (q (w 0x2d42b7825d0606 0x15bc42287508bb7 0x176c5b9874517d6 0x176e2b780b5120e) (w 0x2f32312c62511dd 0x2dce17982ed05a6 0x21e4169819d04f9 0x1dd40e2829505ea)) (q (w 0x9745f380cb01ba 0x2fc25e6c56f0e3a 0x9743b880650346 0x2f8e5f9856f0e3a) (w 0x1c740ce81a317e9 0x2fc45f1828497e3 0x1d943ba4be38ade 0x2f8c06b80c70ee2))))) (q (q (q (q (w 0x1b2a3b2c25d0ade 0x1aa42b78be382e6 0x1d962b78bcd0eca 0x34c38d890717d1) (w 0x2f3c08a471b84ba 0x70414a8b730446 0x2f9a5b9c25d05a6 0x2dca5e6c56f120e)) (q (w 0x18525b9c0cb04f6 0xc2414a856b0382 0x2f3e08682ed0616 0x4545f3c879023d) (w 0x2dcc467819d179e 0x374065825d07da 0x23d417b899496e7 0x183a5b9c3ed16e6))) (q (q (w 0xb4c5e7c8cf033a 0x2dcc4af8299031a 0x9742b7871b179a 0x20f45fb471b8eca) (w 0xbb241ec1c1038e 0xa5255ec293157a 0x20f412e88b710f2 0x68c12e827f0606)) (q (w 0x241c45b8be7113e 0x2fba41ec25d0ade 0x47613d825d023a 0x4740738abd0229) (w 0x67443c411d8146 0x97414a811d119e 0x15c430386c2823b 0x15c43df427b857e)))) (q (q (q (w 0x9ee45d827b0c0f 0x20f408e81c70382 0xfb43b2871b0bb6 0x22245f2490787ae) (w 0xf5c08e81c7120e 0x1c6c41e80a307da 0x404073411d8eca 0xb92073c0a30006)) (q (w 0x7dc1008a291572 0xf5c41e80e7023a 0x9ea08ec71b0eca 0x257c14c818d17a6) (w 0xa640c68bcf04ba 0x176c3b2871b023a 0x2b440ad411d84ba 0x1d4459d8be084f7))) (q (q (w 0xa6a08ec56f023a 0x7b411185ff0146 0x74c2768b8703d2 0x6960e081a50606) (w 0x22ea111c4df0af5 0x1f443d98bcb034a 0xa7c3a841a58e3a 0x4762b7811d054e)) (q (w 0x8dc12285f103dd 0x10943b3430383a6 0x81430a81308bb7 0x235429c8a1c8263) (w 0x1d9a0e1c1c309c2 0x1c6e22e8453086a 0x1d9a3b2c3c5090d 0x2f8c354445f88be)))))) (q (q (q (q (q (w 0x22262338766907b 0x1262483c5d314f9 0x7224afc51109ce 0xddc29441c989c2) (w 0xa1250ec49b0932 0x2952514c0d305a6 0x15c43dd40ef81de 0x72602e81c894ab)) (q (w 0x4a284c5090a15 0x2ca285c425086a 0xe1c2a140b3808e 0x14ec2e043878a8e) (w 0x2af629b86ae94fb 0x127a2edc4350bb5 0x1d9a59dc513062a 0x22225b9c45308ba))) (q (q (w 0x122447b488988de 0x108c2198ae09797 0x22a43b8812a979b 0x1f7c35448a980e2) (w 0xb8c33285e71152 0x165436582c90ade 0x15bc3e68507023a 0x1aa42f387de8b2b)) (q (w 0x165417182a50cca 0x1ecc16485cd0f9a 0x2f3e08e856f0fa2 0xd341a8838b0675) (w 0x2f3e2e58bce97c7 0xa5c0e38ad11179 0x118407e8b9f02ba 0x58436548bd85ee)))) (q (q (q (w 0x22f437588a9173f 0x1702454c56f0b9a 0x127a45ec15d15a2 0x2b4627681a7063a) (w 0xfbc0b38203089d 0xc9c18186670c86 0x1dbc0e385fd0c06 0x1dcc078870d04da)) (q (w 0x107405f82c90ade 0x13b408e85e5082a 0x71c30e88728407 0x1440d0870d0ede) (w 0x1f3445486a90406 0x1c745e784730b9a 0x2f7a101c56f0fa2 0x59c28286eb15a2))) (q (q (w 0x9b42f3866511be 0x47405f82c90ade 0x3c18a834a8607 0x1dd42ff8043011a) (w 0xcec0e18bd8889f 0xd2c3f683950a42 0xc034831d15a2 0x13b438e81d3089e)) (q (w 0x564097813302ba 0x1d9a0e1c46105ee 0x4cc0e183a70766 0x70e17b846102b2) (w 0x70c227c1670dd5 0x179420f86cb0606 0xfb410182a50d52 0x4742b787d1179e))))) (q (q (q (q (w 0x2d9c5f141c38b96 0x1dc408081a7063a 0x80e03884ed054a 0x194181c99b0e19) (w 0x17a435482a50ee2 0x155c1e98a148bfb 0xa5c2d585af0ad6 0x122c0cf877504ca)) (q (w 0x13cc4cd89ef03e2 0xa94028824f00e2 0x1aa42eb85fd0e3a 0x1e9c08e87d10bd2) (w 0x7c22ffc56f0386 0x14412781a100e2 0x139c2b7871d054a 0x17a435485ff0bfa))) (q (q (w 0x15bc3e885d70f4e 0x2d9a2fec1c3023a 0x18d427a850713aa 0x1f9a2ffc5930cbe) (w 0x71c5b0829b0b5e 0x1fb62b8879e8ee7 0x1e92439c8450bf9 0x179c2e4866505c6)) (q (w 0x99c5dd879d04da 0x47416485fd0386 0x60c33442e390e6 0xa9c35385ff00de) (w 0x1a7c2b886a10b92 0x21cc17184170bd2 0xb8e2fe811d0592 0x1dca2ffc929060d)))) (q (q (q (w 0x219456948a989be 0x604355486588ea 0x70c17187a910e6 0x79a0e1c5fd13d6) (w 0x13545b342e3834e 0x21ce1ca83488bfb 0x143a494c2650ee9 0x17f438441f383e6)) (q (w 0xc0c2ca87b3034e 0x15bc3b88065054a 0x270c2b786a90fa2 0x143e2b786a9054a) (w 0x552178c2f10c5d 0x556152805103ea 0x163a179c2f30539 0xe9c1d987670b0e))) (q (q (w 0x59c37584610906 0x70c3d385e50826 0x4742b7850f0fa2 0x1f4408e850f0bd2) (w 0xee424344838ade 0x16561da855c8a1f 0xa62317c4530ecd 0x1db4241470981ee)) (q (w 0xa9c11141c38386 0x1db62b384b68907 0x1e8e3d1892916c1 0x15bc0e185c70f4d) (w 0x98c48a87e69253 0x67c43c8915852a 0x1c3427081c716ce 0x2756038871d0ee2))))))) (q (q (q (q (q (q (w 0x13843b949ef8ade 0x1baa3b9c9ef0e1a 0x159c40d89ef82de 0x14428f81a10932) (w 0x1dcc3544ad18e3a 0x15bc35482a50ade 0x17ce2f986268ee7 0x1dce3b981811251)) (q (w 0x24a60b08bdd0d95 0x2d8621184330ecd 0x954375871d1251 0x24a62b787a70386) (w 0x1d9c5e7c9350f4d 0x70c494845d08a6 0x24a62b787a70ee6 0x1e8a5eec2a513a9))) (q (q (w 0x15bc3868bdd04b6 0x2f76152848d04ce 0x472547c245151d 0x5ec3654bdd97ba) (w 0x1aa42b78bdd17cf 0x23625eec9290ade 0x1b2a5f4c53905f2 0x10dc5e14bf18856)) (q (w 0x69c2fe870c9787 0x1aa4152877100ca 0x14dc51a4bf38ade 0x108c21987670e1a) (w 0x160c028851f0b3a 0xa943d3871d17e6 0x2f743d9856f0d52 0x28d62b781c30ee6)))) (q (q (q (w 0x206c0d0856712bd 0x55607e8b8502aa 0x1dc4113806505c5 0x232c02889bb0382) (w 0x11c2171c71d05be 0x168428f842b10f2 0x5542c182e3105e 0x58c36542e38e3a)) (q (w 0xa940aa86eb05c6 0x1dcc38e81c307da 0x15bc5ee87b30d52 0x24a20aaca3508e6) (w 0x16720aac1550302 0x70e28e831513b6 0xf72171cba70f3d 0x1dce0cb847190ce))) (q (q (w 0x160c2dd839710f5 0x189c2f3867690cf 0x24a6116829a8c4f 0x21e24afc4e90af1) (w 0x6c24edc1870a32 0x10043b342118422 0x2dc60338b70946b 0xa5c0e782650eea)) (q (w 0x293c24d4b858536 0x16c3ba4a4f892e 0xc740d7849a97bb 0x25464a88a8497e7) (w 0x12c243ec07110f9 0x217433b4a858a72 0x1ec426087aa8cef 0x8140b88a848f63))))) (q (q (q (q (w 0x231e18a88c682e3 0x14bc41785191375 0xf72542caf50e3a 0x17ce0cb80bf0be6) (w 0x2fd628c820b0aa9 0x2fde38e852f1376 0x2fda485c24b1215 0x2a1654284d915fa)) (q (w 0x2a1257ec06717b9 0x14c45624a858b8a 0xb7c29a89ba958b 0x12fc2484bdd9196) (w 0x2fde30185050c6e 0x2fe60cb82730de6 0x21e42998a350b79 0x168428c85171376))) (q (q (w 0x17142c1871d105e 0x2a14578870c946b 0x2ff60b986be97f7 0x1b0a5ffc5710e61) (w 0xb8c3504c018ae2 0x300e176815c85c7 0x2a5a602c0fd0249 0x14e44654a97899e)) (q (w 0x11dc4734c079376 0x2fe428287bb0992 0x190c3b985830b3a 0x11de0cb82730c06) (w 0xcac2bd828b0969 0x1c4426e853710ce 0x10ac21f8471032e 0x14e44dd44718826)))) (q (q (q (w 0xb7c38c8c0697f3 0x12464f384909813 0x180c31b8c090992 0x9be0cb880904de) (w 0x160c2d082df180d 0x9be238826f0e16 0x104c2d082bf08ed 0x188c3cf87730b06)) (q (w 0x9be2b883ed04de 0x2fc57a8b3f0d41 0x9be5fd857104de 0x189c3ce817b0d81) (w 0x1e9423a86c888e3 0x1e7423a86c088ef 0x180c31b84908c47 0x202426482bf04e6))) (q (q (w 0x104c23b8623032e 0x9bc5fd847107ba 0x11c459f862088e3 0x59c371426f84de) (w 0x11cc2b882e304aa 0x2362137c26f15ea 0x252c4bf42e38a7a 0x2ffa238c5830b3a)) (q (w 0x95a137c26f15ea 0x11de0508099044a 0x9ba248c60905fd 0x2d2c379426f8b86) (w 0x70e0e1851d06ea 0x9be2e1895f04dd 0x180e28e843f0b39 0x2f82311c4e91019)))))) (q (q (q (q (q (w 0x9be13786f395ea 0x4aa3b9c95f0e8d 0x9ba404c93b133e 0x2fa4465426f8b86) (w 0x168234ac6951297 0x219c171494b9296 0x267e15a82e085c7 0x239a179c1cd05e5)) (q (w 0x5ec35a47dd8fba 0x98c09b82bc93cf 0x147410288790ece 0x29625a5c5a30a3e) (w 0x222443d886517e2 0x1c740e18be90ece 0x70e2448ac70b06 0x10fc24c866f092d))) (q (q (w 0x2d2a337c59b0856 0x160c38e890f1196 0x222429b88e090cb 0x160c215843f0ece) (w 0x20c04683c69697 0x73c1a4804b06e6 0x1a344fd81210666 0x1ecc31383df061a)) (q (w 0x3f45c285a301fa 0xedc03d8bd08097 0x60c444868500da 0x160c38e88cb11aa) (w 0xbdc5a5804a811b 0x604354808d0b06 0x2fec0bd86cb08e6 0x12e13787510e72)))) (q (q (q (w 0x70c563866f10c9 0x1b2c025848909a6 0x27bc137875102f6 0x3f445e404b84de) (w 0x12c386408d85ee 0x9543d3404b84de 0x2f3c4b4862e8243 0x1e9c2e384370902)) (q (w 0xd4425283488387 0x236422987670766 0xf1e2e3887b10ce 0x48437581c3173d) (w 0x12e137804b094b 0x1b2c34284370df9 0x189e3d3816102d6 0x2d2c2c1868d0b45))) (q (q (w 0x22241db80988c5f 0x52446a8087027e 0x2d2c31786951196 0x1a14375806d01fa) (w 0x1c74246818302de 0x2fc35480b50b06 0x219209fc0c10d96 0x12242698ac71426)) (q (w 0x1b2c5fd813f0f66 0x4fe13787510182 0x7620a4c19504d5 0x4fc386419584d2) (w 0x1b2c0e1826f0096 0x9bc3a8804b0182 0x30620581388097 0x2c6058840d07a9))))) (q (q (q (q (w 0x4fe13188d1057a 0x25620e1c4630ea9 0xa7c5e941d984ba 0x102e2728b3a84d3) (w 0x2332317c5c7106d 0x11bc484466f897e 0x1a562e687168d1b 0x2e5a27dc4cd09f5)) (q (w 0x136456246fd854a 0x608480008e2f 0x22a2098c2d30261 0x17145ee4755854e) (w 0x69614f81a4906f 0x1422425c29f1095 0x640ca450989f2 0x9bc1518ab88033))) (q (q (w 0x21ec4f08a58832b 0x219626f8bac84df 0x65415385c31031 0x16745fb8272832b) (w 0x65c5738437057e 0x6043d348198b06 0x22a60ca88898d52 0x171c09086270dd5)) (q (w 0x4860ca88a908e6 0x117a313c5630539 0x1bf4090445f88aa 0x1c418146fd8096) (w 0x12c09082a5032a 0x27543d186ca8607 0x12ec3de816304b6 0x48415283030f9a)))) (q (q (q (w 0x1e9c3e2804b02aa 0x12340ca86fd0dd6 0x12e44ea8ad08607 0xc0c3d987c502aa) (w 0x12c09087a7054a 0x11c0284303832a 0x26244cd888b0676 0x18bc2e38071077e)) (q (w 0x1bf615284b90e3a 0x21e40db8031078d 0x71c5b381ef0412 0x1c7424684bb0f7a) (w 0x80c4e140318972 0xa9403880310f66 0x55418186fd0f9a 0x1f141f6804b0242))) (q (q (w 0x25545ec4031832a 0xe9c004404b85da 0x2ef44dd41218766 0x281c2e2871d146a) (w 0x6de0ca80310f9a 0x2222101c9b7105d 0x654018897104aa 0x20f2181c19513de)) (q (w 0x171c2c1884f032a 0x249c5ed43c78062 0x25744b2827d105e 0x1c7424683c70542) (w 0x171c018825d032a 0x9f40d5860e8dfb 0xa840ec89650ee2 0x1c7437e87b3078e)))))))))) (q (q (q (q (q (w 0x171c018825d032a 0x9f60ca83030f4e 0x21e445d819d0cb1 0x1ef40e3829505ea) (w 0x97414f81a50976 0x1f140aa871d0b1a 0x6dc13e81950062 0x55609981588063)) (q (w 0x1a220cac45d14e9 0x1ac20d2c17b0302 0x1aa205ec68f017a 0xbe453e41b78302) (w 0x17c092427d88de 0x134429b8a6e8607 0x22b41b243c78912 0x14645fa859e8d63))) (q (q (w 0x17140c3852f10f2 0x13343e0459f8b06 0xe9c59646fd8e66 0xc62b780308f47) (w 0x1a82417c8390f3d 0x1b6225ec69f097a 0x64450248398026 0x114c529484f831a)) (q (w 0x4c004830a9117 0x26443d848a9801e 0x159c13181708f63 0x71c43c8295119b) (w 0x1b864e686e091ab 0x113a413c82703bd 0x20343d3844f84aa 0x148c12b49098302)))) (q (q (q (w 0xf341c08a6312ae 0xc4c416807b0ad2 0x11fc37586cb08be 0xf04217816702e6) (w 0x1e243d3817d0d0a 0x60401884dd0562 0x6fa484ca851212 0x170c4a541bf806e)) (q (w 0x5ec344843d0b06 0xc434c868f1162 0x252e2c2897e924f 0x121c4b481db129e) (w 0x249c34e85d1085e 0xc448486a90d32 0xb40da4927950a 0x125c52782150b36))) (q (q (w 0x134418c88ab0af2 0x122448486a90d32 0x21420dac031124e 0xfaa2cdc0cd079a) (w 0x214619188dd005a 0x1fd62c1897d0fe9 0x2620dac56f0369 0x5460998151137e)) (q (w 0x1be2484c08902b9 0x22aa493c4230866 0x2e824aac48909a6 0x21943d3495989be) (w 0x120a4aec1b50302 0x6d44ae844f0ba2 0x2f0c3fa8bf8889f 0x113a241c42f0b8e))))) (q (q (q (w 0x1d40a8444f8ade 0x171c230826e82a3 0x2194354426f8b06 0x6d60da844f0ade) (w 0xc12227c0cd0e7d 0xc7c1b1800f0026 0x5a436a47f58646 0x137c3aa86ee90cb)) (q (w 0xf2c1b183068ddf 0xccc18d8313079a 0xd3c1a883e70656 0x634184475589ba) (w 0x15941e684b3128a 0xf9c1f58025067e 0x1e9a3aac4dd0eaa 0x2c844c0495d8ade))) (q (w 0x20dc4304965885e 0x9be217826e92fb 0x1d5a4bfc56f0ea1 0x15bc3544989857e) (w 0x1323 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,885524789128048197636),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,402911936814960925253344788205450859552786),(13,1135008823070654488),(14,9187550532977523703905),(15,936845489248256133),(19,8154397711225463095432),(24,16979255381),(37,67101729398243836627697809),(39,262470492037476332793191841836),(40,828756900778885270),(48,8560068465856640852101),(64,1035950524204638342),(70,9224453027224081391769),(72,113260906021007),(78,132506655056041),(82,7342691439533838475398),(88,117661972979867),(89,999908529354784903),(94,734172511369601045),(96,1004404982089474194),(115,954848893044170887),(116,954862087519273109),(118,954862087519248519),(119,9335174029560946065580),(121,136904701436071),(132,548888),(135,14429708423),(140,5111761501465224958596606862622853),(141,118211795779732),(142,92914571714612),(143,136901949825159),(144,123709689569413),(152,6678505075586893078685),(154,9224371956933029240979),(159,75566202618122521378521275),(161,101167217713285),(164,1387141674136084521),(168,557121078272726585324201902213),(170,8191340761509711290518),(178,86871887781905),(184,70126220951326327857029282),(188,86871888756833),(194,186922681524277),(195,139104396042430),(196,815235655193903188),(202,17181712591),(204,1387164214124453908),(205,1387164214124249093),(210,10470228065),(216,810742502202318980),(217,1026919682631073957),(218,1139537711398584407),(219,136349643374689),(221,2150190453584585897409895756611588),(223,1324114368627269641),(225,120410953269398),(228,1040432680335081607),(232,1035923583082487942),(235,99517144924293),(236,125906229338245),(237,1153060607123661005),(245,122060220711065),(249,277331515939669825596911108140),(253,119989023840511190087385094),(255,1711436585126027349),(257,1153060609606656188),(258,102266259734690),(262,633901773859715322775500136596),(264,851279296895164548),(265,71335072983970160288530573),(267,6678405983748827086872),(270,626470504595802700874704461969),(273,1153058409308160169),(276,97867676246166),(298,16980385951),(300,131953274978448),(301,8523422683936004055175),(308,127005741097110),(311,9335092956520309342367),(312,11363757328497979400212),(317,72544367756494956485927066),(318,137452846440607),(324,68725181423645),(347,1135011022027194523),(348,9261292448533922095272),(353,208915598639163),(357,208915598811181),(361,851279847053607069),(365,1139543211775533218),(366,9334867750697129189524),(369,9445872508401847091374),(374,105014904504479),(376,999901932285042838),(377,1040429382202810518),(384,103366241099924),(385,689133216293068933),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(391,940932357460450251106844975108),(392,89464348029142593159110694),(402,1026937276964839556),(411,999917328669024391),(413,1035945575865442438),(425,14499618272979467206722),(427,923326993851793540),(429,932334193106534532),(431,9298244508218461790415),(432,986377388634980484),(433,119860593524899),(434,10920981453922841731110),(436,1711436584656183373),(437,1711436583582441549),(444,923346238124040346),(447,127008962699433),(450,139103322226878),(451,13577312604388730724400),(452,69521425837986203972133014),(483,136904701681871),(490,981902380739747986),(504,123155906297881),(517,132506520756388),(548,208924121587804),(549,9187334316209507565592),(550,1139534965237235890),(551,64381941429492603098791988),(559,9150598493085333971064),(568,9445872508401713160412),(570,1531277205324603421),(571,72543223797123918272233608),(572,37783101295547712826540085),(577,9335092956520309342365),(581,15436906723),(584,228702579818544),(585,1391669466240679972),(586,9445858997602965242062),(594,139104864895072),(596,70427862038360933298143385),(597,4612172464368527114300),(606,8486529178192438960152),(637,1657391190910001193),(638,8486515681690362568854),(639,6567788573550717419548),(640,1085491220019667089),(641,1085498367181308063),(644,309519165997544756919495245870),(645,1013431426018943123),(646,8560316187477793742984),(647,1153054010859290829),(658,1135039063399366828),(659,5132068672287477190466748827205777),(660,1135039063399170220),(661,1035953266741813289),(670,1080995317645164718),(674,132506655137951),(683,8892402627796626940069),(685,9445818460808339390640),(709,1017933926738911410),(711,140754267414687),(714,9445818463007429730480),(715,1711436585126035509),(716,9482765988852080984242),(717,139102516387987),(719,1139543212447031458),(748,207261498900500),(749,9150598491985956544632),(750,208915598762037),(751,68725651185684),(752,1387177410411536409),(753,562996687229329433),(754,563000536660877337),(755,3547445),(756,563003285439946777),(757,1008926177124515936),(758,209460522156052),(759,3252519),(760,1116968032187777040),(761,3726656680787848798233),(762,3547433),(763,3318085),(764,1783483730783207455),(765,1819512527466643500),(766,8523427187534893187208),(767,7342632901535245418628),(768,169333179719700),(769,9445872513899338244253),(771,138553901154391),(773,21542936680),(774,3547457),(775,828761848782536854),(776,9445818464106941382829),(777,7859141721854412128389),(778,138000387637410),(779,1153054010859307153),(780,8265145769249180598430),(782,8523224517305122979973),(783,1878069770600489028),(784,810733705034899477),(785,16980582629),(786,1535796199994204252),(787,138001461330070),(788,563000536660934676),(789,7859209291242790887558),(790,80273342496875),(791,139104395993295),(792,3514709),(793,3416421),(794,3449189),(795,3481957),(796,16711983257),(798,117108659953811),(800,24764162152),(801,3481969),(802,101165338640517),(803,756685010740740136),(806,123709488251030),(807,123709958094993),(810,1026900988382969956),(811,954843394345042004),(812,103366442524836),(813,99517547618454),(814,118210788761747),(817,7932991765587738935428),(819,3383639),(823,13134545706772720951337),(824,657604719426961424),(827,1878056573507805204),(833,5608368697541545656344),(838,113811198828698),(842,132506252402833),(843,684627416702812184),(850,1008859096579031064),(855,139104194666718),(856,13171484230915407028262),(859,77681970380892765792043175),(860,1134987379439861884),(867,8264956580677139873888),(871,1085491220154384529),(875,16712081639),(876,711649014467035166),(880,9445872501804239716382),(883,1085494518890414276),(887,136904701190294),(889,1153058405884813364),(891,1080944183911415920),(892,981901280825409620),(893,963850593599782998),(894,1080956277666701417),(896,3837377668280903565332),(898,9335097462319832539309),(900,828760199112368275),(902,16644882519),(904,1026940575633997924),(906,1035908187637710950),(907,132506655146191),(909,9150598493086474805368),(911,66498779337645340180627590),(914,72844459150362295791755409),(915,1008886589873487968),(922,1085494517749563588),(927,810728206269186100),(934,139100368904345),(938,9187519001181854236820),(939,1387164214594281513),(941,1085493419378909320),(942,8523395679379461947524),(943,68915560935102388437680265),(944,8301958157414907936913),(945,1878056573977665577),(946,1153054010859290769),(947,1117012568181407864),(948,16980582553),(949,1085493419378417797),(950,1071983718196207782),(951,127008962560169),(952,1116976830361927800),(953,1153058405884919860),(954,1116972980930379896),(956,563009331076177956),(962,1044962122311188615),(970,99516943638678),(977,123709823770783),(983,132506654916774),(984,1080990369707925609),(988,1387137825308483604),(993,9335083949869669654692),(995,132506655170758),(997,1035923583082487951),(1001,828761848849604741),(1002,104465954152598),(1003,6936804533563372576901),(1004,779213455781740692),(1005,828761847507329157),(1006,13171484234767120597033),(1007,1387155418501259289),(1008,118211594543302),(1009,3416445),(1010,131401304367238),(1011,1071984270166614182),(1012,140753462083795),(1013,66498963570875804693971084),(1014,126458870366295),(1015,1153054011261821104),(1016,138003474981012),(1017,9445872506202152935572),(1018,1031444175731146949),(1019,118211594150041),(1020,6936791010669057171596),(1021,689133764974657566),(1022,123709488226454),(1023,117112082702469),(1024,37783101313563760603562032),(1025,1387141674135953433),(1026,169328347684889),(1027,139104932954332),(1028,6789212553379973234740),(1029,833250051756556328),(1030,16980582632),(1031,16980582631),(1032,1008874494305812576),(1033,3121461),(1034,7932847631706153353351),(1035,101166211129494),(1036,5192923324202576125837921675976724),(1037,101167016435862),(1038,3416405),(1039,1062975421309026473),(1040,7305671841799350550630),(1041,1044962120431952038),(1042,8338612924540942352408),(1043,257522055503875433703409877000),(1044,127008023134358),(1045,3449173),(1046,139102516822221),(1047,8486529217774857560160),(1048,1031448024155627655),(1049,1157556511042060466),(1050,123709487759495),(1051,1139543209560785053),(1052,65894058146376852752597022),(1053,140754200436920),(1054,136349912072312),(1055,169334790922293),(1056,120960574922900),(1057,140753663434972),(1058,16711491737),(1059,125908511531156),(1060,968383332164452484),(1061,7047471480609208246420),(1062,120960709206164),(1063,132506722295971),(1064,8560320698775479427205),(1065,169882935853116),(1066,8781650092015765151889),(1067,101715093651496),(1068,127557107761288),(1069,105015844151461),(1070,3416373),(1071,9445872508950931939516),(1072,9445872508949925167261),(1073,8892267487367984693388),(1074,810734800855269401),(1075,140754468593854),(1076,382843355278901268),(1077,118211594076295),(1078,990909029164490899),(1079,117111746961555),(1080,8855464059666629992472),(1081,936862535101046920),(1082,1071984270166769833),(1083,9224371949784257519766),(1084,12819202210),(1085,140754468716734),(1086,1044936279962443929),(1087,1153060607593250925),(1088,3449209),(1089,999917327125627030),(1090,1139534415481462938),(1091,140752589553823),(1092,136354475475064),(1093,1013432525396312088),(1094,12349366422),(1095,563009331076177940),(1096,563000534983155732),(1097,563003283292266521),(1098,14020088508101866258492),(1099,1711436584387575837),(1100,1017935026519163058),(1101,117111746961556),(1102,84122707067025),(1103,136901345706132),(1104,68725651185700),(1105,136901613223960),(1106,141303955292272),(1107,209460992057380),(1108,124809201172684),(1109,1044961022799683748),(1110,2924841),(1111,113260906135695),(1112,10604445793),(1113,2039977),(1114,140754468847838),(1115,828761849185280148),(1116,76171182117838041390874820),(1117,1139514621721690274),(1118,75566719199019676841795734),(1119,229256563753020),(1120,623994323909329235074650570885),(1121,127008022667411),(1122,10604380257),(1123,1139538264443338957),(1124,7674768858908179153032),(1125,1139514621251829917),(1126,8560329680132989329570),(1127,136901815607460),(1128,137454121795771),(1129,136901949825174),(1130,8560329682881768399010),(1131,1013430876867526815),(1132,140754468847806),(1133,122060220833942),(1134,8560320698775009263749),(1135,208915598770229),(1136,137454927200415),(1137,1031445275242373253),(1138,137454121820307),(1139,13577312604388730732585),(1140,7674552683927042113669),(1141,16712007833),(1142,563000536660877341),(1143,1711436585461653596),(1144,1441214007326769193),(1145,6494042135699504857224),(1146,963859941059395735),(1147,136905372786914),(1148,136904768397465),(1149,136901614051380),(1150,1153045214564843613),(1151,563009332753899545),(1152,4612194980716322660377),(1153,140754200363189),(1154,1044961022799618212),(1155,9335178533710396661980),(1156,8191286718314182787217),(1157,8892267488468435869832),(1158,1044962122512515238),(1159,127558852845743),(1160,963857191877664901),(1161,8117414164280441471121),(1162,70126220789195641760039074),(1163,1013428127752904902),(1164,123709756727494),(1165,69823804902881143901438114),(1166,14430027923),(1167,1117010915222388856),(1168,999917328065093785),(1169,16711983288),(1170,562996686692261913),(1171,9335065932723455115348),(1172,1076464776895651990),(1173,1071984270167023791),(1174,16711999672),(1175,69521167673649961417113753),(1176,69521019982594984262156422),(1177,101166278189191),(1178,140754468741325),(1179,118209849352345),(1180,69520245219349387025907865),(1181,101165607100549),(1182,136904701681848),(1183,1040435979876712623),(1184,846777897163235461),(1185,9445872513900143747260),(1186,1044962122310688903),(1187,959382182505652377),(1188,9445804949457486725286),(1189,77380587588826833874542796),(1190,123709488152726),(1191,981897982155882520),(1192,1080989266169765993),(1193,1040432680938946695),(1194,127008962683044),(1195,614081130122138649675026276472),(1196,16711999657),(1197,131403989008559),(1198,136354475016279),(1199,17181909221),(1200,1044962121102721159),(1201,123709689569415),(1202,9445872508401511735444),(1203,792725353370058887),(1204,140752589652175),(1205,1071984270167023814),(1206,9445818455308029493410),(1207,1135033560404377661),(1208,12148007065),(1209,1130533264211607716),(1210,125355601207437),(1211,136905372737720),(1212,4612194980714644938793),(1213,123710025072775),(1214,9445872508949924954269),(1215,136351522152500),(1216,77380587588826834210037908),(1217,9445818456959444689053),(1218,828760199515095190),(1219,7859069664260307075112),(1220,1387212595857367081),(1221,122060220457095),(1222,8855464075059792781364),(1223,8855464092651978825812),(1224,136349643104280),(1225,98966516506685),(1226,12752191651),(1227,9445818456959444811983),(1228,5192923331761425261497770068058322),(1230,1878069771674361916),(1231,860291444757594268),(1232,1153058959735447742),(1233,132506655146153),(1234,55617155535879190158082183),(1235,564567155771016743521914953876),(1236,1531274456545337369),(1237,127008694296791),(1238,1153060607257723039),(1239,9150589481488167305336),(1240,990910129817165981),(1241,14430150815),(1242,936862535100989575),(1244,14430126287),(1245,1153060608801079458),(1246,132506655170726),(1247,1013429776952729733),(1248,968383331761438748),(1249,101166412406934),(1250,208924121587772),(1251,1878069771674361948),(1252,138553901154425),(1253,103366241058964),(1255,139104395968671),(1256,127008492937429),(1257,139104396099806),(1259,139104194642110),(1260,89617714692196),(1261,1139543212782575778),(1262,140754468659359),(1263,1135029716073283614),(1265,132506655146199),(1266,138551283908638),(1267,98966516277300),(1268,1603340298196131876),(1269,16711983273),(1270,108312969494662),(1271,136350046027873),(1272,76171551124778208997392574),(1273,127008023158934),(1274,1085494517078237350),(1275,968378385436033183),(1276,76170591758968490734878868),(1277,9150292209824074612856),(1278,139104395952316),(1279,8043748802220791185540),(1280,75566645376010738036424871),(1281,126458199482454),(1282,1085495069049110694),(1283,139104395632813),(1284,981902380337037398),(1285,4219251282054889266484086431613062),(1286,1085494518689226902),(1287,132506655113431),(1288,14430126215),(1290,1117025213370474616),(1291,16712081640),(1292,139103389237426),(1293,8781695141205238923414),(1294,76171182117838041390612644),(1295,1004420928631373854),(1296,118209849475231),(1297,16711999641),(1298,139104932839614),(1299,1085497268072390852),(1300,55617266207344130883035289),(1301,70126220933327874010955926),(1302,1040449725516660871),(1303,1878060425221546052),(1304,564557484106178380711255556244),(1305,1080983771162443888),(1307,9445872508952140120269),(1308,118211795656837),(1309,127557107327109),(1310,127008492937366),(1311,1044949476047986823),(1312,9335047910074916995096),(1313,72544109475047531231707272),(1314,127557309087877),(1315,8560316187478465282246),(1316,959382182505652371),(1317,69521167678161807784345734),(1318,17181909173),(1319,626467786025566774630070681732),(1320,9445872508401847353550),(1322,131956831289431),(1323,14899929223),(1324,77380587633858430155210914),(1325,118209849499807),(1326,8117490733720443977873),(1327,1153060609002741965),(1328,8892267488468435869836),(1330,64382089111547529435299997),(1331,55617081717386495296446597),(1332,14698602694),(1333,132506655146182),(1334,9187550532977523704007),(1335,1121527164670107874),(1336,981886983952621719),(1337,14899929235),(1339,815244451555491975),(1340,139104932864184),(1341,16711950520),(1343,5192923331761425261500518847054021),(1344,828760198239912071),(1345,122060220809369),(1347,77380587593332633129058480),(1348,968382783885197465),(1349,995408230879887496),(1350,1080995317846433966),(1351,13577312604388730871825),(1352,7785255666367503343748),(1353,9445732866023583219874),(1354,101165338624135),(1355,1085497268072390820),(1356,1121526065091354820),(1357,6457112614357020278920),(1358,118211795796118),(1359,7859128219301800099880),(1360,959382183109771397),(1361,8486358059002610696360),(1362,120960709206212),(1363,1126030763625906338),(1364,125908847075538),(1365,9445818463007429894320),(1366,8449437547608159789189),(1367,13134590746619634556964),(1368,140753663434974),(1369,1126026915805282482),(1370,563012082606710825),(1371,120960574963845),(1372,16980582584),(1373,1153054010859307228),(1374,1139537714419056847),(1375,120960574529669),(1376,1711436584387518493),(1377,122060220833945),(1379,127558852821199),(1380,6789217068525815013509),(1381,1153058959735447774),(1382,544759511306613043529272934533),(1383,1153054010859184318),(1385,169330495365149),(1386,70126147164355531113824388),(1387,828755250437603476),(1388,125908377288852),(1389,103915929854108),(1390,1153052361591603359),(1391,127008694263961),(1392,981897982156111924),(1393,815237304728928284),(1394,139104932823228),(1396,1153045214564835473),(1397,2924853),(1398,118211594543254),(1399,9187325324955051303060),(1400,2040049),(1401,1135026966690889852),(1402,17181909223),(1403,117112082899092),(1404,1139534415078768836),(1405,16712007905),(1406,1116976830026424440),(1407,140754200355045),(1408,122060220809351),(1409,122060220833927),(1410,1950127363832848409),(1411,136905372795105),(1412,118211594215559),(1413,103366241099940),(1414,1135030815786934396),(1415,139102651064525),(1416,1139527817807241369),(1417,1139528917520195737),(1418,1085495067438252168),(1419,1044962120297414791),(1420,138003609215111),(1421,16712081592),(1422,123709958095053),(1423,120960574496901),(1424,125908847075476),(1425,1031445275242569881),(1426,1153045214430683344),(1427,120960574455955),(1428,77380144857966262831538351),(1429,125908376821907),(1431,118211594469529),(1432,139104060448988),(1433,990909029970133125),(1434,936857587298803845),(1435,1071984270166909094),(1436,140754199945369),(1438,1035947774888738918),(1439,17181909145),(1440,968375086901149849),(1441,17181909233),(1442,16980582641),(1443,8892253978219175354504),(1444,1085493418707820751),(1446,1044962121103302792),(1447,7933032305682778628231),(1448,84122707067015),(1449,16711950517),(1450,125908847091925),(1451,14698602646),(1452,1062977070777917636),(1453,122060489285782),(1454,101167217819798),(1455,70126147096801536703266948),(1456,9335169517714511872120),(1457,101165338615944),(1458,959367885968441477),(1460,101165338640519),(1461,101167217795220),(1462,139104396026076),(1463,8781650096413811916950),(1464,828748653367836805),(1465,1117016417612955768),(1466,123709488152729),(1467,7859141737249454194841),(1468,132506655170775),(1469,968375085223190663),(1470,101165741318280),(1471,9482747977752777605343),(1472,1531292599292960788),(1473,7933059319581075726472),(1475,70124486754712069675851909),(1476,104465752727702),(1477,118209849270408),(1478,8892344050210917433480),(1479,1044958821762605192),(1480,60150036978056947540492422),(1481,1139534415213011140),(1482,120960709206149),(1484,9335178522163913654445),(1485,76171551124783157739258078),(1486,8560320698774741164228),(1489,1153060607592603709),(1490,981897982156013608),(1491,139104932864153),(1492,59243416400319521383055493),(1493,104465954152614),(1495,67102983902946036624310416),(1496,623978001639660807331530440857),(1497,1044949476048052369),(1498,1387177408263913492),(1499,1062975419496824969),(1500,756690507694317608),(1501,8264952076524132671509),(1503,85771570872345),(1504,83572547641368),(1505,1139534412461129885),(1506,1153060607727730850),(1507,1139534415682830498),(1508,8264848494286016135264),(1509,136905372786917),(1510,9335065932723052249140),(1514,8523224517304854429828),(1515,619027450555899340452879679642),(1516,67101803230257777141325974),(1519,1116980128896811128),(1521,8560325195776425787526),(1522,1035908187637710935),(1523,136349911810145),(1525,98966247841844),(1526,105016045478050),(1527,467996952005378106702003716232),(1529,1044961022799421573),(1534,123155772080153),(1535,126455112196136),(1536,126454306889756),(1537,8191129076934062030990),(1538,87421443276936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570439,get4 s2570439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac0128c050fd5 0x90c1228672804b 0x91604180988057 0xdbe1b7838f001d) (w 0x266e2e9842f1085 0xc642728b5915b1 0xf2c1f249b78a22 0x23dc38749cd884e)) (q (w 0x2bac13948f78322 0x27562298aca84e7 0x278621384390bd5 0x392509c3a708f9) (w 0xecc23e4a358146 0x836217820c94a7 0x2af2531c3630611 0x184443c4a7588ba))) (q (q (w 0x4941e68a9094fb 0xc12542cb1f07ce 0x2a141f580fb01ea 0x3ee06a843d163e) (w 0xd22125c24b0409 0x7344114a8580da 0x13ee27d87c09047 0x1eda55ec0d507d5)) (q (w 0x13b41a84ac5830e 0x2d32568c31900e2 0xc641a54ae78756 0x13b44554aeb89da) (w 0x1a8426086a6963f 0x2cee0048308965b 0xd1a5a5c0d916bd 0xa7201fc351007e)))) (q (q (q (w 0xed40044b4d821a 0x73c5a64b598752 0x71c14f8baa969b 0x12fc3ee8aae96cf) (w 0x2e161c9853c8fbb 0x189c1ff822d095a 0x2e5e2de85bf0ac2 0x28a412388f303cd)) (q (w 0x1ac00380750346 0x2743c942478556 0x131c39987b70f82 0x2e7e2b7856d0996) (w 0xfda414c1051051 0xdfc3d64ba188b2 0x1bf63e086fd098e 0x1d2c36289b10f05))) (q (q (w 0x237c1668413082e 0x2b143e489c50892 0x1b92224c79309f2 0x1bf2362c2f702de) (w 0x2e7c3d646fd96f2 0x157c4f146fd8dfa 0x11643db85cd1596 0x15d4328864309f6)) (q (w 0x1b940b386a2938b 0x2e7e0888105158b 0x1b142244bab8f26 0x19443f1864309f6) (w 0x27143d085750c96 0x138425944498f26 0x71c14e8567065e 0x16dc25a44fb8e66))))) (q (q (q (q (w 0xcbc27086c59456 0x112439981c709f6 0x1edc3c986fd1756 0x15e42d683f88893) (w 0x2b1227dc5690fce 0x13ec14c82290552 0x11243e287b70f26 0x11243e284dd09f7)) (q (w 0x1ac44f446fd8f6e 0x135c3d687c1032e 0x135e0dc873309a2 0xfec2bc856516fd) (w 0x1bf407984d707fa 0x1f143db87930dde 0x59c37244d78892 0xa342de46b18222))) (q (q (w 0x1bbe22c85810dcb 0x135e3c98b9f09ad 0x1d2c37ec2a31259 0x11243e287b709ae) (w 0x1f060c087a089af 0x3cc47586a3129a 0x135c25c8b9f09f6 0x1edc3c984490f8a)) (q (w 0x16f41468a7a8893 0x13ee2e584d78ac2 0x27a431b866111bd 0x234a31bc4f9032e) (w 0x1d2c3ca865b0d6e 0x1ccc25f857d0c6e 0x128431c87ad1166 0xaa455c87c9020a)))) (q (q (q (w 0x184e03386128c6f 0x1122358c6b10c99 0x29ec3e046b78ada 0x177235bc6b70f8a) (w 0x1f122eec64b0fc6 0x60435147338ada 0x3c004862c8f5b 0x29cc5ad8a590866)) (q (w 0x116443d85830e26 0x171c43d839305ea 0x18b64a684590d5e 0x1d2a389c2a30e65) (w 0x18b43e4871311fe 0x116427c88db0f06 0xfcc358462d8f42 0x1c4e1e483f68d63))) (q (q (w 0x1ac41fb84fb0e65 0x1eb43d0862d08b2 0x11243c986a30d6e 0x15b431b87c489f7) (w 0x11263c9844909f6 0xc1227dc53112d5 0x1374257462d948a 0x1ac628288de8c6f)) (q (w 0x1ade3d485d50f9d 0xf92399cafb0e59 0xa723c1c3eb1696 0x15c43c047a1820a) (w 0x141c26485428f5b 0x1f062e38a508f6f 0x1dea3e2c4230901 0x6442b548ff8ade)))))) (q (q (q (q (q (w 0x59c336496b831e 0x12414e49c582fa 0x1d04018874293d3 0x29462b787029457) (w 0x284a52cc32907ed 0x128c2454a1388ae 0x296622b8a588947 0x295c5398a450611)) (q (w 0x115c1d3832914b2 0xc144ff86e6958b 0x4c0048a33167a 0xc437c4b4b801e) (w 0x159425b4b7f9412 0x115c5744b9f87ee 0x2eae22887c495d3 0x2eb618c84ed093d))) (q (q (w 0x2ef629b8335095d 0x2f3e089810b0609 0x24a401c2d11005 0xe12049c1530732) (w 0x160c2d1438588b2 0x122426884ae8733 0x2f4e036867497a3 0x26f63e380491379)) (q (w 0xfda0a4c2cf0291 0x29ea167c3070612 0x16c44c54bdb8552 0xa64469857d0312) (w 0x2f76154825d020a 0x234c5ee88b710f1 0xaa437f877b020a 0x26c33c4bdd84ba)))) (q (q (q (w 0x1f74115839f0746 0x13743c0893903a2 0x8c394877f0a0e 0x195c0f181d90052) (w 0x1e1c3c580f7052a 0x17242e1860f10f2 0x23e45ed877d0dfe 0x64c54088b7149a)) (q (w 0xa612e82a90502 0x39c14c81cf0f59 0xaa401480d30312 0x126a014cbdd04ba) (w 0xaa458d40e789a2 0x2ad431c877e83c7 0x1d041548ab90f16 0x1e1c42287290052))) (q (q (w 0xb2417f402983c6 0x2a0605181148fbb 0x2c6e0c681910965 0x2b825eec703065e) (w 0x18b25f0c46908c6 0xcbc46183471612 0x2c262b787428c5b 0xd8a56ac4e315a9)) (q (w 0x1fa45d04be9884a 0x63425b4bf188b2 0x7dc5d84bf58322 0x2ec6100818b031e) (w 0x287249bc2a9126d 0x163455a870b09a2 0x1c640c8818b03ee 0x2ec40188188943b))))) (q (q (q (q (w 0x340c782ad0502 0x62649b87030316 0x24de49b85710e05 0x1c7247bc71d11ee) (w 0x21f249bc68f126e 0x1c8226fc2af09be 0x137c3238a1d101e 0x1cfc47b89370e1e)) (q (w 0x44347871d0312 0x2a5a0c4c00d000e 0xf244b544df8a22 0x24de21a8be890fb) (w 0x1aba43ec58310f9 0x16dc1fe496b88b2 0x6340c787a1020a 0x1c008856f0df6))) (q (q (w 0x15bc37d832f001a 0x1c3c00680070022 0x29441978bf4943b 0x15b4387c70f143a) (w 0x160c2e28942943b 0x2c7621a8b1c952f 0x5741ca839b16dd 0x7ee05c81fa872b)) (q (w 0x6263478a1d0311 0x6440c584e51155 0x204e4098ac0943b 0x14a40c8818b1209) (w 0x275c2eb49058932 0x7dc48249d78b7e 0x1bd2482c1910316 0x2d405f80bd05ba)))) (q (q (q (w 0x2f608b818b031e 0x1c5216ec1810311 0x13a44824ac18ada 0x2dbe21883ea920b) (w 0x1c1a5d8c45911b5 0x2fa626e82dd15f6 0xb741518a7b0e0d 0x2fde1538a7a97eb)) (q (w 0x2ad437882dd0e0e 0x443908bf50e7e 0x24125fac00d000e 0x1c2e5fa870b0a7e) (w 0x10bc238c95f08e1 0x1c1c38585d10a7e 0x2064170490585ba 0x2fa438a820103ee))) (q (q (w 0x2f416e87070ba2 0x241437f870b0312 0x44003800d0e7e 0x1c2c0fb853f01de) (w 0x3400380110caa 0x2f415386f0817b 0x1c2c16e870714f2 0xb7438385d112be)) (q (w 0x1c2c2e88a4d0e16 0x1dd205ec2dd0e0e 0x141c25540ef8ade 0x806088822883ef) (w 0x59c368818d031e 0x1dd40c7ca510312 0x4400380bd05bb 0x44402540bd801a))))))) (q (q (q (q (q (q (w 0x116405e82ce85c3 0xc1c23683fe8dff 0x1b643fd80bd0612 0x17ac0c0816f129e) (w 0xd5c1ad83610dfe 0x164a37fc3ed017a 0xc1c5974415882a 0x11b4167470b8612)) (q (w 0x206612e8a188ff7 0x2822482c0790289 0xd6c37f8b2f8ade 0x2fa605e836106ae) (w 0x1c445fac4e91171 0x14fc5f48767156a 0xd6c18283610616 0x2fe62c680bd06ae))) (q (q (w 0x2dfa5fdcab50ca9 0xc145fc86b915f2 0xd5c1ad86ff0612 0x2fea57cc0bd06c2) (w 0x14fc5bf86b917ea 0xd6c37f83050616 0x2fe605e836106ae 0x19540cb85ed11dd)) (q (w 0xc2c29f858d17ea 0x104c1f480b506ae 0x2f4182830907ca 0x5ec00a45ed97f2) (w 0xf942f686b9087a 0x17ac184830517f2 0xd841ab835b15f2 0x1bfc50480ef017a)))) (q (q (q (w 0x2f41ab835b06c2 0x1bfc2b88a088bdb 0x2f41ab835b06c2 0x208605e83071042) (w 0x15ea2f6c5ed0c8e 0x15ee31b84dd1066 0x1b409e815b0229 0x7d4115834905ca)) (q (w 0xa545518671073e 0x16ac54788e7052e 0x191c37f857d0b52 0xae42bd8a7b0bd6) (w 0x208429f830517ea 0x1cfc151825d0ad6 0xd5c1ad83610bda 0xc2c05e83070612))) (q (q (w 0x2abc0c9889f119e 0x18d4321857b0e2a 0x974477865f0cc2 0x2fd432a85070546) (w 0xc2c29f8be90ece 0xd841848307060a 0x1cfc05e835706b6 0x1cfa09ec58d0bda)) (q (w 0x105c2f585ed16a6 0xc2418283e50cae 0x2f41ab835b06c2 0x2824077813d0826) (w 0xd5c1ad83610dfe 0x1664526413d817a 0x2dfc3b383e504ba 0xc2c09e86b90ade))))) (q (q (q (q (w 0x1bfc5048309060a 0x2f41ab835b06c2 0x2fd209ec5ed0e7e 0x13243b387111032) (w 0x2084323813d099a 0xc2c29f85ed0e7e 0xd5c1ad830506c2 0xa7209ec0bd0612)) (q (w 0x79a15cc04710f2 0x1f120f3c29f038a 0x2e7445c42e58b8e 0x8c1a5457b868e) (w 0x125c10a83730362 0x3641f445999172 0x31c06b86fa8b53 0x17b60808a768b57))) (q (q (w 0x18d607b81010df5 0x18de51980090279 0x19861d989630026 0x12044b4848708a6) (w 0x15c12247118b96 0x8361068980848b 0x15841bb8a7f0af1 0x1f161f383eb0fe6)) (q (w 0x2d7a27dc33509f5 0x2d6a3f9cad90632 0x90c3ee446588ca 0x20861398aae9033) (w 0xff24c0c42d1171 0x221cbc393072e 0x245a519c43b0852 0xaac56b4917866a)))) (q (q (q (w 0x143e216850e94ef 0x29fe05180ab0289 0x4e2138c0bb04e1 0xf345244aaf880e) (w 0xccc02b834a9493 0x51c15b814c8697 0xade0cb8700828f 0x11f2380c45116b5)) (q (w 0x39a56bc3ad0baa 0x179c30040e78912 0xcbc3734af98ca6 0x16a618d85a8973b) (w 0x2dba5f4c42907cd 0x10c423f4b6f81aa 0x12245368bd097f3 0xb4053830694db))) (q (q (w 0x156e2e6855a97a3 0x1b525fdc5cb15e9 0x19340888c0582ce 0x301e53d88a30ac2) (w 0xa341cb84ef0a79 0x301c2de85b905ea 0x11642e58a7b17f6 0x146c2ca4c0795f6)) (q (w 0x302e07c83fa9813 0x30361aa835d0885 0x27fe4ff83290011 0x10041c6837115c1) (w 0xeec1d78ae0981f 0xd6421a8acc9823 0x304e0688124959b 0x1d0a119c2330129)))))) (q (q (q (q (q (w 0x305e3a48c158ae2 0x23a260cc8fb0af9 0x21ce03383ab10e6 0x1bca474ca23182d) (w 0x1d4a379c7530b86 0x128c1fd4c178c46 0x160c143828d0ad6 0x1d4c2e1857d0af2)) (q (w 0x2b82143cc170792 0x28944338463161e 0xa1e3a985c3050e 0xa1e14386f30e85) (w 0x1d4c1438c071455 0x15f60b786d48947 0x128e251874505ee 0xe1436a816f0e89))) (q (q (w 0xa1c51584a3135a 0x392143c7530b86 0x22b40ee44a38006 0x42c39f41dd891e) (w 0x114460846f38226 0x2b82240c481090e 0x12042128ae9086a 0x219e522873e8903)) (q (w 0x15842bc8a8d07ed 0x10242b548ad8b7a 0x28c05383f90813 0x2b6056856a944b) (w 0x1fd4515c513144d 0x2ba62b68748951b 0xffa608cbe107f1 0xe6c1194c178222)))) (q (q (q (w 0xe6e60286928467 0x5b434989210da9 0xeac3a2867502fe 0xe2c5848c0f074e) (w 0x303c0828b5a82db 0x5b41b88ae11612 0x5fc0ba869282ff 0x2f3421587450d6a)) (q (w 0x5b61b8816d15c2 0x5d61d389ab15c1 0x5fe60789d11611 0xcbc220840307ed) (w 0x5fc2b7874302ea 0x5b60b68371181e 0x17020bfc9c70c95 0x1fa43f0427b84f6))) (q (q (w 0x5b60b68ae88807 0x264c3108629050d 0x104c21084250e82 0x1d443a28bdb050e) (w 0xe9c570462982da 0x18a63a283710c52 0x1f861c7838b0805 0x18a23f4c0ff16b5)) (q (w 0xfb447449938302 0x5b43a889930d26 0x2026036880891d3 0xd741c587130881) (w 0x1fa436a499386e2 0x2b840c0816f0d26 0x11cc47487431326 0x1d44143858d0c52))))) (q (q (q (q (w 0x5b6607837102da 0x2272314c56d0ea1 0xa441ff47e981fe 0x16c1a442918ad2) (w 0x2c24088839a91d3 0xe6e2c682870ea2 0x264e2e383c1110d 0x1ad433a85c70901)) (q (w 0x5bc0b0816b0e8a 0x163414387511612 0x2c24082839a8903 0xe6e2c682870ea2) (w 0x1d1436a89930ce9 0x264e0c0816702fa 0x2a424e3c4590f81 0x3444f34a9180ce))) (q (q (w 0x4f43e081250e8a 0xf44194832f1522 0x11b43fb810f07fa 0x264c34984810daa) (w 0x1d4458486f50736 0xe6e29f858d050e 0x120618b807d0701 0xa1c3a88acb15d1)) (q (w 0x1d3c2e285830b1a 0x14bc57446d58736 0xe6c3a785c5146e 0x1f062c682870ea2) (w 0x2f843e084d915d1 0xa1c3a88b090daa 0xe6e1cd874f0b1a 0x1b56299846913a5)))) (q (q (q (w 0xa6227dc4cf09f5 0x2baa3e0c2650216 0x21b24c9c05d065a 0xf24435486d8632) (w 0xd240b683e490d7 0xec5808be10626 0x5b61e4833110d6 0x492435ca2f0c7d)) (q (w 0x5b418349d381aa 0x304457b80d90192 0xf2408283fb0dea 0x37e06f844e82db) (w 0x2c0c46d80a3060d 0x2c251444f8e26 0xf9405284108947 0x28be2c38494814b))) (q (q (w 0x1d4a51bc5c514bd 0x113c4264a5f8736 0x2f12575c3c9156e 0x2f3c4f94b038b8a) (w 0x1f8c1654bcd8636 0xedc12242cb8c96 0x84e1098380848b 0x2f8634d80bb0d79)) (q (w 0x2bca4c8c9910d35 0x1e6a602c7a308aa 0xccc3c24c0f8ade 0x22661e988989823) (w 0xa7260dc879027d 0x8c60e6892b0462 0x122414e82b51835 0x15840fc801104ba)))))))) (q (q (q (q (q (q (q (w 0x24ae05783d1079a 0x97415a828b04fd 0x14a438b8012856b 0x9dc24d849906ee) (w 0x122409f87d505aa 0xf441e6856103f2 0x24aa057c3d3015e 0x2be05480af056a)) (q (w 0x97405786150ad5 0x7e40fe80110912 0x2b1c2c38012815f 0x86414180a90ad6) (w 0x6ac24d849906ee 0x97424481cd040a 0x15aa09fc0af0022 0x28c054829d0b66))) (q (q (w 0x122409f84b104ba 0x126410c8282827f 0x243c10241fd8356 0x44057813f03fa) (w 0x1baa057c25d0912 0x2fcc183413f8ade 0x12bc0c681cf0433 0xad605784890962)) (q (w 0x21e405888bb17ad 0x1c1450c85830a72 0x2c615a825d0912 0x22e424c8c1113d9) (w 0x15ac1ea83590a52 0x2bc12e84890c2a 0x2c615a852f0162 0x126c0178c110609)))) (q (q (q (w 0x97424481ab03fa 0x2c605882b5815e 0x8c425980470431 0x97424480b1039a) (w 0x2f44ec40b1815e 0x128424680b10433 0x2f450e87188163 0x126c46e83048463)) (q (w 0x73c18381af0e0b 0x2bc24484b1095e 0x1bda38bc0b10462 0x1c140d7813d827a) (w 0x7f41f1849a8e0b 0x16cc43c856b0356 0x73c2598047053a 0x2bc12e84890e0a))) (q (q (w 0x7f638b80b10462 0x125c2a4890301dd 0x30445f983190df6 0x1224058871703fa) (w 0xce43c240b1815e 0xb54298852883fb 0xc8414184990012 0x1224182802f13da)) (q (w 0x1bfc29786f685ab 0x162c16a849b035e 0x2c6c0e682b5040a 0x2bc12e84b3095e) (w 0xcbc24480b103fa 0x2f438c40af8162 0x2f61e7844c8163 0x17fa15ac3bb013d))))) (q (q (q (q (w 0x9740ec82a10e12 0xce62b7869a85ab 0x168a1f1c5891235 0x15bc36e444d8872) (w 0x15262b7872a8a63 0x254a2c5c1670d59 0x22dc4c245b38202 0x37409e46f784ba)) (q (w 0xc434d47058196 0x6ac3e147098d32 0x12dc2db829c8357 0x2be26980ae8b6f) (w 0x1c5e33e816b0dbd 0x1fd424b471982f2 0x1f4414486ca8f0b 0x1fd658487508f87))) (q (q (w 0x1e623e1c7c30f11 0x128a481c7890062 0xf2c1f483e50852 0x32406c835a9237) (w 0x216e131885a9257 0x5c24ecc1770d95 0x29b20b8c55f0b12 0x10b43b34a1d89a2)) (q (w 0x213c0584a6d8842 0x24e1178092909f 0x8be38788f70161 0x2782387c42f124d) (w 0x41431a48f7885e 0xb9622982e48c6b 0x37a0c5c18b17a1 0x10b452940df81c2)))) (q (q (q (w 0x8362e8820c924f 0x1f824f0c3d11815 0x11bc1ca47e188d2 0x2b360028acc872b) (w 0x100a0bac3b302e9 0x157c1f1440388d2 0xd8e1b18b4a87c7 0xada316c18d0c59)) (q (w 0x2dac37b42b7897e 0x960178024897f 0x28404c82250129 0x1bde1df855a805f) (w 0x1d4a58dc4c10f7d 0x22fa5a5c6ab017e 0x1f3a1ecc2c907b2 0x301423f48bf9636))) (q (q (w 0x28ae18a8a2a9637 0x27562e6858713a9 0x21e25b5c87912d9 0x884258418f831e) (w 0xd8a110c55f0c2a 0x2e7427d89ab062a 0x221a27dc53f0942 0x15bc3e84bd18b9a)) (q (w 0x2f1e22c8bc697af 0x126a602c51b0701 0x2612605c4d3063a 0x40c3934c1b820a) (w 0x1ec1224c1d81f2 0x2c9e0668b26848b 0x10dc4b482e51679 0x1e442b787bd0ba2)))))) (q (q (q (q (q (w 0x15bc3de85d103b6 0x121c3c880310f02 0x15bc3de84370ba2 0x307e22c81db8f22) (w 0x307c23e83b9138d 0x307e0ed843706aa 0x2eac60f8a131679 0x76e2e381db086e)) (q (w 0x55260fc1130539 0x13bc5834c2188ce 0x161c1a086ee960f 0x1f845798b5b1232) (w 0xd062e5845908fa 0x2e82372c5610dc9 0x11642e583fd09ae 0x1bbe5ed86aa89af))) (q (q (w 0x172c1978af10929 0x12561aa84d708b2 0x22b401981f50365 0xa3407486b90b7e) (w 0x10d41be8a4d14e6 0x2c1c19e834508fa 0x172c4af8927161a 0x29ec1ac86ef022e)) (q (w 0x2bec27a85610c9a 0x135c22c84951632 0x1ff43728a588367 0x2bcc2e58a7b08b2) (w 0x1c04222433d884a 0x27fc1fb434591b6 0xa342de85610b0e 0xd1422c85cb14f6)))) (q (q (q (w 0xd0422c8721067a 0x15c43cd41b38366 0x172c39d82230f7e 0x88e39d82a70366) (w 0x2c3219ec0671825 0xd063aa83e70796 0xd161a38375148d 0x1f3a143cb53050d)) (q (w 0x125623986b71686 0xc341a8804d104d 0x90c264819710d2 0x135c26e860689af) (w 0x12540be86870782 0x1e6c1118bdb0d56 0x2c6c12286b889af 0x1b3431e8431157e))) (q (q (w 0x1aac0b381730dda 0x5f434383c117b6 0x135c3c58bdb0d56 0x141ac83d489af) (w 0x13a42b28b5f17ea 0x1b962748afa8d6f 0x6cc14384d70f6a 0x179c00c87568367)) (q (w 0xc34337863b0bea 0x2c841f582430f6a 0x2ec3c586cd0862 0x1f243a98b4b016e) (w 0x2d45ed86ab0eee 0x125411184c30366 0x1b3421883408033 0x1d4c5a580bb0f16))))) (q (q (q (q (w 0x2d45ed86ab0dfa 0x643df40b78366 0x27fa00ccb53016e 0x109420840b7963a) (w 0x108455441b38266 0x16c414b42238796 0x15dc4988a57050f 0x2f5a1a0c4dd0ad2)) (q (w 0x4cc13d44118032 0x119c2de427b8b0e 0x6043d444678b0e 0x288c35544118822) (w 0x2f5c208c6070822 0x130e1978bb2892b 0x12244aa83190b31 0x40c07c86b889af))) (q (q (w 0x1ae44a989c88aef 0x306c25f8ac9018e 0x12543cd81050e42 0x31c2ff459984ba) (w 0x1662303c25d01ae 0x198a00dc1170036 0xaac06386b90662 0x41453b45778aee)) (q (w 0x15da2ccc4950f36 0x166424a879b01ae 0x16660818b688aef 0x18ee07c83d10c99) (w 0x41412e83410951 0x2ce415685770e42 0x1f4424a879b11f2 0xefc5e8401b8036)))) (q (q (q (w 0xd062368864855b 0x2742254c5cd1575 0xd044e8457788b2 0x5b434985770e8a) (w 0x5b63a487411612 0x1d1422c817508fd 0x15cc3fa8413082e 0xd040bf85748683)) (q (w 0x297c3a484c902da 0xc3443587b682db 0x159425a83e50a5a 0x1cfc1998c11039e) (w 0x132455f84dd164e 0x1ad420987410a0e 0x5fe1218a5f0836 0x1d240bf8bfb0e89))) (q (q (w 0x1d420bfc16d0ea2 0xd2c06f434197f6 0x28fa1a5c89b0626 0xc340ee45778666) (w 0xd3c1a381b9009a 0x2b8429b832b096a 0x15dc06f87550852 0xe8c33a84dd0696)) (q (w 0x297c28384c9073e 0x279c40087410ea2 0x13240bf83410e8a 0x5b41218a5f0a0e) (w 0x5b41a040df8e92 0x6043a2417f8e92 0x5fe349817f03bb 0xd44186862507b5))))))) (q (q (q (q (q (q (w 0x1d1420b83a317a6 0x297c1cf817f17b6 0x5b43a880df09ba 0x105c400417f8e92) (w 0x13241218bdb0e8a 0x20021a0ca5f0a0e 0x297c28384c90486 0xd2c20987108697)) (q (w 0xd0434981810e8a 0x5b43a880df02fe 0x5b62b680df8a7e 0x104c20b8abd0e81) (w 0x279c451880882ff 0x141c5478675022e 0x2f6c3a284c914be 0x23ba1a0c16d0ea2))) (q (q (w 0x123c18689e702fe 0x1d1426485070c66 0x1f8c0b6875117b6 0x5b652f83410c7e) (w 0x17ec02785f7061d 0x305406f417f86ce 0x77406f8629180e 0x1d1c06fc16d0d26)) (q (w 0x1dca0b6c74f09d2 0x2a8a187c72301be 0x944125434192b6 0x1d3c5fb830e8497) (w 0x2cfa187c5cb160e 0x11b42be4287850e 0x1b45c8434b8e8a 0xe8e1fe83678662)))) (q (q (q (w 0x5b20eec30f03b9 0xd74220416d89de 0x8c455430f86aa 0x1c8a1edc56516be) (w 0x138c50b44419166 0x7760ee88a28993 0x11040ee816d0afd 0x7760cf861c82db)) (q (w 0x219a220c07910c5 0x25fa0bac175123a 0x5b43fa44dd82da 0x71c0ee8bd48aef) (w 0x2eda028c6f500a2 0x6840f485fd041e 0x71c3b784d511aa 0x17de0858b088afb))) (q (q (w 0x96c46a81dd0e7e 0x1bd4028857d09c2 0x1460e3816d0ea2 0x7760b685f70ea1) (w 0x15dc12dc32f0d89 0x71c13281dd053a 0x96c58441dd89c2 0x13846088567053a)) (q (w 0x15f60b68751038e 0x5b42be81130fe9 0x1840be86748afb 0x71c0ee857d0e7e) (w 0x14442b869309c2 0xfbc3a1405183a6 0xc9c197844700c3 0x1bd429c8823154e))))) (q (q (q (q (w 0xfd4193806083bb 0x5c45538875088e 0x1384466829d01e2 0x1bd40288879038e) (w 0x8fc11d817e80c3 0x150c2a0848f0742 0x1d1c0ba85070e8a 0x1d3c2bb837f065e)) (q (w 0xacc030852d0a5e 0x199c32181dd040a 0x192432886330fc6 0x1cf43a585750c96) (w 0x5b43a8839b0ea6 0x233414e80f102e2 0x14443c81c709c2 0x5e00b80030dea))) (q (q (w 0x5b43a8809d1611 0x1bfc4c6801680c3 0x1d0c089810b06fe 0xa74030874f09ba) (w 0x13840288879119a 0x71c0b687510dea 0x1461f9829c802f 0x186102861511a1)) (q (w 0x15943a2882917d5 0x27650789e308b2 0x134c244832f0af5 0x1d3c06f8747063a) (w 0x5c391839b013a 0xffc25685c0802f 0x5e00b8576813b 0x1d7206fc4590695)))) (q (q (q (w 0x15dc00b86f30dea 0xc0a00bc57701be 0x5c57440df81a2 0x135a00bc16d0ea2) (w 0x11845fc40f189a6 0x5c61ae8a2e82db 0x5d60ec86350fa9 0xeb42df8bed0ab1)) (q (w 0x10cc504845d0a66 0x241c28889430846 0x1e420bfc5830e06 0x10cc50441d9830e) (w 0x117450441dd8846 0x10643c5423b88a6 0xace2978502847f 0x26a181c2a1097d))) (q (q (w 0x11a44d7409b80ea 0x295c03182ce864f 0xcbc1e0891d0692 0xdfe0818a2c8697) (w 0x9c21cdc4950f35 0x11540d942719026 0x118c09a88488367 0x23a409e41358b0e)) (q (w 0x4f21d0c8c3065e 0xeb619e812500b6 0xd1a1f7c42d1081 0xf4449743f3865a) (w 0x191409e82651186 0xfd608285991386 0x111e024803d0691 0x1156089810b0279)))))) (q (q (q (q (q (w 0x1112247c45916d5 0x135e22b8a130e26 0xe7619484570739 0xd541ae832909ad) (w 0x13762b78a0289af 0x1762281c32b0dcd 0x15bc35e4577817e 0x16662728aaa8afb)) (q (w 0x42c48e870113fd 0x11462288aba8bb3 0x1e422fbc4d917b9 0x6c35545fb8ade) (w 0x105c20d86ba8037 0x18762b7878c8bfb 0x1a62312c56f0f1d 0xdec54c40298052))) (q (q (w 0x122442888c10646 0x239409e832389a2 0xc742bd437b8912 0x1822bdc489065e) (w 0x302c2bd86b7035a 0x2c40578489063a 0x15ee268890f13d6 0xf4c35b8315129d)) (q (w 0x4f41328a731066 0x16b4057837b0af6 0xf1c244801d0b4e 0x23ac0c08bcb15fe) (w 0x122460889eb09a2 0x16bc14b401d89a2 0xf4e4878060878f 0x76268880d0039)))) (q (q (q (w 0x27b413283d11565 0x7f6268848903fa 0x304457a85a706f5 0x1421bdc4d10912) (w 0x21e407980518ad2 0x1344244890f00c2 0x2a6407382150162 0x16b414783fc81e7)) (q (w 0x12bc2598aff127a 0x3ce079848909a2 0x15ee079831d08a9 0x122424c85a703f9) (w 0x17aa0fecaff09a2 0x7f41bb8afb16ae 0x3cc2bd8a1d072e 0x1df2079c01d09a2))) (q (q (w 0x1ea434e85e306f6 0x1344475880d0b96 0x7f657f80af002e 0xc8c1ac83d507a5) (w 0x2c426884891172 0x2a6410a81b1000a 0x1e32073c0e7015e 0x29ba191c1b50ba2)) (q (w 0xc8c073830d03fa 0x134424488eb15fe 0x643d440e7815e 0x7407980e683fb) (w 0x169200ec9eb1796 0x2d4c00b40e7886e 0xc8e55a86c081e7 0xdee35d80310d79))))) (q (q (q (q (w 0x1d8a1e9c2f5127d 0x6043d243d58592 0x2fec49682a90d4e 0x15ee0c0869089a3) (w 0x1a7c55a880f0d55 0x256434884d1003a 0x60415482a3002e 0x2ad43cd45af925a)) (q (w 0x18a655781448bc7 0x5c55a85731021 0x1e74396892d0546 0x25645fd84d10b5e) (w 0x2200ec01d0942 0x121a268c435084a 0x179c33285930826 0x532243c2c9077e))) (q (q (w 0x1b5c00e45af85a6 0x10ac21f86f8803b 0x192612187b68c67 0x1252027c36b009d) (w 0xc221b5c0311702 0x14e09280df00a6 0xd3425a836f069d 0xdbe081813c81bf)) (q (w 0x3c00986ff16fd 0x198e219842f0012 0x1d721b7c36f0eb9 0x2fa207cc36f01f2) (w 0x25144b0436f8796 0x19d657780168ccf 0x2f12349c43f0fd5 0xbe40ad46b58b86)))) (q (q (q (w 0xb4c48246b7810e 0x32c09786b70262 0x51403c81308d8b 0x12041ab46d78d6e) (w 0x4860908a448903 0x2cea373c2cd1249 0xece1d983a712c6 0x1cea377c00914c5)) (q (w 0x11406f46f39772 0xb3435e40df8076 0x18de0078636859b 0x1bd621a850b084a) (w 0x22d231bc0130c6d 0x1bba37cc53708d2 0x10fc31b46ef801e 0x10e431b443f8856))) (q (q (w 0x17a43bd4439884e 0x29a42f546fd8f1a 0x121e2ea84868dff 0x223a380c2c90ef1) (w 0x1bd205dc0bb05a2 0x1c0e2e58711032a 0x11644e387e10909 0x11e625d84788e23)) (q (w 0x200a390c431164d 0xb4620f82d110a6 0xeca391c173177d 0x88c5548351079a) (w 0xc3f9473d8632 0xfa454888f917c6 0x2cac18c84e9003a 0x1cfe00e8bfe87d3))))))))) (q (q (q (q (q (q (q (q (w 0x2afa3a0c1670da5 0x2941f34743887a 0x2e92052c585084e 0x2cc19d458588c6) (w 0x1d161e48a588167 0x5c23a3c3591295 0x1d1a3a4c01d08a6 0xcc44744747884e)) (q (w 0x27e41f2898706e2 0x226a3a5c3130792 0x2d5c4ff474f81aa 0x191c085891d10de) (w 0x1bc41e48a11157e 0x10a44dc8ba48ea3 0x21da3a9c3c90876 0x11bc484475588de))) (q (q (w 0x1d7626c8b3688df 0xccc5a681cf0ed9 0x1dbe1948b4e8edb 0x1ce23b9c56d0e61) (w 0x1e0a3bbc731003a 0x136437b47798632 0x2a8432e86468def 0x2a2a32ec3c915ee)) (q (w 0xc4c32e83e50076 0xf244dc8ba5153a 0x38400b465d94d2 0x1ede2b8872a8f07) (w 0x16ea3e4c45715ad 0x292a3f0c5351652 0x2a0c44183fd0092 0x19143234049820a)))) (q (q (q (w 0x1fdc1e880ff021e 0x2d41d647eb8da6 0xb2414488910d66 0x1fdc1e887eb1016) (w 0x15cc0b786d301fe 0x1cec5788729082e 0x1d2a3f5c1810d22 0x2bdc1ac847301aa)) (q (w 0x1aca3a5c7eb0792 0xc4c552843b1126 0x2a7c198865c8feb 0x1d2c34887f5002e) (w 0x1cec3f583c915ee 0x1d2e00e87310f6e 0x1612069c0d3002d 0x261c580810315da))) (q (q (w 0xcda2c2c7290792 0x40c5ab8ba508d2 0x5c06b80c70c8e 0x1cac2c284170bbe) (w 0x2d43a5873b0e7e 0x234c00b43378af6 0x2d5c05686468b0b 0x122c5d283310b0e)) (q (w 0x211c4dc831b0cba 0x46c3a5801d0792 0x5a056c3370fd6 0x2b43db426184c2) (w 0x12219bc01d0e62 0x3842d740498552 0x134428580ea81c3 0xbdc23340eb8862))))) (q (q (q (q (w 0x16be2b687808a17 0x5a16cc2d9002d 0x67400b41a98352 0xa061408016833b) (w 0x5a3a5c7d3002d 0x9fc00b47d38faa 0xa8e151801684ff 0x5a06dc0db002d)) (q (w 0xa1400b42838506 0x1f563fc8016850b 0x3923ebc7d7002d 0x37400b40e584ce) (w 0x32e065801681bb 0x5a063c0c7002d 0x35c00b40cf819e 0x38e071801681af))) (q (q (w 0x5a13cc279002d 0x68c00b42ab8556 0xa7e14f80168347 0x5a150c2a1002d) (w 0x9d400b425d84ba 0x97e12f801684eb 0xac20d7c1af002d 0x99c0d842b184ce)) (q (w 0x9de13b80168363 0x5a32cc659002d 0xb4c00b47eb919e 0x1fd644f801685a7) (w 0x5a3fcc941002d 0x251c00b480192e2 0x202645b80169007 0x5a405c8bb002d)))) (q (q (q (w 0x75c00b460f8c1e 0x1d7e3af801683af 0x5a16dc2db002d 0x272c00b480f940e) (w 0x1ffe3ff80169023 0x5a409ca65002d 0x269c00b411f823e 0x20ce5188016904f)) (q (w 0x5a0a1c143002d 0x26c400b484194b6 0x215e591801690a7 0x5a431caad002d) (w 0x2ddc00b4865970e 0x21a61338b5e90cf 0x5a435ca39002d 0x1c7c00b47258e4a))) (q (q (w 0xc0618080168e3f 0x5a3edc7db002d 0x99c076462b8c56 0x3a613380e881db) (w 0x5a43acb0b002d 0x99c56d465b8cb6 0x220e5c4801690ef 0x5a3a6c74d002d)) (q (w 0x1e5400b46c78d8e 0x227e1338bba8f2b 0x5a310c2670c41 0x9a400b4217842e) (w 0x4c6098801684d3 0x5a425c84b002d 0x28a400b48a395c6 0x22ce1338a4e915b)))))) (q (q (q (q (q (w 0x6d245acbf3002d 0x99c4cf41b584ce 0x22e65b38016916f 0x5a123c247002d) (w 0x99c56a48bb949a 0x23361338a349183 0x8420a3c267028d 0x17b400b421184ce)) (q (w 0x79e0f380168bdb 0x5a467ca49002d 0x99c10944bf897e 0x2346133891a8427) (w 0x128a382c705002d 0xb5400b44a384ce 0x6ae0d5801685ab 0x5a057c0af002d))) (q (q (w 0x99c07848d396ba 0xf6e13383da81e3 0x5a303c607002d 0x6c00b417582ea) (w 0x16ae2d580168037 0x1fca181c303002d 0x1b1400b47f384ce 0x1b5e36b80168d8b)) (q (w 0x5a3bcc2670ef1 0x99c075401781c2 0x3ae282888e81c3 0x99e3c4801d0f01) (w 0x49c095805b0b55 0x10a421d86368b57 0x159450084b4911f 0x11a45de85370abe)))) (q (q (q (w 0x2441c48d5866a 0x21c40fb4839801e 0x253a0fbc69f0d4e 0x172c3a483ef032a) (w 0x1a4455a80f2832b 0x257c34f86a717ee 0xa343fe48db8b96 0x1c24472c385138e)) (q (w 0x65446d801914f2 0x1b720cac6a9003a 0x1b6a46dc03102ce 0x239446d88e982ce) (w 0x29e42e5801d0b1e 0xc43c848db8b06 0x83446d426784ce 0x2f1a3c8c1950032))) (q (q (w 0x1c444b5853716c2 0x25942e380b11206 0x1c463c887d10b8e 0x1a123c8c9d90d09) (w 0x1982477c64f02fa 0x1d2424283a7874e 0x5cc19146618b96 0xc8c0b386e88647)) (q (w 0x22ec33084610e82 0x654191cbf70b96 0x4c2330c7030e22 0x12a3a0c2d31226) (w 0x5340fa807517be 0x18c5ef48bb8e82 0x50423780890132 0x1b5c17b88bb0dea))))) (q (q (q (q (w 0x2ad4058899d057e 0x1ecc39c81730d96 0x1bac23087110f9a 0x5f434283c102ce) (w 0x2620a0c661032a 0xcb43ba807500c6 0x120242ac08910aa 0x14940998767048a)) (q (w 0x176c3a081f50d6e 0x18fc324852d10aa 0x118436283c10282 0x59c0be86eb0d0a) (w 0x1ce455a81730d96 0x1ecc2c681950162 0x4ce38886610f9a 0x4f20a0c84b1171))) (q (q (w 0xa543eb80ab008a 0x212c12e829f1106 0x26ac0b841958162 0x11642428ab1074e) (w 0xcbc59a83a08903 0x149623689208743 0x14dc5cf82930b81 0xcbc1fb856107fa)) (q (w 0x17042538a448c7f 0xff44c58293059e 0xcbc1fb83d10ac2 0x1b5c35b82d2859f) (w 0x1ade01d8a9c8c93 0x1272362c3c91371 0xfac2b280d90422 0x8418340d987ca)))) (q (q (q (w 0xf341d983470946 0x2aa418c873d1642 0x116425442118446 0x1c4622c8a728daf) (w 0x1cf60c4870b0d2d 0x28445ca86d70279 0x18da36bc7110792 0x18021b1c3630a7e)) (q (w 0x296431b460190ba 0x1b5c21684210792 0x29b42b683628e23 0x10b43888b070e8a) (w 0x27fa1b1c6d70842 0xa1236bc4230866 0x16e2155c0d70556 0x1252388c58708c6))) (q (q (w 0x41418144958062 0x1d162be86ca8e83 0x25a2314c6290299 0xd761aa835d088a) (w 0xc5428984e5092d 0x3440628356888b 0x13945ac835090ab 0x1af4073879a9177)) (q (w 0x39e15f82c70592 0x1e6247cc8450f31 0x2fb42aa49058ed2 0x78c3cc455591b2) (w 0x1cac3c785e30f2e 0x51a0f1c8f9120a 0x1ec128849f06ea 0x187a289cb470a26))))))) (q (q (q (q (q (q (w 0xf6620b85df07b2 0x78e3cc863903c5 0x18d22e4c5c91831 0x78c47d85ab0286) (w 0x35456c41438f32 0x127410d80328b57 0xc1c2b28aa7035a 0xe4c19683911256)) (q (w 0x2cac54883190692 0xb5210dc2310ac2 0xf2410d833b088e 0xc641a4835109a6) (w 0xb5659582311522 0xcec02383e10249 0xd241a884d30792 0x86c1188a910632))) (q (q (w 0xae419d432d9656 0xb5419682130a42 0x86c377833b088e 0x2b441a8834909a6) (w 0xf2c2b285690632 0x2cac1188a910792 0x86e1b884428427 0x13a415ccbe70f4d)) (q (w 0xecc10d877905ab 0x8c459583cb0426 0x28541b98528865b 0x2c7c422881f0342) (w 0x84c1e585650632 0x111e0c1868487c3 0xfa437787a70756 0xecc19680d51136)))) (q (q (q (w 0x2cac1e582310426 0x22196c3e10792 0x3c426e43e18716 0xdc437783a90716) (w 0x2cac1e582130792 0x134c26e40f1865a 0xcb41e480f10ef2 0xdcc1c586ee81e3)) (q (w 0xc64276881f069a 0x8c454883cb0aca 0xf82196c2131656 0x15941a68869118e) (w 0xdcc06c844c87c3 0xf2c2b086ef0872 0x137422387a681b3 0x134c06c83ab0792))) (q (q (w 0x3c41f084e909ca 0x84c1d98a910632 0xcb459583cb0462 0x2e6c0d58aa681b3) (w 0x1bbc1d4838f071a 0x215c06d837107d2 0x84c1d9832d01b2 0x15842b283cb0792)) (q (w 0x36659583190462 0x10b44b189b50c6d 0x16c55483190446 0x3642d48b2b027a) (w 0x3c62698b1681b7 0xd2421c84010435 0x40c198876f07fa 0x16c07884dd00b6))))) (q (q (q (q (w 0x16a4595813d01b6 0xc6406c85ab1552 0x84e2eb81708357 0x1e9c36581630dd5) (w 0xe360ab82a9065b 0x101c1c689230425 0x10c21c86370802 0x16c078838b008e)) (q (w 0x16a4595813d01b6 0xdc40d583190b56 0xd32021c0d91552 0x6ac02d804305aa) (w 0x16a4595813d01b6 0x10e18c80d90b56 0x6ac02182d506a1 0x2cac09e805b01b6))) (q (q (w 0x3642d485ab0632 0xd1c02d83068087 0x1c446041ab86a2 0xc1c3ba830b069a) (w 0xc644018b2b0462 0x10c27280d90b52 0x10c27288ea8427 0xb54059832c85ab)) (q (w 0xd3420084070662 0x84c02d800f01e2 0xefc55483710b56 0x16a427281ab0752) (w 0x8c418c8b2b01b2 0xcc426e40b38086 0x139402d80f1069a 0x2ce18c80b30086)))) (q (q (q (w 0xd3422180711165 0x2cc18383610616 0x13940d58371077e 0x16ac55485a90086) (w 0x8c459580d91006 0x14443c240438632 0x1a6a059c4431152 0x36635e879b1126)) (q (w 0x3c62a5854f0b71 0x2eb40f281e10531 0x1cc46680a701e2 0x101456c802101ca) (w 0xea405983cb0802 0xd1c1b883bf0786 0x13940218319069a 0x2b640c58ab281e3))) (q (q (w 0x28ac22183cb080a 0x6ae606833b12aa 0x1a82109c56d0d85 0xcb644982d58ada) (w 0x2734059438b8086 0x2d242728319161e 0x84c1c589c9071b 0x13721c5c473065e)) (q (w 0xe2c06c8511144e 0x3c402183190ade 0xe2e217861c81b3 0x3641c581ab01e1) (w 0x282428184dc8357 0x10b42b782230632 0xf6c56c41ab8356 0xe2e18c80690042)))))) (q (q (q (q (q (w 0xcbc1d5c56d0f3d 0x3c406c81ab06c6 0x1f4405d86ca81b3 0x14142a785790d52) (w 0x840168351093e 0x211c27280430632 0x864238231089e 0x110c205819304e1)) (q (w 0x1e9c1b1838d0802 0x2bc435487d10d96 0x10c1b1838d0042 0x10c41e402181b2) (w 0x173c2a9402d81b2 0xe4c5838c0d0a22 0x745f1833b0686 0xc640788021005a))) (q (q (w 0x1d6c221402189ca 0x1fcc2b2805d088a 0x128c4688ad9136e 0x10c18c80210006) (w 0x2144072400389ca 0xf941f58565079a 0x139402183190006 0x17458a800e8007)) (q (w 0xf2c4348309088a 0xf944718b270aca 0xc27283190462 0xc241d489928043) (w 0x8c41e686ef10d2 0xfca016c4e50632 0x1dd205dc00f0752 0x20ec25a80d99582)))) (q (q (q (w 0x153c03981e503c2 0x22ac24b83c30a96 0xc1c185834d068e 0x8c40168ad9019a) (w 0x10ec21480bb0086 0xc6427280030042 0xb41c588ba805b 0xc6400180210852)) (q (w 0x22d41ad400389ca 0xdbc2b286ef0176 0x8c43c1889b15b2 0xc6400188cf09ca) (w 0xf941df80b28043 0xd5c1ad8309068e 0x233c2728231060e 0xb601083190006))) (q (q (w 0x1ce05d83b5007d 0x2ce45a85650ffd 0x2cc18c80730059 0x17fa016c4e50006) (w 0x2b64039c49f04f2 0x8c427280b30ace 0xf2c18c8003119e 0x152c2dc40bb805a)) (q (w 0xd8401f84050176 0x233c11884e50166 0xc6400183e50802 0x1ca05dc02d0796) (w 0xfc56c80bb0a9e 0x139405983610ace 0xc6400188cf0462 0x127a039c02d0796))))) (q (q (q (q (w 0x15e42bf854f04f2 0x5940bc867c8177 0xe426e86a902ae 0x2ec039834d0076) (w 0x8402184891602 0x101c2008ad90446 0xfc1e183cb07ca 0x8c4059802d06c2)) (q (w 0xc642728003119e 0x22ac13a856a8043 0x2b641f284050042 0xc64001802d0796) (w 0xf2c377400389ca 0x11c4f44021879a 0xe62b88798805b 0x5b201dc8790b75))) (q (q (w 0x1b2c3758223074e 0x6040b981670f4e 0x1ce02186a90006 0x211c43580cf0279) (w 0x173456740b38006 0x3361b185488177 0x1cb2067c1a90505 0x3c616480cd112e)) (q (w 0x1cac2c984130ea1 0x3c435982c90ade 0x1cac3a9885281e3 0x225a078c0f10ade) (w 0x1cb407886b30de6 0x1cb2078c58d019a 0x191a066c0cd02f6 0x28441978a33123a)))) (q (q (q (w 0x12e446a83c90ea2 0x1acc2b687310aea 0x3c432f8881019a 0x292066c56f0e56) (w 0x197419889ff08c6 0x1cec078c82d0de2 0x15bc39583c9019a 0x3c61e480f0819b)) (q (w 0x3c405683630e59 0x1cc43db80cd0e72 0x2b60668739003a 0x1ce2066c3a708f9) (w 0x194a078c56f0e7e 0x3740a64157960a 0xe9c167416580ea 0x17620b6c9ab08b2))) (q (q (w 0x199c1a38647062a 0x26ac27d83a70242 0xcbc26984890de2 0x6ae07f83a282f3) (w 0x5ec34886730d66 0x1b4c37881810306 0x5bc36941e182de 0x15240f0846d03cb)) (q (w 0x1ce4311833683c3 0x13a439941e183c2 0x7842b782238e72 0x1cac0bc87728463) (w 0x88c0f0872d0462 0x18ec323417983c2 0x20d20f0c105067a 0x792081c1e10206)))))))) (q (q (q (q (q (q (q (w 0xcbc081872d0a4a 0x22a41da862c83c3 0x1ebc4f184690aca 0x13641978a0f14d2) (w 0x1ce40f0877283cb 0x21843f088ca83c3 0xcda111c3b50a2e 0x40c39681e10ed2)) (q (w 0x7865a283368207 0x15ea118ca0f0ee5 0x14cc20142718206 0x10945d2827593fe) (w 0x11642e6847d086a 0x1bc4138872d077e 0xd1438184f684e3 0x109437a89ff0c7e))) (q (q (w 0x5e405686f1086a 0x116423f845904e2 0x151c320873884f3 0x1cec25d85cb0a0e) (w 0x26ac172873102e2 0xe7c1e083a70056 0x5e4397845904f2 0x291a015c2710e6e)) (q (w 0x5e4056863f09ee 0x1cb2138c32906aa 0x40c348802b0302 0x254425d87768057) (w 0x40e39b81790e5e 0x1caa061c0c30335 0x122015c02b01e2 0x74078872b08b2)))) (q (q (q (w 0xac0bc83228093 0x1cea0cdc0490d22 0x1a44056819b11b6 0x5ec35940498092) (w 0x9e6396819b8056 0x2c1c39640498092 0x8c2024c04903c2 0x1ce4078872b08b2)) (q (w 0x22520f0c2790092 0x5e4397873b0de6 0x5e60f087370056 0x3c4395838f04e1) (w 0x11f2118c1e10092 0xb9411883a70cc6 0x11640bc896b0b8e 0x1cac0cd872d0e6e))) (q (q (w 0x15d432587e301e2 0x78408180490e72 0x171c17280cc8093 0x107c39d80cd88b2) (w 0xac35980ad0e52 0x66c39680490826 0xae078872b03c2 0x217a024c4230cc5)) (q (w 0x7459e40ad8866 0x21dc2d040f18ece 0xa52081c58305c6 0xff20bcc25d1096) (w 0x10c434e419b816e 0x20444ba88b1002e 0x1a3c3c182d30602 0x115453383ea802f))))) (q (q (q (q (w 0x1a6c0c98bb1051a 0x1a74218856f0e02 0x9340b086891162 0xbdc345816b0cd2) (w 0xc340e3868f10f2 0xb244bc81f70056 0x14fc17a8699002e 0x1a7c28381610d12)) (q (w 0x267200bc2f70d16 0x44c38241e18592 0xe920fbc84b04d2 0xda445883530c36) (w 0x90c0b588e7070e 0x7fc0f081f70056 0x192c32887e30c86 0x14fc34786a30212))) (q (q (w 0x1a7c28381610d12 0x15bc34d82f70d16 0x209200bc575002e 0x15d4329860d1032) (w 0x2bc24484a10ade 0x5e16a801705ce 0x20920fbc3d90c95 0x21c459684890ade)) (q (w 0x14fc00b84cd0982 0x13641e18556802f 0x253c1da86108463 0x235414981c30b62) (w 0x13643ae832f141e 0x1a6c297868f10f2 0xb5400b86a70ade 0x17f411f86cc802f)))) (q (q (q (w 0x9a61978ba0847f 0x15cc0a181810d35 0x59c12a86dc84e3 0x50c34d82710f1a) (w 0x174c0bf42718ae6 0x291c1c881dc82ff 0x266c5588843126a 0x13742e983bf09b2)) (q (w 0xaa0eec14302fe 0xdcc1a441f183e2 0x1f6c342427986ee 0x97e12f82bc859f) (w 0x4f213fc56304fd 0xaf654a812d0046 0xaa171c0290f11 0x26642ce405980b2))) (q (q (w 0x7b60f6802a8603 0xfc2191c19d10e9 0x1e9c30e869d08da 0x23841f84337803a) (w 0x1a74297855f066e 0x414150860e866f 0x2c3c05289fe867b 0x1e32052c3310792)) (q (w 0x59c0c086dd0b1e 0xa540e082d28687 0xd1614f825d132a 0xd4e35088010dc5) (w 0x1b6403a805f012d 0xa5408080f70456 0xb4c43c83451272 0x1bac33a8809097e)))))) (q (q (q (q (q (w 0x228c33680d30ada 0x62412e88010542 0x8c54d436986a6 0x202434b813100ea) (w 0xa5410b81070fea 0x974151811f0b0a 0x210419c411f85ee 0x7421b9c11f0d52)) (q (w 0xb840ae81f50106 0xce41bbc2f708da 0xbdc0c4825d053a 0x44419c438b8d52) (w 0x1aa41b9829f0716 0x22c433481a5023e 0x5ec0b7818306d2 0x15c434d411f8312))) (q (q (w 0xa721b4c6a10222 0xbdc1b488830712 0x47c34e825d08c2 0xdce2b686a886d3) (w 0xa621c4c6a10896 0x5c0e886a90546 0xe2612e838905ea 0x1fac15182091349)) (q (w 0x5c16c80790d52 0x17021c5c25d10f2 0x3c4bd814b081e 0xebc1dd86f50a7a) (w 0x1e44b3809904a2 0x3a1c6c041007a 0xe3e05d83c51192 0xad404f83af001d)))) (q (q (q (w 0x97c09b838f04ae 0xb4c1c68615040a 0xa7401e80410396 0x62412e83890716) (w 0x3cc35441378d12 0x44c0e5c69b0ade 0x1a0c0b58669026e 0x1a741b4868b02c2)) (q (w 0x29fc31442b5823e 0xe260fc82d900f2 0x253c2c38453154d 0x26411383af0776) (w 0xf1412b4227812e 0x62404b8099044e 0x1a5c08581ca812f 0x25e04b80750397))) (q (q (w 0xdca0e5c1cb0d39 0x25c0e580230fea 0x25e1c4869d0d42 0x161c30a808b129d) (w 0x2b3422c8aa70397 0x222c55342279222 0x1a5c05587610396 0xe2404b8233044e)) (q (w 0x62409b82b5042e 0x1a2408f86830d3a 0x1a2c0b5866902c2 0x2ac12f409786d2) (w 0x1f5c13f82050d2e 0x1f4c1a281c10712 0x1a2410b884b02f2 0x6740f34137853e))))) (q (q (q (q (w 0x15414a8879049a 0x25c14f8137038a 0x1a2c0b0816b0cd2 0x1560c4825d06d2) (w 0x1aec08e8b8b0d79 0x2e2c36e40978542 0x25c0b086db023a 0x7d40ce8867115a)) (q (w 0x25e03582a104ba 0xd4c08ec5710db9 0x200404b833d02c2 0x1d1209bc0550312) (w 0x5e612381a30fea 0xd6c12988af1719 0x1ae035813d0e4e 0x4dc03580d702f1))) (q (q (w 0xcf4307829501ee 0x62412e809710f2 0x17b41508801023e 0xd143a2406b80aa) (w 0x1fd45f781050526 0x68c03282ab0246 0x25e150825d01ae 0x4de338816b0db1)) (q (w 0x4dc07b80c70605 0x25e2f68801012e 0x25c0bb81610cd9 0x154400818900d6) (w 0x25e09f86dc80d7 0x196c3ca893303a1 0x1b6209fc2a1026f 0x4fc08080f70fb6)))) (q (q (q (w 0x20040bb81610cda 0x5e603580550542 0xd4c09f81050239 0xb3c3ba413f9002) (w 0x19ec3ed86fa8397 0xa8407981cb0ade 0x5ac07b8101020a 0x3ce02a806b027e)) (q (w 0x24e414a88f31545 0x1d41c4805f10f2 0x1afc33e872701a6 0x97408080f701e6) (w 0x5ac15088010312 0x1540358179027e 0xa840358137023e 0x21c3e5405580aa))) (q (q (w 0x118417b815d1106 0x97439186ad09fe 0x1ae02a817302ce 0xbd42c2856d0dd5) (w 0x97427e86e303a2 0x47e2b7834281e7 0x4de2d884590b6a 0x4fe0a686cf0e09)) (q (w 0x20e42b787fd0db9 0x4dc09f8425086a 0x21e437582d900f2 0x3cc14c829d0546) (w 0x1ac27e86d1138a 0x3ce02a816704ba 0xebc0428057004d 0x10d4557800f028a))))))) (q (q (q (q (q (w 0x1e416c800b084a 0x15bc58086dc80af 0x5c420685cb0dd6 0x52c06081390d9e) (w 0xbbc16c807900ae 0x97427e86d110f2 0x11644c540578016 0x1614375856f0dba)) (q (w 0x27140798057053a 0x1540b3825d09fa 0x32c36c405780d6 0x183c42581c50e96) (w 0x220c40d888d0532 0x9740358057053e 0x1e9a02bc05502ce 0x220c1bb806b8c3a))) (q (q (w 0x1b7c17b82290b0a 0x15c35f87070cfa 0x59c0c0817d04ba 0x1e3202bc05502e6) (w 0x33a060c1110fda 0x1b7a065c13105a6 0xc8c09840c18182 0xd144ca82950382)) (q (w 0x3ce17b825d053e 0x1c942b782a312ad 0xf1456e89370682 0x1bec2e680bb0a02) (w 0xbdc12e8671027a 0x119c004413981e6 0x11842e680bb1306 0x242688a52827f)))) (q (q (q (w 0x52c29d80ca8297 0x374003846115ba 0x8d40a882588197 0x6bc0988833011e) (w 0x1c14181a90046 0x18c0a8402381ba 0x8d434682590297 0x169c01182d3011e)) (q (w 0x6a44084023800e 0x8c13e813105a6 0x9ec06580dd000e 0x1a12011c461027e) (w 0x18c047c67b0ade 0x53413b83170066 0x8c00484d100fa 0x3cc12e82a3051e))) (q (q (w 0x4e409f827b01ba 0x1184088810d020e 0x6040b380570182 0x8e17b805502fa) (w 0x56c3af8151011d 0x218c56e822b0b96 0x8c14a83411546 0x41c079813901ba)) (q (w 0x118417b8111021a 0x59c02b80c104ba 0x8e02a817d0302 0x193a019c11d0dc5) (w 0x14ec1ce407d88b2 0x95c00f408b8116 0x5142e081950466 0x2ec04582d30c2a))))) (q (q (q (w 0x1f421284d1137e 0x37403a838910f2 0x116408581130db2 0x8c4e286d10066) (w 0x6040b380570182 0x15c435e401f80aa 0x7c36186ad0222 0x1540b3817300ae)) (q (w 0x740b98744803f 0x7c00e8991003e 0x2bc2b781328047 0x118415987051172) (w 0xce12e82f7169a 0xcc33d814b0c91 0x8c382899102fa 0x41c15980b1027a))) (w 0x118417b8b4d0222 0x7c00e825d01fa 0x67 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,885524789128048197636),(1,16175112405),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,860271100101074968),(12,138555177050236),(13,138546787024920),(14,2040039),(15,1884212),(16,117112150016204),(17,117658214400052),(18,66498963746516190496964741),(19,8154397711225463095432),(20,136903425425432),(21,1376296),(22,109414159106183),(23,62871743390167550533894278),(24,16979255381),(25,123705729671220),(28,136353804124263),(29,1153058959533637794),(31,127557309071495),(33,15369674905),(36,1139534415615606897),(37,67101729398243836627697809),(39,517249969057418876661654349337364661649452),(40,968389931717607590),(41,522459663867091640850098307217),(44,84121834545192),(48,1017928976185000098),(53,136354475982944),(57,136354811519096),(64,1035950524204638342),(70,9224453027224081391769),(71,136353804320784),(72,113260906021007),(73,122608365469839),(75,136353804435486),(77,62870636581019528467644549),(78,619039843300095640392799936662),(82,9335052418626105172130),(86,9445872508951267483836),(87,15504023604),(88,1966243),(89,1031442526463115316),(91,68010268689594547740885149),(93,132506252337342),(94,1139534965237276850),(97,1387164216272003077),(99,84122639949876),(102,1139542662221365463),(103,6936777507566152359988),(105,86321931657268),(107,84122639835188),(108,1117019161224069252),(109,1080989819751538841),(110,86321663090740),(111,8560329701575210754183),(112,68010231742031315801907253),(113,117107988668468),(114,5756068780064155664437),(115,77379960331966627763953717),(116,954848893111279669),(117,1067421835190509588),(118,954848892909838389),(119,1116972980930379863),(120,981897982155620454),(124,72544072572557129944342660),(125,9335011857088776478873),(129,633901773527678430297562775605),(132,548888),(135,14429708423),(140,5111761501465224958596606862622853),(141,118211795779732),(143,1153058957922607129),(144,1044958823239434373),(152,6420241645857945133108),(154,66499000721092221556990084),(155,1013432524523642905),(158,131951194325124),(160,8523156959461817614388),(161,117658012811350),(163,76170443977819527712964661),(164,1387177408263987241),(170,8191340761509711290518),(171,1697925784700100633),(178,8117414155483543019572),(182,8855477610603995259042),(186,8449464570853513150516),(191,9335137994716412035158),(194,186922681524277),(195,139104396042430),(196,1335320),(197,896314743211597958),(199,12819202169),(204,1387164214124453908),(205,68010268689594545257816214),(206,95119098552372),(209,92919806599220),(210,10470228065),(213,67103315818234175649161361),(216,774711505958502453),(217,9224385467181551575197),(218,1139537709519003701),(219,136349643374689),(221,2150190453584585897409895756611588),(223,1324114368627269641),(225,120410953269398),(228,1040432680335081607),(232,1035923583082487942),(235,92918665748532),(236,9335137986467725099094),(237,1139537164662710374),(238,9335137992516650082390),(240,1878069771674361909),(241,963854440950579253),(242,132506655056025),(245,122060220711065),(246,8560118003803140194344),(248,8560118009300698333224),(249,277331515939669825596911108140),(251,1697925785505669173),(253,14647097636781151133702),(254,138555176222816),(255,1711436585126027349),(256,118209446723743),(257,1153060609606656188),(258,102266259734690),(262,9335174029560744943764),(264,4706086072595375122592780919177269),(265,126454307168284),(267,5608481308422950846488),(268,10939580516),(269,9298167940976811319452),(270,626470504595802700874704461969),(272,75868876875959185482023074),(273,77380587633869975966728349),(276,97867676246166),(279,10939998310),(280,8892402627244522250385),(285,1013432526067826774),(287,1135023664799686749),(290,923325345322639495),(293,1085469776657268881),(298,16980385951),(301,8560329699925473673366),(302,1466420),(304,12013690932),(307,9335088446873300566118),(308,127008694264018),(311,9335092956520309342367),(312,139104932773974),(313,1607818055877165076),(314,77380144767882725345034402),(316,130305886830728),(319,1130506872912248884),(320,828760198978109492),(322,846777896022474804),(323,9187482952591276712086),(324,68725181423645),(328,999917328065257639),(335,12416524340),(336,12416393268),(337,16711622708),(342,16175079583),(344,1116994423688986677),(345,1085494518890610847),(347,3800484180133484503060),(348,136354475507832),(350,8855265908431999107218),(353,208915598639163),(357,207266331369517),(358,963856090553565245),(360,562996686222499865),(361,851275997957562420),(362,126454038732824),(364,103915459944500),(365,1139543211775377460),(366,1116982327584538756),(368,67103315863271821324558481),(369,116556286296088),(370,16980386011),(374,105014904504479),(376,999901932285042838),(377,1040429382202810518),(384,633901773896658352168087757010),(385,84122707066932),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(391,1135030266232471759),(392,89464348029142593159110694),(402,1026937276964839556),(403,1117015317564457080),(406,69518843001056065634082845),(411,8892371099851529846880),(412,117657945710616),(413,1035945575865442438),(417,1153058957922320409),(421,69823768117495332068409489),(427,923326993851793540),(429,932334193106534532),(430,9445867996554674692252),(431,9298244508218461790415),(432,986377388634980484),(433,15101255893),(434,10920981453922841731110),(435,64987105338097116107686033),(437,1531277205459083284),(439,120410818715796),(444,923346238124040346),(445,1139528367697264668),(447,1040449725516685447),(450,139103322169534),(451,13577312604388730724400),(452,52291871576608168582717492),(458,968387732090118294),(459,131406069620886),(460,139104060407996),(461,16913186940),(464,8855477605105967595673),(467,131956496613585),(469,126458870571104),(470,8855144304644789010578),(483,1157556508223226006),(489,127005942497455),(490,1878069770868662313),(492,1878069770600489013),(497,9261305965379312730274),(503,123709353992340),(506,131955825246361),(516,1017936126030790834),(520,138555176222807),(522,1711436583985127484),(543,1139542661952815261),(544,8892267487368790024334),(546,132506520928461),(548,876630),(552,9445818456959310586071),(554,131955824976004),(559,9150598493085333971064),(562,120410952949910),(563,140752186753183),(567,932349587141869713),(568,9445872513350320791772),(570,1531277205324603421),(571,72543223797123918272233608),(572,37783101291044113199169589),(576,17181712599),(577,9335092956520309342365),(579,11401209366365969817653),(581,15436906723),(583,9445818456958974656674),(584,228702579818544),(585,1391669466240679972),(586,8322211925),(593,702645114753835061),(594,139104864895072),(596,132506252460252),(597,4612172464368527114300),(606,8486529178192438960152),(607,101165137297460),(609,8560329699926614417553),(612,16712081637),(616,1013431426018943109),(619,9445867996554876018844),(622,15436791929),(623,1139543212379906212),(644,309519165997544756919495245870),(645,17181663391),(646,8560316187477793742984),(647,1153054010859233485),(649,343044673555765058310432568453016425922613),(658,118210788843673),(659,5132068672287477190466748827205777),(661,1035953266741813289),(664,117658348363806),(674,132506655137951),(682,633901773564607956040912707746),(683,8892402627796626940069),(685,8892375605650248040624),(699,1697903792319922201),(702,117658214146076),(709,86871887806489),(714,9445818463007429730480),(715,1711436585126035509),(716,9445818463007228567728),(717,139102516387987),(719,1139543212447031458),(727,126458065264724),(729,1040432680938971271),(731,69823805015477732058120342),(740,136905372147764),(749,9150598491985956544632),(750,207266331320373),(751,68725651185684),(752,1387177410411536409),(753,76170222351147474696445993),(754,563000536660877337),(755,3547445),(756,563003285439946777),(757,1008926177124515936),(759,3252519),(760,1116968032187777040),(761,3726656680787848798233),(762,3547433),(763,132506654629974),(764,1783483730783207455),(765,126458199482470),(767,7342632901535245418628),(768,229256563433492),(769,9445872513899338244253),(771,7342632892738548441140),(773,21542936680),(774,3547457),(776,9445818464106941382829),(777,959367885968556165),(778,138000387637410),(779,1153054010859307153),(780,8265145769249180598430),(782,123159664599136),(783,1878069770600489028),(784,702645110458195989),(786,125358687854692),(787,138001461330070),(789,7859209280796557885492),(790,70126220901799928511389849),(791,139104395993295),(792,3514709),(793,9335047913376740253780),(794,84122774044758),(795,131956026753228),(796,16711983257),(797,123709487784083),(798,117108659953811),(799,127008492937423),(801,3481969),(802,101165338640517),(806,123709488251030),(807,123709958094993),(810,1026900988382969956),(811,954843394345042004),(812,103366442385460),(816,75264487735110467010592888),(823,13134545706772720951337),(827,1878056573507805204),(833,5608368697541545656344),(841,626463553899448141672615133324),(842,132506252402833),(843,684627416702812184),(850,1008859096579031064),(855,139104194666718),(856,208923115102261),(858,1139547609822363810),(859,968391031161692295),(860,1134987379439861884),(866,14430150863),(867,8264830478235084783668),(874,139104395911375),(875,9335065932723656384674),(876,711649014467035166),(880,9445872501804239716382),(882,16711983329),(883,68725181227033),(890,1080987620459790493),(891,132506655137968),(892,1153060608331669711),(893,963850593599782998),(894,67707742059714627722715161),(895,8265109732205153271904),(897,136905305628829),(898,1080950232232017972),(900,1139528367697231896),(901,7932829618957179732100),(902,16644882519),(903,1139534415615606868),(904,140753462059223),(905,122060220833990),(906,1035908187637710950),(907,123155906691168),(908,123155906789520),(909,9150598493086474805368),(911,66498779337645338905329716),(912,123709353599123),(915,1008886589873487968),(922,1085494517749563588),(926,968354193227153432),(928,118207768854580),(929,139102516387973),(930,136353804419100),(931,9445872508401713111253),(932,1153058409912475867),(933,828757449729155124),(934,139098758258740),(935,117111746961561),(938,1126013719048085654),(939,1387164214594281513),(942,1085498367583903910),(944,8301958157414907936913),(945,1878056573977665577),(946,1153054010859290769),(947,1117012568181407864),(948,16980582553),(949,1085493419378417797),(950,1071983717659172999),(952,1116976830361927800),(954,1116972980930379896),(961,117108525670452),(968,136349912006776),(976,968378385436033177),(977,123709823770783),(982,126458064986196),(983,132506654916774),(984,1080990369707925609),(988,1387137825308483604),(992,118209849376915),(993,9298276022415904407605),(994,77380587629365827590594708),(995,132506655170758),(996,9187564039927376830671),(1002,6936691930377072246836),(1004,779213455781740692),(1006,1441220604396478512),(1007,1387155418501259289),(1008,9445858998153123594415),(1009,3416445),(1010,131401304367238),(1011,1071984270166614182),(1012,968361341327933585),(1014,126458870366295),(1015,1153054011261821104),(1016,138003474981012),(1019,118211594150041),(1020,846777894210412596),(1021,7932829622255714615428),(1023,117112082309172),(1024,10671562804),(1026,169328347684889),(1027,139104932954332),(1029,1139514621251829812),(1030,16980582632),(1031,139104395567156),(1033,64382089098034530724585524),(1034,7932847631706153353351),(1035,101166211129494),(1036,11806479219254102499369),(1037,101167016435862),(1038,3416405),(1040,279807093676109712850357092372),(1041,127558852591791),(1043,564567155771016736374351102004),(1044,127008023134361),(1045,3449173),(1047,8486529217774857560160),(1048,1031448024155627655),(1049,564557483995452874225209212980),(1050,123709487759495),(1051,1139543209560785053),(1054,136349912072312),(1055,169334790922293),(1057,140753663434972),(1059,125908511531156),(1060,968383332164452484),(1061,7047417433565053485108),(1062,120960709206164),(1063,15571148963),(1066,7563894739682481840262),(1068,127557107761288),(1069,105015374389413),(1070,3416373),(1072,9445872508949925167261),(1074,70124486700667223738982452),(1077,118211795263540),(1078,1031445275242373267),(1079,117111746961555),(1081,7637834838364650610821),(1084,12819202210),(1085,140754468716734),(1086,139102651064483),(1087,1153060607593250925),(1090,1139534415481462938),(1091,140752589553823),(1092,136354475475064),(1095,1080985420899664029),(1096,563000534983155732),(1097,563003283292266521),(1100,1017935026518900883),(1101,117111746961556),(1102,84122707067025),(1103,8264825944947502260245),(1104,68725651185700),(1106,141303955292272),(1107,209460992057380),(1110,55617007907890002828402740),(1112,10604445793),(1115,860291444220592181),(1116,127006345076788),(1118,75566719199019676841795734),(1119,9298240003512342618217),(1121,127008022667411),(1122,10604380257),(1123,1139538264443338957),(1125,1139514621251829917),(1126,5756068781163868618805),(1127,117111142899764),(1129,101166211055668),(1130,127558852731087),(1131,1013430876867526815),(1134,8560320698775009263749),(1135,208915598770229),(1136,137454927200415),(1138,9335133491666540486841),(1140,116558836432921),(1141,16712007833),(1142,563000536660877341),(1143,9150598492536651579417),(1144,1441214007326769193),(1146,963859941059395735),(1147,1139532216055480416),(1150,1153045214564843613),(1151,117661972242516),(1152,4612194980716322660377),(1153,1139547059529613432),(1157,8892267488468435869832),(1158,1044962122512515238),(1159,127558852845743),(1162,70126220789195641760039074),(1163,1040455223410835663),(1167,1117010915222388856),(1169,16711983288),(1172,1076464776895651990),(1178,140754468741325),(1181,101165607100549),(1188,9445804949457486725286),(1190,123709488152726),(1198,136354475016279),(1199,17181909221),(1205,139104194666711),(1206,9445818455308029493410),(1207,1135033560404377661),(1209,1130533264211607716),(1210,125355601207437),(1211,136905372737720),(1213,123710025072775),(1214,9445872508949924954269),(1216,5111761501465225093738135687962820),(1217,9445818456959444689053),(1218,828760199515095190),(1220,1387212595857367081),(1223,8855464092651978825812),(1224,136353804386328),(1227,9445818456959444811983),(1232,1153058959735447742),(1233,132506655146153),(1236,1531274456545337369),(1237,127008694296791),(1238,1153060607257723039),(1241,14430150815),(1244,14430126287),(1245,1153060608801079458),(1246,132506655170695),(1248,968383331761438748),(1250,10604380185),(1251,9335133491666540486862),(1252,138553901154425),(1255,139104395968671),(1256,127008492937429),(1257,959353042561581192),(1258,132506655138011),(1259,9150666055327424430270),(1261,1139543212782575778),(1262,140754468659359),(1263,1135029716073283614),(1264,118210788794515),(1265,132506655146199),(1266,138551283908638),(1271,136350046027873),(1272,76171551124778208997392574),(1273,127008023158934),(1274,1085494517078237350),(1275,968378385436033183),(1276,76170591758968490734878868),(1277,9150292209824074612856),(1278,139104395952316),(1279,981902929958592674),(1282,1085495069049110694),(1285,4219251282054889266484086431613062),(1286,1085494518689226902),(1287,132506655113431),(1288,14430126215),(1290,1117025213370474616),(1291,16712081640),(1292,139103389237426),(1293,8781695141205238923414),(1295,1004420928631373854),(1296,118209849475231),(1298,8338914727846705537171),(1305,995412629462950021),(1307,139104395894989),(1309,127557107327109),(1310,127008492937366),(1312,9335047910074916995096),(1313,72544109475047531231707272),(1320,14362632313),(1322,131956831289431),(1323,14899929223),(1326,8117490733720443977873),(1328,8892267488468435869836),(1332,14698602694),(1333,132506655146182),(1334,9150598491986426708088),(1336,981886983952621719),(1337,14899929235),(1338,139103724904655),(1342,77380144857964063808282786),(1343,846763051743076492),(1344,7895918115861831000198),(1345,122060220809369),(1346,936857587298803857),(1347,77380587593332633129058480),(1348,968382783885197465),(1350,72846304058987637320040653),(1352,950348592085876873),(1353,9445732866023583219874),(1355,139104396026044),(1358,118211795796118),(1362,120960709206212),(1363,1126030763625906338),(1367,995397782834733202),(1368,140753663434974),(1370,563012082606710825),(1371,120960574963845),(1372,16980582584),(1373,1153054010859307228),(1375,120960574529669),(1376,1035908187637710969),(1377,122060220833945),(1378,1044958823038181538),(1379,127558852821199),(1381,1153058959735447774),(1382,8301958157964865077381),(1385,169330495365149),(1391,127008694263961),(1394,139104932823228),(1395,1044962121035686024),(1397,999920077985456290),(1398,118211594543254),(1400,2040049),(1401,1135026966690889852),(1404,207266330877972),(1405,16712007905),(1406,1116976830026424440),(1408,122060220809351),(1409,1139543211775852706),(1411,16712081633),(1415,139102651064525),(1416,1139527817807241369),(1417,1139528917520195737),(1422,123709957972125),(1426,1153045214430683344),(1430,8855473066865884733464),(1431,981902380337037433),(1432,139104060448988),(1433,990909029970133125),(1440,968375086901149849),(1442,16980582641),(1443,8892253978219175354504),(1446,1040435979473903751),(1448,84122707067015),(1450,125908847091925),(1451,14698602646),(1457,101165338615944),(1458,959367885968441477),(1461,1153054010657570978),(1462,139104396026076),(1463,1013427027301343385),(1464,828748653367836805),(1465,1117016417612955768),(1466,123709488152729),(1468,132506655170775),(1469,968375085223190663),(1470,101165741318280),(1471,9335034403677772824780),(1473,7933059319581075726472),(1474,1080995317645107374),(1479,1044958821762605192),(1481,1139534415213011140),(1483,9445813951710079991958),(1484,9335178522163913654445),(1486,1085494518890553540),(1489,1153060607592603709),(1491,139104932864153),(1492,59243416400319521383055493),(1493,1153060607929049303),(1495,67102983902946036624310416),(1497,1044949476048052369),(1498,1387177408263913492),(1502,1044962122311327951),(1504,83572547641368),(1505,1139534412461129885),(1506,1153060607727730850),(1507,1139534415548571810),(1508,8264848494286016135264),(1510,1040449725718372514),(1511,968382232652865668),(1516,67101803230257777141325974),(1520,7895909108658213396501),(1522,1035908187637710935),(1523,136349911810145),(1526,105016045478050),(1528,1153052361591808198),(1534,123155772080153),(1536,126454306889756),(1537,8191129076934062030990),(1538,72845898136035275568423052),(1540,9445818460806594298029),(1543,138552827412601),(1544,127558852821127),(1547,999917328870719647),(1550,8265109703064537825376),(1551,968378385436033159),(1552,986392782670373014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c00e8167012d 0x7c00e89910066 0xf4c15e88ac80ab 0x2c402a82a101a6) (w 0xea02ac01f04ba 0x51413f8a7103f2 0xf4c45682d312ea 0x974150822f01a6)) (q (w 0x301202bc0af0942 0xde421a807f0772 0x16e416c8a7112f6 0x25242af887905de) (w 0x4540228047096e 0x27542e6805711ea 0xcc00f80550a5e 0x17fc43281d6808b))) (q (q (w 0x268c4fa84db0322 0x1560e3829f04ba 0x21e4382819d0391 0x22e402a80b11096) (w 0x11600f8045053e 0x21e416987d90509 0xa1202ac28d05ea 0xf4c1698a7f12ea)) (q (w 0x28c0a080af04ba 0x2c7400940578022 0x17042c383e30656 0x2f04345407d8022) (w 0x11740098761138a 0xb4c29c807d08a6 0x15c147883305b2 0x3dc055814100aa)))) (q (q (q (w 0x97402280110146 0x116019801f015e 0x1560b981610d15 0x15e02a858b0d11) (w 0x7c00e81610e89 0x7c00e8097008a 0x11ec23b40458066 0xb4c2e688270ff2)) (q (w 0x2bc12e83d31526 0x170203ec0750282 0x134455785370b12 0x1d603a8165028a) (w 0xf8c2e683350c6d 0x14e42e085bf0b0e 0x1f4147807505a6 0x2b3400b838900eb))) (q (q (w 0x1a5c34182170cd2 0x59c0b581890d52 0x1164239801f003a 0x15c02a81130216) (w 0x1560198045020a 0x2b341c4887900e9 0x1b4436c89c501ba 0x44c02b80550d16)) (q (w 0x11408284590216 0x1a72019c01f0066 0x11645886df02ce 0x1aa02ac1050222) (w 0xcc02a801d0302 0x7c00e8991003e 0x2aba035c03300aa 0x18640a289f105de))))) (q (q (q (q (w 0x9fc413830f12ea 0x5041698813115a 0x3dc3a680d307a6 0x1ac40082a1045e) (w 0x2bc250801d04ba 0x1ae0198055003e 0x1d60bd816f0d59 0x1d435281610d7d)) (q (w 0x1ac01981171002 0x6945fe869c80fb 0xcc035807d0117 0x8c0c6816c8067) (w 0xacc019825d0452 0x7c02b808b08c2 0x4bc067813c8047 0x5645ec82d30e0a))) (q (q (w 0x8a4230818d0566 0x97417b8b4d05e6 0x15bc0b686dc80d7 0x1f600e86eb0da2) (w 0x15bc192834b0db9 0x10d42188aaf000a 0x1bac3688145029a 0x1b72045c0af003a)) (q (w 0x22c382856f106a 0x21e409b82d300f2 0x1f414e82ef05ea 0x1bac36889c504ba) (w 0x59c019806b003a 0x1164507407d803e 0x59c375807d0a62 0x7c019806b003a)))) (q (q (q (w 0x1164507816c80d7 0xa740c4856f0d36 0x4ec341825d002e 0x1ac00e86a908e6) (w 0x5e011801f0066 0x1e43ea80cf0d2d 0x1a7410b81830cd2 0xb4c02281310276)) (q (w 0x1c9c06e80ce80d7 0x60433e80790faa 0x4c4169806b02fa 0x2d341798229031a) (w 0x8c00b804505ee 0x5e00f803304ba 0x8e15080d3097d 0x1ae0198303002d))) (q (q (w 0x31c00a81610db1 0x16cc011806b01ae 0xcc00b88010542 0x1c5a00ac25d003e) (w 0x59c3544017918a 0x15b437140238dd6 0x1ae2e980ac8067 0x18da03cc5830405)) (q (w 0x1a4a03ec46308d2 0x10f4319408b86b2 0x28e1e18a84812f 0x2c92055c56d0ee9) (w 0x2bc416e40ad8b9a 0x1c72060c305027a 0x745f240c7968a 0x33e578813c8197)))))) (q (q (q (q (q (w 0x31a069c0cb0df5 0x31e43e813d14a2 0x12542fb8b4501b1 0x1ae409e80c70cae) (w 0x1d9a06ec70b018f 0x37437d856f168a 0xd5c1b0835b027a 0x3c206ec6b9018e)) (q (w 0xd6c1b0856f0ae2 0x1a5a078c0c706ae 0x1c9c06e80f38302 0x1bec35c80c11726) (w 0x278c56040dd81e2 0x4f45a287750616 0xd5c1b080dd16fe 0x37635c80c706b6))) (q (q (w 0x1c9a078c4f30055 0xefc1d341078302 0x31e00880c6821b 0x1d2208ac4590475) (w 0x17ec133411d8b96 0x4ce1aa8a8c8263 0x87209bc4690c7d 0xa84303413985be)) (q (w 0x5061508174827f 0x3e20a5c5cd091d 0x13e40f940f98162 0x56e00e89f082a3) (w 0x275a0b2c0a91449 0x14012416d803a 0x962b98660800b 0xaa0b8c5c50aa9)))) (q (q (q (w 0x13c40154175855e 0x636127802a82f3 0xaa0c8c19f0055 0x13ac0154195833a) (w 0x67e27a802a833b 0xaa0d2c4e70055 0x13b401541a989aa 0x72626d802a835f)) (q (w 0xaa0e5c4e10055 0x92401541d7854e 0x1be037802a83cf 0xaa038c0710055) (w 0x174015406580ca 0x68e0d1802a80bb 0xaa0f9c2a50055 0x70401541f9853e))) (q (q (w 0x71e0e3802a8383 0xaa0d0c1a10055 0x1a401541a7834e 0x7160e2802a80d3) (w 0xaa0f4c1e90055 0x74c0e8402b83de 0x6c60e981b083a3 0xac20f7c1d304ad)) (q (w 0x3841f241d383a6 0x362070c11b01ca 0x46e09e84e3099e 0x2b0418387c70279) (w 0x85e0fb85748407 0x8764af854f068d 0x125c24d82150361 0x89e0ba857e8363))))) (q (q (q (q (w 0x1dd4185821d092d 0x30409e83070236 0x8760e384b28237 0xd3208dc2030235) (w 0x87438a420380e2 0x4f4078830b0ada 0x29ac560422f860e 0x8ce183830b027a)) (q (w 0x8ca11ac7630c95 0x1dd211dc1170312 0x91e09e823b0b92 0x32e11d80cb0ee9) (w 0x91c065870b03c5 0x32e08b823b0312 0x3742f484870e4d 0x2ac0658697027a))) (q (q (w 0x2fc06e8197176a 0x6c20c4c0cb0d2e 0x62432a80ab09c6 0x2ae18580c1027a) (w 0x46e24682190235 0x65c26585770ae9 0x2ac38a801d0eea 0x19520c4c0cb0d2e)) (q (w 0x2ae05581890236 0x1c540e381c91409 0x2ac185813d0ada 0x213c18384ae8237) (w 0x626185813d0a5e 0x32c34b85e901b9 0x17540eb858081bb 0x2ac0bc80dd0e4e)))) (q (q (q (w 0x2ae08d8775027a 0x62206ec179142d 0x3ca08dc13d0392 0x33c06c40f38196) (w 0x33c48b80e0819f 0x1c9c06583c90182 0x33e055865701e6 0x33c37d80ef01a6)) (q (w 0xa8c4bb8106819f 0x1dd40658697027a 0x2e7456040d3819e 0x30606980c1027a) (w 0x36606080f30e4d 0x36437d856f01a5 0x7cc03881ec81b3 0x3be12d829c81c3))) (q (q (w 0x63c146819103d9 0x2d02079c06904b6 0xe545d7410783e6 0x4f6088822905ee) (w 0xfe20c4c1c501b1 0x64617b829d0ad2 0xff20d8c32f182d 0x6c42b085c1095a)) (q (w 0x7aa0c8c19105ee 0x5b20d8c5c1095a 0x8120f1c2f90a72 0x165a0f3c18d03ce) (w 0x71454441eb882e 0x4a44fd83310433 0x8a60f98071020a 0x1fdc08783d10ff5))))))) (q (q (q (q (q (q (w 0x1f4438e83d71206 0x19c07f8124821f 0x43c48186cb01a2 0x3fe3e883d70832) (w 0x43e0d3831d0231 0x1e5a08cc5c512f9 0x20c0e8423b8ade 0x4ac08080d8848f)) (q (w 0x31406c410196c6 0x414095812716f6 0x233c39342498c8a 0x10244ff424d90d6) (w 0x1c9c54e848b04ca 0xc4c5e78bcd07f2 0xf2450887070636 0x94e5198abe849f))) (q (q (w 0x1e0c44d836f0bd5 0x29a4214813484af 0x74209ac6c504a6 0x9943e0829705ea) (w 0x1c402d80d91186 0x966082812900ce 0x15a42b285b707f9 0x96e0828829065e)) (q (w 0x232c1cc425f8756 0x16ec1d085d706e2 0x17ac253831704f2 0x158454880531486) (w 0xcbc09b81cd0e4e 0xa2c1d588c31052 0x2d5c2b9870704be 0xeaa12fc259020a)))) (q (q (q (w 0x24c40a4267839e 0x15a40298267183e 0x2c508805b14ae 0x2e383810504be) (w 0x41a029c46d0279 0xaa4143405b838e 0x15a460e884907fa 0x4a2049c70707a2)) (q (w 0x41e06881050552 0x1c1c1e88a910126 0x19e03381068127 0xcc442a82a904b1) (w 0x30745ab83fb0bd6 0x1c1c04989b900ce 0x211c3be40678f4e 0x1fb2049c0b5017e))) (q (q (w 0x4143634107803a 0xdc42d241298942 0x6760ce8226827b 0xcbc60e831b0405) (w 0x18741d581cb13e6 0x1e9c0cf88ea8407 0x69c46e42038406 0xd22113c1a90912)) (q (w 0x2c3c18983e50436 0x1b141e48a690bd6 0xcbc24588988437 0x2cc47b826113f2) (w 0xcc438f88490c56 0xf2438387ff0436 0xcfc37f421b8d8a 0x1ada12fc6c50626))))) (q (q (q (q (w 0x86c12f824d0662 0x936127824c8437 0x40210cc8490431 0x67c2bf424f96ca) (w 0x2844059824c84bf 0x75c12f424d8792 0xbb40a9844084bf 0xa6442d802a82a7)) (q (w 0x70410242678536 0x261443c82630536 0x98e083895c8383 0x9de0e381c90055) (w 0x9ee2a685510b75 0x71402e826703d9 0xa545f681e884cf 0x130400187a483d3))) (q (q (w 0x4f213ec79f105e 0x17ac28b855302e2 0x1c1c565852f08c6 0x1f8209ec6f90b06) (w 0x1e42ce880b06e2 0x4f203cc5830a2e 0x18742b6879f09b2 0x10ac5e2413d8f52)) (q (w 0x34063417188c6 0x60400d40c7800e 0xa0e078859484ff 0x2400780130181) (w 0x265a143c4330846 0x4fc3a0428b88ae 0xa361438bc4827f 0x1b5c5ba428f8df2)))) (q (q (q (w 0xa4e2c680c7019a 0x69428a818d0ab9 0x1dac41880d8834b 0x27fc2998bf0853f) (w 0x2aec21a842515e6 0x882063c0c708b2 0x14bc2ad82218c22 0x6b419089728547)) (q (w 0x2406c41ad8a42 0x1562004c013001e 0x33a007c3b90a36 0x4e0088007001a) (w 0x232043c087048d 0x68424c424788da 0x19406742a58a3e 0x8540f8405980b2))) (q (q (w 0x68c1404065841e 0x11b417b88bc841f 0x71408988d2842b 0x98c3c641c583f2) (w 0xbdc0888b9684c7 0x3084004428188da 0x1e400442a7872a 0xabe2f482d48557)) (q (w 0x4f63d485c50279 0xac635581730d99 0x1efc159c1db0d85 0xaf63178286856b) (w 0x1692167c5170011 0x173436a8519050e 0x81415d888485a7 0x1ac16985350012)))))) (q (q (q (q (q (w 0x1ae1c2896b0daa 0x22102c1570ae9 0xaee2e680bb08ce 0x6ca169c0890011) (w 0x30216cc587079e 0x3060088007001a 0x1b540b882230011 0x8ca0b8c5830b8a)) (q (w 0x96406280d10432 0x4c569821303e6 0x3462ba86530bce 0xc744ff89e10465) (w 0x6860d0849f062a 0x30240c583c70aad 0x6344ff81f1076a 0x1940d087b10a1a))) (q (q (w 0x99c12c81c116ae 0x34425c81f3020a 0xe62032c0710026 0x44410a40d184f2) (w 0x175c140418b8b06 0x15cc022818b0343 0x14645b5418b80ca 0x290400485a508c6)) (q (w 0x46441b85c50daa 0x70600983d90d56 0x7042f481711391 0x7062ba864b0026) (w 0x1a242f489cf0561 0x2b4c022846d0382 0xeac2ba86530bce 0x2cb20c5c0650316)))) (q (q (q (w 0x5c436141c18302 0x15b456981f18f7e 0x11d40f842138026 0x4c30286310ada) (w 0x70416a85e90426 0x62e032818b0756 0x10dc209862107b9 0x20fc08741c1819a)) (q (w 0x1a7c11781af00d2 0x1aac0f08a5714e6 0x2722087c0130d4e 0x179c22c810f02ae) (w 0x192c40e81c10ca6 0x43446b410f8aea 0x1cf426886888383 0x295c5398ac50512))) (q (q (w 0xac20f0c0130d56 0x7840ab80c7818e 0x2aec15e80f10aea 0x43e08784590b9a) (w 0x22fc24f82c901d5 0x8bc4e3831d034e 0x4c52b8a73158a 0x2fc3d884b908b2)) (q (w 0xaf406340eb965a 0x31e22c85cd1576 0x179425e81a50295 0x104c1df8013018e) (w 0x3ac22c85cd1576 0x4e0c58065021e 0x19622c85cd1561 0x622009c0130b5d))))) (q (q (q (q (w 0x48c14d8b71018a 0x1c40f982f701fa 0xe6c54b878e81d7 0x43e15f82c9092a) (w 0x1c40f9893b0201 0x308423780088203 0x6260bd86ba8247 0x4e00a801309b9)) (q (w 0x2f6004825d0179 0x2da09fc13f16e9 0x1bc327834f084a 0x4fa05bc0c10782) (w 0x13c2a3413f8182 0x22027c1ff070e 0x30421a842504ea 0x30622c85cd1576))) (q (q (w 0x3620c5c9a90d99 0x1e0088007001a 0x182006c1af092d 0x1224152818f00a2) (w 0x71c0d4890d121e 0x1bb408881908023 0x4dc42c863680a3 0xcbc0e5807114d2)) (q (w 0x159c100804480c3 0xcbc0e581c7043a 0x24520d2c01300c2 0x3840158209031e) (w 0x71c0e5807103e6 0xac0d283388057 0x1e32070c0070026 0x3842b781a78302)))) (q (q (q (w 0x37c18440e1834a 0x9a44a6812107a2 0x4a06fc9ab065e 0x2f12090c0070056) (w 0x171c02488c7022a 0xc34282800c834b 0x18c433283df11be 0xb2413686050bce)) (q (w 0x122456381a50736 0x4c0e580df0ade 0x47a006c0bf000e 0x55c1cd85830b8e) (w 0x343c784c70aea 0x37c3cb81210d36 0x15bc00380130396 0x71c3ae400d81c2))) (q (q (w 0x4c00680e18a5e 0x1640f38276823f 0x286c14a80f705de 0x7240e387e703e6) (w 0x7242cf40f78a5e 0x48600980070736 0x18742f4802b0671 0x3400980070242)) (q (w 0xee4004411f823e 0x2b2c2af82a3177a 0x4864ea85cd08b2 0xec08a818d001d) (w 0x71c258855f0b72 0xee2e681c90a5e 0x4c006811f0ade 0x3d402c400d800e)))))))) (q (q (q (q (q (q (q (w 0x72c06f40f5825a 0x16e12e805a823f 0x71414a80f30235 0x9740fc81c70f82) (w 0x3ce00680130396 0x171403c87110011 0x7a432c412d8daa 0x1f040e2811b0346)) (q (w 0x46e12e81f9038e 0x7b4142805d1501 0x21e417b819503d2 0x71c0158299052a) (w 0x1c0e5825d03f2 0x36079800d0026 0xae22c85c70519 0x17622c85c7051d))) (q (q (w 0x3ce2e6862f0555 0x1e2c00980070021 0x8dc04d4011801a 0x14142a08543073e) (w 0x44c04a839900de 0x232c04b867908aa 0x1aec0c180ef0402 0x12d440285670a5a)) (q (w 0x71c46a821d1046 0x1e2c3c3877d000e 0x194432186530bce 0x72c008898f0aea) (w 0x4c0308699065e 0x5bc36d4011801a 0x175c00680618502 0x1df42b980110b1a)))) (q (q (q (w 0x38400688ff001a 0x4600688ff0026 0x4404ac007023d 0x4600688ff0026) (w 0x1a643a581730d75 0x23fc0fc805b08aa 0x71c14a829910f2 0x4c003825d03f2)) (q (w 0x46a02dc00d0022 0x4c008805b0392 0x3600688ff000e 0x7d417a8929154d) (w 0x17045c282908023 0x9b2009c29b052e 0x25e2fc805b83f6 0x160c2b682470dc5))) (q (q (w 0x44009409b82de 0xcc17b811108da 0x1c2b9809b03a6 0x460b78583001a) (w 0xeaa009c14f0089 0x1bb2008c4dd0022 0x2272019c28107b2 0x1a2c02a88c5016a)) (q (w 0x1bb420b85e90bbe 0x15d4019864a8137 0x5bc2b985d7099a 0xcc14086e88067) (w 0x13742b985d702de 0x461d58011001a 0x57431380870121 0xce0888215072a))))) (q (q (q (q (w 0xca043c0b907b9 0x8b40e8403385ee 0xb601685c1053a 0x23c43df82c70565) (w 0x15a401682e71032 0x2dd454181050ac2 0xad2070c7bb08b2 0x38435085e115a6)) (q (w 0x15d4329860d0bce 0x342b687bb099a 0x141407340118022 0x14b4173854311e2) (w 0x171c12186af10f6 0x39e11581d081c3 0xb2008c01109b9 0xe0c28440ef8ad2))) (q (q (w 0x193c20986f50b2e 0xbac174816b011e 0xe62089c8190ae6 0x5b429685430a0a) (w 0x46c29b843e8237 0x47e17b811b82da 0x55e00881051479 0x16b42a188cb10fd)) (q (w 0x22a0b6c52d0a72 0x22e132826d016a 0x73c4658bc90299 0x10fc045829d039a) (w 0x5c17386bf00f6 0x2f220a6c8f102c2 0x1afc005825b039e 0x1c0b7814d058e)))) (q (q (q (w 0x194c2f3860d0022 0x11b408284cd0aea 0x55c23484630012 0x215452e400b801a) (w 0xa740e681cf1196 0x2314173807b0116 0x2a44068408b91e2 0xafc19788c31052)) (q (w 0x2b4c356843f0116 0x44003800b0dbe 0x15d432985e70c1a 0x11b4082800d099a) (w 0x55c23484630012 0x5bc0c886ec8017 0x5bc4ef408b820a 0x4400587a90116))) (q (q (w 0x175c1738b968017 0x15cc045c58d1032 0x13342ba86530c1a 0x5bc04d40d1820a) (w 0xd45e4889c8137 0x1afc0a6c5f900b6 0x206400b809b0dbe 0x179c30682c90596)) (q (w 0x192c40e81850ca6 0xfb422484cd0aea 0x34423682890b1a 0x2e00681050016) (w 0x206a04dc1810d15 0x44419783ff0ad2 0x11b4022409b8136 0x2c0e980110136)))))) (q (q (q (q (q (w 0x26e0b78573001a 0x27640b85690139 0x11b408882f71442 0x160c0e980130dbe) (w 0x26c00680110ae6 0x2c00940d18016 0x2c0d086de8017 0x2e2b9809b01a2)) (q (w 0x1b24465843f0b45 0x240e6816304f2 0x70c09b825b1522 0x160c19788c31052) (w 0x1e940088007020a 0x28f2009c00b0f9e 0x41400986e908da 0xa42009c00b0022))) (q (q (w 0x74c5108817095a 0x1ba4236811111c2 0x1a9c2c1857302d2 0x4400687cf0026) (w 0x1e92009c00b0f4a 0x1ba204dc00b02de 0x16342b9809b0342 0x1e82005c00b0026)) (q (w 0x2b7c00840138362 0x2e8c2a1409b8016 0x1834321824311e2 0xb9c2ba86530ca2) (w 0x25ac1c282870a5a 0x2c00885c714ea 0x1aaa068c00d099a 0x55e04d80d102ce)))) (q (q (q (w 0x14241c186f50c9d 0x59c02b8669009e 0x61420a82eb05d2 0x1f8c32187dd02d6) (w 0x1944165860d103a 0x13342ba86530c96 0x17741648243029e 0x133400584590aea)) (q (w 0x55e0ab809b001a 0x116400880d100a1 0x272028c1570016 0x27651081110ac6) (w 0xb9c04e87df0d15 0x194c30685e71032 0x15cc16481d30aea 0x14400684cd08b2))) (q (q (w 0x55c04d800b0022 0x1c25c80de80a3 0x26c10286a681a3 0x14402e87cf01a2) (w 0x2e00880070016 0x78c5ec88cb1731 0x160c17b8755087e 0x122426988c680a3)) (q (w 0x77c026812480bb 0x215402e878f032e 0x24028816d0eda 0xbdc6108755087e) (w 0x17d4008800701fa 0x90c2c186510c86 0x2b4c1bd816f0dba 0x13342ba86530bce))))) (q (q (q (q (w 0x2c006856f0f1a 0x1340fb839a809b 0x15d42b7800b0f1a 0x1a6a026c00d099a) (w 0x15bc005804d034e 0x14628e8b30809b 0xdc05c816b0001 0x30c1b2867703be)) (q (w 0x454028878f032e 0x17d42f3864301c2 0x194c32586510c1a 0x90c2b784cd0aea) (w 0x12408b82550dba 0x653a800d0ade 0x1b408a807b005d 0xe0c01a83c10226))) (q (q (w 0x23c027850900b6 0x105417582e90bf2 0x1f8c32187dd02d6 0xb2c2be860d0bce) (w 0xa24329864b0ca2 0x1d6426685730aea 0xe6c16482430f26 0x15bc02680110002)) (q (w 0xd60a7800b001a 0x134c58e8ac7165d 0xe6c144857d02aa 0x42f1878f0912) (w 0x3f402684610022 0x15bc01a86dd05ee 0xe6a000c00b001a 0x190c23080e10c02)))) (q (q (q (w 0x192c32886dd0c1a 0x2fc2ba81670ca6 0x15bc02680010d36 0x8ec005800d099a) (w 0xc22000c0150016 0x9645398a5701ae 0x7ba005c2a11506 0x2d5c0cd4011844a)) (q (w 0x4404c403588b2 0x25342b0802c8023 0xca016c4590c9a 0xc5c31b403788da) (w 0x4dc1d080f914d2 0x11640194049865e 0x43408a84848067 0x1362e382e5126a))) (q (q (w 0xb8445e82df0235 0xb9c35d86db143e 0x23c433c817b02de 0x90c3be80070306) (w 0x190c329860d0b06 0x1e1c26685750ca2 0x16ba027c00d0002 0x287c08f40518002)) (q (w 0x1aec028816f0db6 0x41402782bf058e 0x190c3c582430efa 0x1e1c26685750ca2) (w 0x1a62027c00d0002 0x43be804f0302 0x3bc1fe404f802a 0x182028c1051506))))))) (q (q (q (q (q (q (w 0x15cc027858d0bae 0xaa027c0010efa 0xb2015c96b072e 0x1e2c40c82e70026) (w 0x2a0c2b085690056 0x1e1c003813f020a 0x954474401388b2 0x1b6c04e80328057)) (q (w 0x74c40c82e702ce 0xac3c584590ae6 0x1e1c02780130d32 0x183400a8001001a) (w 0x1e1c26685750ca6 0x132009c001001a 0x4bc065402b87da 0x82c10481451752))) (q (q (w 0x28404c822503de 0x4c00088fe805b 0x189c02080e68003 0x4e07e815d011a) (w 0x1363d481870f3d 0x1ed2027c1d90735 0x132c000852b030e 0x5bc026405b801a)) (q (w 0x13617380010ada 0x17144d681710d59 0x14d402081d080bb 0x15842b485c10402) (w 0x4140ae81911506 0x1744ef86ed0d56 0x1d5428580088083 0x160c2e2811901fa)))) (q (q (q (w 0xe6c34d86bd0dba 0x4f2020c0070082 0x17144ee405d82f6 0x13c5bc87bf0dc6) (w 0x400684c500b6 0x6040204061892a 0xb9c000813d00ba 0x136026800d092a)) (q (w 0x1afc08281490299 0x6140b78045002e 0x194c32585e7103a 0xb2400682890aea) (w 0xfb4224814f009a 0x2365bc879c80bb 0x17426284cb0f3e 0x98c006816f0002))) (q (q (w 0x15a4029405d82de 0x1b8c23687e91506 0x5a029c4c50d42 0x11b45064017913a) (w 0x5c34540998002 0x85c02980550132 0x224405a85e900ba 0x13400684170592)) (q (w 0x164c0c988a6802f 0x3f403681230a26 0x1a6c35e86dd0f1e 0xb242c680010cf6) (w 0x132c2b785e9082e 0x60c00b82170972 0xb9c20b8891016a 0x134164800d0512))))) (q (q (q (q (w 0x6b4055401780ba 0x26f4267890f0c2a 0x6e4188405382b6 0x56c02986270f3a) (w 0x564153812f0756 0x1c2ba86530bea 0x1afc2c682e70002 0x11b4026800d0512)) (q (w 0x5c02e86df0222 0x1314506879e809b 0x342368111009a 0x17400b86df0002) (w 0x14aa00bc01704c6 0x13626286a10282 0x2bc029c1e50d3d 0x132c1f68001009a))) (q (q (w 0x5c00a404d801a 0x1762228008802f 0xc440ef821f037d 0xdb40a84099832e) (w 0x1b0c23681aa8137 0x27637186a10d02 0x164c2c8841d02a1 0x1e745bc82628157)) (q (w 0x16fc29789c88173 0x42e6838508b2 0x34600b82e70197 0x4068856d009d) (w 0x164a068c56f05ce 0x35e32587e311fa 0x35c2b6898312dd 0x241dc858d0aea)))) (q (q (q (w 0x16f42df85870a5e 0x5c05d85cd08b2 0x37e06882e70002 0x1f8c000853f0155) (w 0xbac17485750c96 0xb3406b40ab85f6 0x118415d89830772 0x15d405580d78dba)) (q (w 0x42e6856f05ce 0x6f404b40ab802e 0xbec00a83110132 0x1d6422485f90bde) (w 0x194c2fa85e701ae 0x42e682e70aea 0x34406f80ab001a 0x88204bc0170ade))) (q (q (w 0x14bc4d086f709b2 0x17204cc3bf0b9a 0x16f4295855f0b0e 0x3400384590242) (w 0x12e400080bb0b9a 0x17404c85fa80bb 0x40068007098a 0x173422c896c80bb)) (q (w 0x1e3c31081988133 0x5fc0ee80f30232 0x17345b5811508a6 0x2d40a340ab840e) (w 0x15f43dc843500f6 0x5ac0b08015011e 0x342b985e70156 0x2dac23086dd022a)))))) (q (q (q (q (q (w 0x25c10380990b9a 0xb9c00b856f00ba 0x15d432980070002 0x5e173801700ba) (w 0x6040bd816f0081 0x1060068001027a 0x104047c2c90029 0x194c30682ff0083)) (q (w 0x25e2b780170aea 0xc4404e80c30375 0x169420980870dc2 0x171454b85191596) (w 0x112400080070b06 0x20742f385f50ade 0xb0408482bf0c96 0x15d4329860d05fe))) (q (q (w 0x27944078017001a 0x60c0bd816f031e 0x1d2043c0010302 0x21c4f2846d02e2) (w 0x4003813d02de 0x23c17f4087812e 0x23e2ba86530c1a 0x9fa043c017010e)) (q (w 0xbdc0204097825a 0x1e340b786dd05fe 0x21c2ba86530c1a 0x52020c56f002e) (w 0x194c30682ff058a 0x10602080170aea 0x27940b586950d0d 0x182c17f82bf00d6)))) (q (q (q (w 0x5c00080070196 0xd0c34d40878082 0x21c1cd858303ba 0x10400085cd0ade) (w 0x1242020c017011e 0x182043c3d90592 0x1e7c00b808702de 0x7c0068041098a)) (q (w 0x45bc805a80c3 0x21c0c0804c80b7 0x5c030805b011a 0x400680410996) (w 0x1e7c0b786e2809b 0x16e0068041098a 0x1c5bc859f0f69 0x3426584b90002))) (q (q (w 0x2bc0c0805280c3 0x16c0468061010e 0x5c000804d05ee 0x13600680410996) (w 0x64c1ec84df0735 0x15bc135878d0f1e 0x43c17f860910ba 0x10426580170002)) (q (w 0x2bc3124017801a 0x132c02684dd002e 0x17ea00bc00d0082 0x173400684c50902) (w 0x13600b80410002 0x14bc4ea810d14f9 0x173425c8007009a 0x5c020805d0002))))) (q (q (q (q (w 0x10631d829e802f 0x17140b889dd00e9 0x4141b38bb2809b 0x4f402689c880a7) (w 0x26a026c001000e 0x105c0f5861f0586 0x123429f83ab0fc6 0x15d4325823d0472)) (q (w 0x3400b8001009a 0x5c4360404d803e 0xbf43ab405b8f6a 0x1c569805b00bb) (w 0x194c2f380170002 0x2f2043c00d0aea 0x6c2e286d500f2 0x1c09e80870302))) (q (q (w 0x1e6026848b0002 0x15d432583d90029 0x23e1ea879c810f 0x192c03c8087003e) (w 0x1374026800d0aea 0x1e62e28a86809b 0xa2415780530d85 0x1e43df84dd003e)) (q (w 0x1e7c12086810786 0x13425c84c50a56 0x8dc000800d000e 0x2de4000404d802e) (w 0x167c1cd4053809a 0x1c267805300f3 0x22029c04d0002 0x171436a87110fde)))) (q (q (q (w 0x42978017046e 0x26402e87b48133 0x194c2f38017009a 0x25c029800d0aea) (w 0x4026852f000e 0xdec118813880a7 0xe6c33d887902f6 0x1c1208053009e)) (q (w 0x128400b8237001a 0x15bc000804d0a5e 0x21c027c001027a 0x176246808c80a7) (w 0xf544f18129066d 0x192c027805d0f3a 0x1e3402680010aea 0x13e006856f00a6))) (q (q (w 0x4003806100f1 0x13c02680538972 0x1a7c1e184c280bb 0x228405781810cfe) (w 0x12e402680010482 0x5c02781d50996 0x18602e8417001a 0x13405784171141)) (q (w 0x3400b804f03aa 0x13c265862500ba 0x132c05c8061001a 0x4006804d009e) (w 0x402080c6809b 0x5843704041809a 0x1c02087b500b6 0x402684590b9a))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c0bf839a8083 0x1342b780010082 0x1ac06086cc8083 0x179c3ab82bf058e) (w 0x104c0c5404f8ca6 0xb6c00d80c11576 0x1c325881d009e 0x10400680010b9a)) (q (w 0x6e2ba804d08b2 0x160c0ee83430e11 0x42e6801b0736 0x2db200dc04d0ade) (w 0x1efc2fd87ab057a 0x6c26284cb00a6 0x6e0268001001a 0x1b04020c5150b31))) (q (q (w 0x1c144814b0182 0x42e68017046e 0x19a2027c04d0036 0x7a029c66b0dce) (w 0x18c505401f809e 0x29cc06c888700ee 0xefc52b84d700a6 0x52c09f81f50182)) (q (w 0x1c2ba864b07aa 0x163400085cd046e 0x5c00682410036 0x6e00f804d08b2) (w 0x13400b82370ded 0x52a00dc01b0002 0x132c09087ab0082 0x1c00d84b9098a)))) (q (q (q (w 0x173400b8237001a 0x1bdc26e8001009a 0x40268017046e 0x33a00dc5af002f) (w 0x20c09780a100be 0x56403f83bd0496 0x48c178815d0096 0x3f4091401f81fa)) (q (w 0x1a6417b801e8083 0x19e40b781810db6 0x40c480070306 0x1a6200fc0170efa) (w 0x1dec00f81810016 0x15bc00b877d000e 0x7e0b78a1e8017 0x2c47f80170efa))) (q (q (w 0x2fb42d2400b802e 0x26ec3878009001e 0x1734317818713b6 0x1562007c9d50a5e) (w 0x14bc5b582510d62 0x12c22c88fe8097 0x17340b58679078a 0x1b6c2ba864b0fc6)) (q (w 0x6c007878b0a8a 0x5c00380010016 0x2de447f400b802a 0x1e0400084cb0efe) (w 0x5c006800b098a 0x1f405287128003 0x2122005c0b1161e 0x1c430983fb1706))))) (q (q (q (q (w 0x361e481f3020a 0x112007c56d1381 0x44d980b1001a 0x2c0c2138008801b) (w 0x3200bca370daa 0x27fa006c00106c6 0x94c09a884910de 0x27e200dc0070d8a)) (q (w 0xf0c38c404b9132 0x6c18d806906a2 0x2c041fb8a73019e 0x341e480f11366) (w 0x18ac1ff404d8002 0x13e00383c9097e 0x42c06c80e3041d 0x9740fc81c5009e))) (q (q (w 0x41b18001009a 0x274400589c8809b 0x5a4356404f8002 0xfdc00d82d51126) (w 0x2b0c1e489d11366 0x22a029c04f0002 0x1834027857300aa 0x1e9426685750ca6)) (q (w 0x3a026c053009a 0xfdc00d89c9065a 0x5c1e48ac313a2 0x3e0038001009a) (w 0x400789d10755 0xfdc052827e801f 0x1c00780010792 0x984245804a802f)))) (q (q (q (w 0x2cc00d862b0e3e 0x21ac58083f71092 0x163400383c913a2 0x9340078001002e) (w 0x41b18001001e 0x1ea458986be801f 0x1d5a00bc2c9058e 0x1cd2025c1970926)) (q (w 0x1d3c022404d865e 0x11b422c800100ea 0x3c23484630012 0xed402683aa809f) (w 0x2422c804f0626 0x4007846908c6 0x2d4300400d801a 0x23c58787a9108e))) (q (q (w 0x2c3c3d485750c96 0x11a423180090002 0x1360078459009e 0x9f43ce81330f49) (w 0x402684cb099a 0x11a4231800908b2 0x36006804f001e 0x13c00682570435)) (q (w 0x4007845908d2 0x2d1c169809e801b 0x11042358c02801f 0x1c08883b10112) (w 0x97c11481b6809b 0x14e0cf880c809f 0x1c5818a37064d 0x34a02ac7890016)))))) (q (q (q (q (q (w 0x1761e480c906fe 0x104c365841900a9 0x11b435a4055809e 0x118c167405f800e) (w 0x1c36a88070d6a 0x22da031c41300c3 0x170c03e81030a46 0x7440386b515ca)) (q (w 0x104c0318069800e 0x1a2027c055009e 0x122c0b2405580c2 0x247c54e40638012) (w 0x1e243658abf0036 0x1f4420b841b0037 0x1f2027c04f0826 0x1a65758aa50626))) (q (q (w 0x19ba027c25f009d 0x1f2035c19704e6 0x2bac552831315e2 0x1b0c06a86a080eb) (w 0x1a7c06a86c080ef 0xc7c264807c80f3 0x1dc03580790107 0x2a94426830d016a)) (q (w 0x1c00e82c915d6 0x106c00d818105c6 0x6e0278413082e 0xc3403580730f65) (w 0x1f4458986cb058e 0xf9405a805d0f7a 0x1e241e483e7156e 0x1aa400d804f0826)))) (q (q (q (w 0x3fc375404f8302 0x604354801b02de 0x180c03e404f809e 0x1c2c186b50b86) (w 0x1e6154824880bb 0x7e003801f0d69 0x1d600380750f15 0x160c2e1805d0601)) (q (w 0x1d400f807d8792 0x5ec366401f8826 0x104c00f8055003e 0x1e200fc04f0036) (w 0x15411f4075820a 0x60403a86aa80f3 0x11cc02f804480eb 0x1e420980750ed2))) (q (q (w 0x6c209801f07ae 0x1843c5401b809e 0x138c15b805a803f 0x21342bc830d016a) (w 0x14fc452801f154a 0x6a00fc0070276 0x7a00dc04f15e2 0x76c3cf401f8b1a)) (q (w 0x7c0bc8578809f 0x7e00e804f0b9e 0x1df402dc4590d69 0x104c00f800700fa) (w 0x13243ce401f8036 0x2c1c3cf405f88b2 0xc3405a805f00d6 0x745758aa5109a))))) (q (q (q (q (w 0x114202fc0070592 0xee405640758baa 0x1d63e480750012 0x17e06e805f0efa) (w 0x11f2034c00700d1 0x172c08e8459021a 0x17c034877d00f3 0x6c209801f03fa)) (q (w 0x1e740cb8820803f 0x2b9402e8505057e 0x1e9400e804f100e 0x14c44f841300c2) (w 0x13e00d801f00ce 0x104c027800700b5 0x9940a989f6809f 0x29840e880d914e6))) (q (q (w 0x2403d8a3b048a 0x119400383c3009a 0x114277801d0222 0x37434e817d0cfa) (w 0x7401b404d8f4a 0x248a022c0450a7e 0x114480879d03ae 0x13c0fe869d009a)) (q (w 0x6c033801b003e 0x11603a8078803f 0x18a00fc413003e 0x3945768b550626) (w 0x2a944268ab7119a 0x1df2026c01d0792 0x7f2026c04d008a 0x104c35f841f00aa)))) (q (q (q (w 0x104c026804f808a 0x1e72026c01f0036 0x743cf806b0106 0x2d4101830d002e) (w 0x1df45758aa5109a 0x1340278045000e 0x5e00d8413003e 0x145c16b81e70505)) (q (w 0x2eac145876710c2 0x70200fc0070ba6 0x5c3d3841305b2 0x11600b80230036) (w 0xd600381050069 0x6c00b87a7008a 0x13600b883d008b 0x1e22027c007178d))) (q (q (w 0x13c3e8841f1586 0x114365804d08b2 0x104c00d80170f4e 0x6e0038614802f) (w 0x20da022c0071785 0x1c137404d800e 0x14e0038482809f 0x84202ac00701f5)) (q (w 0x1c07b405b800e 0x1e003803a80bb 0x1f42015c02b1111 0x1e24365802b05a2) (w 0xae354888906c6 0xac44484370199 0xd2418684788077 0x176c0d783290f66))))))) (q (q (q (q (q (q (w 0x25432780b70f7a 0x1a142f883c108b2 0x1f3401d87d102fa 0xac3548889002e) (w 0x222421b801e8077 0x1f4200fc03b0056 0x2fc00b801f0bbe 0x1aa444483630f12)) (q (w 0xcc09b85da803f 0x5f422d86850c9e 0x7c35488890046 0x222441e80c1107a) (w 0x1fdc2b08050803f 0x1f0a015c46d05ee 0xae41b1801f0526 0x159450a862c8067))) (q (q (w 0xcbc53587af14d2 0x194019403b89b2 0x31402c40338572 0xca028c12b024e) (w 0x27ba02cc01f0452 0x7c3d380590056 0xae00f8033006a 0x7c3d3852513dd)) (q (w 0x122019c02b065e 0xcc4d5810d08b2 0xac01d802b003e 0xdc458401f803e) (w 0xce21680088057 0xc3401ac06f171d 0xee12f801e806f 0x7f2024c5cb0901)))) (q (q (q (w 0x1b9404985c30bbe 0x1df202cc18112be 0x2ae4472879d0be6 0x1640c0801d0016) (w 0x2ad4024879c8017 0x1640c0800b03fa 0x2c02487a48017 0x74015400b8302)) (q (w 0x9438180e88057 0xac34e83630dca 0x7c00b803b0016 0x2c15483f48017) (w 0x17a43df400b803e 0x2bc400f40178f02 0x117c23f400b8016 0x1fc2908380803f))) (q (q (w 0xae0058038804b 0x2c3cc81b50f7a 0xc4c00f86ea8073 0xf0401a816714da) (w 0x72c34285f115ce 0x1cc3d98ab502fa 0x1e9c35487cd0f7a 0xac01c87d1036e)) (q (w 0x118420988ee803f 0x2c3cc84950bca 0x1e2435481b70f4e 0x27f200fc023003e) (w 0x260c15d402b809a 0x8c23085cd05ee 0x6dc3d3883d003e 0x12cc19987e4803f))))) (q (q (q (q (w 0x122456380910962 0x2bf4092402389a6 0x3f43c4863d01aa 0xe602e870c806b) (w 0x7a015c43d0055 0x7cc12740398072 0x12600f803b80e2 0x5ec365805513dd)) (q (w 0x1ecc0248ab50fa2 0x1263e6801f00e6 0xedc12283150059 0x1a14036804100f6) (w 0x177c0c187b3016a 0x1bac17b80eb156a 0x105c0bd86cb02de 0x1f340248789092a))) (q (q (w 0xb60058799003e 0xf5c5f3803513dd 0xe40164035803e 0x1eca01cc00b0f32) (w 0x22840c981970a26 0x242c128801b04f6 0x1a140368041001e 0x3f46108a150306)) (q (w 0x240c016801f05ee 0x1b2c20b85df016a 0x1e2424a80390512 0x27bc0058799006a) (w 0x6e0b086ea801f 0x1c408086cb16fa 0x185a016c01f03e6 0xd62e6850f16e6)))) (q (q (q (w 0x166c06a87710759 0x2c3e889030e86 0x57c3754039803e 0x36c47687888083) (w 0x193c2098ab50f66 0x1b2c3e6802d08c2 0x1e9c3c884a50fa2 0x1b2c00d801f001e)) (q (w 0x57401180128037 0x2ad43d980fd05ee 0xe43e6802d08c2 0x7c00787a70036) (w 0x1bac0b586848027 0x21401340138026 0xc74439402393f6 0x1bd401181250ee2))) (q (q (w 0x282011c06d0782 0x1ec18a80250022 0x1b4011864f16e6 0x2ad43d980130782) (w 0xb43e6801b0072 0x4600787a7003e 0x1e9c00882ad0081 0x2d42009c6cb001e)) (q (w 0xbc05180ed008e 0xd745b9837d06ea 0xd43b28617094a 0xefc009868500da) (w 0x442e6801f055a 0x2ac2009c00f0f4e 0x173400988430e36 0x3e00787a70022)))))) (q (q (q (q (q (w 0x2952008c01d1801 0x1af2009c00f003a 0x46007800b0022 0x1e3200dcc010d79) (w 0x10c3d5401f820e 0x2ad42b880238d42 0x2c0bd801a804b 0x2c131800f003a)) (q (w 0x9e0a1869a8037 0xb63dd85710f2d 0x39405380a91431 0x43423e80811666) (w 0x10bc10687470946 0x257c2458ba70016 0x6c007801d0ba2 0xbc0b98028805f))) (q (q (w 0x7f400582710062 0xa600d800f08e6 0x3c0cf8afb0035 0x50c0b9869a8037) (w 0x5cc011402f8016 0xbc2b88ab5003a 0x8e00d8029001e 0x107c31c85e50d41)) (q (w 0x15c400e87810f56 0xa455a8023005e 0x2c016800f0036 0x46008800f003a) (w 0x14200dc2710f35 0x6043f6402381ea 0x3c005801b003a 0x1dc2e187c48053)))) (q (q (q (w 0x10f409d800f003a 0x3c00d85710022 0x6c208800b0052 0x4c2014c00b001e) (w 0x12543c5801d0ae2 0xa4005800f0036 0x4421b84708037 0x6c00780190ba2)) (q (w 0x6e12f800e8033 0x3c0c0800b003d 0x2c0098796803f 0x6c01280188027) (w 0x7c013800f003a 0x7c0138a550016 0x6e007801d0016 0x6c00fc703001d))) (q (q (w 0x5c3cf401b8022 0x3c00e858d0ae2 0x2c00c801b0dfa 0x3c00e87ac802f) (w 0x6e00580270036 0x5bc05a80230dc5 0x165c32f882b06d6 0x5d40ce87ab0a0e)) (q (w 0x1eaa011c417003a 0x1a840118ab50c72 0x4400c8571003a 0x98c013801b001e) (w 0x2e00980170016 0x2bc4005801f0021 0xfc19d400b801e 0x15bc005400f868e))))) (q (q (q (q (w 0x4e006800a8023 0x5e005800d0d35 0x1e3200cc3d70001 0x343c7401b801a) (w 0x89c43680d8803b 0x8e0068796803f 0x7e2448c11003d 0x122400f8ac7111d)) (q (w 0x15a00fc1cb0006 0x6043c68053009e 0x17ec00581b50002 0x16a012c00b0026) (w 0x94607402789a6 0x2c2b6800b0026 0x3600686bc804b 0x1fc401081b30011))) (q (q (w 0x1b7421883ef0f46 0x2605a836317c2 0x12a41af84210065 0x19ea010c0f10006) (w 0x131c0be84ab006e 0xd8c164800b0a0e 0x9c18c89808053 0x72c014801d0912)) (q (w 0xd8c3cb80250b1a 0x4400581810036 0xc4c08a402789ba 0xd7c0108007001e) (w 0xd8c07883bf0006 0x16341b18027000f 0x604008801b004a 0x2c000813b0016)))) (q (q (q (w 0x7c014801c801f 0x2c00387970396 0xd8c26e83630b1a 0x3c00680010016) (w 0x2c0c080110036 0x240004007804a 0x8d42ba40098016 0x2c001801d0996)) (q (w 0x2c01182c90002 0x15d2001c007004a 0x2400584cd15f2 0x59c0038003004a) (w 0xc0c0801a8007 0x5c005856f0016 0x401d80038022 0x14c400540078016))) (q (q (w 0x5ec35e40098026 0x1dec3cd87970056 0xa006c01304c6 0x2624293400f8086) (w 0x60c33d800f0c4a 0x10f42ba86530bce 0xc131857d01aa 0x1e6c3bd85830a7e)) (q (w 0x34003800b0026 0x460218624801b 0x4c131817b0019 0xa7417a8044801b) (w 0x18d406c89d3007a 0x2c441b780050ad2 0xc06a8b6f0e42 0x4c3bd879b085e)))))))) (q (q (q (w 0x5840044005801a 0x3400286bd04aa 0x2c00c80130f36 0xc6c4398252800b) (w 0x35403681250c6a 0x4c35e81830cf6 0x98c00580010006 0x10c3c740098026)) (q (w 0xb240258006801b 0x145b7830d001a 0x4c00180090d7a 0x5ec004c00b0002) (w 0x104c3b2867a802f 0x65c45085cd02ee 0x1c3cb800f0f1e 0x5c13180050012))) (q (q (w 0x178c00640098026 0x4c00380030012 0x2c00080050b1a 0xa002c00b0ade) (w 0x1426580130022 0x2c00080070016 0x2a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h91 h100 h108 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2570439 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1069 85),(R u101 Z2304 101),Z3566⟩,⟨(R Z298 u69 69),(R Z1338 u122 122),(R (R Z2484 u80 80) u108 108),Z3911⟩,⟨(R u91 Z546 91),Z1659,(R u101 (R u85 Z2745 85) 101),Z3997⟩,⟨(R u32 (R u16 Z796 16) 32),Z1957,(R (R Z3103 u108 108) u123 123),Z4117⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1156 85),Z2356,Z3710⟩,⟨(R Z405 u80 80),(R u91 Z1423 91),Z2594,Z3933⟩,⟨Z605,Z1757,Z2798,Z4014⟩,⟨Z922,Z2019,(R Z3207 u122 122),Z4135⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),Z2376,Z3828⟩,⟨Z478,(R u32 Z1501 32),Z2652,Z3953⟩,⟨Z706,(R u100 Z1850 100),(R Z2880 u64 64),Z4039⟩,⟨(R u91 Z967 91),(R u100 Z2055 100),(R u127 (R Z3263 u123 123) 127),Z4154⟩⟩,⟨⟨Z179,(R u121 Z1271 121),(R u127 Z2418 127),Z3877⟩,⟨Z504,(R Z1547 u96 96),(R u100 Z2683 100),Z3973⟩,⟨(R u32 (R u16 Z780 16) 32),(R u101 Z1898 101),(R u121 Z2940 121),Z4087⟩,⟨Z1018,Z2150,Z3331,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1103 85),(R u101 Z2316 101),Z3615⟩,⟨Z335,(R u91 Z1369 91),(R u121 Z2516 121),Z3918⟩,⟨Z551,(R u101 (R u65 Z1703 65) 101),Z2767,Z4001⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1972 37),(R u127 (R u121 Z3144 121) 127),Z4121⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1166 85),Z2362,Z3716⟩,⟨(R u65 Z441 65),(R u91 Z1430 91),Z2630,Z3937⟩,⟨(R Z615 u108 108),(R u100 Z1796 100),Z2803,Z4023⟩,⟨Z926,(R u100 Z2043 100),(R u127 Z3240 127),Z4139⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2383,Z3858⟩,⟨Z489,(R u32 Z1513 32),Z2660,Z3957⟩,⟨(R Z720 u80 80),(R (R u100 Z1866 100) u108 108),Z2887,Z4043⟩,⟨Z972,(R u121 Z2093 121),(R u127 Z3295 127),Z4158⟩⟩,⟨⟨(R u100 Z183 100),Z1305,(R u127 Z2425 127),Z3895⟩,⟨Z508,(R u32 Z1556 32),(R u100 Z2687 100),Z3977⟩,⟨(R u16 Z784 16),(R u37 Z1907 37),(R u121 Z2944 121),Z4092⟩,⟨Z1037,(R (R Z2167 u108 108) u122 122),Z3341,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1107 85),Z2325,Z3632⟩,⟨(R Z349 u69 69),(R u91 Z1381 91),(R (R Z2563 u49 49) u58 58),Z3922⟩,⟨(R u91 Z557 91),(R Z1735 u36 36),Z2790,Z4006⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1995 101),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4126⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),Z2368,Z3763⟩,⟨(R u65 Z450 65),(R Z1446 u96 96),(R Z2642 u123 123),Z3942⟩,⟨Z647,(R u100 Z1800 100),Z2838,Z4027⟩,⟨Z930,Z2047,(R u127 Z3247 127),Z4144⟩⟩,⟨⟨(R Z163 u36 36),Z1224,Z2409,Z3862⟩,⟨Z496,Z1519,Z2675,Z3962⟩,⟨Z761,(R (R u100 Z1870 100) u108 108),Z2903,Z4047⟩,⟨Z985,(R u121 Z2106 121),Z3302,Z4165⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1313 u25 25) u58 58),Z2430,Z3899⟩,⟨Z512,(R u127 Z1595 127),Z2691,Z3982⟩,⟨(R u16 Z788 16),(R u101 Z1933 101),(R u59 (R u57 Z3013 57) 59),Z4096⟩,⟨Z1041,Z2207,Z3509,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1111 85),Z2342,Z3668⟩,⟨(R Z401 u80 80),(R (R u91 Z1391 91) u123 123),(R Z2589 u122 122),Z3929⟩,⟨(R u16 Z576 16),(R u100 Z1752 100),Z2794,Z4010⟩,⟨Z901,(R u101 Z1999 101),Z3187,Z4130⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1187 32),Z2372,Z3782⟩,⟨Z469,(R u85 Z1482 85),Z2647,Z3948⟩,⟨(R Z670 u69 69),Z1811,(R u127 Z2850 127),Z4031⟩,⟨Z936,Z2051,(R u127 (R Z3258 u123 123) 127),Z4149⟩⟩,⟨⟨Z175,(R Z1233 u96 96),(R u127 Z2414 127),Z3873⟩,⟨Z500,Z1543,(R u100 Z2679 100),Z3968⟩,⟨(R Z773 u80 80),(R u101 Z1891 101),Z2909,Z4083⟩,⟨(R Z1011 u28 28),Z2135,Z3317,(R Z1011 u28 28)⟩⟩,⟨⟨Z287,Z1328,(R (R Z2456 u44 44) u64 64),Z3907⟩,⟨Z542,(R u127 Z1599 127),(R u37 (R u21 Z2710 21) 37),Z3991⟩,⟨(R u16 Z792 16),(R u101 Z1938 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4100⟩,⟨(R u85 Z1062 85),(R (R Z2219 u108 108) u123 123),Z3521,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1073 85),(R u101 Z2307 101),Z3568⟩,⟨Z331,(R Z1339 u122 122),(R Z2485 u80 80),Z3913⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2746 85) 101),Z3998⟩,⟨(R u32 (R u16 Z797 16) 32),Z1958,(R u127 (R u121 Z3132 121) 127),Z4118⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1157 85),Z2358,Z3712⟩,⟨(R u65 Z434 65),(R u91 Z1424 91),Z2623,Z3934⟩,⟨(R Z612 u80 80),Z1758,Z2799,Z4017⟩,⟨Z923,Z2031,(R Z3209 u122 122),Z4136⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1200 32),Z2379,Z3829⟩,⟨Z479,(R u32 Z1504 32),Z2654,Z3954⟩,⟨Z715,(R u100 Z1851 100),(R Z2881 u64 64),Z4040⟩,⟨Z969,(R u100 Z2056 100),(R u127 Z3291 127),Z4155⟩⟩,⟨⟨(R u100 Z180 100),(R u121 (R u91 Z1274 91) 121),(R u127 Z2420 127),Z3878⟩,⟨Z505,(R Z1548 u96 96),Z2684,Z3974⟩,⟨(R u16 Z781 16),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z4088⟩,⟨Z1019,Z2152,Z3333,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),(R u101 Z2317 101),Z3616⟩,⟨Z336,(R u91 Z1372 91),Z2537,Z3919⟩,⟨(R u91 Z554 91),(R u101 (R u65 Z1704 65) 101),Z2768,Z4002⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1985 101),(R u121 Z3150 121),Z4122⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1167 85),Z2365,Z3752⟩,⟨(R u65 Z443 65),Z1434,Z2636,Z3938⟩,⟨(R (R Z616 u80 80) u108 108),(R u100 Z1797 100),Z2804,Z4024⟩,⟨Z927,(R u100 Z2044 100),(R u127 Z3241 127),Z4141⟩⟩,⟨⟨Z139,Z1218,Z2387,Z3859⟩,⟨Z491,(R u32 Z1515 32),Z2662,Z3958⟩,⟨(R Z721 u80 80),(R u100 Z1867 100),Z2888,Z4044⟩,⟨(R u91 Z979 91),(R u121 Z2096 121),(R u127 Z3296 127),Z4159⟩⟩,⟨⟨Z184,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2426,Z3896⟩,⟨Z509,(R u32 Z1561 32),Z2688,Z3978⟩,⟨(R u32 (R u16 Z785 16) 32),(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4093⟩,⟨Z1038,(R (R Z2169 u108 108) u122 122),Z3351,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1108 85),Z2329,Z3639⟩,⟨(R Z350 u69 69),(R u91 Z1384 91),(R (R Z2565 u49 49) u58 58),Z3923⟩,⟨(R u91 Z558 91),(R u100 Z1749 100),Z2791,Z4007⟩,⟨Z883,(R u101 Z1996 101),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4127⟩⟩,⟨⟨Z87,(R u85 Z1171 85),Z2369,Z3776⟩,⟨Z455,Z1447,(R Z2644 u123 123),Z3943⟩,⟨Z648,(R u100 Z1801 100),(R u127 Z2840 127),Z4028⟩,⟨Z931,(R u100 Z2048 100),(R u127 Z3252 127),Z4145⟩⟩,⟨⟨Z172,Z1227,(R u127 Z2411 127),Z3864⟩,⟨Z497,Z1532,(R u100 Z2676 100),Z3963⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),Z2906,Z4048⟩,⟨Z989,(R u121 Z2109 121),Z3304,Z989⟩⟩,⟨⟨Z188,(R (R Z1314 u28 28) u58 58),Z2435,Z3900⟩,⟨Z519,(R u91 Z1596 91),(R u100 Z2692 100),Z3983⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 Z1934 101),Z3052,Z4097⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2211,Z3512,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1112 85),Z2345,Z3690⟩,⟨Z402,(R (R u91 Z1392 91) u123 123),(R Z2591 u122 122),Z3930⟩,⟨(R (R Z589 u28 28) u44 44),(R u100 Z1753 100),Z2795,Z4011⟩,⟨Z903,(R u101 Z2000 101),Z3198,Z4131⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1191 32),Z2373,Z3783⟩,⟨Z471,(R u85 Z1487 85),Z2648,Z3950⟩,⟨Z671,Z1817,(R u127 Z2852 127),Z4032⟩,⟨Z943,Z2052,(R u127 (R Z3259 u123 123) 127),Z4150⟩⟩,⟨⟨(R u100 Z176 100),(R Z1234 u96 96),Z2415,Z3874⟩,⟨Z501,Z1544,Z2680,Z3970⟩,⟨(R Z774 u80 80),(R u101 Z1894 101),Z2910,Z4084⟩,⟨(R Z1013 u28 28),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3318,(R Z1013 u28 28)⟩⟩,⟨⟨Z288,Z1331,Z2475,Z3908⟩,⟨Z543,(R u32 (R u16 Z1609 16) 32),(R u37 (R u21 Z2716 21) 37),Z3992⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1939 101),(R (R Z3100 u122 122) u123 123),Z4114⟩,⟨(R u85 Z1064 85),(R (R Z2220 u108 108) u123 123),Z3524,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z2310 101),Z3569⟩,⟨Z333,(R Z1340 u122 122),(R (R Z2486 u80 80) u108 108),Z3915⟩,⟨(R u91 Z548 91),(R u101 (R u65 Z1692 65) 101),Z2753,Z3999⟩,⟨Z830,(R u37 Z1960 37),(R u121 Z3137 121),Z4119⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1158 85),Z2359,Z3713⟩,⟨(R u65 Z437 65),(R u91 Z1428 91),Z2626,Z3935⟩,⟨(R (R Z613 u80 80) u108 108),Z1763,Z2801,Z4020⟩,⟨Z924,(R Z2033 u36 36),(R Z3210 u122 122),Z4137⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1202 32),Z2380,Z3830⟩,⟨Z486,(R u32 Z1511 32),Z2656,Z3955⟩,⟨(R Z718 u80 80),(R u100 Z1854 100),(R Z2884 u64 64),Z4041⟩,⟨(R u91 Z970 91),Z2057,(R u127 Z3292 127),Z4156⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1277 91) 121),Z2421,Z3879⟩,⟨Z506,(R Z1550 u96 96),(R u100 Z2685 100),Z3975⟩,⟨(R u16 Z782 16),Z1905,(R u121 Z2942 121),Z4089⟩,⟨Z1029,(R (R Z2164 u108 108) u122 122),Z3337,Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1105 85),(R u101 Z2320 101),Z3619⟩,⟨Z344,(R u91 Z1373 91),Z2541,Z3920⟩,⟨(R u91 Z555 91),Z1712,Z2770,Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1986 101),Z3158,Z4124⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1168 85),Z2366,Z3756⟩,⟨(R u65 Z446 65),Z1436,Z2639,Z3940⟩,⟨(R (R Z617 u80 80) u108 108),(R u100 Z1798 100),Z2806,Z4025⟩,⟨Z928,Z2045,(R u127 Z3245 127),Z4142⟩⟩,⟨⟨Z141,Z1220,Z2389,Z3860⟩,⟨Z492,(R u32 Z1516 32),Z2665,Z3959⟩,⟨(R Z723 u80 80),(R (R u100 Z1868 100) u108 108),Z2892,Z4045⟩,⟨(R u91 Z980 91),(R u121 Z2100 121),(R u127 Z3298 127),Z4162⟩⟩,⟨⟨(R u100 Z185 100),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u127 Z2427 127),Z3897⟩,⟨Z510,(R u91 Z1591 91),(R u100 Z2689 100),Z3979⟩,⟨(R u16 Z786 16),(R u37 Z1911 37),(R u59 (R u57 Z3001 57) 59),Z4094⟩,⟨Z1039,Z2170,Z3437,Z1039⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1109 85),Z2335,Z3661⟩,⟨(R Z352 u69 69),(R (R u91 Z1389 91) u123 123),Z2579,Z3926⟩,⟨Z560,(R u100 Z1750 100),Z2792,Z4008⟩,⟨Z894,(R u101 Z1997 101),(R (R Z3183 u58 58) u61 61),Z4128⟩⟩,⟨⟨Z88,Z1180,Z2370,Z3778⟩,⟨Z459,(R u85 Z1475 85),(R Z2645 u123 123),Z3944⟩,⟨Z651,Z1808,(R u127 Z2841 127),Z4029⟩,⟨Z932,(R u100 Z2049 100),(R u127 Z3253 127),Z4146⟩⟩,⟨⟨Z173,(R Z1229 u96 96),Z2412,Z3866⟩,⟨Z498,Z1533,Z2677,Z3964⟩,⟨(R Z771 u80 80),(R u101 Z1889 101),Z2907,Z4081⟩,⟨Z1002,Z2112,Z3307,Z1002⟩⟩,⟨⟨Z284,Z1322,(R u16 Z2444 16),Z3901⟩,⟨Z539,(R u127 (R u91 Z1597 91) 127),(R u100 Z2693 100),Z3984⟩,⟨(R u16 Z790 16),(R u101 Z1936 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4098⟩,⟨(R u85 Z1060 85),Z2214,Z3515,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1128,Z2346,Z3707⟩,⟨(R Z403 u80 80),(R (R u91 Z1393 91) u123 123),(R Z2592 u122 122),Z3931⟩,⟨Z593,(R u100 Z1754 100),Z2796,Z4012⟩,⟨Z920,Z2009,(R Z3205 u122 122),Z4133⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1193 32),Z2374,Z3810⟩,⟨Z472,Z1496,Z2649,Z3951⟩,⟨Z703,(R u100 Z1847 100),Z2855,Z4036⟩,⟨Z946,Z2053,(R u127 (R Z3260 u123 123) 127),Z4151⟩⟩,⟨⟨(R u100 Z177 100),(R u121 (R u91 Z1265 91) 121),(R u127 Z2416 127),Z3875⟩,⟨Z502,Z1545,(R u100 Z2681 100),Z3971⟩,⟨(R Z775 u80 80),(R u101 Z1895 101),Z2911,Z4085⟩,⟨(R Z1014 u28 28),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3321,(R Z1014 u28 28)⟩⟩,⟨⟨Z291,(R Z1336 u122 122),(R Z2482 u108 108),Z3909⟩,⟨(R u91 Z544 91),(R u32 (R u16 Z1620 16) 32),(R u101 (R u85 Z2736 85) 101),Z3995⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1940 101),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4115⟩,⟨(R u85 Z1066 85),(R (R Z2221 u108 108) u123 123),Z3563,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1076,(R u101 Z2311 101),Z3570⟩,⟨Z334,(R u91 Z1368 91),(R (R Z2487 u80 80) u108 108),Z3916⟩,⟨(R u91 Z550 91),(R u101 (R u65 Z1698 65) 101),Z2764,Z4000⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),(R u127 (R u121 Z3143 121) 127),Z4120⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1159 85),Z2361,Z3715⟩,⟨(R u65 Z440 65),(R u91 Z1429 91),Z2627,Z3936⟩,⟨(R (R Z614 u80 80) u108 108),Z1765,Z2802,Z4021⟩,⟨Z925,(R u100 Z2042 100),(R u127 Z3239 127),Z4138⟩⟩,⟨⟨(R u65 Z129 65),Z1214,Z2382,Z3854⟩,⟨Z488,(R u32 Z1512 32),Z2658,Z3956⟩,⟨(R Z719 u80 80),(R (R u100 Z1865 100) u108 108),(R Z2885 u64 64),Z4042⟩,⟨(R u91 Z971 91),Z2061,(R u127 Z3293 127),Z4157⟩⟩,⟨⟨(R u100 Z182 100),Z1288,(R u127 Z2424 127),Z3881⟩,⟨Z507,Z1553,Z2686,Z3976⟩,⟨(R u32 (R u16 Z783 16) 32),(R u37 Z1906 37),(R u121 Z2943 121),Z4090⟩,⟨Z1036,(R (R Z2166 u108 108) u122 122),Z3339,Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1106 85),(R u101 Z2322 101),Z3620⟩,⟨Z346,(R u91 Z1375 91),(R (R Z2562 u49 49) u58 58),Z3921⟩,⟨Z556,(R Z1734 u36 36),Z2776,Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4125⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1169 85),Z2367,Z3759⟩,⟨(R u65 Z447 65),Z1440,(R Z2641 u123 123),Z3941⟩,⟨Z645,(R u100 Z1799 100),(R u127 Z2837 127),Z4026⟩,⟨Z929,Z2046,(R u127 Z3246 127),Z4143⟩⟩,⟨⟨Z158,Z1221,(R Z2406 u63 63),Z3861⟩,⟨Z495,Z1518,Z2674,Z3961⟩,⟨Z724,(R (R u100 Z1869 100) u108 108),Z2899,Z4046⟩,⟨(R u91 Z982 91),(R u121 Z2102 121),Z3301,Z4163⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u127 Z2428 127),Z3898⟩,⟨Z511,(R u127 (R u91 Z1592 91) 127),(R u100 Z2690 100),Z3981⟩,⟨(R u32 (R u16 Z787 16) 32),(R u101 Z1932 101),(R u59 (R u57 Z3002 57) 59),Z4095⟩,⟨Z1040,(R (R Z2192 u41 41) u44 44),Z3501,Z1040⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1110 85),Z2341,Z3663⟩,⟨(R Z400 u80 80),(R (R u91 Z1390 91) u123 123),(R Z2588 u122 122),Z3927⟩,⟨Z565,(R u100 Z1751 100),Z2793,Z4009⟩,⟨Z898,(R u101 Z1998 101),(R (R Z3184 u58 58) u64 64),Z4129⟩⟩,⟨⟨(R u1 Z91 1),Z1182,Z2371,Z3780⟩,⟨Z462,(R u85 Z1481 85),(R Z2646 u123 123),Z3947⟩,⟨Z654,Z1809,(R u127 Z2849 127),Z4030⟩,⟨Z934,(R u100 Z2050 100),(R u127 Z3257 127),Z4148⟩⟩,⟨⟨(R u100 Z174 100),(R Z1230 u96 96),Z2413,Z3868⟩,⟨Z499,Z1536,Z2678,Z3967⟩,⟨(R Z772 u80 80),(R u101 Z1890 101),Z2908,Z4082⟩,⟨(R Z1010 u28 28),Z2117,(R Z3316 u96 96),(R Z1010 u28 28)⟩⟩,⟨⟨Z285,Z1325,(R u16 Z2450 16),Z3905⟩,⟨(R u91 Z541 91),(R u127 (R u91 Z1598 91) 127),Z2695,Z3990⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1937 101),Z3096,Z4099⟩,⟨(R u85 Z1061 85),(R (R Z2217 u108 108) u123 123),Z3517,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1140 21),Z2348,Z3708⟩,⟨(R Z404 u80 80),(R u91 Z1422 91),(R Z2593 u122 122),Z3932⟩,⟨Z599,Z1755,Z2797,Z4013⟩,⟨Z921,Z2011,(R Z3206 u122 122),Z4134⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1197 32),Z2375,Z3827⟩,⟨Z475,Z1500,Z2651,Z3952⟩,⟨Z705,(R u100 Z1848 100),Z2859,Z4037⟩,⟨(R Z962 u27 27),(R u100 Z2054 100),(R u127 (R Z3262 u123 123) 127),Z4152⟩⟩,⟨⟨Z178,(R u121 Z1268 121),Z2417,Z3876⟩,⟨Z503,Z1546,Z2682,Z3972⟩,⟨(R u16 Z779 16),(R u101 Z1896 101),(R u121 Z2939 121),Z4086⟩,⟨(R Z1015 u28 28),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3322,(R Z1015 u28 28)⟩⟩,⟨⟨Z293,(R Z1337 u122 122),(R (R Z2483 u80 80) u108 108),Z3910⟩,⟨Z545,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3996⟩,⟨(R u16 Z795 16),(R u101 Z1941 101),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4116⟩,⟨(R u85 Z1068 85),(R Z2222 u123 123),Z3564,(R u85 Z1068 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
