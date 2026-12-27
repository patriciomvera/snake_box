import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2608539 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 128104447402121) (lf 14295916691) (lf 3457353)) (node (lf 95118293082253) (lf 33538661720085) (lf 12913148743045081579550) (lf 100065759117336)) (node (lf 47830433718291) (lf 139100906021021) (lf 1941613) (lf 136353804124246)) (node (lf 8117414157133615939732) (lf 128106595147973) (lf 3252619) (lf 8117414157133615939732))) (node (node (lf 13221601413) (lf 4094009381) (lf 188022797295638) (lf 3211615)) (node (lf 1543675923) (lf 170428463505430) (lf 141302345474209) (lf 136349911810076)) (node (lf 87421443301511) (lf 105015844192430) (lf 2056403) (lf 87421443301511)) (node (lf 88521357598865) (lf 14027432133) (lf 3293463) (lf 88521357598865))) (node (node (lf 11208417415) (lf 7449468967) (lf 9224371956933029675162) (lf 3342703)) (node (lf 46731190509587) (lf 136901614297269) (lf 1892455) (lf 123156577386536)) (node (lf 153933305790484) (lf 14295867589) (lf 140754200363192) (lf 153933305790484)) (node (lf 11342749829) (lf 14966989007) (lf 3309863) (lf 11342749829))) (node (node (lf 84122371432583) (lf 401453) (lf 139103322218709) (lf 3383707)) (node (lf 117108525670547) (lf 16845889723) (lf 57731273269289) (lf 138550679928886)) (node (lf 102815008792731) (lf 127007083520135) (lf 141304224522429) (lf 102815008792731)) (node (lf 127005875314855) (lf 6510223433) (lf 3359031) (lf 127005875314855)))) (node (node (node (lf 9798992004) (lf 6789194545579406164104) (lf 1744981) (lf 3195211)) (node (lf 87420906365063) (lf 103916265447573) (lf 123710025162911) (lf 123155503644696)) (node (lf 30238247673863) (lf 139100905906333) (lf 16980484269) (lf 136354475212896)) (node (lf 10551960982613777399830) (lf 8560226109437932765320) (lf 3326211) (lf 10551960982613777399830))) (node (node (lf 7231862348606289805445) (lf 12685025453) (lf 122060220809366) (lf 3440993)) (node (lf 10403094675) (lf 101717107957927) (lf 1153045214430625952) (lf 109961766567966)) (node (lf 118207768879239) (lf 175926021685296) (lf 1728691) (lf 118207768879239)) (node (lf 123705863938201) (lf 14832738501) (lf 3473689) (lf 123705863938201))) (node (node (lf 1122313) (lf 16040468655) (lf 53332555767885) (lf 3539313)) (node (lf 29138736029701) (lf 101716973658265) (lf 131407277777095) (lf 1376296)) (node (lf 101715094462613) (lf 1630279) (lf 16980599003) (lf 101715094462613)) (node (lf 810742502202318980) (lf 16040714439) (lf 3457321) (lf 810742502202318980))) (node (node (lf 110511187370119) (lf 401425) (lf 139103053717709) (lf 92368640737296)) (node (lf 99516071190661) (lf 1548349) (lf 66527500509225) (lf 123158724870216)) (node (lf 981871590655615122) (lf 127008023044231) (lf 1153060609606779068) (lf 981871590655615122)) (node (lf 127005338427527) (lf 123709085573321) (lf 3375425) (lf 127005338427527)))) (node (node (node (lf 4630585349) (lf 385069) (lf 120960574963908) (lf 3342667)) (node (lf 927837191354310790) (lf 846777897163571348) (lf 1008928926708908190) (lf 1245208)) (node (lf 47832446984211) (lf 4228341815) (lf 7449927759) (lf 1884262)) (node (lf 122606218076311) (lf 181425459019852) (lf 3482023) (lf 122606218076311))) (node (node (lf 2617434119) (lf 15906218149) (lf 1794139) (lf 3539297)) (node (lf 14161207443) (lf 101717107859607) (lf 15906709669) (lf 136350046027806)) (node (lf 118209782145171) (lf 46734412161093) (lf 991285) (lf 118209782145171)) (node (lf 1351717) (lf 15906480269) (lf 3391773) (lf 1351717))) (node (node (lf 22541666164741) (lf 12819226767) (lf 68725718556701) (lf 3449251)) (node (lf 46731190509573) (lf 833265998702641304) (lf 1071984270166999206) (lf 126455917625396)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 2072701) (lf 6789122479188201341064)) (node (lf 56627600613383) (lf 8781650092566125265038) (lf 3260715) (lf 56627600613383))) (node (node (lf 110510650499205) (lf 12282405043) (lf 8265136760400524181660) (lf 123154966773776)) (node (lf 117108525670533) (lf 4094074909) (lf 136904835915977) (lf 1638472)) (node (lf 10478020865789331144716) (lf 1646665) (lf 17249042680) (lf 10478020865789331144716)) (node (lf 1384489) (lf 114912724066449) (lf 3506497) (lf 1384489)))) (node (node (node (lf 10000343173) (lf 1532079) (lf 120960574849172) (lf 3473751)) (node (lf 7674638247921714299016) (lf 1499191) (lf 193520556818512) (lf 100066027552796)) (node (lf 84023517438318590189256710) (lf 4228243487) (lf 1657385143260479536) (lf 84023517438318590189256710)) (node (lf 8191210140627843072142) (lf 14631420108) (lf 3178761) (lf 8191210140627843072142))) (node (node (lf 10134560903) (lf 8707709976289488437388) (lf 14967070931) (lf 3309933)) (node (lf 15944596496403) (lf 855785096552431766) (lf 129757943185572) (lf 100066832859176)) (node (lf 118209782145159) (lf 13758963909) (lf 2039929) (lf 118209782145159)) (node (lf 1315079681447600132) (lf 6376005711) (lf 3195173) (lf 1315079681447600132))) (node (node (lf 40133852274697) (lf 1450033) (lf 139103053766869) (lf 3187075)) (node (lf 86321931657363) (lf 12819341499) (lf 1908841) (lf 116560447045686)) (node (lf 828750302635278472) (lf 127007486189767) (lf 139105067180253) (lf 828750302635278472)) (node (lf 10847144912193109417990) (lf 53331750395977) (lf 3391797) (lf 10847144912193109417990))) (node (node (lf 110512261243017) (lf 12282388627) (lf 53332690034719) (lf 85772107743256)) (node (lf 7822122132367603810436) (lf 8389107741) (lf 16712016041) (lf 136353669906516)) (node (lf 103914654638235) (lf 12101532526851584983048) (lf 3162371) (lf 103914654638235)) (node (lf 10920940892388331929608) (lf 941365585509941392) (lf 3293509) (lf 10920940892388331929608))))) (node (node (node (node (lf 1106053) (lf 101716168319113) (lf 14698602707) (lf 3490121)) (node (lf 112710479126669) (lf 1387141674136010772) (lf 123710025195735) (lf 109961363914776)) (node (lf 17044108140551) (lf 103915996946589) (lf 7315497005) (lf 138552827412566)) (node (lf 8117414157133615939724) (lf 110514274869385) (lf 3260675) (lf 8117414157133615939724))) (node (node (lf 11074183301) (lf 7315234853) (lf 188022327394326) (lf 3318163)) (node (lf 1812111379) (lf 170427993604118) (lf 1153045214564942032) (lf 138548935098396)) (node (lf 100615985504407) (lf 105015844126878) (lf 2056371) (lf 100615985504407)) (node (lf 123705863954585) (lf 14832771277) (lf 3375385) (lf 123705863954585))) (node (node (lf 13355901063) (lf 7449600047) (lf 1810525) (lf 3441009)) (node (lf 15944596496389) (lf 101717107875993) (lf 61029808136231) (lf 126455112319016)) (node (lf 1261021641035644936) (lf 13758931077) (lf 17181909176) (lf 1261021641035644936)) (node (lf 12148121765) (lf 16040730831) (lf 3375401) (lf 12148121765))) (node (node (lf 92918464454791) (lf 3288670225) (lf 123709890928797) (lf 83572547584016)) (node (lf 117110136283283) (lf 12550824091) (lf 8121032777) (lf 1490998)) (node (lf 120407194837147) (lf 127008023109831) (lf 139104127525053) (lf 120407194837147)) (node (lf 127004935774343) (lf 53331750363153) (lf 3506487) (lf 127004935774343)))) (node (node (node (lf 1089541) (lf 8560118009301034123428) (lf 51132995510293) (lf 3244363)) (node (lf 113809185431687) (lf 101716973625493) (lf 123710025097375) (lf 126454038577176)) (node (lf 47830433718279) (lf 851282596235411612) (lf 15906480301) (lf 1835104)) (node (lf 88521357615255) (lf 1044945627757707400) (lf 3350935) (lf 88521357615255))) (node (node (lf 1105927) (lf 15906250925) (lf 118211594469526) (lf 3473761)) (node (lf 14161191059) (lf 101717107957911) (lf 1892579) (lf 117658348077086)) (node (lf 118209782161559) (lf 21475344432) (lf 137454121795762) (lf 118209782161559)) (node (lf 123705863938193) (lf 15906480325) (lf 3490073) (lf 123705863938193))) (node (node (lf 22541129293831) (lf 12819226791) (lf 53332555767837) (lf 3252619)) (node (lf 46730922074117) (lf 136901614280873) (lf 128108608413863) (lf 109963242962996)) (node (lf 101715631349911) (lf 47834058006599) (lf 16980598971) (lf 101715631349911)) (node (lf 1368103) (lf 13893165199) (lf 3506473) (lf 1368103))) (node (node (lf 110512261111943) (lf 97318524493969) (lf 121510330736797) (lf 100065222246416)) (node (lf 117108257235077) (lf 4094124085) (lf 16712016103) (lf 126457259802696)) (node (lf 981886983952629915) (lf 963883583378350214) (lf 1139548160517701820) (lf 981886983952629915)) (node (lf 127005875298439) (lf 114912858284177) (lf 3408193) (lf 127005875298439)))) (node (node (node (lf 2483134469) (lf 163831125229612) (lf 120960574963860) (lf 3391829)) (node (lf 88520417992841) (lf 828761849185206420) (lf 1843297) (lf 86871887822876)) (node (lf 30238650327047) (lf 4228341791) (lf 1648378493358686254) (lf 138555109113976)) (node (lf 8191075032088930599054) (lf 1695949) (lf 3514795) (lf 8191075032088930599054))) (node (node (lf 4764917767) (lf 12684992653) (lf 6376104027) (lf 3359079)) (node (lf 14161240211) (lf 855785096552530086) (lf 15637979301) (lf 138549069316126)) (node (lf 100615985488007) (lf 46734143692805) (lf 1024085) (lf 100615985488007)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 3522845) (lf 29140078370853))) (node (node (lf 40133852209157) (lf 16040583343) (lf 105181121517887267174711324) (lf 3473785)) (node (lf 83417800140907063963435012) (lf 1116994424628641944) (lf 1044962122311188646) (lf 138550545711156)) (node (lf 720660063086346376) (lf 56630687883271) (lf 1711436585126035516) (lf 720660063086346376)) (node (lf 56628540203047) (lf 1712209) (lf 3309867) (lf 56628540203047))) (node (node (lf 92919001325701) (lf 12550840499) (lf 9298167940976811278492) (lf 136349106503696)) (node (lf 117110136348821) (lf 8389107765) (lf 136904835915945) (lf 117661971955796)) (node (lf 10478164998020038606868) (lf 44535120453641) (lf 17249042656) (lf 10478164998020038606868)) (node (lf 10920688686960707141640) (lf 123709085556881) (lf 3522881) (lf 10920688686960707141640)))) (node (node (node (lf 11074084997) (lf 12483674284) (lf 1761367) (lf 3490135)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 193520556802128) (lf 109961632350236)) (node (lf 87421443301523) (lf 11732412989545260630046) (lf 1657385143260282928) (lf 87421443301523)) (node (lf 88521357631641) (lf 5436448837) (lf 3211529) (lf 88521357631641))) (node (node (lf 11208302727) (lf 1433647) (lf 16846151899) (lf 3162479)) (node (lf 29138736029715) (lf 855784546461073558) (lf 127558517031076) (lf 109962437656616)) (node (lf 6715326495144419672198) (lf 14295834821) (lf 25233924200) (lf 6715326495144419672198)) (node (lf 11611218085) (lf 6375989319) (lf 3227941) (lf 11611218085))) (node (node (lf 40134926016521) (lf 3288719401) (lf 121510733455517) (lf 3219847)) (node (lf 99516071190675) (lf 12685107355) (lf 8121032807) (lf 117659958689846)) (node (lf 828750302635262088) (lf 113812943986823) (lf 139105067180221) (lf 828750302635262088)) (node (lf 100617059377319) (lf 5436448841) (lf 3473717) (lf 100617059377319))) (node (node (lf 7379454317793297612932) (lf 12550824083) (lf 53332690001999) (lf 86871619387416)) (node (lf 1237015) (lf 33538661785629) (lf 15638012073) (lf 138552693194836)) (node (lf 103914654638229) (lf 12101532530700077023240) (lf 3187075) (lf 103914654638229)) (node (lf 10920940892388331913224) (lf 1008921229322190992) (lf 3342661) (lf 10920940892388331913224))))) (node (node (node (node (lf 1204357) (lf 128105521160357) (lf 14430134419) (lf 3539273)) (node (lf 918828891648401540) (lf 101716973740197) (lf 123710025195679) (lf 116558433779736)) (node (lf 30238650343447) (lf 139100905971885) (lf 1639378441399271468) (lf 1753174)) (node (lf 8117414157133615890572) (lf 1044949476249747652) (lf 3293443) (lf 8117414157133615890572))) (node (node (lf 13221666949) (lf 7315365933) (lf 1540282755446259734) (lf 3375457)) (node (lf 1812127763) (lf 1396149973036613654) (lf 1013431976714698912) (lf 1277980)) (node (lf 118208171548823) (lf 175926021685296) (lf 1859795) (lf 118208171548823)) (node (lf 123705863954577) (lf 15906513101) (lf 3408153) (lf 123705863954577))) (node (node (lf 13356032135) (lf 11879702695) (lf 53332555817045) (lf 3457393)) (node (lf 29139004497941) (lf 136901614297257) (lf 1612349146718330918) (lf 136350717116456)) (node (lf 153933305790472) (lf 14295801989) (lf 16712007864) (lf 153933305790472)) (node (lf 11611185285) (lf 14027448463) (lf 3408169) (lf 11611185285))) (node (node (lf 110510650499207) (lf 401449) (lf 123709890863261) (lf 85771570872336)) (node (lf 99516339658901) (lf 16845856923) (lf 8121032745) (lf 116561655005256)) (node (lf 102814874558611) (lf 118211393151111) (lf 1153060609606910172) (lf 102814874558611)) (node (lf 100617059360903) (lf 5436416017) (lf 3522871) (lf 100617059360903)))) (node (node (node (lf 1409359877) (lf 8560081976655523119240) (lf 1531274456545656852) (lf 3260747)) (node (lf 96217938927759) (lf 103915996881045) (lf 122610245099679) (lf 136349643374616)) (node (lf 47832447000599) (lf 1135011022429847708) (lf 138554371571884) (lf 136354877866086)) (node (lf 122606352326799) (lf 1044949476249747592) (lf 3416479) (lf 122606352326799))) (node (node (lf 2617319431) (lf 12684992677) (lf 122060220711062) (lf 3490145)) (node (lf 10403111059) (lf 105015777091751) (lf 15235326117) (lf 123155906297886)) (node (lf 100615985488019) (lf 21475328048) (lf 1024121) (lf 100615985488019)) (node (lf 123705863905425) (lf 13758931085) (lf 3522841) (lf 123705863905425))) (node (node (lf 22541666164743) (lf 11745419407) (lf 53332555702301) (lf 3375481)) (node (lf 46732801155093) (lf 136901614280857) (lf 127008828350631) (lf 116560312827956)) (node (lf 101715631349909) (lf 56630687899719) (lf 16846119099) (lf 101715631349909)) (node (lf 30239321546759) (lf 16040845519) (lf 3522857) (lf 30239321546759))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 139103053717661) (lf 109960827043856)) (node (lf 117110136316053) (lf 4094124061) (lf 15638257865) (lf 136352864600136)) (node (lf 981886983952621714) (lf 1035941177416278150) (lf 1153060608667254972) (lf 981886983952621714)) (node (lf 819750800968704134) (lf 123709085573265) (lf 3440961) (lf 819750800968704134)))) (node (node (node (lf 2483200005) (lf 1433773) (lf 117112082825364) (lf 3359063)) (node (lf 97317584773257) (lf 846776247694688404) (lf 1585320401457348688) (lf 92369446043676)) (node (lf 47832447049751) (lf 4228309039) (lf 131407143362735) (lf 2031736)) (node (lf 8191210140627843104918) (lf 1794253) (lf 3547567) (lf 8191210140627843104918))) (node (node (lf 4765048839) (lf 15906349229) (lf 14967087323) (lf 3457383)) (node (lf 7748434236364146507923) (lf 855785096552530070) (lf 15906414757) (lf 1294366)) (node (lf 118208171532423) (lf 1459212463857246212) (lf 1024053) (lf 118208171532423)) (node (lf 29139809902597) (lf 1695823) (lf 3490079) (lf 29139809902597))) (node (node (lf 40134925950981) (lf 16040452239) (lf 123709890978005) (lf 3506553)) (node (lf 83418980732527781374738436) (lf 4228358203) (lf 1071984270166769830) (lf 1474612)) (node (lf 828750302635278484) (lf 12027736546106405347334) (lf 141304224768237) (lf 828750302635278484)) (node (lf 56628540137479) (lf 5436465225) (lf 3326251) (lf 56628540137479))) (node (node (lf 110511187370117) (lf 12148170899) (lf 1826911) (lf 138548129792016)) (node (lf 117110136283269) (lf 4094009373) (lf 128108608430249) (lf 123159530176596)) (node (lf 10478164998020038557708) (lf 12101532530700077023300) (lf 17249009888) (lf 10478164998020038557708)) (node (lf 10920940892388331929636) (lf 123709085524113) (lf 3547567) (lf 10920940892388331929636)))) (node (node (node (lf 13221568645) (lf 1417261) (lf 52232641372183) (lf 3539287)) (node (lf 7674638256168252850312) (lf 1396149973036613654) (lf 141302345490593) (lf 116558702215196)) (node (lf 100615582834835) (lf 105015911309471) (lf 1657385142991847472) (lf 100615582834835)) (node (lf 88521357631633) (lf 6241787981) (lf 3178773) (lf 88521357631633))) (node (node (lf 13355786375) (lf 4228259887) (lf 14698569883) (lf 3211631)) (node (lf 46730922074131) (lf 101717107974313) (lf 129757540286628) (lf 116559507521576)) (node (lf 7895918115861830975622) (lf 117111478853765) (lf 141303956185273) (lf 7895918115861830975622)) (node (lf 99517145063557) (lf 7449862223) (lf 3309861) (lf 99517145063557))) (node (node (lf 40134926082057) (lf 401455) (lf 139103053766813) (lf 3391869)) (node (lf 117108257235091) (lf 16845873339) (lf 7047274569) (lf 123157516910646)) (node (lf 10404369013426501148690) (lf 127008023060679) (lf 141304224653533) (lf 10404369013426501148690)) (node (lf 127005338443943) (lf 6510223437) (lf 3506485) (lf 127005338443943))) (node (node (lf 7379454317793767399558) (lf 837769598330101906) (lf 53332690001951) (lf 92369177608216)) (node (lf 17044108140563) (lf 103916399665309) (lf 136904835670185) (lf 1736788)) (node (lf 121506840682637) (lf 12101532530700077006856) (lf 3195139) (lf 121506840682637)) (node (lf 101716168335525) (lf 14430150867) (lf 3342663) (lf 101716168335525))))) (node (node (node (node (lf 1204359) (lf 128105521225897) (lf 981902380739747986) (lf 3162443)) (node (lf 918828892453707908) (lf 103916265447589) (lf 123710025162959) (lf 117657945423896)) (node (lf 47830836387863) (lf 139100905971869) (lf 16980484301) (lf 126458870415456)) (node (lf 1302559) (lf 936859236700815496) (lf 3318163) (lf 1302559))) (node (node (lf 13221798021) (lf 11879686309) (lf 122060220809414) (lf 3408225)) (node (lf 10134659219) (lf 1396149973036613654) (lf 1153045214564941984) (lf 100066161770526)) (node (lf 100615582834823) (lf 21475344444) (lf 1859763) (lf 100615582834823)) (node (lf 88521223381137) (lf 14027432077) (lf 3424537) (lf 88521223381137))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 53332555816989) (lf 3482023)) (node (lf 46731190542357) (lf 136901614297241) (lf 1612345848116068390) (lf 138549740404776)) (node (lf 153933305774088) (lf 954875284611965060) (lf 140754200363192) (lf 153933305774088)) (node (lf 12148056197) (lf 14966972615) (lf 3424553) (lf 12148056197))) (node (node (lf 92919001325703) (lf 3288670225) (lf 139103322218653) (lf 86871082516496)) (node (lf 117108525703317) (lf 9224227824150620029082) (lf 7047028777) (lf 117661166649416)) (node (lf 837756402579759250) (lf 127007486173319) (lf 1153060609606910140) (lf 837756402579759250)) (node (lf 127005875364007) (lf 6510223377) (lf 3277119) (lf 127005875364007)))) (node (node (node (lf 2483101701) (lf 8560118005452542083208) (lf 117112149942421) (lf 3293515)) (node (lf 113810124955783) (lf 846777897163571364) (lf 122609976598687) (lf 138548666662936)) (node (lf 30238650327059) (lf 1564735) (lf 1957999) (lf 138553901154406)) (node (lf 122608365609119) (lf 1044949476249731208) (lf 3449251) (lf 122608365609119))) (node (node (lf 4764803079) (lf 11611185293) (lf 999917328870719638) (lf 3514795)) (node (lf 12013723795) (lf 105015777091735) (lf 15906709701) (lf 126454441230366)) (node (lf 118208171532435) (lf 1613893) (lf 991317) (lf 118208171532435)) (node (lf 1008894837821505680) (lf 15906611405) (lf 3293467) (lf 1008894837821505680))) (node (node (lf 40133852209159) (lf 16040452263) (lf 68725987057693) (lf 3424633)) (node (lf 29139004465157) (lf 136901614182553) (lf 1071984270166999238) (lf 123157382692916)) (node (lf 101715631349897) (lf 47833655336967) (lf 138555311210682) (lf 101715631349897)) (node (lf 56628540153895) (lf 16040714383) (lf 3244331) (lf 56628540153895))) (node (node (lf 92918464454789) (lf 97318457409704) (lf 139103053652125) (lf 116557896908816)) (node (lf 99516339626117) (lf 4094074925) (lf 15638257833) (lf 138551887888456)) (node (lf 1286173) (lf 1035945575865442438) (lf 141304224751841) (lf 1286173)) (node (lf 1035923583082487942) (lf 123709085556937) (lf 3473729) (lf 1035923583082487942)))) (node (node (node (lf 4630814725) (lf 1532077) (lf 990909030104334484) (lf 3424599)) (node (lf 6493974569610265067656) (lf 846777897163456660) (lf 193520556818524) (lf 98966515908636)) (node (lf 47832446984199) (lf 4228309023) (lf 16040706222) (lf 2064508)) (node (lf 8191210140627843104910) (lf 1794255) (lf 3383707) (lf 8191210140627843104910))) (node (node (lf 9597689991) (lf 15906218125) (lf 16846135515) (lf 3539303)) (node (lf 1220629) (lf 828762948696850582) (lf 129757943185604) (lf 98967321215016)) (node (lf 118209782210711) (lf 117111747322053) (lf 696373) (lf 118209782210711)) (node (lf 1315075283132653572) (lf 5436465223) (lf 3178789) (lf 1315075283132653572))) (node (node (lf 22541666230281) (lf 8781505959783715618958) (lf 139103322218715) (lf 3539321)) (node (lf 83418980840616371454885892) (lf 4228341787) (lf 1071983720075411622) (lf 109963377180726)) (node (lf 828746454143238280) (lf 118211393167559) (lf 141304224768221) (lf 828746454143238280)) (node (lf 10847144907794660253702) (lf 6510223439) (lf 3375413) (lf 10847144907794660253702))) (node (node (lf 92919001391241) (lf 12550856883) (lf 53332690034775) (lf 1179664)) (node (lf 6641530511650192507012) (lf 8389107757) (lf 16712016073) (lf 126458065109076)) (node (lf 88521223397525) (lf 12101424440460528091144) (lf 141304157634784) (lf 88521223397525)) (node (lf 10920940888539839889416) (lf 1008921229322191048) (lf 3178821) (lf 10920940888539839889416)))) (node (node (node (lf 11074117765) (lf 3288703013) (lf 188022797295686) (lf 3277149)) (node (lf 7674638256168252833928) (lf 170428463505446) (lf 141302345474257) (lf 117658213859356)) (node (lf 118207768879251) (lf 105015642808479) (lf 1657384043480219696) (lf 118207768879251)) (node (lf 123705863954589) (lf 6241755205) (lf 3277077) (lf 123705863954589))) (node (node (lf 13355835527) (lf 7449485359) (lf 16846119067) (lf 3285391)) (node (lf 29139004465171) (lf 101717107974297) (lf 129757942939812) (lf 117659019165736)) (node (lf 1253401) (lf 13490495621) (lf 17181909224) (lf 1253401)) (node (lf 12148088997) (lf 14027448519) (lf 3227943) (lf 12148088997))) (node (node (lf 79791760605864921497911300) (lf 3288703017) (lf 123709890928845) (lf 3416479)) (node (lf 99516339626131) (lf 12819325083) (lf 7047274537) (lf 136351656640566)) (node (lf 87421711769747) (lf 118210990497927) (lf 141304224653501) (lf 87421711769747)) (node (lf 100616656707719) (lf 53331750395921) (lf 3522869) (lf 100616656707719))) (node (node (lf 7379454317793767399556) (lf 1482805) (lf 52232909938719) (lf 98966247473176)) (node (lf 30238247673875) (lf 139100906021045) (lf 1117020816129196200) (lf 123159664394326)) (node (lf 8117288054694580748428) (lf 114912455614661) (lf 3227907) (lf 8117288054694580748428)) (node (lf 101716168335497) (lf 14698586323) (lf 3424585) (lf 101716168335497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a38cc317064d 0x1944314471b869a 0xad238fc5a70e3b 0x1d4004472184e2) (w 0x1854212407580d2 0x11f40a285a30b2e 0x2161d680848e47 0x1852392c47d0849)) (q (w 0x18d426347278cc2 0x10942c8c6190b22 0x18661a684e1039e 0x168c31ac6610bc1) (w 0x1972394c1410542 0x149c268472b8cbe 0x1cbe08681408e5b 0x14a420781bf0529))) (q (q (w 0x5dc05481668e63 0x61416d816c82ef 0x1c9c2d1473382fe 0x2239bc4210e6b) (w 0x104c012873981c2 0x1484209473b8822 0xa8239fc5650e7b 0x4840044741822a)) (q (w 0xcf420a47438236 0x41c392474581ea 0x1d1e16585448e4b 0x104a2d8c65f0b61) (w 0x197c2f5474981da 0x1d3632d86088e97 0x184a3a7c6610c49 0x1d4631386138cbe)))) (q (q (q (w 0x18523a9c4fb096d 0x1d5e20f87558e9e 0x18b23acc35d09a5 0x1d762f8875b8c5e) (w 0xcdc208475f8932 0x1d8e1af842c8ec3 0x17a23b2c54b05cd 0xcac14f87678c6a)) (q (w 0x1a5c076869c8ed3 0x1a7619b84188d2f 0x15aa3b5c19b0325 0x1b2a3b6c4430a02) (w 0x15123b7c6e501da 0x161c2d0477189fa 0x16863b3832a8b0f 0x1dce36a80ed0df9))) (q (q (w 0x183a3bac6250931 0x84c1c885d30c46 0x1de613a82908eef 0x38c004477b81c6) (w 0x84c2c585d48efb 0x1dfe1fe84128bab 0x15a23c0c1df0571 0x152c10d4783860e)) (q (w 0x1e1e187832a8f0b 0x1a5c07280e70d99 0x1e2623684128d2f 0x116e22d846b0731) (w 0x1a623c5c75d0655 0xe3234ac6950586 0x86a34cc38b0742 0x197c2ec478d844e))))) (q (q (q (q (w 0x1d463a8849a8f1f 0xa423c8c35f0855 0x76c15c4793860e 0xa5429484168f2b) (w 0x193a3cbc1bf0676 0x1e662f6864f8ca2 0x1b22319c6610c65 0x14a415b479b859e)) (q (w 0x1e7e2a484408f3b 0xe622e9c5d30425 0x223d0c4350752 0x1e4a094c129023e) (w 0x474004479384e2 0x1e9637187a3824e 0x1cea3d3c767064d 0x3d43be445b88b6))) (q (q (w 0x1df61a083988e77 0xc341c7801b0529 0xcdc20c84690746 0xffc20083990012) (w 0x10dc29547a98a52 0xcdc004839904ea 0x1ea420a8413067a 0x3c420c47a98e76)) (q (w 0xe64004846b066e 0x1eae22d83ff0802 0xffc1cc846b0d39 0xe3c1d184188d3b) (w 0x10041cc8075066e 0xcec20a47ad87fe 0x223d6c7ad0f5f 0x1eb43d8c0eb01ba)))) (q (q (q (w 0x1ece132832c8f5b 0x104a3dac3450829 0x1ec43d0c4150f42 0x2407a87b48f6f) (w 0xa723dac3fd025e 0x1edc214429d8ece 0x155c29547b787fa 0x52408f841304fa)) (q (w 0x19720a4c3fd0f6e 0x197c2e2465d8e96 0x19442f6474b8bb2 0x155c20947b78b8e) (w 0xd643d647b98a56 0x12ea3d6c4cb008a 0xffc1cc47bb8676 0x106401187ba8f7b))) (q (q (w 0x15362a6852a8f7f 0x1ea422d80f30d39 0xb040f682150432 0x1eca34ec5450596) (w 0xa0a3d4c5970bd2 0x1f062c681b10bb2 0x943e1c0a70011 0x10ec20884130852)) (q (w 0x116a3e2c3fd086e 0x1f1e022836b07fa 0x185a3e4c2f90659 0x19442ff46178ca2) (w 0xdec3e6c6290f97 0x16c33147cf8932 0x12ec118850c8fa3 0xc1410d47d3896e)))))) (q (q (q (q (q (w 0x1f5e32885c68fab 0x17823eac2ff0fa9 0x11f415384990e9e 0x178415142a7862e) (w 0x9c4149474f8b2e 0x18542cb87748fb3 0x58c22e84408fb7 0x1f7628384b688bb)) (q (w 0x14aa3efc5070971 0x12da13dc27b0a96 0xfdc1d087e1874a 0xc04184821a8fc7) (w 0x64c16f83208603 0x162c2c441938332 0xc8613a80b485bf 0xa4418e822d0435))) (q (q (w 0x162613887210526 0x186a2c5c2770a55 0x37c3bc47e58c5e 0x1f9e06f87928ef3) (w 0x1e4a3f4c2770435 0x152429547eb81de 0x1fbe265853e8fdb 0x126a3abc757092d)) (q (w 0x1d5424b47f187c2 0x186c21147f38e4a 0x1fd615285e30b26 0x186c2c985e30545) (w 0x7e23fbc4250c37 0x180c2c985cb04ca 0x1fe627383e106f6 0x4343fb47fb80ba)))) (q (q (q (w 0x1c8e08387228fef 0x172c301c62f0c05 0x16b22e5c1f906f6 0xf9c24c45ad8b2a) (w 0x16042bf80008ffb 0x1536201854c8aff 0x5022c0c0270391 0x9c414747ff81f6)) (q (w 0x1c7638e85c69003 0x16542e648038936 0x17962ca85e48b9b 0x86a402c2750011) (w 0x139c1bd480783ba 0x202e02e880987c2 0x20022efc5950bbd 0x200c0f9480d8386))) (q (q (w 0x19b4132805707ce 0xf841ba41f38ff6 0x173e2e782129007 0xe42407c05d06f1) (w 0xbf410d460b8c16 0x6f440248118606 0x1912402c2970522 0x147c31586458c8e)) (q (w 0x1f341ba48138936 0x20560b184408f9b 0x124c40bc5730a7d 0x101413d48198996) (w 0x7040dd80090436 0x206e29b86d484f7 0xe64201852b04e6 0x155428485070436))))) (q (q (q (q (w 0x1b240ee827b0972 0x72c1a486f10ff6 0xd7426684cb008a 0x169213dc81906c6) (w 0x14fa32fc5d90cbe 0x9ee34884cb04f6 0x192240cc0c70d35 0x16562f9851f0b2a)) (q (w 0xa4240ec5070731 0x6c03d481f8046 0x208e11682909043 0x16a4300c6470c01) (w 0x1512413c147104b 0xf9c33648298996 0x1d44206482b87c2 0x1ae63fd86b88ea3))) (q (q (w 0x19a2416c2c11001 0x2022417c05d00b2 0x1c82413c05d104e 0x142425c48318582) (w 0x15ec2bc80009067 0x1b4e29b86d28af7 0x43430dc61b0845 0x72c1a486e1106b)) (q (w 0x20e61608544906f 0x1c0c34888370996 0x191c2e4483784f6 0x108a323c5a90b93) (w 0x20ee086872f0e6a 0x1b4a41ec1b10975 0xc3c41846d3906e 0x11f43f9483781f6)))) (q (q (q (w 0x1b4e29986d28fe7 0x169a41fc1090289 0x210e2f688418ca2 0x1fac00448458282) (w 0x11416086a50fce 0xd2441a86e28fcf 0xa9618b82a4908f 0x1b540e587e7108d)) (q (w 0x1f9e34886d30a6e 0x17a40a088370655 0x70c41648378b46 0x20c418e821b060a) (w 0x165c30a842301f6 0x79c3648265106e 0x20ec37186b503c2 0x1f9c22580c70fe6))) (q (q (w 0x1b4c29b86d50692 0x9ee13d87050d22 0x51a353c1070d4d 0x9ec37e46d380a6) (w 0x2dc22184128fcf 0x168c31281410936 0x20de22c83988fe7 0x211e20a84130752)) (q (w 0x104441bc469106d 0x211c0538009004a 0x1141b183fd0852 0x21261fe8428908f) (w 0x212e35f87fb0dcd 0x15242ab87610731 0x1ef63de85578a56 0x6dc2bc86590b6d))))))) (q (q (q (q (q (q (w 0x3fc08482610002 0x5040a3832d001e 0x17642d385f10506 0x18b42c6858f0b26) (w 0x1fec24c86270c52 0x15e606282f107c2 0xd8c37887c70d4a 0xd243fb870506ba)) (q (w 0x20d4382458f8396 0x1b8c2c78475108e 0x1b543f381cb0692 0x1efc004458f8d22) (w 0x1ef42008469066e 0xd642a282a90aae 0x78436487fb0de2 0x1140e583490b1e))) (q (q (w 0x1fbc34884cd0996 0x1f5440245578fce 0x1a722c7c1dd0596 0x1fec378859386b2) (w 0x72c1a4858f0d92 0x11439d84cd0996 0x132c02285928b1f 0x20e40f64593899a)) (q (w 0x1f9c2c785568b4f 0x132c3a345578d22 0x12ea34ec6c90b1f 0x1efe00487bd868a) (w 0x71c00447f784ea 0x1ea430a8422900b 0x72c1a4884b021a 0xba434e858f0d22)))) (q (q (q (w 0xd2435c46158b26 0x1a440e586150dae 0x18562c981e70b1e 0xd8c1fe845b0619) (w 0x8542ab80450c2a 0x1ed409d445b8432 0xe6421b852b04ea 0x104c20a84290752)) (q (w 0x13341b183fd0f42 0x4ee0f380450e76 0xa5430ac0270011 0x104c20c85290802) (w 0x116c02286b98e76 0xa5c13a88048f43 0xa143fb47a98522 0x2740be80988f6b))) (q (q (w 0xa540d8882103e6 0x110c23987a90f6a 0x132c0e583490f42 0x163c39d8691099a) (w 0x93434e84930aae 0xe5c1c9845b048a 0x164c09d836b077e 0x210c0a2413b808a)) (q (w 0x169a0f9c32d02fb 0x132c022858f0276 0x93607d84228277 0x4ee13d813b0df9) (w 0xdaa13dc5350dc1 0x1f1a22dc0450f56 0x9ea22dc45b06ba 0x11d4214427b8aae))))) (q (q (q (q (w 0x18943f9849901f6 0x3ec151458f87fa 0x165c23a85e10852 0xf84351858f0af2) (w 0xd8c1fe86ef08b6 0x1f9c0e5834906ba 0x1c0a2bcc5570d22 0xd2429a8579106a)) (q (w 0x9ec2ab86910396 0x15e63ed842484f7 0x10622c7c8250289 0x1fec3774597868a) (w 0x1a440e5834906b2 0x155c13d81e10d8e 0x17ac3e087ba8b4f 0xbc40628265065a))) (q (q (w 0x169c22d836b0d46 0x1f9c26684cb008a 0x9ec0f086c70d22 0xd0441e45a78aae) (w 0xe642c685d90506 0x14ac0a387c50b4a 0x1a8c15482f1018a 0x1bbc22d854500ba)) (q (w 0x169c1ae836307fa 0x133426580450d8e 0x9ec0f087e70aae 0x14aa13dc5350d22) (w 0x1b5222dc40104f2 0x1b5209dc13b04f6 0x155e2a2827b859a 0x126a2c6c13b0996)))) (q (q (q (w 0x45415345a78eba 0x19dc04e81a10d6a 0xa9e3fc804900b6 0x1bea2bcc3e10af1) (w 0xb1c41445d98a6e 0xb1c2a2469d8276 0x16062c084b68d47 0x12ea381c5070fbe)) (q (w 0x9f400281c9068e 0x1c0c1cc85490a56 0x25c1d383f684fb 0x100c1cc43a7813a) (w 0x9f6381827d0ebb 0x17862f086610b85 0x85410c814904f9 0x151429f82cf03da))) (q (q (w 0x1334265804506c6 0x1a742c6827f0276 0x9f629b86fc8293 0x132c266c2cf0a89) (w 0x91415346618276 0xf8433081ed0d92 0x72c38286e30de2 0xefc34e813b0692)) (q (w 0x524022836b0796 0x91629b86f28293 0x16340a487ad04f9 0x124c2b9413b8276) (w 0xa9e18b87688293 0x132c29f813b0291 0x163618b829e8277 0xb8e17282e30a55)))))) (q (q (q (q (q (w 0x1882172c0fb0c35 0x120624083910e9a 0xcb2194c2690651 0x126c316862f0be2) (w 0x18b6131832c8c43 0xcaa330c2cd0a89 0x14dc37a429d853a 0x1c0e29a87168d3b)) (q (w 0x1da6385874d8ade 0x1a923d0c7ef0276 0xbe435c87a988c6 0x19442f6832d05d2) (w 0x17427381f90b8e 0x1140e585930de2 0x1984348856f0e2e 0x151416586c904ca))) (q (q (w 0x1c2c3d086d50996 0x1c5a2c9c7ef0276 0x164c37e85c78a66 0x4ec38587ef0ade) (w 0x1ae6422832c8b27 0xad23d0c3fd0829 0x51a3d5c2c70246 0x17427381f90c8e)) (q (w 0x1ed602e81f88f5b 0x23404e47c189ce 0x85410b83228f8b 0x13ac25584d28f8f) (w 0x1f7e24384268fb7 0x1f9e138881f1059 0x1fbe2018483084d 0x1fce09884050855)))) (q (q (q (w 0x19b23fbc1310011 0x15123fdc05d00ae 0x11415b481f89ee 0xf2428b48218086) (w 0x20a625584d0904b 0x190a41ac4f10a89 0x92c0f746518ca2 0x20f6294879d056a)) (q (w 0x12f2422c03b02b1 0x640aa4847851a 0x13ac2a2401982b2 0x213607282969097) (w 0xdf428f86510bfd 0x134a2ffc05b07ca 0x1932328c1cb0692 0x1bea427c4210e4e))) (q (q (w 0x214e29688518a5e 0x134a3c6c2470f19 0x3b420a4855807a 0x2166293828e90af) (w 0x215a42dc5270525 0xb7c000485d87fa 0x217e02d837c85bf 0x19da430c1eb056d)) (q (w 0xb64191486384ce 0x219e0e3829290cb 0xada434c24f0565 0x21ae13887210496) (w 0xa4a432c72110ca 0x12840ad48239046 0x17ce2fa85f290db 0x2192437c30f0565))))) (q (q (q (q (w 0x9c4148886b0b12 0x1c00180f890cb 0x21ce02082b290e3 0x55243ac4610825) (w 0x12bc2b248778246 0x21ee2f9832a90f3 0x1f9a042c0210109 0x45415247e78582)) (q (w 0x17fe13385fe854b 0x22c4c86b0b11 0x15f400045858b0a 0x62c180008afb) (w 0xe42109c5d10425 0x18241c845838c0e 0x181e30683908ba3 0xe42304c60f0721))) (q (q (w 0x18bc2d543918c22 0x16d631785b48b57 0x18ea2d9c5f50b65 0x19642c145f58cb2) (w 0x16e632d85b88b07 0x17422bec65b0af9 0x192c2dd45d18cb6 0x16fe32585be8b77)) (q (w 0x84a000c63f0001 0x18fc30342138c7e 0x16be31185ae8c0f 0x16122fcc6230bf1) (w 0x188c30445858c46 0x17fe27385fe8c13 0x1836200833d0011 0xc9a307c3170e81)))) (q (q (q (w 0xc5c37146118f32 0x6f60de82928c47 0x15b2317c4010011 0x1edc0fa463b88da) (w 0x192e07d842a8c7f 0xa3a32cc2e90659 0xf841be465b8046 0x1e6623a842e8e83)) (q (w 0x15b42b4822b0f09 0x140428785188f0b 0x21fe07f857e90fb 0x22061eb83dd0721) (w 0x10aa441c5230ad5 0x1db428f48858a42 0xa6c0fc476d8936 0x100c22e429b828a))) (q (q (w 0x2d222ec549091a 0x57c13a8405025e 0x16b414d488781be 0x18e4282429b8b9a) (w 0x6c414a45058c12 0x6c402481fa8c73 0x222e04480089113 0x104a000c0010b3d)) (q (w 0x2236236859f81e6 0xe1a447c1cf098d 0x11a43b0489186b6 0x225605c85849127) (w 0x195c44bc5f30659 0x73415148998a76 0x22761ee849a9137 0x1d8a43fc10910fd)))))))) (q (q (q (q (q (q (q (w 0x4d43c84763826a 0x4bc09a80088f23 0x1fde09c87f6913f 0xa5c14a827105a5) (w 0x600080d685a7 0xce0188033098d 0x114a06bc5ad0cad 0x15fc30f80bd0172)) (q (w 0x15a2229c60b0c0e 0x14ea303c2950a46 0xd7426740d781ae 0x22861fe84168c3f) (w 0x167a451c05d06f5 0x2dc14a459f87fa 0x20fe026883e914b 0x229e0a3864703f5))) (q (q (w 0xaea454c6030ca9 0x11d421648ab826e 0x22b2457c0fb115b 0x41415148ad8692) (w 0x10541d484729163 0x22d638f81449167 0x97e12d825f0ba5 0x7e218dc5e70635)) (q (w 0x1ede19585e78f6e 0x22de1af81390855 0xdf245cc843028d 0xa8245dc5a90c02) (w 0x17240fd48bd8c6a 0x23062d6883e917f 0x18da461c32f06f1 0xd2432546378bca)))) (q (q (q (w 0x191e32381448c97 0xa6c19548c583f2 0x99424c86310be6 0x3ec1a4842e918f) (w 0x51c38f84989193 0x23361ab83989197 0x1d1245ec8bd0bd1 0xfac1c648cf87fa)) (q (w 0x133c12781ec91a3 0x1c740fc41ed89a6 0xa760e7829c91a7 0x1eda46ac0e30829) (w 0x196c14847b7839e 0xe0446a80088cb7 0xe0646783fd06be 0x2246bc4370a9d))) (q (q (w 0x22404b48d9880a 0x237608286aa91b7 0x109a46fc3c30a2d 0x22921c0c3fd0702) (w 0xc5c15048a585d2 0xd2421348e1820a 0xc540e9829e91c7 0x21fc0ea82a291cb)) (q (w 0x21fe2e985cf0b0a 0x164e267859309a1 0x1952473c2e10a9d 0x15bc2a148e98eb6) (w 0x23b61ae87f291d7 0x12fa477c4610831 0xec42a48f18a02 0xadc01d815690ab))))) (q (q (q (q (w 0x125c3aa842091e7 0x1d5e1a6875691eb 0x56a47bc8e90931 0x1c9c38d48f980da) (w 0x23f6034800891f7 0x10a447fc3c706d9 0x240e202842b1203 0x1840d0812102b1)) (q (w 0x48608a842080c3 0x24160aa803902b5 0x134235bc5310d6d 0x126209dc4cf0276) (w 0x12ac25b490788fa 0x94c434490989d6 0x242e1fe842a90d3 0x20c2486c33b0831))) (q (q (w 0x4ea439c27110e6 0x1042487c4eb0956 0xff42084911865e 0x245619d84109227) (w 0x203248bc4610ad9 0x4e4485480d8606 0x246e08684229233 0x104a48ec4ab0a55)) (q (w 0x50248fc411004a 0xc5c1954921818a 0x249627b853e9247 0x249e078833d0831) (w 0x24a613082ef0659 0x662495c8a906f1 0x8c40e4492d878a 0x22a6454853a925f)))) (q (q (q (w 0xe2a498c4b5082d 0x11b42b5493386ba 0x10a41e3842a926b 0x24e6278853e926f) (w 0x24ee20983a90829 0xc9a459c8b30825 0x98c19548bd917a 0x24fe275853e927b)) (q (w 0x250621380430851 0xd9609a83650859 0x25024a1c2651245 0x16d42f1494587fa) (w 0x41447083170312 0x10b41e0875c8313 0x1041c686990856 0x4d421745b58076))) (q (q (w 0x1a66020842a826b 0x129a3aec8df0719 0x12bc29f4947833e 0x252e39f88ef1293) (w 0x15124a6c1cf0c35 0x2546167894f89f2 0x106429485610521 0xcec3d0495390ae)) (q (w 0x255e1fe889292ab 0xff44acc0e70f11 0x2576244876292b7 0x14324afc0ed1219) (w 0x3ec0a94961846e 0x259620087ae92c7 0x1e7a4b3c4ab0975 0x14842b2479f8906)))))) (q (q (q (q (q (w 0xe841d2841112d3 0x25b627b866092d7 0x14324b7c2cd0a85 0x13cc2a24971846a) (w 0x25d63e585ec92e7 0x10624bbc2650a39 0x18cc2634979875e 0x7b42da84d292f7)) (q (w 0x16d625584f106ba 0x1dfa4bec47d092d 0xcec489497f81da 0x260e20184289303) (w 0x12da4c2c279056d 0x24be29284bb125e 0x25924c3c2f1064d 0x49c479496581ba))) (q (q (w 0x225e132889691e7 0x55c3ce803b1079 0x1e1e3c382ba8f3b 0x104241ec5290569) (w 0x3b4149498988c2 0x263627b86a29317 0x7224c7c5bf03b1 0x6fc3ec4991845e)) (q (w 0xda446c4993857a 0x5fa46cc42d0852 0xa4a232c4650106 0x265613882c101e6) (w 0xc824cbc4e30a75 0x1e7a4ccc40101c6 0xe623cfc4570806 0x15aa1f4c3e907de)))) (q (q (q (w 0xfbe2928521108e 0x18d4150c10d0541 0x266e16c821a908f 0x12f24cec12b0859) (w 0x117c3b0450b8a16 0x45c44d81b68ec3 0x174c2e785850b76 0x9a43c587fc9137)) (q (w 0x1ff62f483248f17 0x1f222d0c3170b41 0xd34391499f84d2 0x3d40de472380ba) (w 0x20a60f38828837b 0x51a4d0c0d70281 0x11844bf49a380ae 0x269e2948292934b))) (q (q (w 0x1eea4d4c1c31065 0x139429d49ab8a4a 0x26be29c8574935b 0x1e624d8c3ab068d) (w 0x126a3ccc0fb0692 0xd2412649b387c6 0x26d61628544849b 0x23aa44ec4491139)) (q (w 0x15bc29f49b7858e 0x1f1613587c49373 0xf0425449bb80ee 0x26fe1fe8874937b) (w 0x21ca1d8c3b112c1 0xe8c4b548738582 0x11960d5846492c3 0x1d1a481c0071205))))) (q (q (q (q (w 0xc03f474789f2 0x11241c8407d80fa 0x30c44a407f888a 0x181c29089308187) (w 0x1e0a44ac5690ada 0x1cf623680f30e7a 0x1e0e3fd87d10d05 0x246a3e8c2c50a81)) (q (w 0x1741a681430e6a 0x4042114735821a 0x1cdc0a047fb869a 0x8fe11f84c48e6f) (w 0x108a262c10d0285 0x1cec2094931869a 0x270608882a292d7 0x34a120c2410a25))) (q (q (w 0x6e2069c57b0b3a 0x3a447c49c3843e 0x1ad423e870491f3 0x26f64de84a6938b) (w 0x60412882331335 0x1dae0ca876b02fe 0x266e02080450859 0x14244812f11b1)) (q (w 0x41c23f8420938f 0xd562fe835488ff 0xfb61f983ed0731 0x5122fec5090ac9) (w 0xe7424b49c9820e 0x13e44da439d8932 0x273627989b49397 0x166602f857b0b31)))) (q (q (q (w 0x14724e7c5850b79 0xb7c1c849d187c2 0xcb4188825e93a7 0x201c26a425f864e) (w 0x275615f886a89ab 0x1cda4ebc12b1091 0xaf440049d9820e 0x34e05080d293b7)) (q (w 0x277623d84770c15 0xae415a81db0fd1 0xafc43347e9858a 0xcc44e949df81d2) (w 0xcf4075841893c3 0x6f615e81bc93c7 0x4d24f2c03d06d5 0x29c0ad413586d2))) (q (q (w 0x16b40a149e782b2 0x27ae075815a93d3 0x7e24f6c10d0e9d 0xb7c1aa49ef80ae) (w 0x16062c084b886ab 0x21124f8c1110841 0xff44c440418082 0x11841fe891e908b)) (q (w 0xc3c07d82ba93e7 0x27de163854293eb 0x1a624fcc05d03f5 0x17543204699808a) (w 0x1906022836c8bab 0x1ff2140c2810659 0xa823fec63504ca 0x1c9c49847a78f4e))))))) (q (q (q (q (q (q (w 0x22e645c832c93f7 0xcd201fc03f06d9 0xdf24fec2df0bf6 0x99428f437d80ba) (w 0x40408582de93ff 0x280e44084989403 0xa8a427c84f0a75 0xc9a502c10d005a)) (q (w 0x740ad4a07861e 0x1846308853a9413 0x1472505c3d3070d 0x7ea1dec3bd0772) (w 0x8440ec451d80ae 0x7dc4e181f883b3 0x39415f879283ef 0x270e35286e30423))) (q (q (w 0x1a42506c1eb09a5 0xbbc1414a0f9386 0xc642e74a118366 0x11f435943138626) (w 0x7e00f89909427 0xbec1414991897a 0x17e42de42fb8366 0x285e0938008942b)) (q (w 0x734211802f03ed 0x7362dc857d022e 0x6e20fbc5090391 0x16e60fa82238446) (w 0xa4250cc11b0011 0x286e36e8271057e 0x259a50ec3150ba5 0xbbc2e9496789de)))) (q (q (q (w 0x68433242eb85d6 0x69c33346658336 0x259a332c6650d26 0x49c3c04967837e) (w 0x287e08389208f03 0x2040b0c1610435 0x288618081850302 0x86a4edc1bf13b5)) (q (w 0x282a18ec31f063a 0xc7e0a384990092 0x15a23b5c15f0ed5 0xc5414f4a0b8faa) (w 0x1a92511c5130482 0x1e4c3524a258896 0x1daa3c9c0b7018e 0x1f54400476b8236))) (q (q (w 0xcce19989e0944f 0x278605e80cb05bd 0x223cac7950fa9 0x28ae0998a29825a) (w 0x1a32516c82509a1 0x1a42517c6a1018e 0x1502518c6a5018e 0x253c38a454189e6)) (q (w 0x6ec4194a338a5e 0x16462c8891a946b 0xe6251bc5ad0e5d 0xc1c4264a398916) (w 0x28ee284821a909b 0x143251ec52f0e29 0x26c425c4a3f8756 0x17cc3244a418976))))) (q (q (q (q (w 0x27a64f4861c9487 0x12ec25c80251361 0x29161a4891a9363 0xcaa523ca430655) (w 0xb2c51e4a4984ba 0x22ec0a24a339466 0x28f63938a449177 0x251a522c60106f5)) (q (w 0x28cc36a494788ce 0x292e4fd85a29467 0x50a519c5371465 0xefc1b74a4d809e) (w 0x1fa2527c38b071e 0x208400447e9863a 0x294e0e582a294a3 0x22e252ac3e70935))) (q (q (w 0x1f4252bc05904d2 0x47415b47d189f2 0x1506162854094b3 0x274a4ecc47d13b1) (w 0x186a1a8c35306a2 0x28724e9c1d506a6 0x41c0a04a1d8622 0x274e08b89d294b7)) (q (w 0x133c0e583490c35 0xf3c0c9461b89a2 0x274252ec515079a 0x72c3ed4a5f8c8a) (w 0x27a44984a618692 0x298e1eb845293d3 0x12ea532c22d0391 0x12ea0fbc4b703ee)))) (q (q (q (w 0x1aea533c33f038e 0x13943644a6989ca 0x29b627286c294d7 0x134a537c2491051) (w 0x197c1414a2d945a 0x1f7619c87dc8cbf 0x29c62c082270971 0x21da539c58505d5)) (q (w 0x152c51d4877858e 0x29d602e88ca9477 0x15b253bc1ab0139 0x28ee18085691476) (w 0x29d2185c2d90615 0x17445c4a7587c2 0x29e60d381509173 0xd340e587db0e21))) (q (q (w 0x99441387ad0692 0x147c198850494f7 0xcc6300864506ea 0xc7410d82770f55) (w 0x29f612e82ea8f57 0x28ea53fc8470b45 0x15bc49f4a3b88ce 0xc644c783129503)) (q (w 0x20c1d94313862e 0x141c19c846f07e2 0xce63af832c8633 0xb9c059843d080d) (w 0x134a059c2770b16 0x9c40de42e786ce 0x101e13889de837b 0x8fa21ec2c30f01)))))) (q (q (q (q (q (w 0xc1c3bc423f83a6 0x1dae06c876a8ebf 0x229a3bcc2c11095 0x1de440d478180ba) (w 0x263e2b789388ef3 0x1f6a4efc2cd1069 0x168c1a4863514a6 0x1a44086872f1076)) (q (w 0x20ee37186f113be 0x1f02262c05d0989 0xd243ed81cb04ca 0x16a439385c91236) (w 0x19824efc4c50b46 0x277c3488a8389d6 0x1de4364883b0dc6 0xc7443947799036))) (q (q (w 0x1fac406875f0012 0x29c15a475f8582 0xa440e180f9063a 0x9c416088010fce) (w 0x1ae407d886a81f3 0x1d7c07c82e90faa 0x99434889d90d6a 0x1bc4475870b131a)) (q (w 0x1d7e16084090d92 0x1ad43ea8a3b01f1 0x15bc07d810710d6 0x29ec02e870b13d2) (w 0x1eaa07cc2c10d22 0x1f544e288010386 0x1e94225886b0eae 0x26dc20389c30e16)))) (q (q (q (w 0x1c44364875f01f2 0x106c20482990582 0x168a07cc7791036 0x434397874f8e9e) (w 0x19843484757839e 0x1d5e37884f70eae 0x3940d382e502a1 0x25ec3124151859a)) (q (w 0x544352844b0936 0x1fe4024805b0cee 0xd340e7870b07c2 0x1d5c39a869109c2) (w 0x1cd434882cd11d6 0x1c4436486e30eae 0x3e640d877901f2 0x13420a8c56f1249))) (q (q (w 0x72c25c864510fa 0x51c3d681b10b52 0x17427584ab0f02 0x23aa172c26509ce) (w 0x1d1c40d4735859a 0x1640a340f981f2 0x1d7e27b86f08eaf 0x131a07cc0f90e29)) (q (w 0x18de0e7829f0c6e 0x7d23bcc87b0c09 0x1754289478189be 0x89418883150696) (w 0x1c6c20f89d113fe 0x1c9c322832d0656 0x18c4312862b0be6 0xf8413284e70932))))) (q (q (q (q (w 0xb043c98690844b 0x107e40d80f90697 0x18c440985cd0b71 0x22741ee84490b7a) (w 0x16441a983510b0a 0xa8c2f081f486a3 0x11143128a0286a7 0x16e621088f50e4e)) (q (w 0x16e430e88c113c1 0x22722dcc10d0842 0xd541c8891b0eaa 0xd5605e80cb13c2) (w 0x20fc0f68a3d0b45 0x1c4425583550056 0x1b242dc847708f6 0x73c26f835086ab))) (q (q (w 0x1d7c2dc847706aa 0x2f437186c904ca 0x1a4413f83710196 0x3e440d841f0e16) (w 0x102c31887f0817b 0xf840a288bb0b5a 0x1b2437884e700ba 0xd2c34886e3021a)) (q (w 0x3e405e881b0e16 0x21340d88352817b 0x25b440d434b859a 0x101c0044351817a) (w 0x206c432811d024e 0x2f416380f9016e 0xd560e787f886a7 0x34c3888055069a)))) (q (q (q (w 0x9fc09f816f1506 0xcc2069c6e3022e 0x11dc20e862b0a06 0x126c40989dd08f6) (w 0x344225857f044a 0x28408b80d30d4a 0x139c1f086e30aa2 0x1c42069c6c904ca)) (q (w 0x1b8c1a581cf1506 0xc5431e85128663 0xcac49881cd13a2 0x17cc2e687270c8a) (w 0x11ec31886250c56 0x30422582250936 0x34c19886a501a2 0x1b8c1f084e704ca))) (q (q (w 0x1c2c13f86c90de2 0x2f41a8881b06a6 0x1a0a05ec71501f2 0x14542c940c19032) (w 0xd342c840d18732 0x12c44dc40d3839e 0x119c18386070ada 0x3e405b8a310ade)) (q (w 0x2f439a881b017a 0x51205ec7151036 0x28cc05e40f9940a 0x73628a836a817b) (w 0xd1a112c4e314d1 0x2f2198c37f0742 0x149c15a40bd8a5e 0xd461b080088697))))))))) (q (q (q (q (q (q (q (q (w 0xd4e29884db0da1 0x1bb21c8c4db0dd5 0x263c37a441f8a7e 0x15bc20f45138df2) (w 0x8c486441f8dd2 0x14fc25b81f70aba 0x1bf40fbc33b0f76 0x149e27584ab017a)) (q (w 0x9944138a610f59 0x144a293c5270de2 0x144e27584ab03ee 0x107a2dcc3491185) (w 0x2f4293851305ca 0xe62172c71509d6 0xb94364441f88d2 0x10043c442e58d22))) (q (q (w 0x1c7c0a040e181c2 0x149e01184188a27 0x51a2dec3450f7a 0x17427480d781ae) (w 0x178617487b28bab 0xcaa303c1e70435 0xb9230ec32714fa 0x1ada39ac6d50a62)) (q (w 0x13b43dd46b7935a 0xd0425e47558956 0x150438a47938a0e 0x84e109831a8f57) (w 0x1cd43d589cd0ae9 0x91e123821a8637 0x150218dc31b0dc5 0x29142d445418ade)))) (q (q (q (w 0x1d5c02c83e50f57 0x15062a087148fd7 0x150436f84f31371 0xc9a18dc7350636) (w 0x1b522a0c14113ea 0x7043de47358a62 0x1cd418d48018956 0xbb417a85d28637)) (q (w 0x16ac32a89968ba7 0x12ac32848198e5e 0x18d439382a30846 0x1b2c39784f50b46) (w 0xc6c08688190a62 0x1adc51b865689eb 0xdda27ac31b09ea 0x75c24d834f073e))) (q (q (w 0x173c3bb85bf07b2 0xcb21bbc47708f6 0x87e1778283043e 0x75c50283770841) (w 0xbbe08685cf0b7e 0x246a1bbc72f0635 0x173c2df81d7006a 0xc54188810d0546)) (q (w 0x1c9c2f8821f0542 0x168c2d5878f0c6a 0x7c426083770b4a 0x5840cb40358636) (w 0x5861e183c104ae 0x1c5201ac0350da9 0xd417241979096 0xf844ff403589ea))))) (q (q (q (q (w 0xd601a869083af 0x134c26883c90731 0x152420b88070682 0x13bc25585210a96) (w 0xa0614081fa85cb 0x23da0e6c1cd09a5 0x205218dc99707c2 0xdde236854907fe)) (q (w 0xa021cfc1b31135 0x16a42d585c90be2 0x183227ac265028a 0xe341c7841306c2) (w 0x2154004438d89e2 0x7429284010b4b 0x13c41c684130832 0x16fe1a487da871b))) (q (q (w 0x10041bf8a0d0011 0x104c1c6833d0a4a 0x1c52306c4f10832 0x139c27a46518a62) (w 0x43435344f580ba 0xe740178a628d4f 0x11fc4be81450932 0x271435a81070e4a)) (q (w 0x1734140402f8836 0x107424c42818be6 0xa0430286311016 0x1741f0826509ea) (w 0x2734364847f89ce 0x18343788a810e16 0x2dc06286a508da 0xfda27ac0350ca2)))) (q (q (q (w 0x1e9c041830f02c2 0x1f140ee82eb012e 0x23410a823b04d6 0x161433b819d1442) (w 0xdc4024804f00b2 0xc5449482ee811b 0x18c415082a30622 0x18d439386010be2)) (q (w 0x168c2d485ab0b5a 0x434260808d028a 0x237a046c70b03e2 0xffc19b861b01a2) (w 0xe343c484190a4a 0x2a04279808d0de2 0x1bc2046c10d08da 0x1b2423f82d1106a))) (q (q (w 0x1c2c05d80c9011a 0x1a9405b86511502 0x13d43718035018a 0x1f943ad802e811b) (w 0x178c307402f8b56 0x1b8c04686b5005e 0x3242a8870b09ea 0x1bf401a86511502)) (q (w 0x23a43f8402f817a 0xbc36a4035932e 0x15ec2ce80d4811b 0x3560ce8a2081a3) (w 0xce2150c08d0d21 0x1b52177c3e104ca 0xf0c1cc43378ca2 0x1d2c141438d8742)))))) (q (q (q (q (q (w 0x12405b83a183f6 0x1c2a1e1c15902aa 0x104219bc3371502 0x167622c84f587fe) (w 0x6da2f1c74f0281 0x31439b41b78026 0x18d4307460d821a 0x19cc02c86ec8c37)) (q (w 0x28e05181888d6f 0x51a0c4c7ab028d 0xbc4062865f8cbe 0x163e2c7837a8e4b) (w 0x253239bca5309a5 0x1484208474b869a 0x1bb402e89c88f13 0x1b3e29886ce8f57))) (q (q (w 0x135a3e2c1cf0b21 0x7a628a81e906ce 0x3da1c8c4e30721 0x14844c447e5814e) (w 0x206e230894a902b 0x20d62a488790b39 0x245c2b484af1029 0x25a44c4481588c2)) (q (w 0x2076230877d103a 0x296a40ac8151371 0x1baa41dc31714fe 0x34a43cc4e709be) (w 0x23c1e8487b89c2 0x97e2e9825e87a3 0xf6443ec44d0935 0xc5412d832a9137)))) (q (q (q (w 0x100447e425b84be 0x1d0c4f1841302a6 0x39c236825f93c6 0x22ee30d8624913b) (w 0x14143bb82430a31 0xcec3c485689183 0xc6c24b86f10886 0x139444c478988fa)) (q (w 0xba4364889984ca 0x11dc1ee88c09187 0x110c24b849b08f6 0x1b543b988951183) (w 0x2f42a8853105ea 0x1bc2474c26505aa 0x15b412f850103ae 0x1a94236819b01ce))) (q (q (w 0x90c10941d791d2 0x140405b85190e5e 0x1b54460856d112a 0x16b42a8853105ea) (w 0x1ad40eb869105aa 0x17cc19588990f12 0x194c32282650cae 0x75e29d86550eb6)) (q (w 0x75c352873d0e69 0x1c2c53588c30d92 0x84e0768a1a83af 0xcb419382611439) (w 0x174c12e876c8487 0x97e304824305d2 0x108a16ac3dd10f9 0x12ac27f472f9402))))) (q (q (q (q (w 0x14040d884bd097e 0x217c28f81fb065e 0x1db61b8826700b6 0x1e261f883eb0731) (w 0x124c42fc9af03ad 0x11dc2238496912b 0x230629886ca9133 0x220244ec19b1139)) (q (w 0x220624c8497088e 0x1a6c07389bb1441 0xc5452448c38cda 0x182630482430ba6) (w 0xe7424c889907ae 0xb0c03b8a7891d3 0x1de36b866d0d36 0xb0c34a81a70cd5))) (q (q (w 0x1dc03c815302ae 0x1de0f8842101f6 0xcec03c84fb071d 0x195c2f988e88d2b) (w 0x23a629d86550eb6 0x69c46181210d51 0x1a5434d83e70cda 0x126424b83d30886)) (q (w 0x193439388e9112a 0xc6c29d86550eb6 0xbc4503843c8243 0x3ac06e876f0012) (w 0x1dbc4c988c08edf 0x1b5c32b85f3017a 0x126409083d30d2a 0x14ec18d86550eb6)))) (q (q (q (w 0xf9c03b476f912a 0xf4c34a869b01ce 0x1c9c44a84990ede 0x14ec32a875b0c9a) (w 0x90a03bc1210636 0x226c12f41218ba6 0x4419a425f87c2 0x97a2e9c37b06ea)) (q (w 0x213414986a50a46 0x1b543b981bf0592 0x194c2f9875b0c8a 0x14c429d86570caa) (w 0x11dc23d8895017a 0x1dcc4c9425f80ee 0x97c37185310daa 0x1cda12fc895017a))) (q (q (w 0x182220ec349083a 0x17cc3ad869b85aa 0x1a9429d86570caa 0x106c4e286f1113a) (w 0x97c03b847708f6 0x1844187843c8e6f 0x3743b982f10012 0x22740ab86a501d6)) (q (w 0x1b8c03c82c30246 0x97c39b89c50de2 0x225405e841b00ee 0x97e086892080ef) (w 0x277424c83730849 0x111c22943739136 0x125c1ce8425076e 0xf7c43e439d8932))))))) (q (q (q (q (q (q (w 0xdcc02f839d13ba 0x2e42bf857d0b36 0x1cc420c405f801a 0x2e6079846d111a) (w 0x1e5a1b9c8990d35 0xdcc33c80f3060e 0x110c18d868307ae 0x17cc44a8499092e)) (q (w 0x14ec32a875b0cae 0xe7629880770cfe 0xdcc33c83070171 0x225433f839d08f6) (w 0x19543ad86570be6 0x1de29880770a76 0x14c436a85750e79 0x514502805f0d4a))) (q (q (w 0x1d6c03b810d0282 0x19542f285ad0e4e 0x154429d86570c9a 0x22540f884930a72) (w 0x1de29886d080bf 0x184405cc30f0f29 0xdce4ed82bd05d2 0x225442780fb0dc6)) (q (w 0x1eea1cec73500be 0x28ac1b943b789f6 0xe744e286e3037a 0x1cd402f88950836) (w 0x6f6150868a80bf 0x259419d83510715 0x1bc203cc80100f2 0x136c02f435189c6)))) (q (q (q (w 0x1e427186ca86e7 0xdcc0de80770a62 0x1de02f84d9112a 0x1dc09f808d06a5) (w 0xdcc388407780be 0x1e43aa835080f3 0x1dc02f8895037e 0x1de1a6880e80bf)) (q (w 0x175203cc05f0d9d 0xd34447408d816e 0x6f432c8212837b 0x17cc132805f0d12) (w 0x14ec32686330cae 0x10642ae84be837b 0x1dc0fd832f0362 0x1e40de805d011a))) (q (q (w 0x195c32a85cd0c06 0x1b0437482650a76 0x89402f870703ae 0x262203cc53909fe) (w 0x140419784b70a4a 0x27f2046c9ff06ea 0x7ec1ed81d1002e 0x1dc0dec8a30f82)) (q (w 0x7461a687fb00ba 0x19dc23a81ad0949 0x2341e983e50e36 0x2f413281d10d22) (w 0x195c2e6834d08c2 0x1954301864d0e4e 0x23629d86530c8a 0x1b220d6c0eb125d))))) (q (q (q (q (w 0x13fc3788225011a 0x1e638880790a72 0x1a44046c5310ee5 0x75e44b865683a3) (w 0x15aa109c7730d21 0xe64283879314ca 0x1a41f4838706b6 0x16744f1895f0012)) (q (w 0x100429285210676 0x7421a9c461122a 0xdce230890d017a 0xf42099c1330575) (w 0xe76287835b0916 0x141c00485190732 0x1b541f780f50a02 0x9941f486b50a62))) (q (q (w 0x194c2d6864514b6 0x2dc1b9853b0cae 0x2454486859d0802 0x1b2442f84610676) (w 0xe721b9c07909b6 0x2428c839907d2 0xfbc07a85010a0e 0x296c35785310da2)) (q (w 0x195c32985ad0c8a 0x9941a9868b0a76 0x24342ce8401016e 0x1b0c230833b122a) (w 0x1e41b9870714da 0x30c090407980be 0x17c38543538282 0x6fc16489a686e7)))) (q (q (q (w 0x2f410986d510ea 0xb2603c83730a62 0xe7648a8525076d 0xe72164c2c90d21) (w 0x434498439d837e 0x2e419343d18e4e 0x1b8c4ed82bd05d2 0xf4436a89fb01f6)) (q (w 0x14ec32686570be6 0x1b541ce86f08173 0x14c41b984610172 0x1e626d82c900f2) (w 0x1c4205cc0f906a5 0x99c28e407980f2 0xb2613289f881f3 0xd4e06186d30b09))) (q (q (w 0x1a4436485d50de1 0x4ce0f58132873b 0x2e608680b90d49 0xf462b584b50529) (w 0xcda1ebc3450979 0x1f5202fc07900be 0x1df41e8800903d2 0x14a420083ff068a)) (q (w 0x3b43a488ef0a42 0x1b220f4c4610956 0xba4112853b03ae 0xcde0e383d683af) (w 0x173436482c90d21 0x8940d8853b0cae 0x7a429c81d705a6 0x75e03c837300be)))))) (q (q (q (q (q (w 0x2dc03c81e90739 0x1bc41b9805f03ae 0x1df40f182e683af 0x23bc20083ff0012) (w 0x13bc40084ab10ea 0x92410641e381da 0x201c10d88550e5a 0x17942d680b883d3)) (q (w 0x1a444cb86570be6 0x1f54371823b060e 0x9cc0f480088173 0x2e41e841e984ea) (w 0x78c230899305ca 0x6fc4b381e906e6 0x13bc4008a3500be 0x2e603c84ab03ae))) (q (q (w 0x7a425c855b0a55 0x12ac2778a35037e 0x9fc05e821283c7 0x276c37180b71032) (w 0x200405c840f03c6 0x75c02f84ef12ce 0xe1205cc6f100f2 0x38c00483e906c2)) (q (w 0xdcc230890d0b3a 0xcec276805f038e 0x17e03c80b90eaa 0x241a03cc47f104d) (w 0x19940ad40b99176 0x190415c41d78092 0x7a607a886683c7 0x9ea112c3fd084d)))) (q (q (q (w 0x6b420842498e06 0x24b425241ad8832 0x2a444542738916 0x6540cc841307f2) (w 0x1df424283ff094a 0xd141a0833b04e6 0x65627389d08153 0x1dd20ccc271056d)) (q (w 0x5e40b3427391f6 0x15a40c580ad05b6 0xe541cb83f8815b 0x260a0b3c457122a) (w 0x129c2a4879f015a 0xffc0b340ad88ae 0x1c020bcc6f902cf 0x128c0bc80bd015a))) (q (q (w 0x5e622b84a7034a 0xfe2172ca430a35 0x5e41ca8397124a 0x115c25381a50946) (w 0x13541bf896682f3 0x139428786f70d7a 0x14ec28d84d909b6 0x1b34327864505fe)) (q (w 0xcb429885ed0bde 0xf4c2b485fd05d2 0xfe413485650a02 0xe5c05e805f0cde) (w 0xb9e22b8549072a 0x1bcc3cf818b1305 0x129c0d2817905ce 0x5e20c5c4570946))))) (q (q (q (q (w 0x6940b3818b0a5e 0x59e22b84a70946 0x1c120bcc2b109a1 0x5da056c0bd015a) (w 0xffc43a844105b6 0x15a437e84570a92 0x59c22b84a70a92 0x23241bd40ad815a)) (q (w 0x19542d68603028a 0x1c6437141678cae 0xd5c21341778d6a 0x181c26b418b890e) (w 0xefc1cc42db8956 0x2b624180ac85cf 0x12421abc05d1169 0xdce216842b0872))) (q (q (w 0x32c0a380110819 0x189c30986310b5a 0x51400681408023 0x32e29a8712801b) (w 0x1ef21bfc5750ad9 0x2d21cec1c710b6 0x2d620282790262 0xf4636d80bd0db1)) (q (w 0xa421ebc3e50ed9 0x9fc17482f90d2e 0xfbe27584ba87bf 0x11f41fcc8fb0c49) (w 0xd342bc440d920e 0x4f6053813c8873 0x162203cc34d00f1 0x5140a380fb016e)))) (q (q (q (w 0x11065258140887b 0x28fc25c4453818a 0x23fc21544578976 0x122e1fe812b13ae) (w 0x238a26ac5070979 0x291c4e844db88ea 0x9943bc880a89ff 0x15a613288a68a3b)) (q (w 0x129a2b6c4630831 0x9a4196457988aa 0x167e231859e8b37 0x134c267824f0a2d) (w 0x17f61658972849f 0x2502303c86905b5 0x10fc1cc46138906 0x190625583630a56))) (q (q (w 0x71c19b897105a5 0xb8a169c4ab1326 0x22fa327c9990802 0x1eac02e85a904ca) (w 0x196626c84ed0dda 0x13b43e983f10711 0x1be437686730676 0x28bc024805d00ae)) (q (w 0x12ac34686b9028a 0x99419685ed1082 0xfc63f087d28713 0x16dc2e081d90371) (w 0x434080857b0b0a 0x51c0a28031002a 0x139c02e87b503f6 0x14b4347401584ca)))))))) (q (q (q (q (q (q (q (w 0x3ac20a403180be 0xe3c44484be83b3 0x1f5c2a985010676 0x1ecc2f585ed0e56) (w 0x1d7c364826509be 0xe6417c83590e22 0x115422f86a507d2 0x15ee221837108c6)) (q (w 0x154e2a9865d0f65 0x12cc20a45b785f2 0x108232ec2970b83 0x3442bf810d13ba) (w 0x10644a4873e8843 0x198425989528ccb 0x15ca337c2cd12de 0x100400489050942))) (q (q (w 0x1d0c4e286188cff 0x12cc2a2461981f6 0x71c33f88570d2f 0x19be4b7866f059a) (w 0xb3433786970831 0x19be36a86fd0ee6 0x1b5233fca2b0fd1 0xa1c0cb46c3837e)) (q (w 0xcec2bd8386832f 0x19dc37883f5121a 0x7ec07c804900ba 0x1ecc13285ed0fae) (w 0x6c4475871709be 0x15ca1fac6c90d22 0xfd434b84190ac2 0x1c441748287051a)))) (q (q (q (w 0xa1c2a18715032e 0x191c0fd41978e2a 0x96e2c2825a851b 0x28c41f800d0002) (w 0x211c41d85e90b46 0x15ca000c10508fa 0x12cc256853f0f72 0x438283fd082a)) (q (w 0x19bc34886fd0c46 0xa2c14284930d92 0x636a82c10dc6 0x221c24789450011) (w 0x1ee421b88b30efa 0x12cc256853f0a56 0x1dfc1fe81c7082a 0x1c42051c4930e0a))) (q (q (w 0x136449f875f01a6 0x1b8c36481490a7e 0xa1414580a30582 0x41643d86f081a7) (w 0x191428782650329 0x51438885a9121e 0x434364805d10f6 0x24342ae84b68293)) (q (w 0x13c449c833b0956 0x170a0a4c1490de2 0x137c13281f513da 0x52438883f5839e) (w 0x435a80a301a6 0xb04142828b0dc6 0x19bc36486910362 0x1c42000c6fd0daa))))) (q (q (q (q (w 0x1b2438a83f51096 0x251423a8a748147 0x19743af8009016e 0x1c142a283fd038e) (w 0x1742b440d38ef6 0x136438a86c90ebe 0x9c42a28291016e 0x6c406980a30dc6)) (q (w 0x65c00086c90d22 0x1c5436a866f0d86 0x17414640018dfa 0x1364086875f0147) (w 0x7ec02e875e81a7 0xc3c19585ed0fae 0x1b243f3800910e6 0x120c1cc414989b2))) (q (q (w 0xff40c583810ec2 0xbe42f787b2850b 0x7ec35283818b92 0x1bc432e805d01e6) (w 0x34c38283fd050a 0x1c5c13281490dc6 0x1364364877b11d6 0x43413280a281a7)) (q (w 0x6c42e083fd0e0a 0xa2c371875f09b2 0x1b240d880d30582 0x127c2bd83848147) (w 0x14fc38b890d0676 0x28c2a2828b1372 0xfb425240d38d22 0x58c0c8822f010a)))) (q (q (q (w 0x6040c284190152 0x1ad4352819f08c6 0x1ecc187862305f2 0x7ec2e485ef0656) (w 0x26e438b826509ce 0x1742a282c10516 0x1c2c05180d30de2 0x1b0c36481970002)) (q (w 0x6c436a866f0d22 0xe82000c6fd0e2a 0x136438b82f304ca 0xe82042c53f122e) (w 0x1c5c13284e705e6 0x8c411680850ade 0x6c405b80230392 0x1a92042c6c904fe))) (q (q (w 0x12cc20c84630e4a 0x174042874d0a7e 0x2452042c6c90362 0x8c27b833b125e) (w 0x118438140a3921a 0x1a4404286f10146 0x1ecc364408584fe 0x6c4141878f0bd6)) (q (w 0x1a4435280c505e2 0x2a423687028153 0x1dfc05b85688153 0x6c423f856881a7) (w 0x21438584e700ba 0x1c12042c6910d92 0x174273808501a6 0x1c5434886c90362)))))) (q (q (q (q (q (w 0x9c29340858152 0x52619d892e81a7 0x2a405180850de1 0x25a042c71504fe) (w 0x1ad2051c09f078a 0x288c4bb40a992fa 0x1b8c33b81cf07ce 0x18f405481230342)) (q (w 0x7ec05f802d0afa 0x19143ad828303ea 0x17c431a878f0fae 0x17a42f585ed0bde) (w 0xe6417883b50f66 0x15cc23684690d4a 0x110c005849304ca 0x15142a1870509b2))) (q (q (w 0x56c0ab83fd07fe 0x6c01380d3082a 0x1eba016c1b101d6 0x1bc43af80a98292) (w 0x1c1430c87a4817f 0x1a8c3ce85c08293 0x55c02483550dc6 0x1c4405f834d0292)) (q (w 0x9fc364802d1096 0x17ac3d941498e0a 0x1a9417882830f1e 0x52436480b701ce) (w 0x10d420f41498362 0x12cc1e384110ae6 0xff42a2842b1092 0x1b2401681490252)))) (q (q (q (w 0x462016c5430926 0x2842638033069a 0x18ec35240338506 0x28617982f10e2e) (w 0x159c29085c10a7d 0xa0c05b85350e2e 0x8c411680a10362 0x1e02050c27f0392)) (q (w 0x176c2e4811984ca 0x24fc38881cf0142 0x2fa050c6c90362 0x9fc1418033016e) (w 0x612019c6c9039e 0x1a9423680e70336 0x1ad42c3803305e2 0xa7c151858d143a))) (q (q (w 0x170c3c786350c66 0x99426f81f50b8a 0x1b240e7813f0ae6 0x25c06e888a8067) (w 0xca04bc1a102a6 0x12344c140338926 0x7b43be89e5017f 0x12ac0a7885514ba)) (q (w 0x297428b40dd8676 0x19140ca4149858e 0x1a94178862d0bde 0x19dc13181490336) (w 0xb1c36480dd012e 0x1bc4487850f0a7a 0x139c27f40978676 0x25a06ec62304ca))))) (q (q (q (q (w 0x1bc406e86b50e86 0x243c484850f0676 0x8bc05080330e22 0x8741138231045a) (w 0x9fc0d881c9042a 0xb416386e30d92 0xf8c2d3862c8067 0x684352867705e2)) (q (w 0x107438840978336 0x18d439384231262 0x37431287f081bb 0x25c4b140dd91ea) (w 0xe8c1fd40dd81ba 0x293c1c783590f12 0x14f406e86f10716 0xc16386e30926))) (q (q (w 0x1c141ff85250886 0x376075841507fa 0x3ec3a584eb0e21 0x14fc3af809702a6) (w 0xb1c37186c901ba 0x10541fe87050886 0x261c352409781d6 0x18d438b85e908da)) (q (w 0x1ad4311860f0a6a 0x10541fe8705012e 0x3ac00d802701a6 0xb416386e30066) (w 0x118406980a0805b 0x1c0c016870b0ade 0x6c43680d28067 0x1f1c41e409781d6)))) (q (q (q (w 0xf0c25081a30822 0x99404b81c90f4a 0x1c5c26c84b305e6 0x26dc4fb86a3058e) (w 0x1b2413f81b10dc6 0x214019802d0e16 0x11f421c402d8e2a 0xb44a887148067)) (q (w 0x14fc1028542810b 0x7543a781448143 0xc543fa40dd809e 0x2820a4c10d03a6) (w 0x8c20a414f8ed2 0x146a0b1c3fd004e 0x108426183dd0a06 0x1c9c32282a31236))) (q (q (w 0x9842f485ef0c6a 0x274c2c28a1d0486 0x32438b82a10e22 0xa0c29a80bb018a) (w 0x60634887a704fe 0x2ec50285850485 0x17ac0a08145001a 0x17743c786350b56)) (q (w 0x1c140c0c1810bae 0x61634880fb113e 0x24ec21a848f0731 0x6461fe877f1092) (w 0x606348810d0301 0x3dc1c789091205 0x104423583a3075e 0x123c24683990efa))))))) (q (q (q (q (q (q (w 0x151442481910406 0x6140c0870507fa 0x2140a7827f0362 0x6ec33f86e309f2) (w 0x1bf4000802d0382 0x123c3be414f8e2a 0x227c424845d0822 0x1bc20c0c46d07fa)) (q (w 0x104405b833b0882 0xd6c37841858826 0x23c05b80470882 0x141c25a83990832) (w 0x151449a81fd0406 0x240c2852107fe 0x43423684f901c2 0x19fc37181810e0a))) (q (q (w 0x29ca023c1c10376 0x11040a480bb0192 0x23e086834d01ba 0x2401c80430715) (w 0x1bc419d80e1008e 0x1c141508711011e 0xbc438b86a50302 0x1b8c0a782e905e6)) (q (w 0x70427c81bb0cfe 0x1a44016827f0e2a 0x11e37e8001010a 0x3242d185991391) (w 0x186c3c5802b0176 0x1b8c31180091076 0x13f44da80d301c2 0xa8438880330de2)))) (q (q (q (w 0x7c413f810708fa 0x15bc385869108da 0x50432583748057 0x18c431485ad0f96) (w 0x1bc426e83e10932 0xcbc3bf80b71302 0x1f6a047c3fd0822 0x11d4047871106d2)) (q (w 0x38400489450d32 0xac38283fd02c6 0x1a44236856f0e16 0x21401687150142) (w 0x5da015c7030d6a 0x1e3c2b785eb0fa2 0xbc429a82830e2e 0x1a4406281b10e16))) (q (q (w 0xb7c23a8880811f 0x40c02987051092 0x1c9450f80fb01fa 0xb143b886f11242) (w 0x16ac3ad85eb02ee 0xbc414185dd0f1e 0x23c35a80c50362 0x1a44023802b0d4a)) (q (w 0x1c54000802d010a 0x62c1cc40018dfa 0xae1fe876108aa 0x14c438b89a50da9) (w 0x14b438b402d8a5a 0x1b540df8a6a808f 0x216000853b0a62 0x23e18f88af0281))))) (q (q (q (q (w 0x1bf44aa81d10001 0x241af808e8143 0x1c2c29886d501c6 0x16b43ad80a10056) (w 0x404286570caa 0x8c05b89810676 0x2047c6fd12aa 0x1b2404786f10baa)) (q (w 0x1a4439a80b7037e 0x236000808d0002 0xb637e802d0001 0x11e4195823f0eed) (w 0x1a9418b82ed05ea 0x5dc38883910d6a 0x23640d081a70dc6 0xf6423a867713ae))) (q (q (w 0x126c24b83b907c6 0x19542f986330eb6 0x54c04286570c9a 0x9c09484130886) (w 0x23437883fd082a 0x1c2c00086fd011e 0x180c3a040a1805a 0x105419780850caa)) (q (w 0x23c04686f107fa 0x124016870b0dfa 0xf1c3be402d8142 0xe4446c842b086a) (w 0x104c0138129005a 0x1bf41fe8001082a 0x109a016c08d011e 0x1b52050c4cf079a)))) (q (q (q (w 0x182c0df857f0176 0x13c1ec84790d92 0x3424d849700ba 0x19542d6875b028a) (w 0x1bc404289a10cae 0x23c20983510886 0x227c35a80fb0002 0x2341fe8415004e)) (q (w 0x3601686910dfa 0x32013c875008d 0x234013870b076a 0x3637e800107fa) (w 0x1df2016c52d0001 0xb438b8459001a 0x2341fe84150826 0xf34216400d8dfa))) (q (q (w 0x22b424a402d8792 0x180c3ad83e106ea 0xcbc37880850caa 0x404783510886) (w 0xff420a8413001a 0x1c2a006c6fd011a 0x1bf41fe800d004e 0x59a006c001011a)) (q (w 0x1f7a013c47500ba 0x63404f408586c6 0x100446a408d8132 0x34e27489f8811f) (w 0x11e382805f008d 0x600086fd001a 0xcd2006c19b0ed5 0x120c4c140dd8736)))))) (q (q (q (q (q (w 0x40e25583ee81fb 0x1a920a4c33d03b1 0x256438b414f81ce 0x54e17982f10d4a) (w 0x5520b3c0e70ad9 0x38c2094177858e 0x12ac2c941818802 0x10542508a08830b)) (q (w 0x74317418b923e 0x59c482815b0826 0x262a0b3c1a908c6 0x241400480af0b82) (w 0x2be20984a102aa 0x241425984a10831 0x14a420080091316 0x269c0c540af815e))) (q (q (w 0x25e2a280af012e 0x2be1c9839708e5 0x10b20c5c3570931 0x26f4251814b077e) (w 0x9ec425414b890e 0x64612a8090831b 0x16da07bc00301ed 0x99c4f7419788a2)) (q (w 0x68e289849a833f 0x15fa0c8c3cf0321 0xe120d4c053009e 0x6fe4ab833b119a) (w 0x74613c8131056d 0x10a41a484750f9d 0xd143d041d38856 0x766078873883ab)))) (q (q (q (w 0x7b64a287c31091 0x228207bc00701ed 0x7b43bf41fd868a 0x21a102c3fd123e) (w 0x21e04c809d034e 0xd1a10ec2530a2d 0x1a3a010c021075a 0x40a113c6c7059e)) (q (w 0x7fc10184d30706 0x91a101c4ab09ee 0x1bea116c2d90452 0x13a429d422f8a5a) (w 0x91e4c883b2847f 0x1a3433e84e907ad 0x1a1c018868c850b 0xb3e1b08a0c8547))) (q (q (w 0x70c20b83af0a19 0x1d5420080e3096e 0xb3c53380090676 0x14bc38942ed8956) (w 0x70c25c8235105a 0x13b417686fb0956 0xab410e84d085db 0xbd613880b30522)) (q (w 0x9c414882b10641 0x70c1768a40863f 0x94c15d42ed8956 0xcd60f3882904a7) (w 0xaec1e482d905e9 0x148413884ab09a6 0x2c405584050802 0xb64156829085eb))))) (q (q (q (w 0xa1c22b429184e2 0x12ac059872105fe 0x10142008521042e 0xbd426840b38162) (w 0x12ac05580b30522 0x8642558a2c8157 0x1c8414584568167 0xb84059831f014e)) (q (w 0x14ac171854b05ba 0x9c425582170156 0x1a840cb86c48157 0xbb429680b38df2) (w 0xa5441680df01c6 0x26a425c8501046a 0x7840f3821b0386 0x2ac00282710956))) (q (q (w 0xa4610e82ba83c3 0x134c1e48271014e 0x29e25581e109a2 0x70c25c82350529) (w 0x1f742a48398846b 0x14b429986f8855b 0xb64428871285b3 0x14ac15688d712d6)) (q (w 0xb0409880b106d6 0x8d410d8869066a 0x134c26883c9014e 0x12ac00380ab03c2) (w 0xa784e2 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1351764),(6,8191345248066774179987),(8,1589821251701121029),(10,732945131827845791122505146393),(12,828750302635278469),(15,98967322140813),(16,116561655931021),(19,7647000798266015343767633581645849),(21,1013431426623381705),(22,131406069620886),(23,76473081297118850762317849),(24,959350291634511896),(25,3800466176181677580310),(26,66526963793993),(31,1035941177416278159),(32,828754151395762311),(35,14363041913),(47,139102516093015),(48,828749752879423623),(58,110511187443849),(59,812120101642940573180854870041),(60,31133418915280304214450201),(62,900812294652559497),(63,1837521980522930254),(66,1040455223410835663),(67,4219246330294658315468693994274948),(70,67405289081771194986889352),(71,117111143178387),(75,636376444126950673021421166740),(80,70126220951342273326080198),(81,7637744768020833730696),(83,1044962119425368211),(84,70125556755946384825417860),(86,1153060607929049303),(87,1135030266232430748),(89,74961222992284769376469100),(90,968374535534575763),(92,436896997979906079),(94,16979255381),(95,120410952949910),(96,7379400274594278998037),(97,1823973793681547270),(101,138555109081141),(104,25388475337673277540712452),(105,89464975092337560468619289),(106,76472675441731484377055377),(107,544992731194359816),(110,1459212464192790532),(112,139102516387987),(123,810733705035423879),(124,10920940888539705581585),(126,123709756727446),(129,136904701411492),(130,7379161548077886939161),(140,1333122117302272036),(144,1819630175009488925),(148,118207768879236),(153,8523251546600273862791),(154,8523395679382683246727),(157,9187550532977523703905),(158,7895918115861831000198),(164,959382182840967301),(165,77379554481079565893968025),(167,117108257234972),(168,139104932864201),(169,959382179618988085),(176,34730280319139297086324911542025560206),(177,118211795525765),(179,8301994201055535243412),(187,9187302795410364612756),(188,71939646596776408280129687),(190,176473294159880),(192,120960574726291),(194,136905171468519),(196,31435023117833409453522952),(197,29319919473868719998050326),(198,136904701059124),(200,131402243891334),(201,67102098387169056237207694),(202,13577299087540454031401),(203,563009332753801245),(204,828762948898177174),(207,10920940888539839799313),(209,3579082725447514112020),(212,1787969185918369801),(214,70125815064415409186078873),(219,1315075283132653581),(222,29964084217147472508859785060839318333176823300104),(223,76473118361778427094761673),(230,4848070369274782622717380973084806),(232,968375087236694163),(233,532377691032734936044090761224),(234,118211795386501),(235,55616233072508736563707913),(236,117108525670534),(241,569514685130579030131716055190),(244,959367887847833733),(246,999917329071644804),(249,270242367599198216),(251,626472924070980610593578713256),(254,990910129816895621),(257,9187518990734614405257),(258,122060556394709),(264,1139511323186667673),(265,81919253839896),(270,16040706239),(271,1441321209106374676),(273,1315111018065862660),(274,122060220833990),(275,9298280511169976664088),(278,12819341489),(279,138552693170260),(282,8560307163234766790804),(287,206716306792489),(288,1648378493358686247),(289,222122824138807),(290,117661971955765),(291,584376010969011970168549965992),(292,138555176722585),(294,188029844250711),(295,1044962122311254214),(297,8818367923833254756502),(301,96716094895681970875973636),(303,10330568524685056909337),(313,3800466180030908203081),(317,136901614051380),(318,1736757),(320,130870057134768111030018056),(322,7464738912279246918704346345701393),(326,31433842382078812268707848),(328,8818471509373664673942),(333,1072087508416986776079123554312),(334,3800308532600855928854),(336,1139537711398584407),(337,1117010369627488280),(338,1396163716931960863),(339,30239791300639),(356,10920940906132227260441),(359,8560329705973458854023),(361,41875712476799236587571067645408215173),(362,193520556679197),(365,8781690619463804051628),(367,224851335888900),(370,1445715960773869616),(371,119860794851527),(373,222105442885678),(375,436900845800882217),(381,11363433064927097757716),(384,139100905914525),(389,860291444757594268),(393,3763419542005146181638),(396,1139523419156750481),(397,66526963810377),(398,105015642783903),(400,7748447747163028619411),(404,175926021685265),(408,954878033323925636),(409,27203967239142594794635270),(410,8560329682332415287446),(411,1062973771169046661),(412,436900846270644272),(421,1022421581367271574),(425,122414069741441198682423302),(434,999917328669073543),(441,8265109732204750291094),(443,9335052420825128099997),(446,99135754491495030840434713),(447,9335169523762027266236),(448,163285865668637),(452,41875712476794701344720436580158087190),(454,131406270963909),(462,8560248618089079537797),(463,51509349549918677013035279974718914564),(467,554659404659050867546205044872),(472,16913375373),(475,1017930627264356516),(478,1657381843852976176),(488,1139528367697477686),(491,7464738912279246918677958066774033),(495,55617266225352479594938429),(500,123709689569481),(504,1135034664614502596),(508,1589827299619561545),(515,100617461899397),(518,3800466176182147686431),(540,3800466180030908145686),(542,84631596599101415626055688),(544,3800421132485601181716),(553,31133049917337438513209366),(557,1126024165952250003),(558,1139531116677685405),(562,8301958157414907936913),(576,3505286745255513260062),(581,69521167687169556727668870),(610,84628017435285879810891796),(614,136904768299161),(618,1139534964297597092),(621,118211593625671),(634,120960977641668),(639,4058752123908561289264),(642,4575283472122610548780),(645,1017926228882333860),(654,3578997151559519117337),(672,792366256702326462952528617492),(678,1017933926738911410),(681,563009333223718953),(683,136904768167988),(700,9445746397715938058400),(703,218254266122244),(704,8707908162161353261224),(705,213861052039244),(706,222652312633348),(708,6789226077373397647508),(709,1126024165750956215),(711,31435023117833409453539336),(712,31435871731111196889497625),(714,1445714860993806384),(715,120960574455941),(717,21475328017),(718,139102919499972),(719,1013428127954018461),(720,170977749499935),(722,8560329705969767489668),(725,3514649),(726,3547417),(727,3318043),(728,3416349),(729,3547421),(730,9187518998432269648040),(731,563009333223563293),(732,12101960436988187844616),(733,3252517),(734,1044959373129588869),(735,136904701165639),(736,1049455825259896980),(739,2064469),(740,3481897),(741,257515709381291302889053274120),(742,3547433),(743,217707194990636),(744,216060075294796),(745,812186592599899358982828531782),(748,138552693194805),(751,3547445),(752,21476384809),(753,247718871904206868),(754,3547447),(755,11843278096073809510408),(761,3547457),(762,3187055),(764,3318085),(766,136904701288617),(767,486428896494166033),(768,3481929),(769,3514697),(771,571988146840934169516193472684),(772,11806321574026630586397),(774,3468379729265103708185),(776,66527433310268),(777,1013430327111729287),(778,108312969494662),(779,3449175),(782,222122824155189),(783,8781695141208057897161),(784,436899746759016496),(790,175925887311889),(794,3383607),(795,3837386676580274069545),(796,846776247694557221),(799,11843278096073809510436),(800,69823399128564615236436123),(802,3481969),(807,8338887690853832376467),(808,2031669),(812,5030614531583814945505256428265497),(813,846777897163571333),(814,70427788251386837885952148),(815,2213847999418284015624),(816,136904768397465),(818,9445872513348978516116),(842,959381083329470617),(844,118211594215559),(845,106397278479193188600307741),(846,123159530176565),(849,136904768413849),(851,819741999438700567),(859,9150485859658302169097),(860,270242367599198228),(865,11342749748),(897,2064437),(910,2892073),(911,2892057),(913,31133418915280303409061913),(915,3383639),(916,279253415144636436),(919,15090976931200427565060),(921,544759509646406076895413289100),(925,117110136283270),(926,1153060607123431581),(928,12101532540045925842952),(930,959382182841196677),(931,16711590057),(932,990909030104211609),(933,3800421132487614603286),(936,3579082728199984545812),(937,1062973770363863209),(938,127007888842916),(939,1261048029516038161),(940,8560329705974398525606),(941,3514721),(942,8818588612860923199624),(943,16712015944),(945,999917328266420359),(946,9334908288592877338778),(947,2629943),(956,22079324208),(957,959370087072440467),(958,119861063303365),(959,120960709206164),(961,900803498021822473),(962,9445872497403912134830),(963,11806740463773598007344),(964,119860794826897),(966,105015844151461),(967,3416373),(968,968389382095757447),(969,1139534964834541732),(972,968389374981496855),(973,136901614051368),(977,100615582834820),(980,123709890928668),(981,693321382779867170222953979929),(982,2693440830086247030804),(983,117112082866324),(984,117108257235078),(985,21475328041),(987,31435871618512959398289416),(990,1044959372659425413),(991,8560307180826013089926),(992,10920801280799883444249),(994,31435871731111196889522201),(995,12819210398),(996,175930249445405),(997,3449161),(998,13023869734385554604100),(999,31435650401713008532832264),(1002,139100905971886),(1003,3449129),(1004,828762948898160788),(1005,136904701427878),(1006,1139538264241840329),(1009,8560307186876347433160),(1010,6641530511650326749316),(1013,3837251568588969639953),(1014,1139534965237235890),(1015,123709756727494),(1016,193520556802121),(1017,118210789040275),(1019,118209782145156),(1020,3578997151558109806600),(1021,12618036865012607426579),(1022,170978219360297),(1023,153941761531924),(1025,12101532540045925859396),(1026,99516876472454),(1028,12101501001654193168392),(1029,12101501001654193168409),(1030,828762948898234525),(1032,103915996954781),(1033,3984965147614998298672),(1034,9445872513349314060476),(1035,138555177107680),(1037,9445872513349314060436),(1038,9445872500154704765134),(1039,16711753912),(1040,896317493198864519),(1041,828761849185280148),(1042,16040648878),(1043,3578997151558109700116),(1044,1071984270166646959),(1045,109960827248721),(1046,1121499673590669476),(1047,756683907134595081),(1048,1121500773102297238),(1049,1139538264241578148),(1050,9445872504552885543125),(1051,139103053717710),(1052,136904768413877),(1057,2629913),(1058,1139534415213011140),(1060,122060220833942),(1061,16711999672),(1062,9334881263145278742681),(1065,16913170553),(1067,959382182505652377),(1068,1022420481855627428),(1069,1022418282630906004),(1070,968391031027835033),(1072,8523224525002509566087),(1073,9664077865),(1074,828762948898046100),(1075,828761849185075333),(1076,1076461478293684399),(1077,828762948898250902),(1079,828762948696850495),(1080,954848893111279751),(1081,1121500773102297223),(1082,1139534415078768788),(1083,9187302795410767290516),(1084,126457259827241),(1085,3800421132487614603289),(1087,6287802010311564353210281994895364),(1088,1837662168523980829),(1089,1139540462862303411),(1090,138003139313814),(1091,968373436358566035),(1096,7674777890300112208007),(1097,1139527817807634633),(1101,1585320400316342301),(1103,118208171532420),(1105,99135754491495030974652441),(1106,815249400095285269),(1107,31433842382078812268691464),(1108,22079807592),(1109,7932955736241568268447),(1112,1396146123605008409),(1115,968389382095954055),(1116,2693494877130267500564),(1118,34088887443478),(1122,31433842382079911780335624),(1123,257520848090832956003411238920),(1125,3579091732646768836616),(1126,981902929958609095),(1127,968391031363379333),(1128,8560221605838304977032),(1129,13023869716791220813832),(1131,138555311235258),(1132,1040453574142902404),(1133,53198639737299335484866695),(1134,7895918079571503816727),(1135,16040730798),(1136,170427993546777),(1138,170431214968879),(1139,138555311210687),(1141,139104932864184),(1142,1040449724912951443),(1144,127556503502957),(1145,6789226075723727536263),(1148,6789217058628868120709),(1152,69521167673658758919274630),(1153,1035946125218201747),(1154,828750302635262087),(1156,136905037242564),(1157,118211795796118),(1158,120960574890132),(1159,136905171460193),(1160,120960574963781),(1161,120960709206212),(1162,120960574963913),(1164,968391031162069127),(1166,137454457340082),(1167,120960574963845),(1169,175925551824927),(1170,17181909193),(1171,990909029500035205),(1173,13909313446075121041416),(1177,8560329699926145007752),(1179,118211594543254),(1182,175926021529617),(1183,17181909223),(1185,175925551767583),(1186,122060220833927),(1187,9445872500154972758173),(1190,3800421130838347161622),(1191,16711614633),(1194,118211795820692),(1195,1139528917520589001),(1196,1139527817807241369),(1197,1139528917520195737),(1198,1013428127148531847),(1199,990909029500231833),(1200,1153060607123661005),(1202,117111478493331),(1207,140754199945369),(1208,138554371571901),(1210,2695489),(1211,1657385142991847465),(1212,1067470223434088596),(1215,990910129817165977),(1216,120960709206217),(1217,122060489285782),(1218,828762947891413139),(1221,7859141737249454194841),(1222,136902688039065),(1226,9187437916045448609949),(1228,959366236768223379),(1229,122060220457095),(1230,999917328065290393),(1231,175930249289745),(1232,544992731194376212),(1233,1261030437329993745),(1235,950360688592978068),(1237,1044952225699930276),(1240,8560307180278673342613),(1241,1585320401322975249),(1243,1139547610023387289),(1244,139104932921569),(1246,1153045214430617760),(1247,1139534415213011092),(1248,1396163716931960851),(1250,117658348167263),(1251,1040455223410417811),(1253,16711606441),(1255,161079661477892),(1258,824258249356419222),(1261,103366375415977),(1262,1783478785128718412),(1267,828750302635253896),(1269,7859141725702904152197),(1272,1540282755446136851),(1273,1139534415213011077),(1275,140754199961753),(1276,89464347903039054343864345),(1280,1842020078028251140),(1285,9445872513898734067886),(1286,8560329705973257527431),(1287,1139510215151157272),(1288,1387137825308483604),(1289,9297870650066969813079),(1290,2662693),(1291,824242854582960260),(1292,716156463525970052),(1294,222105577119788),(1297,13504412838869617721399),(1298,85768417288277),(1299,9334881264245931360420),(1300,824246153117745284),(1303,9150287705672744869909),(1304,85772108210197),(1308,1013432526336262303),(1316,21475344431),(1318,10330505457795518857223),(1319,70126184003803232857030790),(1320,7342632904285098229892),(1322,193520556802065),(1323,328795759824764945),(1324,6789226075724599992467),(1327,15680227915793244430384),(1331,1044959371854258309),(1335,1044962119425335471),(1336,8707908162161353302184),(1339,68009751991577410062631048),(1344,139104932913377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608539,get4 s2608539 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608539 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c1b383350a2d 0x7ac26984d10157 0x29c00484ab04e2 0x79c0e688288163) (w 0x299c4d882950faa 0x12ac0588003038e 0xbfc10d40b184e2 0xd0c11a82950a1a)) (q (w 0x299c25d84b91362 0x20a40f58009038e 0x29c13884ab09a2 0x26c41678008839b) (w 0x70c11a84bb004a 0x78605382710956 0x12ac0f5882509a5 0x8d60538009039a))) (q (q (w 0x12ec25c83430a19 0x2c42558235038e 0x299c1b540b183c2 0xcd426980430012) (w 0x12ac05881e70a2a 0x2c60e680a704e2 0x73600481c70f7d 0x29c25584d103d6)) (q (w 0x2ac26942358162 0x9c425581cd03d6 0x2ae11a80b1014e 0x2c625580a70399) (w 0x174274892b047d 0xab61b48a0c846b 0xa5425c82ff0a19 0x2401286150686)))) (q (q (q (w 0x201425d42d98956 0x79c0f0821b05b2 0x2c4053827109a6 0xb6625580ab055a) (w 0x100c295855b0a19 0x26c41a182950732 0x240e384bb0972 0x2c4053827103c2)) (q (w 0xd8c1ae84ab055a 0x153a053c0ab05b2 0x2ae1ca82e10a0e 0x1fb2058c28b0169) (w 0xd0c26a40b58806 0xde20f0c1c70732 0x1bb4132805d0ef2 0xcbc297868d0d8a))) (q (q (w 0xb8e1f98a7685b3 0xbb633e83d70cc5 0xdec1f282c90cd1 0x1aea164c2ed105e) (w 0xb8c164866d127a 0x17cc2e686030c8a 0x14ec32b86550ca6 0x5ac237837f0e2a)) (q (w 0xc7410d832104a2 0x70c143828b0f1a 0xb8416c84bd0362 0x14ac283807b061e) (w 0x10141cc82bf0576 0x78400481d10262 0x136413884ab016a 0xd2427784eb09da))))) (q (q (q (q (w 0xd8c1b480a70996 0x268c452859a84a3 0x173407c82c98362 0x14ec32b85f30b5a) (w 0x3e613886830d76 0x1e0c16cc8a906f5 0x20bc16c42e187ca 0x3e41f282e10cfa)) (q (w 0x173416481fa81f3 0xdec30285f30b5a 0x1bb435b826707ca 0x9c407c868d0d8a) (w 0x99e077802881f3 0x101415d80ab0a55 0xec413380090262 0x17340fd81b1097a))) (q (q (w 0x14ec11a8657065e 0x19a4331878304ca 0x1f407c866d0ce6 0x13b426c82710956) (w 0xda41a484ef09d6 0x153a03ec0a70996 0x37c190852b02ca 0x9c42558131080a)) (q (w 0x1bb428e870881f3 0x1194308868d0d8a 0xe54187831d02da 0x24c04a825682cb) (w 0xebc0b288ab0e66 0xba4181881105fa 0x3bc1338295097a 0x3e400481c70686)))) (q (q (q (w 0x9c4255807d0106 0x13bc27584ed09b2 0x29c26584c90692 0x1c4a03ec39506d2) (w 0x1404049c52f0166 0x71c1a184bd012b 0x12ac15d81310012 0x132c27784eb04e2)) (q (w 0x94403e8369014e 0x1a0c14286628167 0x13bc275809481f3 0x1f6128807d014e) (w 0x2560e383430979 0x2420288e70a55 0x9c4255807d012a 0x2cc128839506d2))) (q (q (w 0x944b884bc80fb 0x29440e388670cb6 0x132c13884ab03a2 0x3042a04095814e) (w 0x16b430183750d06 0x14ec32b86550be6 0x30613288b88167 0x1a3436286ed145e)) (q (w 0x5b6157842882cb 0xdd40d583e10d81 0x1aea0d5c82f00ba 0x128c34442578f66) (w 0xde41e983e10356 0x17cc301825706ea 0x6ae29d86570caa 0x5f602e817d0f65)))))) (q (q (q (q (q (w 0x6ac34686c50dda 0x20bc12b417f82fe 0x26407c8145828a 0x16b42e686030c8a) (w 0x195432983d30be6 0x59429d80b30cae 0xc3410a82290122 0xaec45580fb02fe)) (q (w 0x10ec174857102da 0x14ac14a843f086e 0xcbc010801d004a 0xe6425e854d0806) (w 0x136413884ab038e 0xd2427784eb09da 0xd8c1b480a70996 0x246128807d012a))) (q (q (w 0x101432080b10979 0x12ac0488009068e 0xda405384ed04e2 0x246128807d012a) (w 0x24a04ac0df0125 0xa5404a800901de 0x24428084b112e2 0x13bc275827100fa)) (q (w 0x1f61288369014e 0x101c15f81d10011 0x6e450a80dc8123 0x34c45180170442) (w 0x17cc2e68603064a 0x8d429d86570caa 0x4c415d830f04ca 0x8ba049c27104fe)))) (q (q (q (w 0x17dc2c1843103c2 0x228c06e83db07aa 0x8d429d86550c06 0x24c004800b0956) (w 0x1af437286850df2 0xda41b1809100fa 0x13bc27584ed09b2 0x2e05384cb0692)) (q (w 0x5c06e872f0bf5 0x1c9c30180d31146 0x195c32686550b9a 0x1a1413282350a76) (w 0xada03ec6f30692 0x1f420382bf0f46 0x9c435e86e50df2 0x13bc27584ed09b2))) (q (q (w 0x2e00580a70996 0x101c15f8a5914a1 0x1964358407d84e2 0x13ac380868d0d8a) (w 0x13ac38a409189de 0x2c2978093814e 0x1c0411a86e68017 0x28a204ac6bf0d0e)) (q (w 0x70c18e82bb0086 0x1b22021c271038e 0x14b436340b184ca 0x99436280b380be) (w 0x2c05384ef09d6 0x1934393824c81f3 0x1e1c05384d90a76 0x9c429d86570be6))))) (q (q (q (q (w 0x3e405384cb09b2 0x3e605384eb0e2a 0x14042fa82410a31 0xf5406e84bd0bee) (w 0x27e445181b1002e 0x173430186450f82 0x14ec32b86550ca6 0x1b9c04a8265065e)) (q (w 0x3e435f86870e02 0x13b426c84ab0982 0x10241a484ef09d6 0x29c265807d0016) (w 0x10dc1d78398802f 0x5aa04ac1fd066e 0x105c25e846b0086 0x190421f83410156))) (q (q (w 0x4c44cc864f0576 0x1cec29580950012 0x5c1b4836307fa 0x9c425584cb0016) (w 0x5e3f9800b814e 0xa542ac83af12e1 0x10e0fe81c7066e 0x135c15d83cd0439)) (q (w 0x25609c81eb085e 0x22021c0f50085 0x14ac04a8043002e 0x2c13884ab07fa) (w 0x70c1828294802f 0xb6c0f382528087 0x25600582710436 0x10fc04a80430a9d)))) (q (q (q (w 0x38c13889990c9e 0x512055c4ab08b6 0x1eaa06ec5f30b5a 0x1b1435887b31086) (w 0x37432b853b0e02 0xc6018868681bb 0x86a06ec0dd0545 0x1dec41182dd0c0e)) (q (w 0x116c071800b04e2 0x1e4c1cc40f98956 0x6020b2c549028b 0x86c28a816511ae) (w 0x2ac00582b109ae 0xa1c255845b05ba 0x237c04c416581f2 0x59410a82290466))) (q (q (w 0x135c0c8800500f6 0x2c25580f90562 0x47409680dd000e 0x13bc00b80ab01f6) (w 0x29c26c84ed09d6 0x2ae2e08294800b 0x29c2008271000a 0xba4055400581c6)) (q (w 0x29c2008271000a 0x235c209400581c6 0x37625582710a56 0x29c06e82dd0155) (w 0x2ae25582710a56 0x1df41cc8469082d 0x10c16d821b0a2a 0x2c05585490a96))))))) (q (q (q (q (q (q (w 0x10e25582710a56 0xc344b8846b0831 0x1df414384bd028a 0x414a40ab87fe) (w 0x86c43485150156 0x2c13884ab05b6 0x1aca021c0430812 0x2ae355805f0a5a)) (q (w 0x6c406ec9790979 0xbdc37740f98682 0x1b9c026805f0626 0x34c19581fb03ea) (w 0x1afa026c2650f66 0x17cc2e6804d0166 0x3e4018853b0cae 0x13b426c84ab0982))) (q (q (w 0x2ac00b80a709de 0xbf41c44031802e 0x6c414a879305d2 0x1b1404886b1020e) (w 0x12ac01887010d1a 0x29c27784eb04e2 0xc602180170016 0x71c1a084ab01b9)) (q (w 0x1413881330012 0x2460e1850a809b 0x2c0f5851709ad 0x24402182190726) (w 0x132055c4ab0682 0x242038031063a 0xd0404880050156 0x86428b40318956)))) (q (q (q (w 0x1c544d08690809b 0x135c026809501f6 0x3d4076800903d6 0x13ac26c8031016e) (w 0xe4c002800b014e 0xc625583410122 0x1c1436480150de1 0x14ec32b85cd0b5a)) (q (w 0x136413f84c10e2a 0x13b4275801709de 0x29c27582a3014e 0x49c4304017802e) (w 0x9c400b82bf009b 0x142417f8042802f 0x71c19b82d3052a 0x5c00480f5080e))) (q (q (w 0x13ac13884ab0062 0x22002c005014e 0x9c420382bf009a 0xc60028852802f) (w 0x2682021c0db002d 0x3bc004404d81f6 0x10c432409181be 0x10e20382bf0f46)) (q (w 0x289a018c0310125 0x86a04ac1e70562 0x5a425e85090eca 0xa3c0488025055e) (w 0x135c28a87d5052a 0x240e381e1012a 0x12ac05a8139026e 0x256018800b04e2))))) (q (q (q (q (w 0x2ae34280bd0d0d 0x99406983070c71 0x2f406386e70d3e 0x5437940b3816e) (w 0x13405980158dca 0x17342d6827104fe 0x136055853b0cae 0x2ce35e80bd0d7d)) (q (w 0x5c04a804d809a 0x13bc27684d90982 0x24c0188005014e 0x4c408e804c802f) (w 0x13b426c84c1002e 0xc400280a709de 0x130400a40178126 0x16b413f80ab0a5e))) (q (q (w 0x2cc29d86570b9a 0x24c02187f3002b 0x13b4277800b000a 0x13601880a709b2) (w 0x240f5829109ad 0x10c00a80b503c2 0x2c0028093002e 0x29c26c84ed09de)) (q (w 0x13425582710062 0x54243842c812b 0x1404980170086 0x136427684ef0016) (w 0x31e04a8031014e 0x11c40e380910529 0x7ac3ea8a0b0012 0x221401684d703ce)))) (q (q (q (w 0x2541c980c70aea 0x5c0218015016a 0x13bc00580050126 0x29c26c84ed09d6) (w 0x13425582710062 0x2e22f8398800b 0x206a00ac4eb0309 0x15bc40a40178ade)) (q (w 0x10e07a839c8063 0x20d2026c4030c25 0xd8c050409188b2 0x1de27080768127) (w 0x12ea04ac3c502c1 0x1d62050c4ed067e 0x1b92053c4ab09da 0x3b404b40c78a66))) (q (q (w 0x15bc37780c7059a 0x1b2c16685430d96 0x31e0d485ce812f 0x15e2069c96f0da9) (w 0x15c46240dd890a 0xffc22a891481bf 0x3e64ee888081df 0x9c407480db14a1)) (q (w 0x3a600d800881b7 0x2682093c5f304b5 0x2452061c0c301fe 0xb4442541339356) (w 0x1f6c2dc8102828b 0x7e44fc81cb0362 0x58602e87cb0fae 0x59617c844f0c41)))))) (q (q (q (q (q (w 0x190a0b4c573127d 0x243c287897702c2 0x586273826507c2 0xfa0b5c1091499) (w 0x3fc43f403f8796 0x9c415f898a82db 0x35e02b80d682ff 0x116022803b070d)) (q (w 0xae20c2c52f0df9 0x1b520c8c03b0072 0x6ae42582cb0a6a 0xf8413282e50659) (w 0x1b9c0b086be8373 0x5a624981688387 0x9120f0c50d0b01 0xcfc050801b1266))) (q (q (w 0x12ac0b484eb0542 0x912050c0050daa 0x23b400286d50542 0xb3c0b480a10012) (w 0xb2050c4ab09d6 0x134c12781e78562 0x13ac255884b0276 0x1914058851a83d7)) (q (w 0x1bc41f084990c56 0x2d4155898308ea 0x160428085070732 0x7ac1b18825042a) (w 0x13ac255813b0a1e 0x212c00289cb02d2 0x2ac0b086e68163 0x2844e580b10166)))) (q (q (q (w 0x1b8c00281690542 0x28637184eb0d46 0x7da055c9cb0385 0x16f400440b19396) (w 0x16042aa855d08b6 0xff40498517042a 0x144e5853f055a 0x1a1a049c4ab09d6)) (q (w 0x140b482a10156 0x28435180b10126 0x13ac255813b000a 0x2472049c6e302d2) (w 0xab430a8279080a 0x1b52050c4eb0956 0x2c600280ab8e06 0x19c2056c56f0159))) (q (q (w 0x139c04c80b38fd6 0x1bd437487e3019a 0x95405686c10d12 0x162c10d8a6f1052) (w 0x141c1cc85490806 0x7c36a86a30956 0x72400d893302c6 0x40c00289090462)) (q (w 0x2c41b1834909d6 0x93c0f3884a8037 0x12ac00d84d3099e 0x8540f0401b89d6) (w 0xd8c1cc80b5104a 0x212c15582b10fb6 0x5e400284eb0956 0x12ac3fb83431096))))) (q (q (q (q (w 0x15ca00fc01b09d6 0xe62058c0b501fa 0x23405940b58686 0x1ba424880cd09ce) (w 0x15bc36086890dea 0x29c42c082170a9e 0x236420283ab0a56 0x241a3807b0662)) (q (w 0x2c43be8021016a 0xab449f884b0552 0x6c00286d50d46 0xd24268861f003e) (w 0x12ac27584cf06c6 0x85441288848043 0x12ac25c85810142 0x209203dc00509d6))) (q (q (w 0x15bc0f0824f042a 0xb403d83ab0e16 0x6c00f8021127e 0x24c00284eb0956) (w 0x15bc055401b8dc6 0x15ca00fc93f000a 0x7c37f80218542 0x1427586a3127e)) (q (w 0x272c37180930036 0x16b43ff401b8dc6 0xb613f82d0803f 0x59a03dc0bd0b8d) (w 0x11b43bf408d81ce 0x62c26d858e8127 0x28602e81d301f6 0xff405040b187c2)))) (q (q (q (w 0x47403680088143 0x69c0bb815b120a 0xf840b2406d81ce 0x1ec38240b384ca) (w 0x2d652b867680f7 0x632066ca810b8d 0x584385411d8a6e 0x1b220b0c6f10277)) (q (w 0x14dc36a87470276 0x47434880cd0de2 0x80c0ee875c819b 0x5440f85b5014e) (w 0x1ec06684f106ba 0x2aa053c01b0532 0x19400440cd8542 0x43aa407180e2))) (q (q (w 0x58408ec0a70dfa 0x29c13f82130277 0xa6409f814482c3 0x6e20a2c01b03e2) (w 0x5425c850f0a02 0x1a440a984ab09d6 0x40b086d5028a 0x47437880a70dfa)) (q (w 0x287452441458e16 0x3fc2c2824305d6 0x16b42ef8141043e 0x18c4029804f0be6) (w 0x81423a84991196 0x1c5c01783e10e0a 0x133436a86910356 0x51436484f30bfa)))))))) (q (q (q (q (q (q (q (w 0x1bf400d80b7081e 0x1c2c08e86f1014e 0x17f4010853e805f 0x1334017877f0e0a) (w 0x8605386fd09e6 0x1b2200ec01d0b49 0x21c33b40218042 0x14541e785ff04de)) (q (w 0x1df400e838d0a02 0x1ef425c83411066 0xffc05584eb002a 0x33420985250802) (w 0x1dfc382832f0002 0x1bc405386fd005e 0x7601081f1023a 0x13e16689a70825))) (q (q (w 0x74027813b0d21 0x437e802f0042 0xba40f9401d814e 0x1a4414a805d021a) (w 0x104c02787050a52 0x1bc4000801b0efe 0x17f43648265023a 0xde2010c0a70dfa)) (q (w 0x16a40e586010b7e 0x139c00d84c50f5a 0x474378805d04ca 0x1343be402f8d92) (w 0x240178705010a 0x2dc20780250426 0x9fc2fe81810042 0x29c37e801d065e)))) (q (q (q (w 0x96241877c8043 0x212c4dc824905a1 0x6c14c81f109d6 0x1c0a00dc021003a) (w 0x6c36484f31372 0x6e01086d5003a 0x1c5c2b982f90f51 0x1bf43648553003b)) (q (w 0x8638b8443014e 0x1a4400e80990169 0xf3c01084cd03fe 0x237c41285170fb6) (w 0xec428682150456 0x212c25c85010aba 0x425584eb002a 0x29c37e811d0de2))) (q (q (w 0x5649f801b0752 0x1ea200ec79b0d21 0x1a4436a8573018a 0x157401084cd0bfa) (w 0x12ac27584b90a02 0x6c05386fd0002 0x40a00ac93f002a 0x5605380150002)) (q (w 0x55200dc2f902f9 0x9a419c40219432 0x45c1a78424805f 0x3840788008809f) (w 0x23e401040858126 0x2e2010c1a100c2 0x43446e408787c2 0xe8c03283fa8133))))) (q (q (q (q (w 0x1f22053c3850716 0x1c7c52a40ab84ca 0xb2c36a40b59346 0x101409784288173) (w 0x3862b78946819b 0x2a2078c1cf0231 0x1d43308a4f0006 0x259419d84f7002a)) (q (w 0x2a623689268007 0x244a081c77d0821 0x47641b81198efa 0x1b52097c33b0359) (w 0x3cc36a413b8b3e 0x39607286d481e7 0x1f320a2c8310da9 0x9d436a415387c2))) (q (q (w 0x58e16388f282c3 0x1b520b3c0c5043d 0xb0436a41698526 0x3b607686d482f3) (w 0x1b520bec2950da9 0x38c36a4181852e 0x62e14486d481c7 0x1b5207ac0f50da9)) (q (w 0xaf436a418d8516 0x6ae15f86d4834f 0x1b520d6c2710da9 0x9fc0e441b9838e) (w 0x71e18386d48387 0x1b520e4c7490da9 0x162436a41d3905a 0x78642b86d483bb)))) (q (q (q (w 0x1b520f3c85d0da9 0x219436a41eb8faa 0x7d643586d483e7 0x1b520fbc8670da9) (w 0x216c36a41fb90b2 0x7fe44386d483fb 0x1b52101c7450da9 0x257c36a421390e6)) (q (w 0x86640686d4842f 0x1b5210ec8cf0da9 0x25fc36a42218fb2 0x8be4ca86d48453) (w 0x1b52119c73d0da9 0x275436a42418e76 0x93620386d4848b 0x1b52127ca0f0da9))) (q (q (w 0x276c36a42118422 0x94e42686d484a3 0xc2a12aca670da9 0xcdc36a425784fe) (w 0x99e21e86d484b7 0x1b52134c3df0da9 0x9fc3f240438086 0x9c632e86d484df)) (q (w 0x1b52047c08f0da9 0x9fc12341cd839a 0x3de13f80f6848f 0x1b5203ec07d0da9) (w 0x1436a41e983d2 0x6660cc86d4800b 0x1b5213ac9a70da9 0x5fc36a40db81b6)))))) (q (q (q (q (q (w 0xa1641c86d482ff 0x4ba010c0210da9 0x8040f7412f84fe 0x1060ac82b70082) (w 0x22c213fc2650539 0x14943d742878ece 0xe3c01e8241039a 0x242a0e6c08f070a)) (q (w 0x3ac2cb42898072 0xa2e29880ca81d7 0x1c5a015c02b1301 0xbc445e428f817a) (w 0x9940e782a68523 0xa562b1850c8527 0x71425e82370051 0x71627b86508053))) (q (q (w 0x259403a833b071e 0x96c14a817c846f 0x243401482370372 0xe4c1ad87b10012) (w 0x1d41c385250a52 0x3c2014c33b12ca 0x1b7c36286a10702 0x12f40d8852d0e1a)) (q (w 0x11ac23483af0e2e 0x1a54292807d042e 0x1141ff839909ee 0x13b41fe802906de) (w 0x1d419d8387071e 0x425e404592ca 0xe6419d8409075e 0x1f629283ff0052)))) (q (q (q (w 0x1f412385070515 0x13dc0148399008a 0x149419d8695071e 0xa64b2807507fe) (w 0x32a022c3a308e5 0xfa4022812f09ee 0x1432022c3ff0052 0xedc3a981bb074a)) (q (w 0x1f601485250676 0x11407380030195 0x116298807d07fa 0x1d4c1c583a505cd) (w 0xffc292833b09f6 0x1f6014896500ea 0x14941c587dd05cd 0x1d419d8045038a))) (q (q (w 0xa64b283ff0052 0x3b400180470e29 0xe1fe807d0052 0x117c1f488910731) (w 0x1a448a833b01de 0xc0a489650012 0x1161f588908053 0xcec001853103c1)) (q (w 0x1d649280ca808f 0x1d203ec2490195 0x20dc03e881f0aee 0xcec01481e1077e) (w 0xa60018915008e 0x1c5203ac8370195 0x1a4014838b09ee 0x5244b28009008e))))) (q (q (q (q (w 0x1d2014c33b0006 0xe3c1c384f706b6 0x2403480470052 0x52419d81e112ca) (w 0x1b6a001c003122a 0x22014c6a70132 0x194022404781c6 0x255410e8046808b)) (q (w 0x17c4318869a808f 0x1782032c5ab0b5a 0x4c14140698be2 0x4e2d8878f02e2) (w 0x1d618b81150521 0xe5c3f7804d06d9 0x13dc2ab404d802a 0x26611d819280fb))) (q (q (w 0x1c1208ac2510d91 0x197a097c6fd017a 0x11c2028c0c900a2 0x16a20a4c393072e) (w 0x1eb40a384c314be 0x99426f805d104e 0x24096813c82e3 0x1b22096c213028a)) (q (w 0x4ac122413d8d86 0x64e4a786c882fb 0x3a648280e902b5 0x172a033c0670d91) (w 0x47c48141c5839e 0xc36b411f802a 0x83e10786c883c3 0x36a109c48f06c9)))) (q (q (q (w 0xb1c03640db8356 0x85e179826880db 0xba009c0cf0025 0x6d41cf402f87ce) (w 0x8de3cd8546843b 0x1b2211dc26d0d91 0x13f4364424589f2 0x92627786c8848f)) (q (w 0x1b22128c4fb0d91 0x9ac364425b858a 0x81e10386c884d3 0x1b22039c0730d91) (w 0x18c364406f80de 0x1ae03586c880c7 0x1b22135c2c30d91 0x80436441a7834e))) (q (q (w 0x76e0ed86c88403 0x1b220ddc1bb0d91 0x77c36441c18382 0x2e605c86c883bf) (w 0x1b22105c20b0d91 0x83436442098412 0x7be0f881ee841b 0xb20e1c1f10385)) (q (w 0x8c40e1402d83e2 0x15120e1c4b70976 0x2e42a241f18f36 0x8044c280088463) (w 0x806135807300ce 0x185c3eb87fb0379 0x1f2c03b805d069a 0x27c01b809a80ef))))))) (q (q (q (q (q (q (w 0x279c50b8158806f 0x242c49b81e28137 0x9140f841bd87fa 0x17413287b683c7) (w 0x2e40c941f189ba 0x876188821c8327 0x73c18b87fd0549 0x85c294827084db)) (q (w 0x4ac0de421785d2 0x10040b18008837b 0x87407841638a52 0x172414f89c111ca) (w 0x73c2eb85db0c6a 0x9c6480890a843b 0x92425581c10f79 0x9261af82888383))) (q (q (w 0x79a118c2470461 0x27ac04d41e7868a 0x5fc0b185c08137 0x7220bfc28501da) (w 0x246400441c98ac2 0x91c2a2428994a2 0xa4645b80468517 0x70a145c25b0515)) (q (w 0xff413841c38a4a 0xe401e890a84e3 0xad412581ee8073 0xf613c813103a2) (w 0x882098c24d02fd 0x18c46d417f827a 0xacc116820a83a3 0xcec0e184108443)))) (q (q (q (w 0x37451c41c389ee 0x14240dd84b881bb 0x19c03980088377 0x9ac100815880cf) (w 0x77c09c819880e7 0xc3c30e4139834e 0xccc007874084d7 0x1fe222807f05be)) (q (w 0xe620b6c21f02d9 0xdc04e80830116 0x8e41d283f6806f 0x20e040809f0146) (w 0x22e0ad811b00cd 0xdf204ec1fb1361 0xf843f881710816 0x23940b68140813f))) (q (q (w 0x18c03780088147 0x1be0e0800880c7 0x1bf2061c0c306a5 0x4dc33d411b944a) (w 0x742a241418256 0xe6200ec6f1048e 0x28a0b6c8cd11a2 0x16b42ef832b0622)) (q (w 0x14c37185f30bca 0x232c12d82590c62 0xf842a2820d0932 0x1c440008691048a) (w 0x81423a80150de2 0xff434c877f016e 0x168447040a38072 0x410686b504b2))))) (q (q (q (q (w 0x91c3c8801d0dc6 0x1a6405183710516 0x126201cc03907fa 0x242a051c3e102a6) (w 0x12641a48631003e 0x21200fc3e10146 0x1c5413e895b0072 0x1bc201cc4430a6e)) (q (w 0xe408d40859302 0x3dc4c082708147 0x1dfc48f81e304de 0x1c5400a80a307fa) (w 0x32c01cc4430072 0x32e12388168147 0x137400f81e30d1d 0x32c29a86ef0e1e))) (q (q (w 0x1dfc23a832f016e 0x124c22182051226 0x28c29a85d9002a 0x9dc15a401f8072) (w 0x1a4201cc31d0436 0xa0431840a3829e 0x25dc28885048197 0x1e3c32282fb0a3e)) (q (w 0xf843d985eb0bde 0x3de27082f104ca 0x1c540a7c0150e21 0x2dc3bf86fc82a7) (w 0x5c404241c18886 0x5bc37e877f0146 0xcec37840858886 0x1134223891301ee)))) (q (q (q (w 0x21422186a50236 0x54c29a801f0382 0x9144dc401f8a6e 0x240118082810b) (w 0x60c0e8815f00c6 0xc2410a819d01aa 0xf2011c0810476 0xe2003c015000e)) (q (w 0xd2c15c81bb03b6 0x52c05681188073 0x9201ec8eb0ade 0x814012c913090e) (w 0x110c29b870b0dfa 0x1f1c12b401f803e 0xff409a806e80c7 0xb5c05280c680df))) (q (q (w 0xcb40d18147047a 0x314193816702e6 0x20dc081408185e2 0x20e1fe8937017e) (w 0x19a00cc0190011 0x2960ac815501b2 0x2062ef85b30101 0x1fc40b882650195)) (q (w 0x21e429b805d0dee 0x91429f40ad802a 0x20dc4888802817f 0x1f2c48589370692) (w 0x1fc40d1862901f6 0x1bf2063c3fd07c2 0x31a049c6a50126 0x31e00f86fd09ba)))))) (q (q (q (q (q (w 0x31c05b80c50125 0x24e29b8715029e 0x1c540498573017d 0x2b2049c6910926) (w 0x5443c83e10142 0x1c5400f80930d22 0x940f6401f8de2 0x1c2c43a89f308c2)) (q (w 0x2c012409387fa 0x24c381400b890e 0x1c5200fc27d003e 0x1c0a012c01f03c6) (w 0xa4c35a81250106 0x12bc2b540a1829e 0x20dc291806309ea 0x20844ac8083023a))) (q (q (w 0x6f448589370ae6 0xb1c24586a313ee 0xff405086e30256 0xf2031c27d002a) (w 0x18c13e870308c2 0x7e38a801f004a 0x6fc46683c10449 0xcec4c0859d106e)) (q (w 0x9f4012c3fd1126 0x96012869c807b 0x249427b803d0ae5 0xf638a801f0926) (w 0x13dc492856f0049 0x1c5400f803d0e06 0x27741fc8880803f 0x62402981a91402)))) (q (q (q (w 0x314229844d0202 0xcb2012c34d07c2 0x3ec146403d8b2a 0xd3427087ce80a7) (w 0x5d2031c05b07c6 0xa0c0db815d088e 0x173c06780130b76 0xc5418882610b0a)) (q (w 0xcb44f8804f0b5e 0x16cc3938243064e 0x189c31285f30bbe 0xbc41f084990c62) (w 0x6cc0788a228027 0x226c2e885050c7a 0x1f5c322875b032a 0x17c40b2803d0c6a))) (q (q (w 0x139c2f485ed0bde 0xbc41f087b304ca 0x13841a681c4809f 0x1ad408384388107) (w 0x17cc2d680808143 0x1374012849b0c62 0x1a4438886f107c2 0x7c38280150d4a)) (q (w 0x78a012c70b0e2a 0x13e23b847b009e 0x1ad40d08677005e 0x7c382870b00ea) (w 0xbe38a82f10de2 0x17c4221875b14a9 0x8b4194822b1106 0xae4104830f063a))))) (q (q (q (q (w 0x55c3d881df056e 0x1eca040c1230402 0x20402d880912ea 0x1c441a681af0cee) (w 0x1a8c16382f10de2 0x2f4000802f0dc6 0x54382870b0d4a 0x1c54012801f025e)) (q (w 0x68420686b4805f 0x1c4437883e1005e 0x1c1438a80150e16 0xbe381801f004a) (w 0x4a040c9c50141 0xbc403a804f05de 0x17cc3d980728027 0xdec4e286050246))) (q (q (w 0x1a8c04d80490f9e 0xbc400986e3058e 0x4bc1a683e109ba 0x1c5400a86a50e22) (w 0x1c0c378801f0e0a 0x4e01780250e16 0x97a012c01f0e09 0x1a42017c6e300ca)) (q (w 0x1bf4017804f8006 0xbe147847708f6 0x1b8a028c1b500a1 0x13c37e40658c1a) (w 0xbc032828f0026 0x1a02017c013004a 0xc347404f83c2 0x1ce145871480cb)))) (q (q (q (w 0x404500857f01f1 0x17c43ad82d50216 0x31413287b30d72 0x14603982f100a2) (w 0x1c54028898d0d21 0x4e0128013005e 0x4a017c247046d 0x4e38586a50a6a)) (q (w 0x129c254896101b9 0x19ac1e881a508c2 0x114c52b810d0052 0x15bc00f80c505e2) (w 0x1c5c0a986f10e2a 0x9629a8013004a 0x1bc2014c25b11d5 0xbc438b80290182))) (q (q (w 0x9429a8715018a 0x140401e40258026 0x25841cc843b0aca 0x12a425389bd07a6) (w 0x23ac00b802d029a 0x9942b782f108c2 0x1c5c0428879025e 0x14d400f8715002a)) (q (w 0x26dc34840298026 0xa429a87150e2e 0x1c5a012c0250026 0x9438a801302a2) (w 0xe62009c6a50a6a 0xe9a012c59d008a 0xdc044830f012a 0x199405b81d90e52))))))))) (q (q (q (q (q (q (q (w 0x11b4011819d040e 0x9a418087848047 0x824011820c8053 0x1102011c46d0052) (w 0x11b413480d5016e 0x14f41064029821a 0x19dc01180290412 0x4024805906ee)) (q (w 0x163c35a81cb08ea 0x43404385910872 0x53c26e834d051e 0x1c54009801f0e0a) (w 0x8e37886e307c2 0x76c0ef81d901a9 0x12402c820f0cee 0x17cc135402988da))) (q (q (w 0x42c30285850072 0xdec06480bb01f6 0x91401481890b1e 0x96c14780810002) (w 0x53c26e834d0046 0x1c54009801f0e0a 0x1c5c38586f107c2 0xa3c00081328047)) (q (w 0x7c382846d048e 0x4c01187170e2a 0x66c033815a8047 0x28c35a879b001a) (w 0x11f4236816f0d22 0xf84139400d88ea 0x53c00e800d0053 0x1c2c38a80130e0a)))) (q (q (q (w 0x292006c01f0046 0xba00ec19b0116 0x1bba016c68f0ae6 0x1acc23e802d0052) (w 0x1a3c11380e7003a 0x53c011870b001a 0x7c38a87050026 0x1bc405481c2801b)) (q (w 0x53c03c801d88da 0x1c5400f87050026 0x8e3858717001a 0x58a014c19b10ed) (w 0x28c371895901d6 0x11b40b787150d22 0xbe1a6894d005b 0x1c54006801d0025))) (q (q (w 0x284450e8636803b 0x87402a80d10b0a 0x99408b80830222 0xde1f0834d09be) (w 0x54c00e802f005a 0x1c14147801302de 0x7c011870b001a 0xcc01486b2803b)) (q (w 0xd34073894d0dc2 0x18a014c0150e1e 0x5dc33a819b1426 0x3ec01b86e100da) (w 0x1c3c147816f0052 0xa634780e7002a 0x7401480650ddd 0x4c00680230e16))))) (q (q (q (q (w 0x3600f87150e0a 0x1c14147812f0df5 0x36006801f003b 0x2440bd89bd1039) (w 0x26e42b784670062 0x4c0068717002e 0x3600f801d0e2a 0x23c2009c1050e21)) (q (w 0x14d4006401d867e 0x9c18d400d8a62 0x7e1f0823f09d2 0x8d407d83491215) (w 0x211405b832f0286 0x1ba011c05d137e 0xc8a013c489138e 0xadc15a854b03ca))) (q (q (w 0x1aa2014c8830ad6 0x18fc491402d8006 0x20dc0948936805f 0x1c5c1fe822903ce) (w 0x17c3824033801a 0xcc01cc717006f 0x11600681308067 0x413a81c90301)) (q (w 0x102438a827b01a6 0x1c5c019800d01da 0xd7c035838a8003 0x3419d804704a2) (w 0x14600086908067 0x69c09c824102fd 0x16601986f080ab 0x9742e985f90241)))) (q (q (q (w 0xb5430483bd0776 0x15d421982330d4a 0x124c01a83e10636 0x195c2f985390812) (w 0x191432a875b0c06 0xd6006853b0ca6 0xfc09081a50131 0x1d5c21680c30cee)) (q (w 0x2dc44f86a502d6 0x27cc09d80270912 0x1ad401a870b137e 0x17cc14c803311c2) (w 0x14ec32b85ad0bca 0x14402c871709c6 0x3402a4027801a 0x1c5c01b80270dc6))) (q (q (w 0x84c4d18666804f 0x11c05b8837004a 0x25544ab89810676 0x16b447086f1001a) (w 0x139429d86570bca 0x9406b86708067 0x255c19d8047016e 0xae006802b12aa)) (q (w 0x9c38b803300a1 0x1a0c148804e8067 0x19aa01ac00d07fa 0x22dc012802b016a) (w 0x11c27280b70886 0x25544ab89810676 0xd4378800d07fa 0x9c38b80010066)))))) (q (q (q (q (q (w 0x1441fe801e804b 0x1c2a00fc027004a 0x195c2d6801f0046 0x9427480510a76) (w 0x7e01c80270e2e 0xe2a011c00d0325 0x11c1af84f70492 0xa22012c00d0676)) (q (w 0x3d40ea4027800e 0x7e00f87148057 0x1e6446240338046 0x1740e788c70ff2) (w 0xd61f084e704ca 0xff405880250de1 0x24c00a802510f2 0xcc38b8051003e))) (q (q (w 0x72c024820e8067 0xc201bc5910b1e 0x3400b88eb0316 0xc60068230802f) (w 0x4b40f5824b0441 0x4f40d6811502fe 0xe600682450172 0x37a018c0310de1)) (q (w 0x1e24431867709be 0xcec27b81cd0b3a 0x4340e786f1001a 0xa1437140318062) (w 0xfe378800d09ee 0x5401f80310e21 0x13741f080368063 0x21ec09e80b9048a)))) (q (q (q (w 0xde006834d021a 0x91402180390dc5 0x99a01cc00d0172 0x202c0bc86050b5a) (w 0x3402e86e30d6a 0x401b80390e46 0x1c5c0288031069a 0x1c2c00f80330e0a)) (q (w 0x1c4400f8717002e 0x14b4000c01f002a 0x98c04140178e2a 0x179a00fc3e300b6) (w 0x994273899f00b6 0x58407181688063 0xae006802a8067 0x2a019c00d0065))) (q (q (w 0x7c201bc84901fa 0x8b40c84039862e 0x77c0d3820b041e 0x15cc069403f801a) (w 0x42a8800d0d22 0xc5c13f4043802e 0x334340868b0cf6 0x3ec4a28009023e)) (q (w 0x10c02680370016 0x1c1401580250046 0xd201bc017002a 0xd6378870b07fa) (w 0x21e437580b10e0d 0x1b5c05886dc8087 0x21e41fe8043006a 0xe435a4035802a))))) (q (q (q (q (w 0x33437886e30e22 0x13400589450012 0x94011802b006a 0x5a005c017002a) (w 0x14042db40238046 0x2c3824025897e 0x3bc1f4400b806e 0x5c19d84f7039a)) (q (w 0x9433c402b801a 0x1044079818d0886 0x7341f885250f5e 0xc19d84f7103e) (w 0x3400b80010aa2 0x88c02589ce8007 0x270407881f9001e 0x17a42f686350fae))) (q (q (w 0x19b4415862d007a 0x85c136802d0042 0x3b413d82650a8a 0x21e40e784090d06) (w 0x1fe2007c00d002a 0x73c13d808703ae 0x1a44006801f069a 0x4007816f01e6)) (q (w 0x2c00b80230006 0x1243fc401f801a 0x73c076827b02ae 0x19e2012c00d069a) (w 0x3ec00f80250166 0x4001800f0e96 0xe01180170016 0x3e00680970d21)))) (q (q (q (w 0x9b433b80210d69 0x23435282f90062 0x5c00080ed04f6 0x3c348800d039e) (w 0x5c001870b0056 0x5438880230016 0xd240534003802e 0x1f140798009015e)) (q (w 0x137c3d782030822 0xac04783f10a4a 0x154419d84f7039a 0x4c00680170002) (w 0x2c0018017002a 0x5c00a87110046 0x207c00b40038dc6 0xcc01f80088017))) (q (q (w 0x6b40f4813d022a 0x914006801702f2 0x6b4013400f802e 0x14a009c00d02f2) (w 0x8bc07981f30362 0x1c1200fc00d02f2 0x6b40f4800f0026 0x3400b800302f2)) (q (w 0x41c00d86a48027 0x1dc2f680aa8037 0x8613286af0d26 0x1f0419581cb10dd) (w 0x16a42d585c90be2 0x7c00d802104ce 0x1024378869100ba 0x4c132801510f2))))))) (q (q (q (q (q (q (w 0x1140bc800b035a 0xc0078001002e 0x234c4d94001801a 0x612001c05b04c6) (w 0x1bf2005c7150002 0x2740c0400f8002 0x1d42009c00d0002 0x7f4197844b016e)) (q (w 0x71c25c84bf0cf2 0x1a0c1f080130abe 0x2e412281e3017e 0x4e0068717027a) (w 0x5e072819b01d1 0x6e006807d0d21 0x1f2c3ad807f0935 0x17b42f88113021e))) (q (q (w 0x248c017827f0a22 0xf84132831709fe 0x5c129401f839e 0x18400c4017801a) (w 0x46c00186770342 0x7c35a8125002e 0x47c3af8711039e 0x21e4348827b0aae)) (q (w 0xa3c382801b0026 0x2c00a80010e2e 0x3c299800d001e 0x19241de40038dc6) (w 0x67c46385cd0902 0x5b2009c26500ae 0x4a00bc31900e2 0x7fc00b867707ce)))) (q (q (q (w 0x73c38b86b508ba 0x3420d829309be 0x111440f80b909ee 0x46c006800f0892) (w 0x1c740cf40138002 0x7fc00b401994aa 0x49a00bc00d08ba 0x952008c6310022)) (q (w 0x33421480090a4a 0x4424b84750ec6 0x178c07d80ff0212 0x19dc00b8a310d4a) (w 0x3409f87170d6a 0x3c27b80130032 0x2e414984df039e 0x3c299800d103e))) (q (q (w 0x3a008c0150e22 0xc008801380f6 0x64c00540118016 0x18c404f4017801a) (w 0x7c402e829b0c0a 0x21e437e86f104ca 0x440058015002e 0x2c0a780010006)) (q (w 0x340d640038dc6 0x6600681b88023 0x51200dc00d03a5 0x340ee401f801a) (w 0x8e00681ea8043 0x7da012c00d03e9 0x3410c4027801a 0xb600680d28057))))) (q (q (q (q (w 0x93a017c00d0499 0x341084031801a 0xd600681f28067 0x662002c00d0009) (w 0x3406d4037801a 0xf600682848073 0x5e201fc00d0355 0x340be4043801a)) (q (w 0x73c1438942801b 0xe001870a808b 0x1a44016856f0b8d 0x2c00180010dfa) (w 0x540228710808f 0x1bf407085c6808b 0x11435a84890002 0xc00b800b008e))) (q (q (w 0x65c00c801c8093 0x257427b87170012 0x33400086fd02a2 0x11c02286b50912) (w 0x1a9400180170016 0x1eb437840038092 0x9940248a310006 0x437e8711039e)) (q (w 0x4fc0058017002a 0xe3718013008e 0x4401387f70069 0x29444ce40158006) (w 0xc008802f007e 0x21c4015831c8033 0x7600180010cf6 0xc740f7802b10e1)))) (q (q (q (w 0x8400f8037004a 0x5c0028001026e 0x102010c0030086 0x1e8c0068019093a) (w 0xc0028011005e 0x1c2c22580308023 0x14040a480288033 0x204c004802306e6)) (q (w 0x1e8c019800d0072 0x1a4400c83e1005e 0xa6400086f10e16 0x541328007001e) (w 0x207c002801710f2 0x600580030086 0x2600785c7030e 0x1438881710de1))) (q (q (w 0x10c00a80b7103e 0x1c2c00b80030016 0x63c00040098012 0xb40ac899b0ae6) (w 0x940f7801d0076 0x540a0801f006e 0x2c0218005002e 0x1aa2000c0090006)) (q (w 0x8435686af02e2 0x140048001027e 0x5405b881f002e 0x6001800b0086) (w 0x6c42d580690035 0x1bc402e88a7028e 0x1443c82650d22 0x4400a80b7103e)))))) (w 0x1c0008543007a 0x2c0018043002e 0x26 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h56 h58 h63 h64 h108 h114 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2608539 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1025,(R u121 Z2100 121),Z3656⟩,⟨Z287,Z1305,(R Z2408 u63 63),Z3924⟩,⟨Z516,Z1536,Z2753,Z4130⟩,⟨Z720,Z1847,Z3322,Z720⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1081 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3752⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2477,Z3958⟩,⟨Z543,(R (R Z1601 u96 96) u127 127),(R u121 Z2940 121),Z543⟩,⟨Z808,(R u101 Z1932 101),Z3428,Z808⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),Z2325,Z3825⟩,⟨Z466,Z1424,Z2594,Z4025⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u114 Z1755 114),(R (R Z3100 u122 122) u123 123),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u114 Z925 114),(R u101 Z1986 101),Z3505,(R u114 Z925 114)⟩⟩,⟨⟨Z172,(R u56 (R u32 Z1197 32) 56),Z2367,Z3881⟩,⟨Z492,(R u85 Z1488 85),Z2657,Z4063⟩,⟨Z647,Z1801,Z3200,Z647⟩,⟨Z971,(R u56 Z2028 56),Z3572,Z971⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1036,Z2117,Z3663⟩,⟨Z331,Z1326,Z2415,Z3931⟩,⟨Z520,Z1546,(R u114 Z2797 114),Z4138⟩,⟨(R Z747 u16 16),Z1867,Z3327,(R Z747 u16 16)⟩⟩,⟨⟨Z87,(R u85 Z1104 85),(R (R Z2219 u108 108) u123 123),Z3760⟩,⟨(R u65 Z437 65),Z1369,(R Z2487 u108 108),Z3969⟩,⟨Z547,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z2944 121),Z547⟩,⟨Z816,(R u101 Z1936 101),Z3436,Z816⟩⟩,⟨⟨Z141,(R u85 Z1159 85),Z2340,Z3832⟩,⟨Z473,Z1434,Z2626,(R (R Z4033 u63 63) u127 127)⟩,⟨Z594,Z1765,(R u121 Z3137 121),Z594⟩,⟨(R Z930 u81 81),(R u101 Z1996 101),Z3512,(R Z930 u81 81)⟩⟩,⟨⟨Z176,(R u56 (R u32 Z1202 32) 56),Z2372,Z3900⟩,⟨Z499,Z1500,Z2667,Z4105⟩,⟨(R Z666 u69 69),Z1811,(R Z3207 u122 122),(R Z666 u69 69)⟩,⟨Z981,Z2042,Z3614,Z981⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1044 21),(R (R Z2164 u108 108) u122 122),Z3670⟩,⟨(R Z352 u69 69),(R Z1337 u122 122),(R Z2432 u127 127),(R (R Z3939 u63 63) u127 127)⟩,⟨Z528,(R u32 Z1554 32),(R u56 Z2812 56),(R (R Z4153 u63 63) u127 127)⟩,⟨Z763,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3335,Z763⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1109 85),Z2276,Z3764⟩,⟨(R u65 Z447 65),Z1375,(R u114 Z2580 114),Z3978⟩,⟨Z554,Z1723,(R u58 (R u57 Z2950 57) 58),Z554⟩,⟨Z883,(R u101 Z1941 101),Z3452,Z883⟩⟩,⟨⟨Z155,(R u85 Z1169 85),Z2348,Z3861⟩,⟨Z477,(R Z1441 u96 96),(R Z2642 u123 123),Z4043⟩,⟨Z612,Z1782,Z3158,Z612⟩,⟨Z946,Z2009,Z3522,Z946⟩⟩,⟨⟨Z180,(R u121 Z1265 121),Z2377,Z3909⟩,⟨Z503,(R u32 Z1512 32),Z2681,(R (R Z4113 u63 63) u127 127)⟩,⟨(R Z692 u16 16),Z1818,(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z692 u16 16)⟩,⟨Z989,Z2050,Z3618,Z989⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1066 85),(R (R Z2169 u108 108) u122 122),Z3721⟩,⟨Z402,Z1341,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3945⟩,⟨Z534,(R u32 Z1561 32),(R (R u56 Z2881 56) u64 64),Z534⟩,⟨Z775,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3351,Z775⟩⟩,⟨⟨(R u65 Z116 65),Z1128,(R u101 Z2313 101),Z3816⟩,⟨Z460,(R Z1392 u123 123),(R (R u114 Z2589 114) u122 122),Z4018⟩,⟨Z558,(R u114 Z1750 114),Z3052,Z558⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1960 37),Z3489,(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨Z159,Z1182,Z2361,Z3866⟩,⟨Z486,(R u85 Z1475 85),Z2647,Z4054⟩,⟨(R Z616 u108 108),Z1797,Z3192,(R Z616 u108 108)⟩,⟨(R Z962 u17 17),Z2022,Z3564,(R Z962 u17 17)⟩⟩,⟨⟨Z187,(R u121 Z1277 121),Z2386,Z3918⟩,⟨Z507,(R u32 Z1516 32),(R u114 Z2688 114),Z4121⟩,⟨Z700,(R Z1842 u44 44),Z3317,Z700⟩,⟨(R Z1014 u28 28),(R Z2060 u120 120),Z3639,(R Z1014 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1029,(R u121 Z2102 121),Z3658⟩,⟨Z288,(R (R Z1309 u25 25) u28 28),Z2409,Z3928⟩,⟨Z517,Z1543,(R u56 Z2769 56),Z4131⟩,⟨Z721,Z1848,Z3323,Z721⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1083 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3756⟩,⟨(R u1 Z411 1),(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z2482 u108 108),Z3959⟩,⟨Z544,(R (R Z1603 u96 96) u127 127),(R u121 Z2941 121),Z544⟩,⟨Z810,(R u101 Z1933 101),Z3432,Z810⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1144 21),Z2329,Z3828⟩,⟨Z470,Z1428,Z2613,Z4027⟩,⟨(R (R Z589 u28 28) u44 44),(R u114 Z1757 114),(R (R (R Z3101 u108 108) u122 122) u123 123),(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z927 114),(R u101 Z1987 101),Z3508,(R u114 Z927 114)⟩⟩,⟨⟨Z173,(R u32 Z1199 32),Z2368,Z3895⟩,⟨Z495,(R u85 Z1490 85),(R u56 Z2664 56),(R (R Z4064 u63 63) u127 127)⟩,⟨Z648,Z1808,Z3204,Z648⟩,⟨Z972,Z2029,Z3578,Z972⟩⟩⟩,⟨⟨⟨Z35,Z1037,Z2135,Z3665⟩,⟨Z333,Z1328,Z2417,Z3933⟩,⟨Z521,(R Z1547 u96 96),(R u114 Z2798 114),(R (R Z4140 u63 63) u127 127)⟩,⟨Z751,(R Z1868 u108 108),Z3328,Z751⟩⟩,⟨⟨Z88,(R u85 Z1106 85),(R (R Z2220 u108 108) u123 123),Z3761⟩,⟨(R u65 Z441 65),Z1370,(R u121 (R u114 Z2516 114) 121),Z3971⟩,⟨Z548,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z548⟩,⟨Z818,(R u101 Z1937 101),Z3437,Z818⟩⟩,⟨⟨Z147,(R u85 Z1166 85),Z2342,Z3854⟩,⟨Z474,Z1435,Z2630,Z4038⟩,⟨Z597,Z1770,(R u121 Z3138 121),Z597⟩,⟨Z936,(R u101 Z1997 101),Z3514,Z936⟩⟩,⟨⟨Z177,Z1214,Z2373,Z3902⟩,⟨Z500,(R u32 Z1501 32),(R u114 Z2675 114),Z4107⟩,⟨(R Z668 u69 69),(R Z1813 u97 97),(R Z3209 u122 122),(R Z668 u69 69)⟩,⟨Z982,Z2044,Z3615,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2166 u108 108) u122 122),Z3708⟩,⟨Z384,(R Z1338 u122 122),Z2435,Z3940⟩,⟨Z529,(R u32 Z1556 32),(R (R Z2832 u53 53) u63 63),Z4165⟩,⟨Z772,(R u101 Z1889 101),Z3337,Z772⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1110 85),(R u37 Z2278 37),Z3784⟩,⟨(R u65 Z450 65),(R Z1389 u123 123),(R u114 Z2583 114),Z3979⟩,⟨Z555,Z1727,(R u58 (R u57 Z2952 57) 58),Z555⟩,⟨Z894,Z1957,Z3458,Z894⟩⟩,⟨⟨Z156,(R u85 Z1170 85),Z2354,Z3862⟩,⟨Z480,(R Z1445 u96 96),(R Z2644 u123 123),Z4048⟩,⟨(R Z613 u108 108),Z1785,(R (R Z3182 u61 61) u64 64),(R Z613 u108 108)⟩,⟨Z954,Z2011,Z3524,Z954⟩⟩,⟨⟨Z181,(R u121 Z1268 121),Z2379,Z3915⟩,⟨Z504,(R u32 Z1513 32),Z2682,Z4114⟩,⟨(R Z694 u16 16),Z1825,(R (R (R Z3314 u96 96) u120 120) u127 127),(R Z694 u16 16)⟩,⟨(R Z1010 u28 28),Z2052,Z3619,(R Z1010 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3722⟩,⟨Z403,Z1358,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3949⟩,⟨Z539,(R Z1579 u63 63),(R (R u56 Z2883 56) u64 64),Z539⟩,⟨Z804,(R u37 Z1906 37),Z3352,Z804⟩⟩,⟨⟨(R u65 Z117 65),Z1129,(R u101 Z2316 101),Z3818⟩,⟨Z462,(R Z1393 u123 123),(R (R u114 Z2591 114) u122 122),Z4022⟩,⟨Z559,(R u114 Z1752 114),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z559⟩,⟨(R u114 Z922 114),(R u37 Z1969 37),Z3491,(R u114 Z922 114)⟩⟩,⟨⟨Z160,(R u32 Z1187 32),Z2362,Z3868⟩,⟨Z488,(R u85 Z1481 85),(R u56 Z2652 56),Z4055⟩,⟨(R Z617 u108 108),Z1798,Z3193,(R Z617 u108 108)⟩,⟨Z967,(R u56 Z2023 56),Z3568,Z967⟩⟩,⟨⟨Z191,(R u121 Z1280 121),Z2387,Z3919⟩,⟨Z512,Z1517,(R u114 Z2689 114),Z4122⟩,⟨Z709,(R Z1843 u44 44),Z3318,Z709⟩,⟨(R Z1015 u28 28),(R Z2061 u120 120),Z3641,(R Z1015 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1030,(R u121 Z2106 121),Z3660⟩,⟨(R Z296 u69 69),Z1316,Z2412,Z3929⟩,⟨Z518,Z1544,(R (R Z2778 u50 50) u53 53),(R (R Z4132 u63 63) u127 127)⟩,⟨Z723,(R Z1865 u108 108),Z3325,Z723⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1085 21),(R (R Z2195 u44 44) u59 59),Z3758⟩,⟨(R u1 Z417 1),(R (R Z1366 u28 28) u59 59),(R Z2483 u108 108),(R (R Z3960 u63 63) u127 127)⟩,⟨Z545,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2942 121),Z545⟩,⟨Z812,(R u101 Z1934 101),Z3433,Z812⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z2330,Z3829⟩,⟨Z471,Z1429,(R (R Z2616 u49 49) u59 59),Z4031⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u114 Z1758 114),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u114 Z928 114),(R u101 Z1988 101),Z3509,(R u114 Z928 114)⟩⟩,⟨⟨Z174,(R u56 (R u32 Z1200 32) 56),Z2370,Z3896⟩,⟨Z497,(R u85 Z1493 85),(R u56 Z2665 56),Z4103⟩,⟨Z650,Z1809,(R Z3205 u122 122),Z650⟩,⟨Z979,(R u56 Z2030 56),Z3579,Z979⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1038,(R (R Z2139 u41 41) u44 44),Z3666⟩,⟨Z334,Z1331,Z2421,Z3937⟩,⟨Z522,(R Z1550 u96 96),(R (R Z2803 u117 117) u120 120),Z4151⟩,⟨Z759,(R Z1869 u108 108),Z3331,Z759⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1107 85),(R (R Z2221 u108 108) u123 123),Z3762⟩,⟨(R u65 Z443 65),Z1372,(R u114 Z2577 114),Z3972⟩,⟨Z550,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u58 (R u57 Z2947 57) 58),Z550⟩,⟨Z821,(R u101 Z1938 101),Z3439,Z821⟩⟩,⟨⟨Z149,(R u85 Z1167 85),Z2344,Z3858⟩,⟨Z475,Z1436,Z2636,Z4039⟩,⟨Z603,Z1773,(R u121 Z3150 121),Z603⟩,⟨Z944,(R u101 Z1998 101),Z3515,Z944⟩⟩,⟨⟨Z178,Z1220,Z2374,Z3906⟩,⟨Z501,(R u32 Z1503 32),(R u114 Z2676 114),Z4111⟩,⟨(R Z670 u69 69),(R Z1814 u97 97),(R Z3210 u122 122),(R Z670 u69 69)⟩,⟨(R Z983 u81 81),Z2046,Z3616,(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1060 85),(R (R Z2167 u108 108) u122 122),Z3716⟩,⟨Z396,(R Z1339 u122 122),(R (R Z2456 u44 44) u64 64),Z3943⟩,⟨Z531,(R u32 Z1558 32),Z2851,(R (R Z4166 u63 63) u127 127)⟩,⟨Z773,(R u101 Z1891 101),Z3339,Z773⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),(R u101 Z2304 101),Z3789⟩,⟨Z455,(R Z1390 u123 123),(R u114 Z2586 114),(R (R Z3980 u63 63) u127 127)⟩,⟨Z556,(R (R Z1737 u33 33) u50 50),(R u58 (R u57 Z2953 57) 58),Z556⟩,⟨Z897,Z1958,Z3465,Z897⟩⟩,⟨⟨Z157,(R u85 Z1171 85),Z2356,Z3863⟩,⟨Z481,(R u21 Z1449 21),(R Z2645 u123 123),(R (R Z4049 u63 63) u127 127)⟩,⟨(R Z614 u108 108),(R Z1788 u33 33),Z3186,(R Z614 u108 108)⟩,⟨Z956,(R u56 Z2017 56),Z3525,Z956⟩⟩,⟨⟨Z182,(R u121 Z1271 121),Z2382,Z3916⟩,⟨Z505,(R u32 Z1514 32),Z2683,Z4115⟩,⟨(R Z697 u16 16),(R Z1839 u44 44),(R (R (R Z3315 u96 96) u120 120) u127 127),(R Z697 u16 16)⟩,⟨(R Z1011 u28 28),Z2055,Z3620,(R Z1011 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1076,Z2188,Z3724⟩,⟨Z404,(R (R Z1362 u25 25) u28 28),Z2471,Z3950⟩,⟨Z541,Z1591,(R (R u56 Z2884 56) u64 64),Z541⟩,⟨Z805,(R u37 Z1907 37),Z3412,Z805⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),(R u101 Z2320 101),Z3820⟩,⟨Z463,Z1422,(R (R u114 Z2592 114) u122 122),Z4023⟩,⟨Z560,Z1753,Z3096,Z560⟩,⟨Z923,(R u37 Z1972 37),Z3495,Z923⟩⟩,⟨⟨Z161,(R u56 (R u32 Z1191 32) 56),Z2365,Z3874⟩,⟨Z489,(R u85 Z1482 85),(R u56 Z2653 56),Z4056⟩,⟨(R Z644 u5 5),Z1799,Z3198,(R Z644 u5 5)⟩,⟨Z969,(R u56 Z2025 56),Z3569,Z969⟩⟩,⟨⟨Z192,(R Z1282 u81 81),Z2389,Z3922⟩,⟨Z513,Z1532,Z2693,(R (R Z4123 u63 63) u127 127)⟩,⟨Z712,(R Z1844 u44 44),Z3319,Z712⟩,⟨Z1017,(R u121 Z2093 121),Z3651,Z1017⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1033,(R Z2112 u97 97),Z3661⟩,⟨(R Z298 u69 69),Z1325,Z2413,Z3930⟩,⟨Z519,Z1545,(R u114 Z2796 114),Z4134⟩,⟨Z724,(R Z1866 u108 108),Z3326,Z724⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1103 85),(R (R Z2217 u108 108) u123 123),Z3759⟩,⟨(R u65 Z434 65),(R (R Z1367 u25 25) u59 59),(R Z2484 u108 108),Z3965⟩,⟨Z546,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2943 121),Z546⟩,⟨Z814,(R u101 Z1935 101),Z3434,Z814⟩⟩,⟨⟨Z139,(R u85 Z1157 85),Z2333,Z3830⟩,⟨Z472,Z1430,(R (R Z2618 u49 49) u59 59),Z4032⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1760 u97 97),(R (R Z3104 u108 108) u122 122),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u114 Z929 114),(R u101 Z1995 101),Z3510,(R u114 Z929 114)⟩⟩,⟨⟨Z175,(R u56 Z1201 56),Z2371,Z3897⟩,⟨Z498,Z1496,(R u56 Z2666 56),Z4104⟩,⟨(R Z665 u69 69),Z1810,(R Z3206 u122 122),(R Z665 u69 69)⟩,⟨Z980,(R u56 Z2031 56),Z3610,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1039,Z2152,Z3668⟩,⟨Z344,(R Z1336 u122 122),Z2426,Z3938⟩,⟨Z524,Z1553,Z2806,Z4152⟩,⟨Z760,(R Z1870 u108 108),Z3333,Z760⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1108 85),(R Z2222 u123 123),Z3763⟩,⟨(R u65 Z446 65),Z1373,(R u114 Z2579 114),Z3974⟩,⟨Z551,Z1712,(R u58 (R u57 Z2949 57) 58),Z551⟩,⟨(R Z827 u96 96),(R u101 Z1939 101),Z3447,(R Z827 u96 96)⟩⟩,⟨⟨Z150,(R u85 Z1168 85),Z2345,Z3860⟩,⟨Z476,Z1440,(R Z2641 u123 123),Z4041⟩,⟨Z608,Z1774,(R (R Z3155 u117 117) u127 127),Z608⟩,⟨Z945,(R u101 Z2000 101),Z3521,Z945⟩⟩,⟨⟨Z179,(R (R Z1230 u96 96) u120 120),Z2375,Z3907⟩,⟨Z502,(R u32 Z1511 32),(R u114 Z2677 114),Z4112⟩,⟨Z671,(R Z1817 u97 97),Z3302,Z671⟩,⟨(R Z985 u81 81),Z2048,Z3617,(R Z985 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1062 85),(R Z2168 u122 122),Z3719⟩,⟨Z400,(R Z1340 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3944⟩,⟨Z532,(R u32 Z1559 32),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R Z4167 u63 63) u127 127)⟩,⟨Z774,(R u101 Z1895 101),Z3341,Z774⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1112 85),(R u101 Z2310 101),Z3792⟩,⟨Z459,(R Z1391 u123 123),(R (R u114 Z2588 114) u122 122),Z4017⟩,⟨Z557,Z1749,(R u58 (R u57 Z2956 57) 58),Z557⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1959 37),Z3488,(R (R Z906 u17 17) u50 50)⟩⟩,⟨⟨Z158,Z1180,Z2358,Z3864⟩,⟨Z484,(R u21 Z1461 21),(R Z2646 u123 123),Z4053⟩,⟨(R Z615 u108 108),Z1796,Z3187,(R Z615 u108 108)⟩,⟨(R Z959 u17 17),(R u56 Z2019 56),Z3563,(R Z959 u17 17)⟩⟩,⟨⟨Z184,(R u121 Z1274 121),Z2383,(R (R Z3917 u63 63) u127 127)⟩,⟨Z506,(R u32 Z1515 32),(R u114 Z2687 114),Z4117⟩,⟨Z698,(R Z1840 u44 44),(R (R Z3316 u96 96) u120 120),Z698⟩,⟨(R Z1013 u28 28),(R Z2058 u120 120),Z3632,(R Z1013 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1077 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3746⟩,⟨Z405,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2475,Z3951⟩,⟨Z542,Z1596,(R (R u56 Z2885 56) u64 64),Z542⟩,⟨Z807,(R u37 Z1910 37),Z3417,Z807⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1133 21),(R u101 Z2322 101),Z3823⟩,⟨Z465,Z1423,(R (R u114 Z2593 114) u122 122),Z4024⟩,⟨Z565,(R u114 Z1754 114),(R (R (R Z3099 u108 108) u122 122) u123 123),Z565⟩,⟨(R u114 Z924 114),(R u101 Z1985 101),Z3501,(R u114 Z924 114)⟩⟩,⟨⟨Z164,(R u32 Z1193 32),Z2366,Z3875⟩,⟨Z491,(R u85 Z1487 85),(R u56 Z2654 56),Z4062⟩,⟨Z645,Z1800,Z3199,Z645⟩,⟨Z970,Z2026,Z3570,Z970⟩⟩,⟨⟨Z193,Z1288,Z2395,Z3923⟩,⟨Z515,Z1533,(R Z2698 u120 120),Z4124⟩,⟨Z719,Z1845,Z3321,Z719⟩,⟨Z1023,(R u121 Z2096 121),Z3654,Z1023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
