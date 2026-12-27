import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2752789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375413) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 876628) (lf 125906229502117) (lf 125906229502117)) (lf 680003) (lf 131407143297191)) (node (node (lf 756683911430455428) (lf 3359079) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094009381) (lf 15906611405) (lf 140203907735727)) (node (node (lf 2080563219) (lf 92369446043676) (lf 2080563219) (lf 2080563219)) (lf 92484965266054652776169490) (lf 1761367) (lf 8121147479)) (node (node (lf 86441664369572614550798358) (lf 11274838056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224227824150620029082) (lf 69825364418639) (lf 141304359002361))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 126458870415456) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 1925227)) (node (node (lf 87420906365063) (lf 3482023) (lf 87420906365063) (lf 87420906365063)) (lf 4228259887) (lf 14966989007) (lf 13577312605488510795824)) (node (node (lf 118208171532423) (lf 92369580261406) (lf 118208171532423) (lf 118208171532423)) (lf 101716973625493) (lf 8120967253) (lf 8523849851)) (node (node (lf 8191210140627843104910) (lf 12080283700) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 68723570810909) (lf 140202699579599) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128485) (lf 131956831289446) (lf 57727649128485) (lf 57727649128485)) (lf 14027382921) (lf 68726792429613)) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 15101206735) (lf 958563)) (node (node (lf 17044376608787) (lf 11274616867) (lf 17044376608787) (lf 17044376608787)) (lf 105015777091751) (lf 68725987057755) (lf 14020088513050675347516)) (node (node (lf 88521357631633) (lf 125356540198966) (lf 88521357631633) (lf 88521357631633)) (lf 8523341883) (lf 141302345375905) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3277149) (lf 13356032135) (lf 13356032135)) (node (lf 828759099802157192) (lf 139654620758136) (lf 828759099802157192) (lf 828759099802157192)) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 5704425491) (lf 92368640737296) (lf 5704425491) (lf 5704425491)) (lf 97318524493969) (lf 8855446076609906966672) (lf 1859795)) (node (node (lf 85837127663781805736230924) (lf 15302156388) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 136351858475176) (lf 123709890977949) (lf 14093884496544902529086)) (node (node (lf 55528357437477) (lf 15435874371) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 130307497681093) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 16912449620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1728707) (lf 130857387475110)) (node (node (lf 9887797121271134789636) (lf 3506535) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879686309) (lf 1695823) (lf 131407143362735)) (node (node (lf 5838725143) (lf 10469670940) (lf 5838725143) (lf 5838725143)) (lf 12550856883) (lf 122609976533143) (lf 8523800631)) (node (node (lf 88521357582479) (lf 123156577386536) (lf 88521357582479) (lf 88521357582479)) (lf 8389107771) (lf 123710025195735) (lf 141304358969569))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 136354475212896) (lf 100617059360903) (lf 100617059360903)) (lf 12027664488512300269574) (lf 1007723)) (node (node (lf 113811198713999) (lf 3539315) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 13893165199) (lf 132507192107217)) (node (node (lf 963857191810515078) (lf 13087522846) (lf 963857191810515078) (lf 963857191810515078)) (lf 828761849185206420) (lf 1549304248956272724) (lf 8523833403)) (node (node (lf 2214846493) (lf 126455917625396) (lf 2214846493) (lf 2214846493)) (lf 139100906021045) (lf 9371954918371161129118) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3178833) (lf 4764803079) (lf 4764803079)) (node (lf 10920940892388331929608) (lf 16107044971) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 13960265864) (lf 139104396091621)) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (lf 3288719401) (lf 123709085573265) (lf 974931)) (node (node (lf 87421711769747) (lf 12214255651) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 68725987057749) (lf 14020088509751603462204)) (node (node (lf 88521290514576) (lf 131953610063926) (lf 88521290514576) (lf 88521290514576)) (lf 4228243487) (lf 9445746397716005126304) (lf 3522841))) (node (node (node (lf 2751537159) (lf 3318163) (lf 2751537159) (lf 2751537159)) (lf 1417379) (lf 6241755205) (lf 62129856897103)) (node (node (lf 3556941829) (lf 9664364560) (lf 3556941829) (lf 3556941829)) (lf 132503030833321) (lf 5704933395) (lf 8389599349)) (node (node (lf 121506572230797) (lf 1335403) (lf 121506572230797) (lf 121506572230797)) (lf 4094124083) (lf 139103322218653) (lf 141304358985967)) (node (node (lf 55528894341157) (lf 16107044931) (lf 55528894341157) (lf 55528894341157)) (lf 1144019321196298414) (lf 1062975421309026468) (lf 3457321)))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 30239321546759) (lf 126458199326806) (lf 30239321546759) (lf 30239321546759)) (lf 55531042021381) (lf 57731273498665)) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 5436465167) (lf 8855513644349823500462)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 122060220711062) (lf 2039929)) (node (node (lf 122606218076311) (lf 15771959336) (lf 122606218076311) (lf 122606218076311)) (lf 4094074925) (lf 140202833862871) (lf 141304224686305))) (node (node (node (lf 9463472261) (lf 3293509) (lf 9463472261) (lf 9463472261)) (node (lf 6715398561535624495238) (lf 15301697636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15503909063) (lf 2056427)) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (lf 91277957943850287122137102) (lf 1712209) (lf 1153054011731837136)) (node (node (lf 2214780937) (lf 125354929586206) (lf 2214780937) (lf 2214780937)) (lf 34638307581975) (lf 16846135515) (lf 16980598971)) (node (node (lf 2214846481) (lf 136351522422836) (lf 2214846481) (lf 2214846481)) (lf 139100905971869) (lf 6510321745) (lf 3383707))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 16912449643) (lf 97318121824393) (lf 97318121824393)) (lf 12175328519692063703106) (lf 139104396091565)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 3288703017) (lf 14027432081) (lf 1007667)) (node (node (lf 120407060603027) (lf 1597603) (lf 120407060603027) (lf 120407060603027)) (lf 855785096552431766) (lf 68725987057693) (lf 1153060609606910140)) (node (node (lf 417827) (lf 688195) (lf 417827) (lf 417827)) (lf 69823216705567) (lf 6913040483) (lf 3490077))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1532079) (lf 6241755149) (lf 69826438291535)) (node (node (lf 46732801122309) (lf 126453501706256) (lf 46732801122309) (lf 46732801122309)) (lf 1080961229026295952) (lf 14698569875) (lf 8389566565)) (node (node (lf 121508719730829) (lf 16643981347) (lf 121508719730829) (lf 121508719730829)) (lf 12819341499) (lf 1135028616763637916) (lf 140204578824383)) (node (node (lf 88255274414894044026257412) (lf 16912449603) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4094042145) (lf 61029808365607) (lf 3195179)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 56628540137479) (lf 136353804124246) (lf 56628540137479) (lf 56628540137479)) (lf 13758931077) (lf 66528037642341)) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (lf 15906349229) (lf 7449862223) (lf 62129856946225)) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (lf 11363716799950764785684) (lf 712789) (lf 17181909176)) (node (node (lf 122608365592719) (lf 139649252048936) (lf 122608365592719) (lf 122608365592719)) (lf 8389107757) (lf 140202833862815) (lf 3162371))) (node (node (node (lf 10000375941) (lf 3293511) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 138553766936676) (lf 26940786663461) (lf 26940786663461)) (lf 118211393151111) (lf 62129722662957)) (node (node (lf 114908697043081) (lf 3187075) (lf 114908697043081) (lf 114908697043081)) (lf 16040468655) (lf 62127843418129) (lf 1153054011731607728)) (node (node (lf 172041) (lf 131951999451166) (lf 172041) (lf 172041)) (lf 11437512780695877238806) (lf 14698569883) (lf 9372081034554964132026)) (node (node (lf 6509830173) (lf 13087719478) (lf 6509830173) (lf 6509830173)) (lf 1135011022429847708) (lf 141302345490641) (lf 3522833))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802173604) (lf 136355548954736) (lf 828759099802173604) (lf 828759099802173604)) (lf 1695939) (lf 130307497500845)) (node (node (lf 14161240211) (lf 85771570872336) (lf 14161240211) (lf 14161240211)) (lf 7583703081) (lf 16175079633) (lf 111830139851395718072385586)) (node (node (lf 1286173) (lf 14362632278) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 68725718491165) (lf 2089087)) (node (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (lf 105015911309471) (lf 59930430971941) (lf 3178789))) (node (node (node (lf 92918464454789) (lf 3424613) (lf 92918464454789) (lf 92918464454789)) (lf 1417261) (lf 14027432077) (lf 140203907735783)) (node (node (lf 98966516703378) (lf 139647641436176) (lf 98966516703378) (lf 98966516703378)) (lf 3959857203) (lf 6241820693) (lf 7852564533)) (node (node (lf 8117414157133615939724) (lf 17046683683) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325083) (lf 53332689936415) (lf 1153061709118554302)) (node (node (lf 99517145063557) (lf 14362001492) (lf 99517145063557) (lf 99517145063557)) (lf 175926021586976) (lf 108203214782563847118798886) (lf 3326251))))) (node (node (node (node (node (lf 155653) (lf 3391797) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1925204) (lf 125905692565637) (lf 125905692565637)) (lf 811075) (lf 130857387704518)) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (lf 3020201997) (lf 14832738445) (lf 132507191861423)) (node (node (lf 3691175955) (lf 98966515908636) (lf 3691175955) (lf 3691175955)) (lf 12282405043) (lf 47834326425623) (lf 8121147447)) (node (node (lf 86441664369572614550798350) (lf 13087604776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1548349) (lf 69825364418591) (lf 141304359002353))) (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 15033262176) (lf 100616656707719) (lf 100616656707719)) (lf 56630687948871) (lf 893035)) (node (node (lf 113809185431687) (lf 3539313) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 16040730831) (lf 13577312605488242360368)) (node (node (lf 118209782210711) (lf 98966650126366) (lf 118209782210711) (lf 118209782210711)) (lf 103915996881045) (lf 794709) (lf 8389615707)) (node (node (lf 8191210140627843072142) (lf 117659824472116) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 68723570745373) (lf 122609976598687) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3260747) (lf 13221798021) (lf 13221798021)) (node (lf 10920688686960707141640) (lf 136354877866086) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 13960265924) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 16174948559) (lf 958547)) (node (node (lf 32437673631771) (lf 11275624488) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091735) (lf 53332555816989) (lf 14020088513050675216444)) (node (node (lf 123705863954589) (lf 126456051843126) (lf 123705863954589) (lf 123705863954589)) (lf 4228309039) (lf 1153045214564942032) (lf 3424537))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 385069) (lf 139654889193596) (lf 385069) (lf 385069)) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 98965710602256) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849705) (lf 1728595) (lf 1859763)) (node (node (lf 88521223397525) (lf 15435874339) (lf 88521223397525) (lf 88521223397525)) (lf 136351858458792) (lf 139103053766813) (lf 14093884496544902398014)) (node (node (lf 29139809902597) (lf 15436636262) (lf 29139809902597) (lf 29139809902597)) (lf 140200551833759) (lf 129757741859012) (lf 3375401)))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 17046683732) (lf 1368103) (lf 1368103)) (lf 1859779) (lf 1071983720075411622)) (node (node (lf 86321394720901) (lf 3539303) (lf 86321394720901) (lf 86321394720901)) (lf 12685025453) (lf 5436465223) (lf 140203773255855)) (node (node (lf 3691175943) (lf 117658213859356) (lf 3691175943) (lf 3691175943)) (lf 12282388627) (lf 122060220809414) (lf 7986798679)) (node (node (lf 105014166282391) (lf 125355600674856) (lf 105014166282391) (lf 105014166282391)) (lf 33539064504349) (lf 140202833862875) (lf 141304358904033))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 138553498501216) (lf 127005875364007) (lf 127005875364007)) (lf 14430101703) (lf 1941739)) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (lf 4228243471) (lf 16040845519) (lf 141303419363537)) (node (node (lf 963870385950048390) (lf 10603888670) (lf 963870385950048390) (lf 963870385950048390)) (lf 846776247694688404) (lf 1794139) (lf 8255135803)) (node (node (lf 2214846493) (lf 12080472116) (lf 2214846493) (lf 2214846493)) (lf 139100906021021) (lf 1843297) (lf 3416479))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (node (lf 10920940892388331913224) (lf 16108052592) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13960249480) (lf 132507057823949)) (node (node (lf 82814444134824463330082835) (lf 3359103) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695688745) (lf 132505178595473) (lf 974899)) (node (node (lf 102815008792731) (lf 12215148598) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530086) (lf 53332555767837) (lf 141304224522429)) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 1153045214564843680) (lf 3277083))) (node (node (node (lf 1140924421) (lf 3375457) (lf 1140924421) (lf 1140924421)) (lf 1532077) (lf 7315497029) (lf 62129856897071)) (node (node (lf 5704425477) (lf 117657408552976) (lf 5704425477) (lf 5704425477)) (lf 132503030833297) (lf 6107586579) (lf 8121131109)) (node (node (lf 121508719730843) (lf 1925283) (lf 121508719730843) (lf 121508719730843)) (lf 8254890043) (lf 139103053652125) (lf 141304358985951)) (node (node (lf 55528894275589) (lf 16107724912) (lf 55528894275589) (lf 55528894275589)) (lf 1144019321196232862) (lf 129757741613220) (lf 3506473)))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 14362173526) (lf 56628540153895) (lf 56628540153895)) (lf 11953868503918561476612) (lf 66528037642343)) (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (lf 11611185293) (lf 6375989319) (lf 9372026984762365821102)) (node (node (lf 30238650327047) (lf 10469859356) (lf 30238650327047) (lf 30238650327047)) (lf 33538661720085) (lf 999917328870719638) (lf 1693419988264583272)) (node (node (lf 105014032031887) (lf 131952670539816) (lf 105014032031887) (lf 105014032031887)) (lf 4094074909) (lf 123710025162911) (lf 141303956250849))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 15772450916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14430036103) (lf 1941613)) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11879702695) (lf 62128917192783) (lf 1153054011731837104)) (node (node (lf 270359) (lf 126454441230366) (lf 270359) (lf 270359)) (lf 11437260579116744491030) (lf 14832853147) (lf 17114816731)) (node (node (lf 6509830175) (lf 138550545711156) (lf 6509830175) (lf 6509830175)) (lf 139100905906333) (lf 12986944728738600452128) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 16913358972) (lf 101716168335497) (lf 101716168335497)) (lf 1695949) (lf 132507057627309)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 3288702993) (lf 132506252353741) (lf 811091)) (node (node (lf 837756402579759250) (lf 688163) (lf 837756402579759250) (lf 837756402579759250)) (lf 855784546461073558) (lf 68725718556749) (lf 1153060609606779068)) (node (node (lf 811043) (lf 1597524) (lf 811043) (lf 811043)) (lf 69823216672815) (lf 15504023779) (lf 3522845))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 14027432133) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 131951059927056) (lf 99516339626131) (lf 99516339626131)) (lf 1080961228892078224) (lf 981902380672499858) (lf 8389566549)) (node (node (lf 6936696433977169445004) (lf 16644333688) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12685107355) (lf 1826911) (lf 140204578693311)) (node (node (lf 99517413531813) (lf 16913031292) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969645944864) (lf 65428391780391) (lf 3244331)))) (node (node (node (node (lf 873787397950718084) (lf 3277117) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 138552827412566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15369543813) (lf 62129454227497)) (node (node (lf 918828892453732493) (lf 3408241) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 6375989263) (lf 62129856913457)) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (lf 11363716796102272647188) (lf 8120967255) (lf 2039992)) (node (node (lf 7010483411371519295630) (lf 100067638165556) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 8389107741) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 139653278580836) (lf 22542605918217) (lf 22542605918217)) (lf 127008023044231) (lf 68727060930637)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 62128917192721) (lf 1153054011597390000)) (node (node (lf 270345) (lf 136350046027806) (lf 270345) (lf 270345)) (lf 11437512784544503480342) (lf 16846119067) (lf 2072701)) (node (node (lf 270353) (lf 12214501430) (lf 270353) (lf 270353)) (lf 1564735) (lf 141302345490593) (lf 3391763))) (node (node (node (lf 13355835527) (lf 3211609) (lf 13355835527) (lf 13355835527)) (node (lf 792726454291169416) (lf 138554572243056) (lf 792726454291169416) (lf 792726454291169416)) (lf 1794255) (lf 139104127393965)) (node (node (lf 7748434236364146507923) (lf 86871082516496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 15101206673) (lf 2056419)) (node (node (lf 51131384569883) (lf 15033172003) (lf 51131384569883) (lf 51131384569883)) (lf 136901614280873) (lf 105180088500219139439820828) (lf 69827243532351)) (node (node (lf 1859747) (lf 15033983072) (lf 1859747) (lf 1859747)) (lf 140200551866551) (lf 107598678076773038304280644) (lf 3227941))) (node (node (node (lf 9731907717) (lf 3457381) (lf 9731907717) (lf 9731907717)) (lf 3288703013) (lf 14832738501) (lf 132507192058063)) (node (node (lf 98966046916740) (lf 86871887822876) (lf 98966046916740) (lf 98966046916740)) (lf 3557187603) (lf 5704818709) (lf 7852433461)) (node (node (lf 8117414155484147122316) (lf 17046986878) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 16845889723) (lf 69825498701855) (lf 1153061709118423230)) (node (node (lf 125906229469349) (lf 15033172052) (lf 125906229469349) (lf 125906229469349)) (lf 175925887369248) (lf 108203214755541699262988326) (lf 3457327))))) (node (node (node (node (node (lf 548883) (lf 3424565) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 16107044948) (lf 125906229436549) (lf 125906229436549)) (lf 1614019) (lf 130857387704486)) (node (node (lf 42333143965709) (lf 3424615) (lf 42333143965709) (lf 42333143965709)) (lf 7315234853) (lf 15906480269) (lf 140203773452495)) (node (node (lf 2080563207) (lf 100066027552796) (lf 2080563207) (lf 2080563207)) (lf 12550840499) (lf 103367511432038389123694614) (lf 8523800679)) (node (node (lf 86441664369572614550765582) (lf 11274977320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 4094124085) (lf 69825364353055) (lf 141304359002337))) (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 15772418144) (lf 127005875314855) (lf 127005875314855)) (lf 56630151012359) (lf 909419)) (node (node (lf 96217938927759) (lf 3359091) (lf 96217938927759) (lf 96217938927759)) (lf 4228243495) (lf 14966972615) (lf 13577312604388730732592)) (node (node (lf 118209782145159) (lf 100066161770526) (lf 118209782145159) (lf 118209782145159)) (lf 846777897163571364) (lf 991317) (lf 8389615675)) (node (node (lf 8191210140077751713934) (lf 123157382692916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 95509714816837451367415836) (lf 140202699579551) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 3293515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331929636) (lf 138553901154406) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 114362498449544) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 14027448465) (lf 958515)) (node (node (lf 50029859676187) (lf 12080021539) (lf 50029859676187) (lf 50029859676187)) (lf 101717107859607) (lf 68725718605909) (lf 14020088513050138345532)) (node (node (lf 123705863954577) (lf 12214689846) (lf 123705863954577) (lf 123705863954577)) (lf 4228309023) (lf 1013431976714698912) (lf 3473689))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 6241787981) (lf 1957999)) (node (node (lf 3557007381) (lf 100065222246416) (lf 3557007381) (lf 3557007381)) (lf 132503030849681) (lf 5839167571) (lf 1728691)) (node (node (lf 103914654638235) (lf 15436374118) (lf 103914654638235) (lf 103914654638235)) (lf 1531963) (lf 139103322218701) (lf 14093884496544365527102)) (node (node (lf 55528894308389) (lf 1925187) (lf 55528894308389) (lf 55528894308389)) (lf 140200551768223) (lf 129757741858980) (lf 3408169)))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 123159664394326) (lf 30239724216359) (lf 30239724216359)) (lf 1613893) (lf 62129454243941)) (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (lf 11879686285) (lf 6376005711) (lf 9372026984762366017742)) (node (node (lf 5838921751) (lf 123155772080156) (lf 5838921751) (lf 5838921751)) (lf 12550824083) (lf 122060220809366) (lf 7986798647)) (node (node (lf 87421577519247) (lf 126455112319016) (lf 87421577519247) (lf 87421577519247)) (lf 68723570860085) (lf 123710025195679) (lf 141304224751857))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 127005338427527) (lf 139653010145376) (lf 127005338427527) (lf 127005338427527)) (lf 15503843527) (lf 1958123)) (node (node (lf 927837190414786694) (lf 3375481) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449600047) (lf 16040714383) (lf 141303419347153)) (node (node (lf 2214780949) (lf 117658348077086) (lf 2214780949) (lf 2214780949)) (lf 846777897163456660) (lf 6376104027) (lf 17114833147)) (node (node (lf 2214846481) (lf 15772057652) (lf 2214846481) (lf 2214846481)) (lf 103915996946589) (lf 53332690051153) (lf 3514795))) (node (node (node (lf 4764917767) (lf 3293521) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335525) (lf 16643981419) (lf 101716168335525) (lf 101716168335525)) (lf 647245) (lf 132507057823917)) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 3288719377) (lf 15101206733) (lf 1007715)) (node (node (lf 120407194837147) (lf 1597475) (lf 120407194837147) (lf 120407194837147)) (lf 855785096552530070) (lf 68725987057741) (lf 139104127525053)) (node (node (lf 303139) (lf 138550679928886) (lf 303139) (lf 303139)) (lf 8523341855) (lf 1153045214430625952) (lf 3293467))) (node (node (node (lf 2751537157) (lf 3408225) (lf 2751537157) (lf 2751537157)) (lf 1925293) (lf 5167947789) (lf 69826572574799)) (node (node (lf 5704687637) (lf 123154966773776) (lf 5704687637) (lf 5704687637)) (lf 132503030800529) (lf 14698602707) (lf 8121131093)) (node (node (lf 103914654638221) (lf 16107044899) (lf 103914654638221) (lf 103914654638221)) (lf 4228341787) (lf 1135030266232520908) (lf 141304358887647)) (node (node (lf 88253503491431971867082756) (lf 16643981379) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228358193) (lf 1892455) (lf 3522857)))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 56627600613383) (lf 15772336214) (lf 56627600613383) (lf 56627600613383)) (lf 11953940561512599404548) (lf 62129454243881)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 15906218149) (lf 7449731143) (lf 9372022478413690945710)) (node (node (lf 47832447049751) (lf 131951865233436) (lf 47832447049751) (lf 47832447049751)) (lf 11363464594523139899412) (lf 6510272597) (lf 2097401)) (node (node (lf 105014031999119) (lf 136350717116456) (lf 105014031999119) (lf 105014031999119)) (lf 8389107765) (lf 140202833862863) (lf 1157564759124410608))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 131956697071716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15503777927) (lf 68727060930661)) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12819243183) (lf 62127843434513) (lf 1085498367919390896)) (node (node (lf 188425) (lf 10604077086) (lf 188425) (lf 188425)) (lf 11437512784544503578662) (lf 16846151899) (lf 17114816699)) (node (node (lf 270365) (lf 139650057355316) (lf 270365) (lf 270365)) (lf 851282596235411612) (lf 123710025212113) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 17046683755) (lf 101716168319113) (lf 101716168319113)) (lf 1679555) (lf 139104127590605)) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (lf 7583703085) (lf 123709085556881) (lf 811059)) (node (node (lf 981886983818403986) (lf 1335380) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 51132995575837) (lf 1139548160517701820)) (node (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (lf 69823216672799) (lf 8634112179769926238370) (lf 3359007))) (node (node (node (lf 9731907719) (lf 3375461) (lf 9731907719) (lf 9731907719)) (lf 1532067) (lf 14832771277) (lf 110620845065368920025317422)) (node (node (lf 99516339626117) (lf 136349106503696) (lf 99516339626117) (lf 99516339626117)) (lf 1466419) (lf 5704933445) (lf 8389566517)) (node (node (lf 8117288054694580748428) (lf 16912449571) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16845873339) (lf 69825498701915) (lf 140203773386943)) (node (node (lf 95119098552453) (lf 17046683715) (lf 95119098552453) (lf 95119098552453)) (lf 175926021685296) (lf 61029808136231) (lf 3260715)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840311429) (lf 66527500738601)) (node (node (lf 918828892453707908) (lf 3441009) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433647) (lf 7449731087) (lf 13577312605488510992464)) (node (node (lf 118209782145171) (lf 10603487262) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764670996) (lf 794711) (lf 17181909176)) (node (node (lf 8191075032088930599054) (lf 12080144436) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 33538661785629) (lf 122610245099679) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3162443) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 15435915366) (lf 57727649128487) (lf 57727649128487)) (lf 14027382981) (lf 68727060930605)) (node (node (lf 7674566190327676371080) (lf 3375485) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 12396644407632502292496) (lf 974965)) (node (node (lf 1261025489326342152) (lf 138549069316126) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 101717107957927) (lf 9224371956933029675162) (lf 68726792364093)) (node (node (lf 794657) (lf 117659958689846) (lf 794657) (lf 794657)) (lf 4228341815) (lf 141302345474257) (lf 3293463))) (node (node (node (lf 11208417415) (lf 3293529) (lf 11208417415) (lf 11208417415)) (node (lf 828755251310133384) (lf 139654083887216) (lf 828755251310133384) (lf 828755251310133384)) (lf 1794243) (lf 9298240007368016167084)) (node (node (lf 1220629) (lf 9663963152) (lf 1220629) (lf 1220629)) (lf 7583703057) (lf 16174948497) (lf 2056403)) (node (node (lf 51131384602653) (lf 15033720928) (lf 51131384602653) (lf 51131384602653)) (lf 101717040857256) (lf 105181121531399715726917660) (lf 69826438225983)) (node (node (lf 1351717) (lf 15301640259) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 107598678076773038304280612) (lf 3309861))) (node (node (node (lf 11342520453) (lf 3506533) (lf 11342520453) (lf 11342520453)) (lf 4094042157) (lf 15906480325) (lf 132507192058031)) (node (node (lf 98966516703364) (lf 10469269532) (lf 98966516703364) (lf 98966516703364)) (lf 3959873587) (lf 51132995510293) (lf 8523817079)) (node (node (lf 8117414157133615890572) (lf 98967321215016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12550824091) (lf 69825364451415) (lf 1153061708313116862)) (node (node (lf 125905424130181) (lf 15301640276) (lf 125905424130181) (lf 125905424130181)) (lf 565315) (lf 108203214782563847118569510) (lf 3178801))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 16643981396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 127008761233574)) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 8707854109071898083468) (lf 140203773452463)) (node (node (lf 3691241495) (lf 13087506460) (lf 3691241495) (lf 3691241495)) (lf 12148170899) (lf 118211661586583) (lf 8523800663)) (node (node (lf 88521357615255) (lf 117659019165736) (lf 88521357615255) (lf 88521357615255)) (lf 4094124061) (lf 105784551419033653416149022) (lf 141304358969585))) (node (node (node (lf 2483134469) (lf 3506497) (lf 2483134469) (lf 2483134469)) (node (lf 127004935774343) (lf 131956428636256) (lf 127004935774343) (lf 127004935774343)) (lf 56630687883271) (lf 876643)) (node (node (lf 113810124972175) (lf 3391859) (lf 113810124972175) (lf 113810124972175)) (lf 3154436111) (lf 16040714439) (lf 141303419363565)) (node (node (lf 819742003734659206) (lf 10603749406) (lf 819742003734659206) (lf 819742003734659206)) (lf 846777897163571348) (lf 991329) (lf 8523833435)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 140202699514015) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3342667) (lf 2617319431) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 139653412798566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 13289160840) (lf 110016824868412175078228012)) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 132506252353743) (lf 1007735)) (node (node (lf 10404369013426366930962) (lf 12080930868) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 100617327796375) (lf 68725718605853) (lf 114852565098911132447113276)) (node (node (lf 123705863938193) (lf 15772074038) (lf 123705863938193) (lf 123705863938193)) (lf 8523341879) (lf 1153045214564941984) (lf 3490073))) (node (node (node (lf 1140924423) (lf 3293535) (lf 1140924423) (lf 1140924423)) (lf 1433773) (lf 7315529805) (lf 69826572574823)) (node (node (lf 5704491029) (lf 13087408144) (lf 5704491029) (lf 5704491029)) (lf 97318390276241) (lf 6107603027) (lf 137454121795762)) (node (node (lf 103914386186381) (lf 1925155) (lf 103914386186381) (lf 103914386186381)) (lf 4228358203) (lf 123709890863261) (lf 14093884494345342271550)) (node (node (lf 55528088969221) (lf 1597547) (lf 55528088969221) (lf 55528088969221)) (lf 860289795624386718) (lf 125909249589412) (lf 3424553)))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 125358687682646) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 66527500755045)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 7449747535) (lf 9372026984762366017710)) (node (node (lf 30238650327059) (lf 125354795368476) (lf 30238650327059) (lf 30238650327059)) (lf 6863008549520194945170) (lf 118211594469526) (lf 7986667575)) (node (node (lf 105014032031895) (lf 11275165736) (lf 105014032031895) (lf 105014032031895)) (lf 68723570860061) (lf 123710025162959) (lf 141304224751841))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298439) (lf 126459138850916) (lf 127005875298439) (lf 127005875298439)) (lf 13893165191) (lf 1925347)) (node (node (lf 927837191354310790) (lf 3408249) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449468943) (lf 8781650092566125265038) (lf 141303419117745)) (node (node (lf 188437) (lf 123155906297886) (lf 188437) (lf 188437)) (lf 1499191) (lf 14967087323) (lf 16980599003)) (node (node (lf 270367) (lf 131953475846196) (lf 270367) (lf 270367)) (lf 139100905971885) (lf 6510338129) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222823) (lf 16644923512) (lf 101716705222823) (lf 101716705222823)) (lf 745549) (lf 139104396091597)) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 16174948557) (lf 1007699)) (node (node (lf 102814874558611) (lf 1335363) (lf 102814874558611) (lf 102814874558611)) (lf 828762948696850582) (lf 53332555702301) (lf 1153060609606910172)) (node (node (lf 319523) (lf 139650191573046) (lf 319523) (lf 319523)) (lf 69823216705591) (lf 1859683) (lf 3391773))) (node (node (node (lf 2751602697) (lf 3490145) (lf 2751602697) (lf 2751602697)) (lf 1433763) (lf 7315628109) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 125353990062096) (lf 46732801187861) (lf 46732801187861)) (lf 1080961229026328744) (lf 14430134419) (lf 8121131061)) (node (node (lf 121506572181645) (lf 16107462768) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124558541550665754) (lf 1008927827197264028) (lf 141304358756543)) (node (node (lf 88255274378863047984037892) (lf 16644595832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228358177) (lf 61029942616103) (lf 3162411)))) (node (node (node (node (lf 1335443) (lf 3522871) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 131955757547606) (lf 56628540203047) (lf 56628540203047)) (lf 15369609413) (lf 66527500754985)) (node (node (lf 112710479093893) (lf 3342703) (lf 112710479093893) (lf 112710479093893)) (lf 12684992653) (lf 5302181903) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11363716799950764785700) (lf 8120885333) (lf 17181909176)) (node (node (lf 122608365592727) (lf 138549740404776) (lf 122608365592727) (lf 122608365592727)) (lf 4094009373) (lf 123710025097375) (lf 1157564759124345056))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 136354743648356) (lf 1384489) (lf 1384489)) (lf 127008023109831) (lf 62129722662989)) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11879702671) (lf 62128917192781) (lf 9445818464107209818288)) (node (node (lf 270357) (lf 15771877406) (lf 270357) (lf 270357)) (lf 11437512784544503578646) (lf 14967070875) (lf 16846119099)) (node (node (lf 2214830097) (lf 12214362166) (lf 2214830097) (lf 2214830097)) (lf 1135011022429913260) (lf 141302345490653) (lf 3457297))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 17047576702) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1794253) (lf 139104127590573)) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (lf 3288670225) (lf 132505178579089) (lf 679987)) (node (node (lf 981886983952621714) (lf 14362001443) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 68725718556701) (lf 1153060608667254972)) (node (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (lf 96114251522628260181950494) (lf 1876069) (lf 3522847))) (node (node (node (lf 11342520455) (lf 3391845) (lf 11342520455) (lf 11342520455)) (lf 1053944579064430754) (lf 15906513101) (lf 110621361574202983892762670)) (node (node (lf 85771907383428) (lf 138548129792016) (lf 85771907383428) (lf 85771907383428)) (lf 3691421747) (lf 6241820741) (lf 7852564565)) (node (node (lf 8117414157133615939732) (lf 16912769148) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819325107) (lf 69825498701903) (lf 1153061709118554334)) (node (node (lf 125905692598437) (lf 17047249022) (lf 125905692598437) (lf 125905692598437)) (lf 175926021685280) (lf 108203214782563847118798918) (lf 3309867)))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 100617059377319) (lf 125359358771296) (lf 100617059377319) (lf 100617059377319)) (lf 1026932878448541828) (lf 66528037642281)) (node (node (lf 43432789811215) (lf 3457393) (lf 43432789811215) (lf 43432789811215)) (lf 3288719399) (lf 14027448519) (lf 13577312605488510992432)) (node (node (lf 100615985488007) (lf 10940039198) (lf 100615985488007) (lf 100615985488007)) (lf 103916265447589) (lf 991319) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 13087703092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 140202699612319) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3195211) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 15772467302) (lf 26940786647049) (lf 26940786647049)) (lf 13356277897) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 12396716465226540220432) (lf 1007733)) (node (node (lf 1269787) (lf 139648580960286) (lf 1269787) (lf 1269787)) (lf 101717107957911) (lf 1810525) (lf 14020088513050675347548)) (node (node (lf 6509830161) (lf 123157516910646) (lf 6509830161) (lf 6509830161)) (lf 4228341791) (lf 141302345474209) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3178845) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173576) (lf 138555109113976) (lf 828759099802173576) (lf 828759099802173576)) (lf 1053962173398220994) (lf 8855504637150434525356)) (node (node (lf 3556941843) (lf 10939924496) (lf 3556941843) (lf 3556941843)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 2056371)) (node (node (lf 85837127663781805736280084) (lf 15301640227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136351858475188) (lf 139103322218715) (lf 14093884496544902529118)) (node (node (lf 29140078370853) (lf 15302418532) (lf 29140078370853) (lf 29140078370853)) (lf 105015642808479) (lf 107598678058756990325784612) (lf 3211559))) (node (node (node (lf 11342585993) (lf 3539301) (lf 11342585993) (lf 11342585993)) (lf 7315267629) (lf 13758931085) (lf 140203907735759)) (node (node (lf 1237015) (lf 10940022812) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 102762974726246480931749908) (lf 8121147495)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (lf 16845856923) (lf 69825364451359) (lf 1148555359906676926)) (node (node (lf 99517413499013) (lf 15435874388) (lf 99517413499013) (lf 99517413499013)) (lf 581699) (lf 108203214782563297027211302) (lf 3227955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29960d583c507ed 0x146e4fc851b13f5 0x146c29085171419 0x7fc1d6832c8a37) (w 0xc0c1a6452181ea 0x3d40fc832c94cf 0x29ae390876294d3 0x12ba536c70907aa)) (q (w 0x55c2cb81a300be 0x29be13882b50572 0x226c43bc8c110ed 0x29ce076831894e3) (w 0x142a53ac2f70df6 0x23344064a778b42 0x29b253dc7bf14f3 0x230445f4a7d8af6))) (q (q (w 0x11fc23d817a94ff 0x2a0e33387609503 0x55a542c6dd0eed 0x2a1e0ba817d06e6) (w 0x2a263b186d1066d 0x2a2e2cb858d08bd 0x454546c2f7066d 0x2a46396874e951f)) (q (w 0x22f4549c8cd1195 0x2a5e3a18763152b 0x2a660a480f302e5 0x163c54dc42b0a21) (w 0x6d4073813c953b 0x2a8653f889a953f 0xc62551c69d0e7e 0x1b0c1c98aa581ca)))) (q (q (q (w 0x1e0454846c38dae 0x282432489fc9523 0xd6c38d4aa7940a 0x2aae2e885f69553) (w 0x22b23e7c8c10f9d 0x2082556c8cb119a 0x22ec41f4aaf9182 0x2ace39687529563)) (q (w 0x22963d888a50db1 0x28a455ac7810e29 0x201255bca2d1456 0x184c35148059166) (w 0x2aee53c88009573 0xd4255ec6790ef1 0xf8c1a64abf87c6 0x213e460884e9583))) (q (q (w 0x21ba561c4310c0d 0x2abc401486f90e2 0xc54563c3f3158b 0x2b2e218850e9593) (w 0x1432428c8b310a1 0x1cb43a84acd8b26 0x2b462198510959f 0xf1c3b14ad38b4a)) (q (w 0x2b5e2c88ad095ab 0x207a56cc22700c5 0x233445e4adb919a 0x2b7e53c881e95bb) (w 0xc72570c3f9066a 0xfcc3628823100a 0xa9c19a4ac99592 0x203419a42a78556))))) (q (q (q (q (w 0x2b8e17b831a8557 0xc5618e86c50629 0x220418ec8cd1131 0x1d5a573c6a315cb) (w 0x1e943de4ae98c92 0x1eb63d687d08f4b 0x11443fb88691089 0x88c1a747bd84ca)) (q (w 0x2bae18383268fa3 0xcb2576c4330035 0x1ea43fc4aef83e6 0x230445747f984ca) (w 0xec43a94af19006 0x111c239844895e7 0x2bde144827695eb 0x6a57cc8c11005))) (q (q (w 0x17fa4f7c97313de 0x193c3ab45ff8e0a 0x143a57ec56b15f7 0xec41934aff8866) (w 0x2c0e1ed82769603 0xfe456dcadb1195 0x2c1e56283fa960b 0x2bb2429c87110a5)) (q (w 0x1b942874aed880e 0x2c2e45988b09613 0x2c3e3898b0d9046 0x23344404b1187f2) (w 0x2c5639387629627 0xd3a58bc6490d61 0x1cbc29e4b198dca 0x2c762b285c29637)))) (q (q (q (w 0x232a3fbc7f704c9 0x232e3b0831d863a 0x1a5258fc56915e5 0x11f43584b21894e) (w 0x13c40a8853c9647 0x1ec444085f682a3 0x1c1456d8a82964b 0x247c494801a964f)) (q (w 0x2c061818b009253 0x230a594cadf07ed 0x2cb618c8b2b900a 0x1d0a597c8b31185) (w 0x2cce18a8b319656 0x79416c8b070629 0x2cde29886e6966b 0x2ce6291843113f1))) (q (q (w 0xfea59dcac50631 0x112a59ec2c7034e 0x1dac39c4b3f80ca 0x1dae13982710a6a) (w 0xcd25a0c3c70669 0x2d0e38483c71652 0xfdc557caaf117d 0x200c46087e4968b)) (q (w 0x1f9c4598822968f 0x14143d788589693 0x1cdc3734859902e 0x2ce628e8b389697) (w 0x2d362288ab11125 0x22cc42b4b4f8cea 0x2d461e683f890af 0x20425a9c72d0eed)))))) (q (q (q (q (q (w 0xcd4408c8d11166 0x22ac3cf4b558ec6 0x2d6600387f316af 0x178c2f382950cc1) (w 0x2d761d7827696b7 0x2d723f3c8b30fcd 0x2d5c4204b5d8752 0xc5a5abc451000e)) (q (w 0x1b342ee4b5f85ee 0x2d8e181832896c3 0x2b82155c7b10555 0x14f23d8c709078e) (w 0x2d02570c14d0ac6 0x19542f14b658e12 0x2da61e383f896cf 0xcd25b5c6d50669))) (q (q (w 0x2dbe3848b6d85ee 0x2dc61d583b304ed 0xfa25b9c1e50bbd 0x2dd60d1819d06f2) (w 0x36a3d3c7a90f4d 0xa4413b47a9860e 0x299c194832707b2 0xc243734b778606)) (q (w 0x2dee03d844a96f3 0x912575c0f315d5 0x2dfe30d8b7d83ca 0x2c025c0c30904ed) (w 0x1c8439f4b0181ea 0x2dbe1e38b6e9707 0x29d25c2c72f0dcd 0x18d44e44b87872a)))) (q (q (q (w 0x2d143a14b899382 0x2e3656283f69717 0xa3c3584b8f8632 0x1c3c5474b918d72) (w 0x1ac45c88662951f 0xacc12782309727 0x2e5639a8276849f 0xfec5cbcaaf0e81)) (q (w 0x9225ccc3950dea 0x18f43a04b9b85b2 0x2e7e34c8740973b 0x1f225d0c0dd02f5) (w 0x18d45cc47c98f5e 0x39c4814ba385b2 0x2e9e42888c2974b 0x1e7e3d0879f000d))) (q (q (w 0x2d2a3d0c14b033d 0x1fe444b4b4b89da 0x1ad25d4c3990712 0x11ac39f4bab8c66) (w 0x2ebe1818324975b 0x205a3f6c7af0fd9 0x2ec619a88178f5e 0x202a571c0ed15c5)) (q (w 0x2d6413247af8f5e 0x2d661008bae9017 0x9925d9c35716c5 0x1b342ed47f38fe6) (w 0x21064208450976b 0x2ede1d683a704ed 0x227a5dccaaf0e91 0x1b7c195489f9142))))) (q (q (q (q (w 0x2ef60a6853c9777 0x2dfa5dfc7330b3e 0xfc1934b7f85b2 0x2f0e14883269783) (w 0x2f1637d80ed0635 0xc3a5d2c0ed1749 0xd5c5d740d781ae 0x2f1e1ab8a66861f)) (q (w 0xcea5e4c6570bc9 0x1d8a5e5c709020e 0x2d065a08bcd8da2 0x1e663cd8799000d) (w 0x1fa23cdc3d51795 0x18c45ca47e99142 0x7340e88bc4972b 0x1ccc2cf877e9797))) (q (q (w 0x2f460a6845e979f 0x1de23e1c8b30f85 0x75c1274bd38e5a 0xcec3658332849f) (w 0xcee17b83388667 0x2d0c1e386c51715 0xe543a04bd58e42 0xb645cc4bd78dea)) (q (w 0x2f6e1f1877e97b3 0x3025eec14902ed 0x1b443a14bdf811e 0x200c45f8be18632) (w 0xbac06047ab8f56 0x22fe1ee877e9007 0x1bd4463880917c1 0x2f9646687e297c7)))) (q (q (q (w 0x33c0ce4be7901a 0x2e365c68316819f 0x1cfa5f4c3cd0ec5 0xdf43734beb8c6a) (w 0xf34535437f86fe 0x1144558886297db 0x22fe39a88be90c7 0xfea056c2bd0159)) (q (w 0xa441dc4ab185ae 0x1d7c18e869e97df 0x268428c89a297e3 0x2fd655d831897e7) (w 0x2fde1fc8adf0665 0x2fe650d85191411 0x28345fdc51913f5 0x2cb6596874097fb))) (q (q (w 0x1c5a5ffc5191415 0x12a45e8471786ae 0x101c54581a3033e 0x2f462c985c49517) (w 0x30062f3847d0bc9 0x10c4601c5191439 0x1fb41224c059416 0x302620b85e2980f)) (q (w 0x27ea605c0350895 0xd7438d4c0d81da 0xe6c0da83fa981f 0x2ce42188bfc9823) (w 0x1c5460287891827 0x20344668874980b 0x30560d383f6901b 0x17725f4c58317d1))))))) (q (q (q (q (q (q (w 0x306618d8c178daa 0x3da465c8cb0d3d 0xa241924c1b819a 0x307614787510dbe) (w 0x30a60fc0ab0341 0x199c3af4c21814a 0x1d7c18e86a29847 0x309e45988d0984b)) (q (w 0x30a6133826b07d5 0x5f2615c5d30c0d 0x1a1c13b4c2d811e 0x30c65978878985f) (w 0xc3a619c58f0a15 0x142a5e0c3031782 0x143a61ac4ed0b12 0x30e608e8c3789de))) (q (q (w 0x24aa61dc11d13dd 0x16643bd4c3d8212 0x1d0456e8880987f 0x1bc42e886350bf2) (w 0x17c030834e95bb 0x310e25386929883 0x311633886730f79 0x2b9634f8ae50bed)) (q (w 0x2272623c5d30c09 0x17e4442869f1166 0x1c843338adc9893 0x199c31a8c4895bb) (w 0x160c5364c4b8ba2 0x29c6538869e8b07 0x1732626c6cd0bed 0x1d1a627c565099a)))) (q (q (q (w 0x21e25d3c4ff174e 0x5140af48799166 0x309e6138884828b 0x17a2612c7211849) (w 0x228444343238646 0x172a628c5fb110f 0x163c2e54c538b26 0x159c2e64c55898e)) (q (w 0x16242b085c698af 0x22065f2888098b3 0x21ea5f2c6350e81 0x1e4c38e487b9142) (w 0xc9c1b88bee98b7 0x8ac1a54bef8652 0x22c659788b098bb 0x177a597c14b0701))) (q (q (w 0x31862e88c5f881a 0x318e01980350659 0x2822632c0810891 0x8c2633c6e90dda) (w 0x31a615d834900ba 0x27fa635c6490ea1 0x2bda636ca050cce 0x15c3034af7856a)) (q (w 0x1cfc55086a498df 0x31ce01b85e698e3 0x14423d3c7a7000d 0x187451a4c758b22) (w 0x136c0614c778c3e 0x31ee05281a298f3 0xfaa63ec0a10185 0xf845814c7f86e2))))) (q (q (q (q (w 0x320613883b89607 0x172a641c2050651 0xafc1a54c858962 0x299c15d834e990f) (w 0x1cc413b8c898606 0x32362e885f89917 0x31fe5338c8918fd 0xca2647c4350891)) (q (w 0x16442864bc39786 0x324e333869e9923 0x23ca64ac6650efd 0x20a264bc2d905ae) (w 0xeec1a548299056 0x326e5818a669933 0xbba64ec03b02f9 0x2ddc63f4c9f8512))) (q (q (w 0x328618183271912 0x12ba651c7210e85 0x13642244ca5814e 0x15402c80ba994f) (w 0x4400480f69953 0x32b602e834a9957 0x3022442c8b31109 0x174c30148b38c96)) (q (w 0x1f5e41587d69813 0x2fa2657c7210ec1 0x2c341fc4be98e42 0x1dec3408b949963) (w 0xe6c4884cb38efa 0xf345824cb5948a 0x1b6c2f44cb797d2 0x9dc1ee877a9973)))) (q (q (q (w 0xa4c1044cbb972a 0x1640564cbd8076 0x31a60eb8c68815b 0x1ce265ec1d51979) (w 0x18b434a47398c62 0x1a36316868c8d2b 0x1a3a348c62d0d21 0x102c2ea468f8c5a)) (q (w 0x13ce20484f28bab 0x8c220fc405083d 0x75c11a423183ae 0x8ce0eb8232846b) (w 0x197a349c62d0d25 0x18ac330465f8c56 0x1976315865c8cc3 0x822331c62b0cc5))) (q (q (w 0x754103420983aa 0x2c863168b20840f 0x2bda06bc37d01ad 0x18b4621437d83aa) (w 0x191e311864695ef 0x190a322c6230c89 0x73c10d46438c46 0x8760e7821c8437)) (q (w 0x1052180c1d10601 0xffc214441587fa 0x7b60e681ec8853 0x19da209c3fd0825) (w 0x189433a46778c4a 0x7be0e681ee8ceb 0x2b4a0f8c1cd03e1 0x1bec5714ad38242)))))) (q (q (q (q (q (w 0x2f061ab8bc095c7 0x1d8a621c7051505 0x1c2456a4cbf8dfa 0x33061ac871a95ab) (w 0x30725f4c70717d1 0x70c5454c1d875e 0x312e3068c4a9517 0x2d5256ec60d15b9)) (q (w 0x1c1c65b4b558e12 0x31163128c44996f 0x2dda537c2b714dd 0x1e8c0034b779912) (w 0x1e3ce80068f47 0x992065c7bb0195 0x1fc4132479d8fde 0x9963fa82648f77))) (q (q (w 0xc02158c7fb0561 0x20641b743018ffe 0x1fbe41e845086df 0x11423f8c83f08a1) (w 0x211422847f59086 0x114642384508ff7 0x1b623ffc8a70db1 0x23343ea46d99152)) (q (w 0x32e46080ca8fab 0x1ffa1b7c8c106dd 0x22843db47ff9182 0xac645082b08f6f) (w 0x1f4a3e3c8710f8d 0x20ac3dc47d39056 0x206645c88328f73 0x1fba3cec8b90f39)))) (q (q (q (w 0x22ec00347ef9172 0x1eee45d87ba800f 0x1f6a3f8c8bb0fe1 0x22ac3f047db9156) (w 0x20ae455882e8fc3 0xc02417c8ab106d 0x225413243019156 0x1fd644a87f484cb)) (q (w 0x1ed23d9c8690f65 0x21a43e647b590d2 0x20c643488308f9b 0x2132419c8691071) (w 0x21a442e483790d2 0x20f643488669073 0x1fea3d1c8690f45 0x116400d47fb90d2))) (q (q (w 0x1026204801a88b3 0x6a202c4050035 0x279c00d483f929a 0x101e203801a9087) (w 0x6a205c40b0035 0x117400d445588aa 0x21164c1801a88bb 0x6a423c9df0035)) (q (w 0x27cc00d484d93a6 0x219e4fb801a90bb 0x6a434c9eb0035 0x26e400d487193ae) (w 0x22864f1801a912b 0x6a453c9db0035 0x239c00d48a9933e 0x6e483801a9157))))) (q (q (q (q (w 0x117a00cc01908bd 0x3c22f48b992a2 0x5600a845e801f 0x175222fc96b1171) (w 0x76406b45d583b6 0x72e0e5883e81af 0x102a41fc9691085 0x250c422440b83b6)) (q (w 0x21164b088469087 0x2172423c9551099 0x25ec433484d92ee 0x219e4b7886890bb) (w 0x2252434c95910e1 0x259445048719296 0x22864ae88a6912b 0x22aa453c9471151))) (q (q (w 0x23fc00d48a991be 0x22ae3828c4a8037 0x29ba45cc70515b9 0x79460c48bb8022) (w 0x233658783fa9183 0x246246fc3cd1621 0x202a473c393072a 0x78c483c2fb05f2)) (q (w 0x8224a6c3150632 0x25461948bc3006a 0x3c00a801913dd 0x21dc2ee4965949e) (w 0xfec366882112d7 0x1be40f286351746 0x106c22549838c36 0x20824dcc4d9133f)))) (q (q (q (w 0xe4c2ab83fb0f56 0xc5a4e9c0ef0df6 0x230c3d78879182e 0x186c31a87411192) (w 0x2f924ebc6f503ca 0x134c35849db8de2 0x2bc418c49df8c96 0xd324f1c2f70e26)) (q (w 0x2c341fb49e79606 0x27ce1c988cc93d7 0xf344f5c9eb0e25 0x1bb437589fc93ef) (w 0x9fc23587bc94df 0x2b762ee85df0c46 0x2d4c3bd82c107cd 0x199c4d44af18e5a))) (q (q (w 0xf144e74b0d935e 0xb745884ba3879a 0x2c3e5878a649623 0x2f964e086191391) (w 0x30664fe86191409 0x312e30786191481 0x330e1ca839b1205 0x331637486eb1471)) (q (w 0x176a663c4c70b85 0x8943024cc9881a 0x201c43d85dc9997 0x186c4eb83170d9a) (w 0x333631a81e50df2 0x312667cb07062d 0x1d4a668c09109a2 0xe544c14cd38dbe)))))))) (q (q (q (q (q (q (q (w 0x33324c1c1bd05b2 0x1d824ebc9d70da2 0xfc1924ccd8cca 0x335e416841299ab) (w 0x17742ed87ef03ce 0x1c8c2a4854d0966 0x276c3a486a50d9a 0x209443b8a7f113e)) (q (w 0x1bc430d83fb1042 0x5f266cc2d90c6a 0x1cfa66dc32d197a 0x21dc53f85dd0d9a) (w 0x139c5ab4cdd8de2 0x6f466c4b5789d2 0x83c10a880a99bf 0x338e396877a99c3))) (q (q (w 0x17e2672c1030f3d 0x339e2e886670426 0x114258ac5751629 0x211a674c4b3096e) (w 0x1b7c3aa4ceb81e6 0x23c048832b0cbe 0x143a676c17d197a 0x84c6464cef8dba)) (q (w 0x33ce1828b2e99e3 0x33d61ea81071511 0x281a67bc2d907f5 0x189434f4cf98a4e) (w 0x7341224cfb8c46 0x13b45704cfd839e 0x36a570c72f0b3a 0x52418384ef0236)))) (q (q (q (w 0x223c3234cff81e6 0xbfc19b4d018ff6 0x28da682c1031a07 0x197a683c61f0c36) (w 0x166c4b24d098902 0x343639887529a17 0xe961d282651035 0x82240dc52319f1)) (q (w 0x84c2fd4d0f8512 0x1d9a689c5d11a23 0x2a2268ac3d50af6 0x142c287857301fe) (w 0x1c246734d178e12 0x3466240875299cf 0x259268dc42b14ed 0x143468ec5a30b3a))) (q (q (w 0x2d464148b509a3f 0x348621585a30a15 0x2b9e3338ae719cd 0x174433387050bed) (w 0x339e21084311486 0xcd2691c523140d 0x5442e4d258da2 0x312693ca57001e)) (q (w 0x31f2694c08b00f6 0x199c2fb4c7d80ea 0x23c05d4d2b8ba2 0xf443b14d2d8142) (w 0x74c2ee895e87a3 0x42c6724d2f839a 0x34c6083833699cb 0x602568c12115a1))))) (q (q (q (q (w 0x2a22699c8d70fae 0x18d42ed4a899526 0x100c4ee89f11a6b 0x1d045284d3787fa) (w 0x276a69cc6230c52 0x4c41994d3b8e42 0x34fe314873e9a7b 0x1d0a57fc12115fd)) (q (w 0x31f44f74d418e4a 0x4844f74c7d9a52 0x49461d4d438236 0x35162a48a069877) (w 0x351e15082a30ec1 0xcb4195830306c1 0x352e091850e9a93 0x188c3f7888d0c89))) (q (q (w 0x353e218850a9a9b 0x2d4a6a8c27f0c89 0xf8c6714d538f06 0x355e3c18ce29aab) (w 0x34fa6acc6d50bf5 0xe246a04d3f8c46 0x118c5da873e9a83 0x1342fd4d5b8c7e)) (q (w 0xa8c14f8c8c809b 0x357e43d88b49abb 0x1326b0c03f0411 0x16943bd404d8096) (w 0xcd26b1c72d07c6 0x19e435c4d658776 0x35a62e885da9acf 0x1d7a669ccd30655)))) (q (q (q (w 0x32fa6b5c6290c4a 0x1ad26b6c3c10e52 0x10c43014d6f89ba 0xfda6b9c6791ae3) (w 0x2ed43a04d758782 0x35e602184049aef 0x35ee1c483bf07ed 0x3c00c80151089)) (q (w 0x79c036824a9afb 0x360637f8c8c9aff 0x1f146c1c7e90491 0x361633c86088f8b) (w 0xd4a6bcc1d51af1 0x15cc2884d878246 0x362e372850c9b13 0xe926c6c4211b11))) (q (q (w 0xf241fc4d8f83c2 0x364e39487609b23 0x2b3a6cac67f16a5 0x3026cbc3af0ca2) (w 0x101a6ccc0a70996 0x223c3214d9b8032 0x225c33a4d9d8ff6 0x368641788409b3f)) (q (w 0x35d26d1c00f1089 0xb443fb4d758712 0x8ac3024da58592 0x1e0c6cb4da78cfa) (w 0x3c00a88689b53 0x31f26d5ca150032 0x20741eb4c7d8382 0x144c370860287af)))))) (q (q (q (q (q (w 0x92240ec4310cf2 0x36b61fc8b499692 0x31a46d7c6db0efd 0x19e46c2881d0c06) (w 0x30ec286481d8862 0x3616219850a98d3 0x36c621981250a1d 0x1d926d9c82907ed)) (q (w 0x2b6c3b2c7670d8e 0x1cc43aa476787f2 0x36de091893a9b6b 0x33c46dccc270ec9) (w 0x34742884dbb8e12 0x1d42244d1d9a86 0x2a226dfc4dd1b7b 0xfe440f8a8994f2))) (q (q (w 0x370e3868cf09b83 0x1d8a6e2c8810491 0x30c42ed4dc79526 0x1bc431f84630e7e) (w 0x33c424a85fa88c7 0x84c38685d10c22 0x3fc21085109b93 0x373621884489b97)) (q (w 0x29f63cd881114f9 0xf1c5a2cb451945 0x374639887509b9f 0x338c5a982c11975) (w 0x2f041044d979b2e 0x31fc6148357175e 0x205c4454c7f978e 0x37561f28cb29ba7)))) (q (q (q (w 0x2e2e2a8839b1715 0x1fea5cbcb9707ed 0x34126ebc5770aea 0x15d44204dd99022) (w 0x10b430445758aee 0xaac3f145778cf6 0x295c00c8d268557 0x376e38487609a4f)) (q (w 0x368e51980151b45 0x377650585a51255 0x29e45a0ca931681 0x1e1c38a4ddf8e12) (w 0x378e33287649bc3 0x17ea6f2ca9314d5 0x174438682131b8a 0x1f1c09e4dc58c22))) (q (q (w 0x2b026f4c8151bcf 0x1e045674deb8246 0x37be3c08ce29bdb 0xc926f8c6350d49) (w 0xca26f9c1d903aa 0x1b843034df58dbe 0x15244e64df78a26 0x37ee43b85da9bf3)) (q (w 0x366e21584331b35 0x34426fec5231255 0xf1c5c54d118e1a 0x337a5c5c6f10e42) (w 0x32f40b94cdf8736 0xb940604dff8656 0x380e2918a0a9c03 0x1fda702c81b0f0e))))) (q (q (q (q (w 0x190424884bf106e 0x1cfc2d982fd0c7e 0x21bc19b81851a7e 0x235440b87d714fe) (w 0x73c10688d7119e 0x1bc43908a7d14da 0x1c241ea81070af6 0x12fe29189ba8923)) (q (w 0x173c39e823d1991 0x181c1fb83f90886 0x27fc41488770862 0x84c46b88cf0a92) (w 0x29f453684910416 0x12461ea857b0de2 0x124439ec5231411 0x148c4fe44918d2e))) (q (q (w 0x235629188e8906f 0x12fc41b849109ba 0x37f41ab878d1c0a 0x5443344919036) (w 0x19da664ca4b0032 0x83466c84b31752 0x33ec352869f0426 0x227c1998d371a5e)) (q (w 0x20844128a7910ee 0xb6431a83f9103e 0x28125d4c6f10c36 0xf145d48d3f8a46) (w 0x12fc41b873d020e 0x3702702c7590f02 0x41c2bd8d3f05b2 0x380c25f870907aa)))) (q (q (q (w 0xd5c2488e051b83 0xcda248c81b1bfa 0x2a22703c81f14f2 0x271466f4a898e12) (w 0x27044e689c9136e 0x382620c844a99bf 0x5342b68e0b89a2 0x3d4045817302fa)) (q (w 0x70467f887100f6 0x337c66c89050706 0x27244db89c511ca 0x15b62d589c1139a) (w 0x206c66fc7871a7d 0x84c3348c489c1b 0x27fc22885d10e1a 0x186c2a4854d0a82))) (q (q (w 0x1c7c39f4e0f8c6a 0x220c3328a7f0efe 0x1c3410985fb1892 0x18d4378861b0ba2) (w 0x384e29189fe9c23 0x254c3fc4e159c22 0xe6470a85491c1e 0x384266cc2d919b2)) (q (w 0x38464e889e10a92 0x28f438682131891 0x384466c86250c4e 0x2ea41dd83bd0786) (w 0x186c16c87590c6a 0xf0c6c74cd981fe 0xfe41fd8245077a 0x17ec44588290fda))))))) (q (q (q (q (q (q (w 0x29142e8870d0426 0x10c466c8a5112ea 0xc44286850b0842 0x336630d82d90b4a) (w 0x10c430386870461 0x148c67889fe9b1f 0x363c707873f0d8e 0x33f469b83990ff2)) (q (w 0x21dc53f8b1307f6 0x226c44c88290fda 0x1dfc332869f1146 0x8dc1dd83bd0786) (w 0x18d4378861b05b2 0x383c391873e99e3 0x35fc35287a719d2 0x227c2188d371a5e))) (q (q (w 0x144443b8a7f0fce 0x42c4108823104a 0x2ea41fc80ff0206 0x186c16c875919e2) (w 0x2802081c6350de2 0x40e081810b8a46 0x336436e86e10e7a 0xfea5d4cad30b4a)) (q (w 0xe6431e8bb99772 0xd5c5d4883699b3 0xd5c2b68e0d0f02 0x12443c38ad30f02) (w 0x2abc1fd456d9036 0x15441cd8bb89753 0xb6439e86f10c6a 0x10c42884bb9906e)))) (q (q (q (w 0x15b45dc8cde99e3 0x36f22b6c81b0f02 0x13142244bb98866 0x15ac007842b19bf) (w 0xec403d80f519da 0x2bd420f844699db 0x206c1ab84be9a5f 0x219c3c6884c9b1f)) (q (w 0xfe41fb82d90736 0x21741e38a89103e 0x143c2b980ff0236 0x148c4234e0d8a16) (w 0x2a261e38a889c1f 0x1ec2244e118f7e 0xafc1184e1589ba 0x235270bc6070c06))) (q (q (w 0x5ca70ace0f1c2a 0x34a40a682e5176e 0x280c484800f0382 0xf429184dd001a) (w 0x1ec22584190082 0x10ac70788d509ba 0x148c4844e159c2a 0x1e5c70a8e1999fe)) (q (w 0x2b846764e158b56 0x280c48488e90382 0x3c2ce850a99db 0x382a70dc62f0dc2) (w 0x148c6764e0b80f6 0x1e3470c82371c1e 0x1d457a4ced9c2a 0x385650188e9002a))))) (q (q (q (q (w 0x385270cc4dd0891 0x144427685a30a46 0x3856219812115fe 0x282a706c4ef1c19) (w 0x148c4fe8a091716 0x38347074b8b8f1a 0xb6430d8ae69c1b 0x27f45058a0513fe)) (q (w 0x386c70b852315cf 0x382c22484b1098a 0x3836706823700f6 0xf1c30d86671b75) (w 0x27f45058a0513fe 0x36ea70dc5231b77 0x10c42918ae70b5e 0x33b45c588d51c1a))) (q (q (w 0x12442b68d8f1c2a 0x1122248c81b06ae 0x18bc2ea456d8942 0x17560408d2e8b5f) (w 0x235622480370885 0x144427685a90986 0x175400581270a1e 0x33b66e28e129717)) (q (w 0x1084218806f05ae 0x371620f84429b77 0x13b42d484530986 0x34bc029850f0a22) (w 0x20dc6dd8b8b0012 0x2c411b85ab0f0e 0x36ee7028dfc9717 0x2e2c6dd8dc11bf9)))) (q (q (q (w 0x124440d83571b1e 0x36ee40f83f89717 0x3fc70183c71512 0x3706285850f0ae6) (w 0xf1c10986111b59 0x148c6feca0b13fe 0x1b842768e171b46 0x1bc11b82d71b82)) (q (w 0x235426184cf0016 0x368e05882370baa 0x37062918dfd13f9 0x181c6fec06f05ae) (w 0x2bfc69786e100aa 0x37f26d1cda30012 0x368e3c38da30862 0x1b7450481031409))) (q (q (w 0x142c3c085230dc2 0x1bc6764103906e 0x40c2108431106e 0x40e16b85a515a6) (w 0x207c53c8a931a2d 0xf1c70b83f90dc2 0x148c11b8a0b15ce 0x8dc2ea88d50962)) (q (w 0x15cc3038e1a8bab 0x34bc28886e100aa 0x1754004812115fe 0x3702058c2d70162) (w 0xb5c08180b10862 0x1bc5c58d8f1b46 0x2c640d83570922 0x36b2081c21317ed)))))) (q (q (q (q (q (w 0x2c438d44918426 0x335419340b19036 0x2b9e16086908bab 0x37b25c5cce316a6) (w 0x13442224cd59a32 0x40a676c07b0832 0x2c9c1fc4d17820e 0x2c438a4b278e42)) (q (w 0x14c439c40b19036 0x10cc09285109b1f 0x370627784089b47 0x1d7a6fec41f0889) (w 0xc0c6f54e058e42 0x2c60de80b09c1b 0x385617280a50181 0x15ec70dc3cd0ecd))) (q (q (w 0x387e44288229c3b 0x27e2710c3570e35 0x2c60588e238a46 0x1c52712c4210891) (w 0x128c3494e278f1a 0x36461668d909c53 0xcda715cd5d07f1 0x10a2716c107078a)) (q (w 0x85c19a4e2f809e 0xce2718c70d0786 0x1e8c6728e338432 0x17da71ac7f70fe6) (w 0x30271bc48f0916 0xfea018c0c30062 0x166c28542d385a6 0x38ee14281ec9c73)))) (q (q (q (w 0x38f608383c50665 0x180a71ac70d1c69 0x172a71fc759180a 0x390e2cb8e418982) (w 0x2fc2722c7ff119d 0x2fc638286670e42 0x276a723c78f0e31 0x1c62724c8cf14fe)) (q (w 0x5bc04e4e4b8f12 0x30c14680390906 0x1c844654e4d817a 0x10c461c48cb8c6a) (w 0x39462b98cbe9c9f 0x2e9a729c6490e9d 0x13fa5d3c6cd0da6 0x176c367887d10a6))) (q (q (w 0x1d1e3788ba70e8e 0x31ba43ec6330bd5 0x192c2f54ba780aa 0x395631985da98df) (w 0x395e4c586191325 0x18415f86010465 0x396e3c687189cb3 0x179272ec6670ec9)) (q (w 0x180a72fc64d0402 0x174c2f24b399672 0x398e2e985e29cc3 0x399605282b30175) (w 0x210a643c2c1190d 0x8bc6154e6781e6 0xc0c6568bc69cd3 0x39ae61385f8995b))))) (q (q (q (q (w 0x2ce2736c05d0465 0x1c146114e6f8ba6 0x17443788d349847 0x39c6229856e9a6b) (w 0x1a72739c4310885 0x199c611831d863a 0x1dec6438b949ceb 0x337273bcb030efa)) (q (w 0xacc1194e7983ba 0x39f626c86ba9cf7 0x2a5a0adc15b0301 0x1bec39085570742) (w 0x39fe6138760952f 0x320a5acc3ad16b1 0x164c63f4e8181ea 0xc0c62081250a22))) (q (q (w 0x174430685dc98ff 0x399e07a8e669d07 0xcd2742c4d90b95 0x22b2743c1cf03a2) (w 0x174c3734e8994f2 0x3a361ca89d69d17 0xfe2747c51913a1 0x2e7c3b04e91878a)) (q (w 0x208446788bd07ea 0xbdc1ca87ff114a 0xf1c39084030802 0x3a4e340877c973f) (w 0x176a74ac4d90b85 0x1e4474a4d5f9abe 0x357e6af87129d2f 0x71c74cc4db0b89)))) (q (q (q (w 0x3a7626f85c89d37 0x14944e84e9f8f22 0x3a8e21686029d43 0x19e43bb4ea58d0a) (w 0x2a1e04b8a869d4f 0x3aa633f85950ef9 0x1c4a755c0ef0631 0x3ab639087ff115e)) (q (w 0x111a757c5990ef9 0x169c3be4eb18862 0x23546e24eb38cfe 0x39f426c864f1b8b) (w 0x100c1fe8b729d6b 0x2dce603887e87fb 0x172a603c4310c11 0x1ebc43f4eb78992))) (q (q (w 0x3aee215850e9d73 0x3af64e8852313b1 0xc6275fc5971d6d 0x1c52760c8a51002) (w 0xbdc6984ec38f1e 0x3b1e29f84fe9d8b 0x2a6a764ce0707ed 0xb5c1fc4a9b8b46)) (q (w 0x3b362188af49d97 0x2b52767c6650bed 0x1c3c42c4ed18e42 0x27541e28115151e) (w 0xffc2cc8591124e 0x3b4208ac5730802 0x27d438487211c8a 0x100c2008573022a))))))))) (q (q (q (q (q (q (q (q (w 0x17da08ac6f505ee 0xffc3338c43184e 0x1bc469b48598806 0x1e4c38a4a8f93ba) (w 0x3b56414887e9da7 0x1712642c1a71909 0x1cfc0d384b10a7e 0x226c46283f90d4a)) (q (w 0x21fc43b887b1052 0x277437886351a6e 0x106c2f34d3793e2 0x141276cc2051daf) (w 0x249c2c989d5021a 0x260416c83f9035e 0x23441ad882910ae 0x454768899d11ae))) (q (q (w 0x1c2420083ff078e 0x3b1208ac57313e2 0x1e2438a450587aa 0x3b6e0e285ca90af) (w 0x3b7609084390a21 0x3b7e1e281b307f1 0x1a4a42cc61510b1 0x181c301822d0956)) (q (w 0x128427680149dc3 0x112457a850f0a22 0x3b82771c05500ba 0x17463a85111da6) (w 0x1792770c43b0c0e 0x3b8c3034ee58c92 0x2e7e37a8b9e9dc7 0x277430d81151a6d)))) (q (q (q (w 0xb641e389f10e42 0x27767148448822b 0xcda69bc1c30b8d 0x27d2773c2f7078e) (w 0x2b9c3bd4ee98cce 0x2aa44c04ae78eee 0x205c5b2485990b2 0x1bd418c4eeb9116)) (q (w 0xe4c18c4eed85ee 0x310c35f87129ddf 0xfda778c703078e 0x2ca47624ef3836a) (w 0x3bde2c98ad09deb 0x171277cc2f70631 0x6bc1fb4efb899a 0x1c4a77fc3c51dfb))) (q (q (w 0x16442e14f01915a 0x37463248dd09e07 0x1982782c2b50d6d 0xe0c0bb4f078536) (w 0x3c2e2e985e69e13 0x2c6a786c5970b89 0xf1c1fa4f0f8b12 0x3c4e57c83189e23)) (q (w 0x100620184011d59 0x2e7a201c42b0a15 0x27c44f48b9f8e12 0x1e243c7879313ea) (w 0x2e761cc8b9c9d5b 0x3c562b381c30b89 0x3c5e750871513d9 0x198276dc5991db5))))) (q (q (q (q (w 0x21644f44f198532 0x385a42cc9f10e42 0x3a3c4ea8ee10862 0xd6c4c081150ba6) (w 0xf1c42c89e10e36 0x27d44f4899d0e12 0x1e243c787931d5a 0x3a844f689b71e2e)) (q (w 0x216654789f0822b 0x2c21fec6f907f9 0xb6435149b78a3a 0x3a3e1ca8748951f) (w 0x17ea756c395062d 0x13bc5654ee19626 0x10c47718e169e2f 0x3af278dc5d31dc7))) (q (q (w 0x2440624115822a 0x31aa26bc4d71d7b 0x365a78ec72d0762 0x6e41fb4d978f06) (w 0x3c86276850c9e3f 0x972791c4d90895 0x1e44574425d844a 0x3c96112834e95d3)) (q (w 0x3652793c4570b51 0x1f8410e4d958b2a 0x3cae1f183529e53 0x211a796c39507ed) (w 0x280c00a800f0032 0x33ce1ee8cf29e5f 0xb9413b8b95176e 0x10ec6e04f3185d6)))) (q (q (q (w 0x2b626e0c5110a1a 0x1a4a56cc43b0142 0x14b42284f338572 0x10c1034f3588de) (w 0x17ec154821a9e6f 0xd6438e4f398bee 0x32962628ca49e77 0x3cf636286bd066d)) (q (w 0x36d613b8b711b69 0x38e07180f10f4d 0x3c3a067c0cd019d 0x552078c55f09da) (w 0x133400a415586f2 0xc8c3aa43798982 0x2f4a191c6e10dba 0xdc413b4f0f9606))) (q (q (w 0x3cfe3a9874f0532 0x3326525800f1991 0x38e2483c9070631 0x10c46154e3989da) (w 0x3d0e14287489e83 0x3d1616184ad0d21 0x2be41cf8f43062d 0x2f9c67e4f4394fe)) (q (w 0x25e416c861b16ca 0x73c3c9878912da 0x26dc4ad4be783a2 0xd5c4a485d717ce) (w 0x3ab25f3c35b1282 0x3ab637a81cd03a2 0x256a449c8930ce9 0x4943e84f478a3a)))))) (q (q (q (q (q (w 0xe6c0d589ea8fa3 0x3d2e29389709e93 0x25c47a6c52512a5 0x25c27a8ce211e9f) (w 0x6ac1fb4f538a3e 0x311e1158c469eab 0x254a7abc52712b5 0x174c6b944e589ca)) (q (w 0x3c0653c8f009eb3 0x25c438a878f1e9d 0x43419c4f4d9e9a 0x3d761008bc89eb7) (w 0x3d5a7afc23706c1 0x1c547abc9711e9a 0x2b660398ad89ec3 0x39aa7b1c5d31ae1))) (q (q (w 0x74c0e78c430cce 0xfe456f8e869cd7 0x3d2e1ad8f4a9d0f 0x256c7a5871b1ead) (w 0x6f47434f4b9e9a 0x25e44b683c705b2 0x149c4b887810f1a 0x3d444a48f4b1282)) (q (w 0x3d2e7b08f4d12b6 0x25e26dccdb90bf1 0x1c0c38489710f02 0x3d444a48f611e96) (w 0x259c78d80b09e97 0x1c344b1870f12ae 0x2aa44a0878912b6 0x3d444a4870912f2)))) (q (q (q (w 0x3c6c4af4f4d8e2a 0x3d444b3871517ce 0x18547354f5786b6 0x25e44b68721078e) (w 0x3d444a487890f26 0x25047a68f4b12ea 0x258c38a8e6b86b6 0x16946e54f579eae)) (q (w 0x2c4c48e83390bf6 0x3a1c3f183c514f2 0x1a5c16c879719fa 0x25240e981d1039e) (w 0x3862743cf4b1ea2 0x91c2fd80650842 0xb5c3f4888711ba 0x25e45b287b11026))) (q (q (w 0x1c54743896d0f0e 0x74c0e681d1039e 0x3d5c4ad81bd1e9a 0x3d444a4835b1282) (w 0x33fc69481ca9c33 0x23f456881c109ba 0xb5c1cd857311ba 0x2d0c48e8b55058e)) (q (w 0x1c8453e83c70f62 0x18544b68de112f2 0x25240e881cf1c32 0x25d41ad89411ea2) (w 0x3d5c4ad81bd1e96 0x3866408876091fb 0x73c3908b65078e 0x25d47a8894903a2))))) (q (q (q (q (w 0x3c6c4b14e879e96 0x3d5c4ad80b111fa 0x3d444b3835b1282 0x144a47ec71b0a02) (w 0x14327abc77f0dba 0x15cc6114f618dba 0x93c0528c789ecb 0x69c03088dd0462)) (q (w 0x1814301806500de 0x247433282430f62 0x174c2c18e8705b2 0x257c4b1897912da) (w 0x2f9c73587890f26 0x25047a58975039a 0x235c40987e906b6 0x255c0868339102e))) (q (q (w 0x25247a6871b11fa 0x1c540e881cf1ea2 0x23764b587e48b07 0x23f44ab85831e8d) (w 0x2be475645839e9e 0x256a47ec583128a 0xfec0de87150f12 0x37844b6491d85b2)) (q (w 0x229248ec91d12d7 0x20040e981d109ca 0x251437a8ead0e42 0x208448e89790b06) (w 0x23f428f8971072a 0xd644a08583128a 0x25220e9c51f12e2 0x7440e781d31eb6)))) (q (q (q (w 0x1c4a0e8c8fd101e 0x11dc22541d38c3e 0x23f623b85e289cb 0x147c4b881d10e35) (w 0x247633c8e3e83a3 0x197e242829b0cbd 0x103421084b10885 0x160c5e5894497cf)) (q (w 0x74476189749797 0x1ebc44541d19e8e 0x30861708c209cd7 0x2cba743c3cd07ed) (w 0x7447a94f478612 0x1c0438d897083a3 0x4ec1fd4f4b83a2 0x2be43f488210486))) (q (q (w 0x73c1ca8ead100e 0xb642c18945039a 0x25247a583591282 0x74438089710e1e) (w 0x3ab455a89749d5b 0x1c044b8870712f2 0x1c1c4bc896b03a2 0x7460e8870112e2)) (q (w 0x17324b5c52312b5 0x1d0a4b8ce7d167a 0xe542a487211192 0x25d44ad89790f5e) (w 0x1e343c987871796 0x160c4a286fb0e2a 0x106c0e5495b92a6 0x3c6c7348c39088e))))))) (q (q (q (q (q (q (w 0x185403289630862 0x2dfc67e824312be 0x259c0e7823705b2 0x255c2c18945039a) (w 0x1fa44ad896d03a2 0x1e244b541cb900e 0x33044a48b6f12f2 0x160c4a281cf0e2a)) (q (w 0x25044008a7912a6 0x2f2c4a941cb8396 0x108462841cb8396 0x134c35d41cd9026) (w 0x184c38941cf8c9e 0x160e2c8850a83a3 0x3d3a201c58f0805 0x309c61141cb8396))) (q (q (w 0x71c26d8d289283 0x25262428f06928b 0x36024a9c3571959 0x1e0c78e49578c1e) (w 0x257e0908ad892b7 0x34524b1c6231e69 0x183469549678e12 0x25b63968cd492d7)) (q (w 0x22ea4bac1b11b21 0x1c0c4f148bb88b6 0x278e3118d0092f3 0x118a56cc3c71bbd) (w 0x6cc70e446388ca 0x100637e8400967b 0x27ca5e5c6131de1 0x1bf44fb49f38dde)))) (q (q (q (w 0x2c3e3818b0e93ef 0x237a460c6f91181 0x1bc46bb48df8dfa 0x31463788d5a984f) (w 0x3ad2656c2d519b1 0x99c1794cd58f22 0x2c07e42f185e2 0x18446e140f981f2)) (q (w 0xbce382896a81fb 0x25e24b5c78112d9 0x1ba4200496d8dde 0x25e62328c508803) (w 0x34ba628c35718fd 0x23d263fc4470082 0x27ba66cc99500fe 0x30da67ec99500ee))) (q (q (w 0x1c146dc4c37819a 0x79437c85de9a03 0x197c0be4d158ba2 0x31c026880a8cbf) (w 0xc6c18b82a106ce 0x1ebc5b68339048a 0x1c3417b88170fda 0xc5a405c1cb0426)) (q (w 0x1ebc405824504fa 0x202e10982f70fda 0x357415682ab0489 0x3f4109870d0c22) (w 0x13406387a28557 0xc6c2ef8339005a 0x1f8c57c887714f2 0x45417b86f90fca))))) (q (q (q (q (w 0x79438685d1065e 0xb60e582130c22 0x1ebc40580210635 0x86197811505ee) (w 0x104c39184e90db1 0x11ac34c8d510f46 0x177c2ee8add004a 0x914024802110fe)) (q (w 0x20c4446802d048e 0x45437c87f70f3a 0x18442fd8dc9065e 0xaac2e8870d0426) (w 0x3f431281e505ee 0x13ac36c40258396 0x2d5c36c402d8e56 0x353441587250826))) (q (q (w 0xaae0e5846b1082 0x1b643cc84e719ad 0x94155872b005a 0x1774235869904fe) (w 0x1be4010887f0bbe 0x18946e4832f022a 0x91c024824501fa 0x1c3410986110bf6)) (q (w 0x2d4a010c1cb0ba2 0x1e2c74e40258f0a 0x91e17586ba805b 0x5f400581c302ad) (w 0xaae65e820902f6 0x139e397856315e5 0x177a275c5af0dcd 0x1b6637c831b1d72)))) (q (q (q (w 0xa84395cb6b0bf1 0x28cc6be47998546 0x223639686e69017 0x2b7632883af0ead) (w 0x176a5abc0470435 0x13b42894b6b8c6e 0x34ae3b486e699af 0x30ba5b0cb6113b5)) (q (w 0x1d52617c60b0c5a 0x16442894d4d8ad2 0x134c2b385c89aa3 0x230643b88c09ab7) (w 0xb4a6aec3990e85 0xf9460f42d38376 0xbdc70383f4983f 0x14426bbc3c70e12))) (q (q (w 0x14426bec05d00c2 0x1c4a6c0c05300ae 0x46c6e04aad955a 0x364600b800b0b26) (w 0x1d7a6dcc4311869 0x6726e1c7270afa 0x16043de4ddf838a 0xfd2703c1cb0afa)) (q (w 0x29ca70ec8c91052 0x13240074a7385f2 0x1e146aa4e6989aa 0x31160e58c449aab) (w 0x33824a6c1cb1299 0x72c0034ce18396 0x1e9e0e587a6800f 0x1e8a3cfc1cb0f3d)))))) (q (q (q (q (q (w 0x72c3fb47a38396 0x1fe60e587f88fef 0x1e723f9c1cb0fe5 0x72c3dd479d8396) (w 0x9960e582648f77 0x36923dec1cb0f79 0x72c1d24da58396 0x33960e58ce4874b)) (q (w 0x241a71ac1cb1c69 0x72c07149078396 0x72e1e68efc81c7 0x261274ec5231309) (w 0x3ad64ca8ead8a4a 0x3b4c75cce9d1311 0x3bf675689951de3 0x1b2c5e64f079326))) (q (q (w 0x28243c68a04979b 0x19b43388a409e3b 0x2f340d98b8e9e6b 0xf342bd87630d7e) (w 0x3d2c0768cf89e97 0x3d3666089ba99f3 0x1f2c13281df1d3a 0x6040c28147055e)) (q (w 0x37c072812f1d8a 0x6cc2bd83cd01da 0x1e8c3fb41818c4a 0x1f5453c81808f97) (w 0x1d940d983f7103e 0x15ec3b18729162a 0x2e3467c8f4b079a 0x1d8c35f8bcd0366)))) (q (q (q (w 0x2e3a0c0c3cd0af6 0x7945c647d581da 0x8946034b15932a 0x272c7b18a37162a) (w 0x26ea58aca191486 0x2c546608b8f01da 0x1c1c38286fd0e12 0x1d9433281810d7a)) (q (w 0xf340d9857b179a 0x283c0f2898699f3 0x1c6c1a28aca9d8b 0x10c459c86090dc2) (w 0x25fc0f289c09e97 0x384c7378ec51e96 0x1c2458a8cf9171a 0x1af438387050dfa))) (q (q (w 0x1d945e686650302 0x6060d9857b079a 0x235a58ac6950d69 0xf340c08cf99b66) (w 0x55c0bd41818366 0x36ce005803f0076 0x3b160f787a30fb9 0x3d2e3f987e10435)) (q (w 0x6400780151141 0x133c3584f4f944a 0x1e9c2284f518c9e 0x3d6e36a85f89ea7) (w 0x3d9e277811d0a19 0x1ef27b4c1e50635 0x1bfc5234f6b8c7e 0x3944844f6d8dfa))))) (q (q (q (q (w 0x156a7b8c0ed1edf 0x3b122adc7ef10be 0x1fbe18b83190056 0x1a7242fc2030bd5) (w 0x2a4c336875f091a 0x3b1645a889f115a 0x3dce13382710769 0x181a7bac355175d)) (q (w 0x19d27bbc2270876 0x87c5c046758546 0x2e061ac8351069a 0x2be42ab80ef17c1) (w 0x2c0c3bf4be194fe 0x120423b85c49ef3 0x26e14d809a8903 0xcdc7bdcadf14c9))) (q (q (w 0xe4c7554f7d878a 0x1f9c4684f7f8df6 0x18541098761048a 0x3e0639087090cce) (w 0xbdc387810d066d 0x181403086029f07 0x2db27c2c62f0c5a 0x41c1994f878426)) (q (w 0x1c845414f898426 0x3e2e33388ca9507 0x29ac7c6c57f1889 0x7742f24f8f8ec2) (w 0x3e46317862b048a 0x1ef27c9c0690851 0x84c1244f958c7a 0x3e662928a029f2f)))) (q (q (q (w 0x39b61a58e6d0699 0x9225b9cb730bb9 0x3cdc2f14f9b80de 0x18ac1368f378bca) (w 0x174118426d8c5e 0x3e7e0d588de9f3b 0x16e02f805b16e9 0x332a7d0c1af11bd)) (q (w 0x2d02665c62f0c5a 0x2d0645b88ad102e 0xf347d1c1af07f1 0x2c6658c850c9f4b) (w 0x3e9e52b85a50efd 0x24da7d4c3030695 0xeec1e283c71f4e 0x1772318c62d0c62))) (q (q (w 0x280a49bc281050e 0xe443fc4a038a46 0x2b141fa4fa7870a 0x3e2e3068f8a9f57) (w 0x86433880e312c5 0x2b5418c87411946 0x2be453f8b6d0ec2 0x207c4108a791526)) (q (w 0x1c141e382f707ea 0x38e1ca87210df6 0x33824b1ca031449 0xc527d6c2f905f6) (w 0x35645b24faf872a 0x22dc40b87050426 0x20ea6acc8ad1626 0x20ee24a84290f4e)))))))) (q (q (q (q (q (q (q (w 0xd4c1a8830306c5 0x3ece0de83f89f63 0x28527dac6eb0e25 0x1fca7dbc6310a3a) (w 0x151439f4fb98fb6 0xf8c61f4fbb8e46 0x1b1435f8b54987f 0x2d062b98b410e26)) (q (w 0x207c7cb813b07f1 0xccc4098a790fd2 0x9441194f978426 0x1fe444b425180aa) (w 0x3ef633587bc912f 0x17927dfc31307f5 0x3232315c62f0c56 0x8c2440cb7d1102))) (q (q (w 0x9cc31686051f0a 0x2ca47c142738c5e 0x3e4408680b09653 0x208c53c87e70666) (w 0xb640de83f9103e 0x3e16390874096fb 0x258e38a878f12c5 0xc6419b80c70fdd)) (q (w 0x276c10c82f71f0e 0x1bd41ca8b6f173a 0x235c3d788170e42 0xf1c54188cf14fe) (w 0x271c1058b6e818f 0x18bc3168ccb0c0a 0xd6c4db89908fdf 0x175c3c48a250e36)))) (q (q (q (w 0x38c471a4ccb8e2a 0x7ac0f480df14f2 0x2e345c78725103e 0x28543188b9707ee) (w 0xd644e382f70a3a 0x26b41ca89831322 0x188437886351996 0x1c6c4b18a5313ca)) (q (w 0x18bc3168e3f147e 0x28940de87871496 0x2df2310c7150f12 0x264430a82131f6e) (w 0x1c6c1ab835b138e 0x18bc3168e3f147e 0x1e1c5258789144a 0x3edc5c646318e2a))) (q (q (w 0xe541ac89c705ee 0x18c44d6826d0dea 0x1884519862b03ba 0x294c3c48a25037a) (w 0x188638a871b12c6 0xf1c51f82d91f15 0x271c13989910e12 0x258c529835706b6)) (q (w 0x292c3108a570e36 0x1c545018a250f26 0x1c240638a3e8c63 0x205c4e387ef1307) (w 0x276c4c888c906b2 0x18c44d6839513ae 0x295c390871b13ca 0x292c4b18a530c42))))) (q (q (q (q (w 0x1c545018a250f26 0x28fc16c8f808c63 0x271c1398991078e 0x258c529835706b6) (w 0x292c3108a570e36 0x1c545018a250f26 0x18c4519862b03ba 0x271c302898284e7)) (q (w 0x26b41368359049a 0x18c4519862b04e6 0x280c51287931496 0x294c38d862114ae) (w 0x18bc316871512c6 0xfb4621426d93ca 0x226446989db0d3e 0x220c589888714fe))) (q (q (w 0x9ce39086670c6a 0x188631c86370f79 0x18ae0f286f9062d 0x31a248c3c70921) (w 0x38744ed40c78e0a 0x2a0c56d83f48c5b 0x37c71a462f8e0a 0x177c71d85da8c63)) (q (w 0x258e17c83168fdf 0x17ea4c1c2fd0669 0x1e8c6d2499199c2 0x784168824a935b) (w 0x79c20885de938f 0x27961e08d9293af 0x293a501c06f0979 0x1e7a136c26d1f32)))) (q (q (q (w 0x1a9250ac7f30422 0xb641fa4a2585b2 0x1c8c296873e9467 0x339433787f2947f) (w 0x293e1aa8a669497 0x308a529c27d0f79 0x2ab45354a578e42 0xfd25bec6e90dfa)) (q (w 0x332e1cc8b8d85aa 0x1a9271dc1bd1e59 0xeec1fb4f2d88ca 0x1cfc232869c9f03) (w 0x227c4578a7f0c76 0xf043fb4f91916a 0x31346214f998796 0x3f0610585fc9f6f))) (q (q (w 0x82c1994fc386a2 0x3f1e36685f89f8b 0x2db27e4c6671846 0x17e27e5c3f50472) (w 0x1a8a7e6c2a5055a 0x2c427e7c499091a 0x16646aa4fd18376 0x3f4e3c28ce29aab)) (q (w 0x68c02c82bd0465 0x3f560e18f2b07c6 0x23ea58fc791163d 0x3f5e482891b1e56) (w 0x15727eac5991fa9 0xb22aec7f510c2 0x1e2c3be47f58b32 0x19043a0486187c6)))))) (q (q (q (q (q (w 0x3f6e037824a9fb3 0xc527eec7250e81 0xc527efc1e50726 0x3f627f0c39103d2) (w 0x8e46464fd98732 0x3f9626c84429fc7 0x18227f3c6490d75 0xe247ee4de39bc6)) (q (w 0x3fae16c8cfa9fd3 0x322a794cf290fe5 0x8bc3034c8b84da 0x122c24a869c9fdb) (w 0x77c1c883149fdf 0xf4639483d09fe3 0x1d8c24a872708a1 0x19bc3b24ff38eca))) (q (q (w 0x3fde33c8c089feb 0x21062a985451081 0x258a7fcc6490bd5 0x15a447d4963871a) (w 0x1b4439f4ffb927a 0x3ffe02c82329ffb 0x14b42ae846f1e59 0x33842fc4f2d9f9e)) (q (w 0x400e17d82f92003 0x75c1a550058daa 0xe7418a500783b2 0x84c2fe439d83be) (w 0x4460888d028bfb 0x2dda13bc26d04ed 0x9b45b84b7784da 0x2ede1368bb696e3)))) (q (q (q (w 0x2a2a5adc26d16b5 0x9b45c94a8b84da 0xdf6136837c9727 0x2d72581c26d1605) (w 0x9b465d4b5d84da 0x32861368ca09977 0x279a64dc26d1935 0x9b400749e784da)) (q (w 0x561368014801f 0x365a00cc26d0031 0x9b46cd4d0384da 0x366e1368e769b2f) (w 0x3b8a73bc26d1e7d 0x9b47874ee384da 0x3c6e1368f1a9e1f 0xde2798c26d1e61))) (q (q (w 0x9b46da437984da 0x39a61368e689b6b 0x3de25c0c26d1701 0xbf4452426d84da) (w 0x3de614281f09e7f 0x229a79fc7251e7d 0xf0c3fb5009801e 0x3c00c8870a017)) (q (w 0x403e00c884ca01b 0x13342608379001e 0x13342608d26a023 0x6400a8894a027) (w 0x548045015801e 0x19342f250098032 0x64421501783ee 0xf947495019801e))))) (q (q (q (q (w 0x406e2e885dc9d27 0x2bc280ec3e504ed 0x3b44cd4af1860a 0x40860458044a03f) (w 0x403e0078015201d 0x408e1c283910fed 0x2d72812c39b1201 0x6ec46c50278d02)) (q (w 0x7640ea832891b3 0x40ae2e885dea053 0x26ba816c6570ea1 0x19943be502f81da) (w 0x2c0c5db8aeea063 0xb8405d4aef87c2 0x5d40be818d16e2 0x7ec7ba50338116))) (q (q (w 0xf7c1ec8276a06b 0x1aec15c8b5ca06f 0x193c2678f510ea2 0x6400a801a9ea3) (w 0xa443ab5039801e 0x40f626c86b8a077 0x403280cc0152031 0x152c48d500d802a)) (q (w 0x410633586a2a07f 0x2282792c3031e49 0x1d82821c119023e 0xa1418b50458cde) (w 0x1d8433a83f4a08f 0x1e4426385c88ceb 0x40dc3d08276a093 0x3f0e1dd8fc28f43)))) (q (q (q (w 0x1a7a825cd4707e9 0xa040f7504d8cde 0x414618d8319209f 0x414e08f811913dd) (w 0x245a82acaf70c09 0x2524022505781ce 0x46400d50598bd6 0x416e073890c8037)) (q (w 0x417626684190889 0x2fbe1938b5d17dd 0x5ca82fcf450341 0x1e045594095812a) (w 0x41860fb8bc89567 0x1812550caa113b5 0x15844b250638cfa 0x132426a8964a0cb))) (q (q (w 0x9dc5ca8cf2a0cf 0x1e4426f85cc99e7 0x41ae2cb8964a0d3 0x1ada824c5972091) (w 0x1cc69646b78d06 0x31363338c4c80e7 0x31fa696c65704ed 0x2ed45f54c7f886a)) (q (w 0x41b62e785fa976b 0x4132837c8291145 0x39146c950719a8e 0x1d82394c72905fa) (w 0x41ce19b8e458da2 0x1ca83ac8171526 0x85c2fc407385ce 0x18ec7ca50778cd6))))))) (q (q (q (q (q (q (w 0x15842b380189f2b 0x1a94247869ea0f3 0x41f6345877ea0f7 0x32ea83fc5691a6d) (w 0x1a140124dd59baa 0x41962b39064a103 0x420e32584170bd5 0x4132825c3cb2095)) (q (w 0x3d143bf504d859e 0x5244f750858346 0x42262668964a10f 0x3232402c8051139) (w 0x3104203489d9cfe 0x3dfc5958e8e9883 0x1ef2845c6fb0aae 0xd4a846c5530a8a))) (q (q (w 0x133c35d508f87be 0x34de2cc8d36a123 0x3d4e21384231ea5 0x1a8a3e5c2190f95) (w 0xb741fc50938976 0x29c06141bf837e 0x425e1668766a12b 0x42662af856512c9)) (q (w 0x402a84dc2cf0d3d 0xf3472e500b877a 0x56e0ae815aa13b 0x338a0aec6d11885) (w 0x338e39687790956 0x253284fc2bf06a1 0x32f45dd50a1873a 0x32f614882069777)))) (q (q (q (w 0x2592851c67b0d71 0x17430350a58a5e 0x31de63b8e56a14f 0x395e20d81fd1e15) (w 0x1fa444389d70041 0x1bdc407881310ee 0x42a617b81e50ba2 0x3f265898a931f91)) (q (w 0x181a855c2b9188d 0x13647f35055a0aa 0x2b8c8278a749fcf 0x28d43098a2e95c7) (w 0x2d9e20b8b66a09f 0x31fa851c4c32145 0xf7413b4c7f80ee 0x3a8e33d8ea2a15b))) (q (q (w 0x3e1a7a3cf4704ed 0x42a61e386112152 0x1ac280dc6112035 0x2b6c5e650af8d06) (w 0xf1c5a183f72163 0x19fc852877a9687 0x19443278f0f1606 0x1cb44b98acf0ea6)) (q (w 0xa242f250a58f06 0x158c3aa42899e6e 0xbe44c850b38e5e 0xf04622499185f6) (w 0x407285ac7630ebe 0x69c7c043dd87ba 0x407681b81a29f03 0x2dc285bc4c50179))))) (q (q (q (q (w 0x1a7a85ccf0f0d0e 0x1ebc4a650bb9136 0xece1d990b8a17b 0x3a0a5e9c69117a5) (w 0xadc1774a7194e2 0x408a15bc0c5017a 0x1cc469650b98f46 0x195c81b8f469a5b)) (q (w 0x18cc3504f478eaa 0x19542b5874ea17f 0x2e8e5d18924a183 0x2dc43a98d2d0ead) (w 0x2f4e6718bd29a5b 0x423a1dac3710769 0x40ec5e44ce38456 0xbdc7bf46578cae))) (q (q (w 0x430e1679022a077 0x311a696c5691a59 0x19a47de50c58d0e 0x134404884869f7b) (w 0x431e32a84170ad6 0xd4a864c4cd0895 0x77c18b50cb81fe 0x433e0da8b34a19b)) (q (w 0x2e3a868cfab0629 0x14dc0ab50b1a162 0x36429c84f2a1a7 0xc245bc838101b3) (w 0xf1c7d583188703 0xacc12850d585ee 0x26e242809a84a3 0x3c9266bc59b19ad)))) (q (q (q (w 0x1e146ca4f2586aa 0x34563088d149b2b 0x370a60fc5a7183d 0x1e440e74dc38e0e) (w 0x435e37e8e04839f 0x1fd25c1c6e91705 0x1c3c08847f5838a 0x3fae30f8fea8223)) (q (w 0x3a12773c7091dcd 0x1e447f350d98f26 0x3be63778ef89fcf 0x74a681c5a51a05) (w 0x184c64941d38dd2 0x29ce37d8a72a1b7 0x9ca7c5c7051f15 0x1c1454142738c1a))) (q (q (w 0x3e1e3868f869507 0x275a2fec70d0bf9 0x2edc67949d78dee 0x3a3e37a8e8e99e7) (w 0x41da5f5c6f117d5 0x40a45bb50778e1a 0x3d0e37a8f4296ef 0x2bc25f0c6f517c1)) (q (w 0xd545774af18606 0x3e563118f9495df 0x3d4a310c6230c41 0x1c147e44f5387fe) (w 0x3ef63128fbc9f93 0x3352650d0291941 0x85c3cc4cd59fce 0x220630888808f33)))))) (q (q (q (q (q (w 0x2fba3eac6fb0fa9 0xf3c3944befa052 0x29c63068a708e53 0x3fca010c1e50041) (w 0x33ec79643ff87fe 0x3cb6006903299f7 0x2baa7f9c7052169 0x70403950298762)) (q (w 0x2f861d08be080e7 0x1ca23ccc70d0f31 0x35ac1ff47298e12 0x35ae5b88f4687ff) (w 0x2ec2796c1c11e59 0x397468088d70daa 0x1b046244bb18cce 0x3b844004d018c66))) (q (q (w 0x3b1e2068ec69dc3 0x827a3cabb1f0d 0xfca010cb130fd2 0x1b7c1a95033903e) (w 0x41ae2c6906aa16b 0x1e82143c2870d3d 0x3a63dd03718f6 0x3c3a86ec4cd0982)) (q (w 0x1e0c4b990a5204e 0x34645674da99b52 0x3c3e30a82449a33 0x67a33bc8970ced) (w 0xacc1184897829a 0xfda2bbc5772146 0x8b46155027a162 0x106c223422d886a)))) (q (q (q (w 0x169c1f2907ca147 0x18cc3328c48a0fb 0xad4297877ca14b 0x19247a886b30ade) (w 0x2d74340895b1ca6 0x15be3c1872d18d6 0x38fa359c0a7216d 0xaaa4adc5d30d0a)) (q (w 0x1d5c6698731052a 0x39c48042ab89ce 0x334e0e185c889cf 0xec42b482ab15e5) (w 0x5f45dd8d4c8557 0x1e441d885690cbe 0xb3c3fc42ab8556 0x1a04358465f85aa))) (q (q (w 0x15bc63584d916ba 0x15be324872d0f06 0x3c32579c58d0b8d 0x343413b4bbb8982) (w 0x644944d0d96ba 0x312e625904e9e1b 0x241a7a8c0ff1dcd 0x1be47f0831503d6)) (q (w 0x230657c88c083d7 0x42ea827cec3143d 0x4112858c61b1182 0x3b0c4fd50b78da2) (w 0x87286fca072177 0xa943dd87df008e 0x437a023c3850722 0x171210ec5190a3a))))) (q (q (q (q (w 0x1ed43fb50df8992 0x7640eb834ea1c3 0xfdc86183f8a1c7 0xf2c82250c39f32) (w 0x63473480bca1cb 0x147c10e418d829a 0x439e05381a2843b 0x159479750e98b2e)) (q (w 0x104c2ef50eb8abe 0x99613283d6a1db 0x272a1ebc2b504ed 0xb547cc50ef9d86) (w 0x3cb603c8f2ca1e3 0x632879c5691211 0x7aa0c6c08b0386 0xfea1f7c3cb07de))) (q (q (w 0x408a878c3f721e2 0x430e86190f104c6 0xc62878c3cd204d 0x136c22550f585f2) (w 0x43e62648f2ea1ef 0xe4418a827b07f5 0xf140d78b28a1f7 0x3da637c8f68a1fb)) (q (w 0x303a87fc519140d 0x1a243054c0f865e 0x440e28f8916a203 0x281a74fc1c71d3d) (w 0x3efc12551058a3e 0x441e17b8e2c9f7f 0x3efe41487ed1f7d 0xf601e80370179)))) (q (q (q (w 0x442616c82dd11c1 0x52885c0a10179 0x367a886c4730946 0x2d1c18a4d9f8ff2) (w 0x3eac3154b478496 0x3eae1c989048c57 0x443e133826b07cd 0x3a9a888c6db18d5)) (q (w 0x169c7494ea78b16 0x44562618448a227 0x170a88bc4c10b85 0x2fd47c15119899a) (w 0x29e41c1903297eb 0x446e22f8408a067 0x360e409806f1b05 0x3432840c5952101))) (q (q (w 0x11ac2094add95ba 0x44765c88b029a1b 0x3ace75991132159 0x1e9a856c2c907f1) (w 0x8e44ab511380d6 0x42b280dc6eb2036 0xb9413b50ad8796 0x37ce6f98946a23f)) (q (w 0x402a890c1b51219 0x448e1fd83f705aa 0x1a7a7f5cfeb1491 0x199c6e14c95992a) (w 0x1fec8119122a24b 0x42562629094a24f 0x44a623b84730bc5 0x3b9a895c00f0811)))))))))) (q (q (q (q (q (q (q (w 0x47c1a9512d821a 0x3d561c98f54a25f 0x44c626184cf001d 0xb541c8904721b5) (w 0x3f6e16d8fdaa08f 0x1d52899c9370749 0x8bc897513588fa 0x9d41388adca25f)) (q (w 0x8941aa8fa8a26f 0xb7c3ce87fc9f53 0x26641e3897e85bf 0x44e625386908ffb) (w 0x292289dc395172d 0x1e043c38a5117b2 0x26ac38a86290c46 0x33044c781bd1c42))) (q (q (w 0x29544e28527149a 0x22c6458871297b3 0x293289ec5251401 0x2f64511913d10ae) (w 0x6441f4bd994aa 0x26aa89fc015001e 0x18a45eb514197ae 0xe544d551438c46)) (q (w 0x451e2928a4ca28b 0x10ac7b388d5107d 0x3b0c52651499b46 0x453633d8c08a297) (w 0x271450984c12291 0x1c1430885f6a293 0x3304218898f147a 0x2c4c21086270c4a)))) (q (q (q (w 0x3cec4c7514f917a 0x17dc52486110f26 0x10c451e870505e6 0x189e21086270c4a) (w 0x45161c18bc12289 0x34e445e8b130c4d 0x189e52886f3228a 0x45141e681af172d)) (q (w 0x454652886290c46 0x189c2888123126a 0x4502313ca510de6 0x144458c8357229e) (w 0x189c41f81251afa 0x29447b386290c46 0x1d8454a8bd68c4f 0xd4c38289ab0776))) (q (q (w 0x2c643728a3d06ae 0x4946be8d851b82 0x18a44b48623107e 0x179a8a0cf670c4a) (w 0x26ac076831503ba 0xe5446487af06ae 0x1c6c1ab89ab17ae 0x3c84370913f083a)) (q (w 0x454449a8123159a 0x1bcc3138a312282 0x294431486231402 0x284c5ec8a01228e) (w 0x452a313d149138a 0x189e3138a31a27a 0x44ee0d783cd2275 0xc0c57587d1107d))))) (q (q (q (q (w 0xe6c8a289ab1226 0xd640e58bd70706 0x233c4c7882914fe 0x1d9c3b282d911ae) (w 0x1e4c52481af079a 0x1c5431286290c46 0x29323e8ca3114a2 0x164c49a87d1227a)) (q (w 0x284c5ec86270ae6 0x48c1a64627938a 0xb6430a8ae48fa3 0x189c0858a22907f) (w 0x189e67485b28217 0x28c617e8f950e81 0x28522bcc5790b65 0x18cc5eb4a15841a))) (q (q (w 0xdbe0a1836e97b3 0x33a6515879314b5 0x1d8489ec69917ad 0x20043d78a931192) (w 0x1bd417b831921aa 0x437a86ac7090e42 0x3ef480050df8b2e 0x7742e785e4a003)) (q (w 0x1fa444382450bf2 0x18d430d869ea27f 0xf4c10b889ca283 0x184118489d8e12) (w 0x14128a2c6050c06 0x1e145c545058e12 0xdcc0b28152a28f 0x3c843a9818701a6)))) (q (q (q (w 0x157c2e3872f01e2 0x54e50385191432 0x54a8a4d06f0d41 0x61c79041538e2a) (w 0x54c28f89f901e2 0x54a078c55f0b8e 0x3c607881538a4a 0x29d20c3c3450c09)) (q (w 0xe4c4fb514b9576 0x59426d81c8a29f 0x170c07885c70a7a 0x3c6397855f0ea6) (w 0x1c540b2d10513f1 0x3c60a980f109da 0x114408081050f4d 0x21e870808682a7))) (q (q (w 0x236a1f4c2c107d1 0xd4a870c1bb035e 0x147c4ac406180c2 0x445e2c79116a20b) (w 0x3cda8a8cfc70ec1 0x1022149c5e50526 0x100c6d18f6711aa 0x454e2c784c10856)) (q (w 0x3f92720c58f1c81 0x3c66484051b2e 0x3cba8aac0150032 0x182a8abcdab0a32) (w 0x456e28591598dc2 0x179c8aec6e10a15 0x3ade2c78eb6a2bf 0x3ff28b0c58901e1)))))) (q (q (q (q (q (w 0x1afc3a44ffd8d8a 0x10dc30147458e8a 0x47420247498d0a 0x16447e95163824a) (w 0x22147f185dc9fa7 0x2fc446788d110ee 0x1bc42e88a570cce 0xe7c8664fe38c6a)) (q (w 0x1c7c728850ca19b 0xa043de4e518dba 0xb64352824508ca 0x459602485fa8503) (w 0x13bc185811d01b5 0x45a6372850aa2cf 0x45ae20384090a15 0x18b61e387210c59))) (q (q (w 0x26f48b6c5191375 0x2c2c79e8712a2df 0x45c640f882314f2 0x191e3fc88910c8d) (w 0x1afc6e3cdc7103d 0xe4c59a517387ee 0x45de7468a08a2eb 0x24ac0c0c3950301)) (q (w 0x1c8c7ca51799416 0xe541fa47258e4a 0x45f616c862ea2f7 0x2ac2094c0cd0251) (w 0xd6412e4ab18376 0x1b445ec85ea84bb 0xe5418a831903ba 0x114c2398b1497b3)))) (q (q (q (w 0x2c5617b8bf488e7 0x2fd60eb81db0c0d 0x117a8bfc9590862 0x192473051818ac2) (w 0x461626a8f14a307 0x1d828c0c5672301 0x1ba439086fd155a 0x156e237855a955b)) (q (w 0x92431c8630b0d 0x13542e251878b22 0x1cb43c18c6aa313 0x462e338886298d7) (w 0x3d5a77dc5671df5 0x3d5e0d184a9095a 0x37ce1c183951be5 0x19840ed81d51801))) (q (q (w 0x76c0ea82690bca 0xf3e1e78d929803 0x4c00680171c1d 0x463e3338b3ca31b) (w 0x17da6d0cda10851 0x201a717c5f91c5e 0x8617b88010042 0x30ac302885715ed)) (q (w 0x247c0e188fea323 0xfe41fd83c50736 0x2bdc5fa5193834e 0x257413786970f12) (w 0x75c3028715231a 0x29e471e41db83b6 0x464c2cc881f1252 0x3400b85cd0b86))))) (q (q (q (q (w 0x1ccc57351938026 0x130422f858b232b 0x22541099193099a 0x5c009800d1086) (w 0x1c7c57351938f12 0x12c426085b518e2 0x16d629f87890d2e 0x9a41dc80f70655)) (q (w 0x75400681d9002e 0x70c1f341d984ea 0x46042ca877d0b96 0x25ec3c491930b6a) (w 0x84c62488ab0cca 0x210c43882d90e1a 0x9bc34b835b06ae 0x18348c6895d04ea))) (q (q (w 0x5c0ed88950ba2 0x1bc431a8013001a 0x1c84550869e84d3 0x9be31a860d0cce) (w 0x250a13ace4b12b9 0x9bc16382d904b2 0x9a46f9827512f6 0x46340eb81d503b2)) (q (w 0x3400b81db112a 0x364a0ecc9770026 0x401c7a58a930776 0xb5402788bd06b2) (w 0x2aac4ed8871053e 0x1c8406388b904de 0x253c13986670e0a 0x76c44a860d12d2)))) (q (q (q (w 0x5c7468943072a 0x25ea0edc013001a 0x46344ae81db10ae 0x5c4bb81d9114e) (w 0x4f20ecc013001a 0x30044b041db81fe 0x2574761869703b2 0x14944aa41d9a31a)) (q (w 0x4c0ec89ef04b3 0x3caa0ecc00d002e 0x6ec1fd42698246 0x136c5e8427585ba) (w 0x16d60918c7a8773 0x82c455c60b1129 0x25a62c8916a929f 0x25ee30986671559))) (q (q (w 0x24a2550c1d922d5 0x2a865508593035e 0x117455081bd1e9d 0x2a860ec845508b2) (w 0x402a573c5450e85 0x25a2600d1230732 0x3cec093496983b2 0x1fc2234c718a1e)) (q (w 0xbdc1ca8ec89be7 0x25a47078f4e9e77 0x76422a845d08b2 0x46362d2916a92d3) (w 0x45aa8c9c3031119 0x116422e85ab0b52 0x22aa8cbc96903b2 0xb643b386650cce))))))) (q (q (q (q (w 0x1e3c63883451086 0xf34550840b1c8e 0x143c4b4885d1252 0x101c204850b0ae6) (w 0x199430148ab83b2 0xb645938767112a 0x22560ec84070816 0x213444a8cc11085)) (q (w 0x3d3c28585731156 0x117449483cd232e 0x102422a8459080e 0x25a442e8aa103b2) (w 0x76420484071a96 0x3974332894e912b 0x101c205876715b2 0xfe440f8a9303b2))) (q (q (w 0x15cc8b548ab878e 0x76416c88ab129f 0x21c44b4885d1542 0x7644a74c71912a) (w 0xb746f988a8929f 0x31c4421894f1156 0x101c202889510e2 0x25a442e8aa103b2)) (q (w 0x27bc2928846912b 0x1e8a44ac8951157 0x1a4a4a7c0e101d6 0x25a63038603057e) (w 0x5ca550c82f1c5d 0x22548ab4c71811e 0x115422c845d1a97 0x41c43de4df383b2)))) (q (q (w 0x15642a3838f0746 0xe8e2c78d84871f 0x32da838c5891b09 0x1e140784cb7835e) (w 0x23f647e8b5aa32f 0x19b486b51998886 0x11ec89a519b9f9e 0xe3c4ed51358db6)) (q (w 0x18d43908b831d8a 0x22b454988af14fe 0x38aa1c7c8b5113e 0x34da715c5d11f9a) (w 0x3c6f94d378f12 0xde400c8fcd9992 0x119d899a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314223014629288371585052),(16,93393320049403090404974596),(18,1148557009174143198),(22,77077913344508114605703313),(24,7674638256168252850309),(30,7674732831760427630725),(35,262474118261465293877613486089),(38,108203214755541699262603271),(45,628940642682585683704784609415),(48,7342659925882862485639),(57,6383334645262242160775),(67,262466260059102798556430442500),(74,56825896815999337094086789),(77,130302598054029),(86,113260906021007),(88,1026920227353051177),(99,38388006967746290856157237),(101,126033542186047456325828627),(103,8191075032088595030158),(107,100067639189659),(108,14363025563),(113,314474552710761668426156384304),(120,1153060607929073883),(124,12080873621),(126,13208364209366676987945),(129,31132127499066211769253910),(133,7181353014),(136,1396163717401862163),(138,1491011),(148,963857191810539654),(162,703177750965524787600768081940),(168,9224371956933029240979),(169,262470492037476332791379714052),(170,981889732597473426),(173,708130115659372115451963482134),(174,14093884491596093177907),(178,16644751444),(192,572025878662783007),(195,8781690634856899731607),(198,557121078272726585324201902213),(223,1441214009675595793),(229,175930383761439),(230,94001324810660692282327078),(231,1139543211977056432),(232,13872496543863466238055),(233,13872514559911377379369),(236,1335409),(237,1261090910939283464),(245,6247244631740855176926266120110086),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599370608644),(259,810742502202318980),(260,1026915284316102788),(269,10846928735012546469894),(270,2072663),(278,127008962371719),(280,819750800968704134),(281,1035923583082487942),(282,1035927981531652230),(291,9445818463005818855569),(295,833265998501306502),(296,126455716831369),(300,1335417),(302,9187518980837935972488),(306,311992928758686608703401328670),(308,9408807852129016660127),(310,77078245444448234050519202),(311,38388006967746293205008432),(313,13245334270803194994789),(314,175929444237329),(315,102266259734690),(320,2256054939973788870689774367182248334240479095478701858854),(323,111225344864159680141066285),(324,8707894651362471190696),(329,8707894651362471116941),(339,11437512780695877312527),(341,626466576951970530033482834068),(344,128452426897000134244352014),(347,594274089346039146732810502280),(361,175925887344657),(367,277330607474187983474303238160),(376,131953274978448),(377,13208440776058035019846),(384,14646976032994075500562),(391,1121499673590669476),(394,1387141674136010772),(398,14130714927699797540944),(401,626468994951359375908892221589),(409,1396149973036613654),(413,11437512780696078565398),(439,1032478867289171909012273487901),(444,123709689569415),(446,105015844151461),(447,124258908332187),(448,75566202618110426616389815),(455,513166913346809106055698241195081309110301),(462,11363433064927097757716),(465,1013428127752904839),(466,307041168527758110209454997532),(473,633902378470208070085325897885),(474,860291444757594268),(476,8302025743295558443153),(487,14093884494345341984823),(488,14093884494344268242975),(491,860289795288826018),(494,1148522919883980959),(500,1144045709810942134),(503,51177853966212741009640274432440303622),(510,13134550210372281212969),(511,1010274529158647972564272996414),(512,4686036011203080773682),(513,123709488251087),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(521,1459212463857246212),(522,1459221259950268420),(527,125358017388676),(532,1468220762757849094),(552,15053020595190753755202),(554,923326993851793540),(556,932334193106534532),(558,986377388634980484),(559,119860593524899),(561,37783433336941040001228877),(569,628946386445504104474898464942),(576,1067476821644779680),(584,314468205850073573737623715848),(607,12214607926),(619,72845344589573134576918664),(626,130305886814344),(627,756690505009790997),(629,1126026365982359730),(633,119861130453138),(642,1396185707164639263),(653,15034138745),(656,828761848849604741),(685,2211045119104011747347490360803356),(686,2515281263158786803703400460992540),(694,122609439654024),(695,9408979020804116619426),(698,119688342092277903713206338),(699,77380144826425120776323206),(700,106389051208812818512216095),(705,1148541614467727558),(727,15436906723),(730,4503227301542266204636248473313425),(746,846777897163571333),(766,108202919607636518030991401),(767,108203546823956623799140390),(784,279807395833728110513388732462),(787,67797767473017683897890858555283095584),(789,30527664611779644701933609),(790,38388006967745190941876272),(791,38388006967746290587762736),(792,3456759802610970293228846919682433648594952196),(801,13429734148748914294828),(802,13429788193594314162220),(803,307042076882518952194490089516),(811,9445872502354264948909),(814,1135039063399366828),(815,1842034377115516977),(816,1135039063399170220),(817,1135037413527748780),(826,520012275326686678888326205888518318178364),(827,311994441502579288907440308268),(838,1144046262788341966),(839,1144046262788341934),(840,1080995317645164718),(841,1144046262788145326),(842,1144045712428351662),(857,7637672709877039988872),(859,77380144848943670346776751),(865,169330361147421),(876,257522057164172478927826354196),(907,140754199961781),(914,37783470270965980770877486),(916,38387674912839417496821815),(917,7261870196599025378302320429162534),(924,1144052860663316666),(926,16912449633),(930,1711436585126035516),(931,63140865368410444705342629295335899156),(932,1148544913740849359),(946,1720444884026638398),(947,4685968442362444513312),(949,1157563659545469103),(972,108210298305266000844955695),(973,1396185707164516383),(974,1751958533056086060),(975,1787965337157812228),(976,4503148070659668846165739286274198),(977,1823994134176776196),(978,3318039),(979,1842008532686258180),(980,7748447747163028619411),(981,126035128903311657187844116),(982,3514653),(983,3547445),(984,4685720720192743718944),(985,3318025),(986,3318029),(987,3481873),(988,3547409),(989,1769972931565568044),(990,262470492037476332793191841836),(993,3449113),(994,10367538570177045381128),(995,3514649),(996,3547417),(997,17614360195764928077432756408097587204),(998,3318043),(999,3416349),(1000,7932955736791659724959),(1001,3547421),(1002,3136225748696426758176),(1003,3547423),(1005,3252517),(1008,3252519),(1011,3449129),(1012,3481897),(1014,3547433),(1015,59156568563266547544185103954687098884),(1016,14499618272979467206722),(1017,1783483730447679532),(1018,9408924968811890991249),(1019,1819512527466643500),(1020,1842030525603495980),(1021,14942340130748496445506),(1022,1144014372185038888),(1023,126035018231867610875183154),(1025,72845455256526777146785932),(1026,3023157),(1029,1026940575633997924),(1030,2924855),(1032,3137847),(1035,3547447),(1036,3187015),(1037,2031713),(1038,9408924972110560551080),(1044,3547457),(1045,3252549),(1047,3252551),(1048,3318085),(1049,3318087),(1051,15301640289),(1052,3318105),(1053,33550864654078496276004868),(1054,3318111),(1055,292188005484523999757662208041),(1056,119688268305299409180672066),(1057,756685010740740136),(1058,1026900988382969956),(1059,80273342496852),(1062,1134987379439861884),(1063,3416405),(1064,3449173),(1065,3514709),(1067,17114800353),(1068,13135216812939207835715),(1070,1143994578694602878),(1071,1062975419295572101),(1072,77077913403056559163367583),(1073,2150173131189928875084353894891550),(1075,1080944183911415920),(1076,963850593599782998),(1079,3514721),(1080,819735405523927094),(1083,3416421),(1084,3449189),(1085,3481957),(1086,125907236061293),(1088,292187098531873319065309487142),(1090,3449191),(1091,3481959),(1094,1148557008368713906),(1097,14462751817976295047214),(1098,968354193227153521),(1099,67103463518288104782012566),(1102,314473646274736963223181254703),(1103,3481969),(1104,1008886589873487968),(1106,124826092412252981700476978),(1107,810728206269186100),(1108,657604719426961424),(1109,136349240836228),(1112,1715937986401435752),(1113,132506520928461),(1116,38388006967746293205008422),(1117,557135889458790364289495687303),(1119,1148548761762881695),(1120,126034501659974902867107860),(1125,2576175540341064627155385100779568),(1126,36574359997418663395590176),(1130,13960265861),(1132,85771570913308),(1134,89767022237457257977364516),(1135,38387859407305048609521695),(1139,138548934582325),(1150,9298240002969432629444),(1155,419247152002633912475140212974032112369668),(1166,1148554810352263394),(1172,711649014467035166),(1179,107598678058756990325727277),(1184,13245334269153927553118),(1186,1013406683718885509),(1188,138554573168781),(1190,419247152002633912475140212974033521770502),(1191,1824004582758588422),(1192,68915560935102388437680265),(1193,1121500773102297223),(1195,13208413752811003355174),(1197,1148554809681158351),(1199,8523364128893101547655),(1201,11363757363134139375652),(1202,1117012568181407864),(1203,14093884489946423025695),(1204,9372026980363782439110),(1205,1148557009912176828),(1206,4464580473187998277652),(1208,792359005287492328952507793468),(1210,175925014814737),(1212,114861087508177387602452557),(1213,4686036011203685048382),(1217,11437512784544772055078),(1224,32702415023542671729326757736682542253991788879876),(1231,125908041138309),(1238,262463237744567271133242507268),(1243,125356473065513),(1244,1085493419378278533),(1251,10920940921525658525704),(1257,4612068853535994019869),(1259,107598235323386772274356229),(1261,14020088513050473963580),(1262,9372026984759949639816),(1263,9445818464106740195533),(1265,307042076661112988414421516332),(1266,1720444884563640379),(1267,77075810226508334890238102),(1269,36574359997418663529906208),(1271,1116972980930379896),(1273,36574359943347429515198493),(1275,38387859407305049414828063),(1281,101553310987325458780332041),(1290,2150098843603716459575852614696964),(1298,13577312604388730732585),(1304,4237311749177358841159161402085757467436146734),(1305,1441214007326769193),(1311,14020088509751603486811),(1317,21103786620225479811911508569652125700),(1319,855784546662424726),(1321,2150158270771006118243477641109550),(1323,14093884498193834369118),(1330,1441184869798633501),(1331,855785096552554646),(1332,6936804533563372576901),(1333,14093884498194169839678),(1334,14093884498192558907423),(1335,15301812341),(1336,287236245327382478658266857508),(1337,1387155418501308469),(1338,1387155418501275701),(1339,1148536116574019782),(1340,3383607),(1341,2547993),(1342,4686035998005652668447),(1343,3416445),(1344,7564052382712138514580),(1345,14093884498193834369086),(1346,1153061708313116883),(1347,4462669916623847844076646281920645),(1348,1860056471401062422),(1349,68009604521225754697244822),(1350,11437512784544503603222),(1351,13577312605488242360361),(1352,1148557009912430812),(1353,3383679),(1354,3137917),(1355,314474553264204533479919493149),(1356,56826191963905616159858828),(1357,118211392823446),(1358,123709488226454),(1359,1261054626854256648),(1360,8053003013385211921342655961415758),(1361,2535603292889062664220725840937040),(1362,11363716799950764785693),(1363,1067421288924741716),(1364,16711590057),(1365,108203214782563847118823494),(1366,4686036011203483729982),(1367,3121473),(1368,175925887311889),(1369,1148557009912299708),(1370,17114833145),(1371,1008875594086023264),(1372,111225640025578959729721392),(1373,2548021),(1374,9445881521099398504638),(1375,9408668240539762811030),(1376,9408668240540568117398),(1377,127008761372838),(1378,2629941),(1379,1391646373744869408),(1380,18740564052032768300023828),(1381,127008023134358),(1382,1013428127752511638),(1383,1153061709319864508),(1384,122060220391559),(1385,140202162249863),(1386,1720444884831944759),(1387,1148541614467235975),(1388,1860056471401062438),(1389,3137857),(1390,77380587593326032837787810),(1391,2629943),(1392,1139531116677685405),(1393,762659319474357768217977749508),(1394,2393604140929220610521119093997616),(1395,114852565098911131306205244),(1396,9335137994716412084412),(1397,846777897163399315),(1398,968383332164452484),(1399,631407152995754114171500994708),(1400,77380661434346622716108958),(1401,9445746396616425996447),(1402,13758939272),(1403,1144046262788087982),(1404,3416373),(1405,9445872508950931939516),(1406,9445872508949925167261),(1407,118211594150023),(1408,9334881264245931221125),(1409,1148522920622260386),(1410,210560637861920),(1411,169878573416480),(1412,118210789007510),(1413,3449209),(1414,8855473082259450224692),(1415,36574286156374983437443101),(1416,299617157098894247123516391441),(1417,3383655),(1418,35062058781549237465686036),(1419,9445872508952140095696),(1420,8191322743814277611670),(1421,9335052421375286984858),(1422,9445872500154973159629),(1423,9335178533710127866013),(1424,1144045712428294318),(1425,9445818464105330745541),(1426,124825944802264998271008838),(1427,38388006967746290587664416),(1428,3210012724991399206944),(1429,3121461),(1430,309521886338974361763887595540),(1431,75564874335441879278280861),(1432,11400650854583918886972),(1433,309521886338902304169849552916),(1434,34155880916661280966967316),(1435,1017935026519163058),(1436,130857387704417),(1437,11843332145867213127700),(1438,572017632325533727),(1439,13960249353),(1440,552159645380695914853813379110),(1441,4685896366076239069216),(1442,38388006981251042155921440),(1443,257509664014224383754369138696),(1444,11843278096073809510408),(1445,1017933926738911410),(1446,13540387581146570522690),(1447,2271904730338006202848682145497134),(1448,1950128460861276191),(1449,1153061709319880926),(1450,38387896201690914952200230),(1451,10846928735012546469897),(1452,8449437548707872874653),(1453,9298240002969432588484),(1454,1139514621721690274),(1455,11363716799950899028004),(1456,63145550647122476797166260155119534116),(1457,828762948898160788),(1458,1396185707164614694),(1459,139103590695117),(1460,1441221703438303264),(1461,881448370989392170525762625604),(1462,11437512784544503603238),(1463,1396185707164639270),(1464,1139514621251829917),(1465,2353026940507877404979661744947236),(1466,628940642055360348704992313486),(1467,6789226077373397647508),(1468,1126024165750956215),(1469,114362363814021),(1470,4686036011203080994878),(1471,10920981453922841731110),(1472,75262642858011976906588310),(1473,14020097521899533074524),(1474,1139534965237235890),(1475,1387177410411552821),(1476,8855464076159572877366),(1477,77380661434356521609445582),(1478,1441214007326769197),(1479,35061136435334504106950676),(1480,1153054011731607725),(1481,77380550699847784177729740),(1482,1148555905367113890),(1483,37783433390988081404280864),(1484,4612235516959112167456),(1485,10920981455571303841800),(1486,14020088513050675388461),(1487,4686036006802551136309),(1488,8117414155484147056661),(1489,1144014371513950262),(1490,98966516178965),(1491,127008760733831),(1492,209460992016416),(1493,1085498366040080493),(1494,114852565098911131373248581),(1495,846777897297813668),(1496,2576158207669025284389225705693222),(1497,1121496924677243028),(1498,63145550647122476797166260155119796292),(1499,851279847053607069),(1500,118211459817607),(1501,1013430876330262687),(1502,75566055071195379098968221),(1503,9408830389920510238877),(1504,1121499673590669445),(1505,828761849185280148),(1506,1387155418031472676),(1507,1121500773102297238),(1508,1139536614974136484),(1509,115466288296764196480933943),(1510,1720444882952634419),(1511,1148548761561579679),(1512,8302025743298779676831),(1513,77380661434356521609183406),(1514,38388006873147058443042848),(1515,1711436586065690677),(1516,940927525594490895382987841556),(1517,9408965508355497320607),(1518,66497856775239681491239059),(1519,62870636653085369849487502),(1520,1878069769794920477),(1521,15790975927630359339028),(1522,8855464076159304409142),(1523,5436399685),(1524,1720444885033213983),(1525,14020088513050473963612),(1526,14093884498194169839647),(1527,57732997103667068974366868),(1528,314474553079800153585719427120),(1529,14362771508),(1530,15503769763),(1531,2287643989510319243286),(1532,16913186940),(1533,15033172055),(1534,15034138720),(1535,17046683735),(1536,1000352270420351415916094218272),(1537,139652339056725),(1538,136904701436030),(1539,130857387614374),(1540,130857387729094),(1541,114362363977861),(1542,123151745196053),(1543,136901278629943),(1544,175930249445405),(1545,15503982791),(1546,175932665479228),(1547,107598678076773038303895588),(1548,1080989263015518292),(1549,85772041625732),(1550,9445872477612233072813),(1551,9408771818932743168154),(1552,62870599741582824055120008),(1553,14093884496544566927454),(1554,2576175540341064627155384631164976),(1555,940942028867007175288410374204),(1556,139650795937950),(1557,127008962560166),(1558,66497856833787026402869393),(1559,631419243840446821342454792354),(1560,3121509),(1561,1013428127752904902),(1562,123709756727494),(1563,118210788761747),(1564,118210789040275),(1565,9150553435095270719608),(1566,86867257753623),(1567,9445881521098324369567),(1568,60150848751903525773131908),(1569,14093884496544566927422),(1570,314470321470415540720478142508),(1571,1071983720276615343),(1572,2393604140929220610521119093817382),(1573,1080990369707925609),(1574,886403456061535570322036416582),(1575,1153060607928934560),(1576,5152348602384162128301071193669767),(1577,9445746393866908729503),(1578,9445818456958974943392),(1579,9445746390018416705693),(1580,9445746396066401747101),(1581,136905372737720),(1582,8523251547150365376687),(1583,107601666485341776270606372),(1584,107601666485341776404848676),(1585,846777897163235461),(1586,7674737339758034337924),(1587,16912425077),(1588,74961592138865116760277112),(1589,1148557009375502524),(1590,1080990362929848404),(1591,1085493418036592804),(1592,56825896815999337094086801),(1593,1031448570488758405),(1594,1148541614467629206),(1595,1080989266169765993),(1596,8301827554674377605256),(1597,4503148070054836992469201363058833),(1598,614081130122138649675026276472),(1599,1040456869590769799),(1600,1135011021691650204),(1601,8449437547608159715461),(1602,1153045214563803169),(1603,1076461478293684399),(1604,828762948898250902),(1605,626473526762809314453939830934),(1606,108203214782563847118823462),(1607,127007552766087),(1608,1148541614467727510),(1609,111225861386506744800010288),(1610,7464558159129905195981896342634544),(1611,131951059410985),(1612,828762948696850495),(1613,77075810226509984157679766),(1614,66497856797758229383905413),(1615,1080961229026295973),(1616,9371774752393350267028),(1617,14020097521899197399100),(1618,8781650092015765151889),(1619,132506252263560),(1620,6494006103054195196039),(1621,10470203527),(1622,4612208498112744235040),(1623,14093884498194169970750),(1624,207262102978592),(1625,77380661380303427791585442),(1626,1135033560404377661),(1627,572025877991653407),(1628,1130533264211607716),(1629,77380661294708645384437919),(1630,851279296895164548),(1631,14093884496545103724606),(1632,16711606441),(1633,98966516506685),(1634,138553766912117),(1635,9445818456959444811983),(1636,1080983771162443888),(1637,1441220607819104301),(1638,14094388902452215595070),(1639,35061062616831362475524128),(1640,7563957791726800871560),(1641,77379554490089513994674333),(1642,1139543211976999088),(1643,1148538315932745878),(1644,1116968032187777040),(1645,4624934140076169162931527503552660),(1646,126035128867289459990429732),(1647,113812742217864),(1648,2150190453584585897409895756611588),(1649,8523220018653901873302),(1650,1787965339640979460),(1651,7261716721353888740840251425882213),(1652,9482761497890326970464),(1653,6678428501746964791380),(1654,112713230590085),(1655,138003139313814),(1656,127008492937366),(1657,77075699505508196780597405),(1658,115463853326544816277217311),(1659,1441214007192395808),(1660,210560637960224),(1661,61147003104702867452716371966354128924),(1662,9150242661430939549736),(1663,968373436358566035),(1664,4807223265279966923562076994928678),(1665,77078356138419626764943519),(1666,1396180759832092691),(1667,1117018059497611305),(1668,1080994217999442092),(1669,77078171589914098054824056),(1670,1459226208289464324),(1671,1026918033095172228),(1672,108202698242201285109932073),(1673,886400735277397602011667947561),(1674,13134545706772720951337),(1675,31132127499066211769253919),(1676,9445881522749269713084),(1677,140202162667727),(1678,74961333834901890245099640),(1679,74961333861926786544353400),(1680,118211594543263),(1681,16643981409),(1682,11437535333329435811878),(1683,1144034165945630846),(1684,7674638256169058181253),(1685,9482775003198496850098),(1686,77380587539285585618550941),(1687,125357614235780),(1688,11437512784544503578655),(1689,115758115495227372037423126),(1690,107599010140684363347304516),(1691,9408960997608909955229),(1692,1711506404651393084),(1693,14020097521898996146236),(1694,11437260579115939143689),(1695,16107044961),(1696,1711436585662906427),(1697,9150553421901131186296),(1698,1116961435118477405),(1699,14093884496544902029359),(1700,9150431836806961201300),(1701,65894058146370255682830449),(1702,9335178530961348853917),(1703,127008492937426),(1704,9408852905719624155286),(1705,1148557009375576286),(1706,1148557008301383839),(1707,1148557009375445182),(1708,113945944440104512735600681),(1709,77380144799411770892746909),(1710,14020088513050675216429),(1711,299617157098871729127997325380),(1712,1026915284316102805),(1713,9445881522746920722591),(1714,11437841578103627202598),(1715,9445881516150924902576),(1716,107598678076773038438522948),(1717,5132068668962635871980456785469597),(1718,1720444884764835899),(1719,1085498367919128721),(1720,130857387704535),(1721,1148550411634622679),(1722,1441221708136013856),(1723,4685743240939995267094),(1724,108312969494662),(1725,1441220604194979871),(1726,122060220457095),(1727,10920940921525859852293),(1728,122060220211335),(1729,11474343214599618478097),(1730,122060220809351),(1731,7932955736241568268447),(1732,118210788769887),(1733,122060220555414),(1734,118207567093831),(1735,1144052860663341242),(1736,1040455223410417811),(1737,14093884494345342009403),(1738,1148557009375469775),(1739,8043748802220791185540),(1740,72845418376549429549342860),(1741,633902377326298265033976938658),(1742,2271899778577775274351287710793772),(1743,277332120402588641210264829996),(1744,262470492332633250670230126598),(1745,122060220588167),(1746,1819512527466668073),(1747,1085494518957400239),(1748,77078356169959117942071416),(1749,981902380337037398),(1750,31434358922440823179313160),(1751,1148548762098712766),(1752,118211594346631),(1753,544759510679549850211432243333),(1754,76473265944715673285705885),(1755,9150553435095270621214),(1756,127008694296791),(1757,226503556464672),(1758,114362498031751),(1759,132504439890055),(1760,8523395679379461947524),(1761,1720444884026613847),(1762,125358285881542),(1763,11843381719552337100862),(1764,13208332683068297371689),(1765,122060219670551),(1766,127008023117960),(1767,38388006981251042021662752),(1768,9445872508951535780027),(1769,2941239),(1770,77380661380303426583543967),(1771,122408425186410819356295234),(1772,1724943532630138899),(1773,14093884496544365264951),(1774,1004420922860011550),(1775,68010268423848631332905102),(1776,17114800369),(1777,115460939060763134205345854),(1778,15237582630764162039870),(1779,1932061833804546056),(1780,1400637077774827528),(1781,9408807852679108116639),(1782,1148557009912430780),(1783,1148557009912316094),(1784,111225787599528250737033264),(1785,80273342496881),(1786,1130504673687797908),(1787,8523395679381877997718),(1788,9297978721614351212598),(1789,126034796825896133218549828),(1790,8412652158497523302532),(1791,4624854909797813294788254985568404),(1792,72845455265533976401526924),(1793,17046683745),(1794,14093884498194169970782),(1795,2576128491667288936085707345477676),(1796,114362967720069),(1797,13758505093),(1798,9408807852679108141215),(1799,80273342496865),(1800,1265581320588156950),(1801,15435874401),(1802,72845455265533977341075596),(1803,8523413684433464918150),(1804,11474446838078146199614),(1805,4685968442361504858143),(1806,209461126332464),(1807,2941249),(1808,16711606453),(1809,14362091606),(1810,13959757895),(1811,16980582641),(1812,1144046262788169902),(1813,886461786547801479550077362208),(1814,1396180759362289695),(1815,7261909810680282510471119617310798),(1816,1396172513025081391),(1817,93696104915636158038458375),(1818,421967749342159459622661963987299036446724),(1819,108203214755541699263078479),(1820,140202431144134),(1821,1441220606745362485),(1822,170427993604127),(1823,1148554810150936802),(1824,1153045214095073440),(1825,1153045213557817503),(1826,14093884494345342009395),(1827,139104932864184),(1828,14130768977492731273276),(1829,140204444491960),(1830,66800826099900788803485832),(1831,127008022913171),(1832,115461677007078480159907902),(1833,9445872513900143747292),(1834,107603142224867673034735684),(1835,127008962322565),(1836,131404995559591),(1837,139104932995256),(1838,14093884491596093440062),(1839,1085493419445756077),(1840,129757876101284),(1841,129757876101316),(1842,52896666541324006669254792),(1843,6678478045741919027240),(1844,1013429776952729733),(1845,2941237),(1846,69520245219352135872135336),(1847,130857387728993),(1848,1008927827197288604),(1849,127008023118020),(1850,314473646385435442613838397520),(1851,77380587633858430155210914),(1852,126036604683378749644513372),(1853,1035925232349929606),(1854,1153054011597529264),(1855,13245334269154263154750),(1856,8449437547608159789189),(1857,107598678099293235598630948),(1858,1153054010859307168),(1859,1441221703773716511),(1860,3088695),(1861,1126026915805282482),(1862,563012082606710825),(1863,1711436585126035509),(1864,1441182120549810207),(1865,9445881516150320652447),(1866,1153054010859307228),(1867,1139543211977195740),(1868,1013431976714305681),(1869,1013431976714281105),(1870,11275083816),(1871,76473450434700800018325649),(1872,991299),(1873,132506655146191),(1874,140203236540623),(1875,77380661420846272550281435),(1876,9445881516150522241214),(1877,93091568137790504300855325),(1878,11275280424),(1879,9445881514501254660255),(1880,127008023019656),(1881,77380661380295180246335647),(1882,16644374568),(1883,9445746393866841620625),(1884,15033761832),(1885,118211594543254),(1886,62871706577752443885592712),(1887,9445746389465640984721),(1888,2474746160557239841457292339200020),(1889,16980582625),(1890,933445177517486532621052477519),(1891,102766849015396963443163156),(1892,35665599345142918205931542),(1893,1441185968370745361),(1894,127008023093384),(1895,108207678930658481849253958),(1896,1720444885033271351),(1897,16712081633),(1898,2924865),(1899,125909249327237),(1900,125909249466501),(1901,9445881507353287975057),(1902,999917328669073543),(1903,1441205210763886623),(1904,93393873465262491872837670),(1905,1040455773166420136),(1906,1139543212245663908),(1907,1396185707164639254),(1908,1143976435209003075),(1909,1616862088905768998),(1910,11363757332347545362452),(1911,11363716796102272589844),(1912,136905372270632),(1913,175926021685277),(1914,35665599345142918407258143),(1915,123709487833223),(1916,11363739317949035880468),(1917,1013431975707672733),(1918,16174612520),(1919,175925887426591),(1920,1400686012485501032),(1921,9445881507354093740240),(1922,77380144857966262831538351),(1923,11275206696),(1924,8117288054694580748349),(1925,127008962543780),(1926,65894058146376852752597022),(1927,89464680079540369936924708),(1928,1441221703773904944),(1929,15385107008019447037972),(1930,8302034746649542385821),(1931,127008022642835),(1932,1135039063399170237),(1933,1040457422433861800),(1934,1157562001754292308),(1935,1441205211233746973),(1936,122060489285782),(1937,132506252247176),(1938,1040432131384615062),(1939,9371954918370355814558),(1940,262474118076966323544475885574),(1941,9408663734191356371094),(1942,5131994374424140835061297017135237),(1943,119860593524820),(1944,631422264494694302494345109649),(1945,1144046262788145329),(1946,1080990362929848399),(1947,8707894651362471149736),(1948,59488916131983744046680402108340305926),(1949,37783285573811974187515926),(1950,1396180210076278806),(1951,1022576255735541137062188507191),(1952,127008962699430),(1953,15385147558008279416877),(1954,131957436235919),(1955,11400551742402673942569),(1956,309521584181342487388310724637),(1957,262460819745340580137078677510),(1958,136900539744310),(1959,1008926177124515936),(1960,1396198906136027189),(1961,262474421489161483201370275844),(1962,1441185969176043549),(1963,631416523351564853400065794198),(1964,1148550411634647255),(1965,108203214782563847118413862),(1966,1139536614974202029),(1967,136351858475049),(1968,138003609215126),(1969,130857387729111),(1970,14094316844858177626215),(1971,122060220588179),(1972,11363649242107862130708),(1973,20771398479259925572409333558976823340),(1974,139653412757623),(1975,85767544545301),(1976,10469416981),(1977,103915929854108),(1978,846777347407683748),(1979,1040455773166313607),(1980,10773389486384832880644),(1981,1400652473152299037),(1982,35665525535645875176710166),(1983,1387155418031472669),(1984,175934679556156),(1985,1396163717401862197),(1986,14020097521899197530172),(1987,11437445230550093045801),(1988,11437445230550092947487),(1989,38388006967746293205024816),(1990,2576140873485828577022894038941727),(1991,4259615217133407037068699517697311712884391967),(1992,933444573054567718107344601165),(1993,12027664488512300064777),(1994,309519165997544756919495245870),(1995,31435871618512959398289430),(1996,1819524075560099884),(1997,10920940892388331929617),(1998,819750800968704151),(1999,38387859407305048609513501),(2000,4686017994055792066591),(2001,175926021586975),(2002,175930383663135),(2003,1842030525804879918),(2004,1040435979809628329),(2005,819740898182479925),(2006,2150190453584401461496005454520324),(2007,1387177408263913492),(2008,9150440845105727586454),(2009,175928370511920),(2010,1693419988264484965),(2011,63477898215840277688793395428265082942),(2012,1319612968828518444),(2013,14020088509751603454037),(2014,279808000370424893023302664236),(2015,1072087508048020365558646218760),(2016,108205022599515166275854406),(2017,59486685227873450670415155984895361087),(2018,1396207697866973206),(2019,108203399286036679835312166),(2020,124826276857169123925016614),(2021,6491138631658490816576476275875877),(2022,8855419053362740609158),(2023,13577312602189103489072),(2024,36574359997423614150819857),(2025,1148557008301646014),(2026,5172583969358076896419974768468118),(2027,440756830163169145189180882972),(2028,14020088513050675290157),(2029,10920981455571303825425),(2030,14020088509751603200059),(2031,11363649242107258052628),(2032,1387164214124453908),(2033,2576175540341064600133237581004841),(2034,132506252263620),(2035,1139543212245655728),(2036,1711436585663037499),(2037,1657456612388724777),(2038,1040455772025577607),(2039,13577312604388730724423),(2040,1387137825308483604),(2041,7748194942240954539450896461873196),(2042,14093884491595489198127),(2043,1148550411634647238),(2044,1139543212245418148),(2045,8302030215556687446044),(2046,1711436585126035507),(2047,1035923583082487951),(2048,2194621922925911223719463556997246591612496477750804234244),(2049,32702415028987521927355516847590023453765615820804),(2050,3991994022093203360272889059534160422334963716),(2051,104465954168995),(2052,981897982156111924),(2053,1819512527802261548),(2054,981897982156128310),(2055,1135026966690889852),(2056,1135030815786934396),(2057,1144038015041675390),(2058,1035947774888738918),(2059,1085493419445690537),(2060,981897982156013608),(2061,7261984087989334016012984156299305),(2062,549700692145365843807275499662),(2063,819754093932625941),(2064,59243416400319521383055493),(2065,1819512527668027438),(2066,756690507694317608),(2067,314471832295522556093642571796),(2068,1139511872942481555),(2069,107598678058758090038738980),(2070,9445872513899338105005),(2071,1080962874132307989),(2072,1153061707239112815),(2073,1400723392122191904),(2074,1031427681043259561),(2075,860288145685758111),(2076,981897982155915292),(2077,1387155418165714973),(2078,1153054011731746992),(2079,9371648620262064889941),(2080,111225344837137533896097839),(2081,8264965591174996852832),(2082,115457101795695841719599151),(2083,61150735102737399132749221370119209005),(2084,76473450434699699634307231),(2085,115464222261428491102158895),(2086,13577375657532561621039),(2087,1139547610224033888),(2088,6247705149970195509013553187291140),(2089,9150409306713055330424),(2090,9372026980363782176934),(2091,1116978477548609557),(2092,623994323798500117755466940549),(2093,1008892084881104917),(2094,1013422629388877957),(2095,594283460661206683532781674650),(2096,1139536614974136489),(2097,1085494518957334694),(2098,9150598491985956544632),(2099,9150598490336890331256),(2100,9335137992517052792977),(2101,9150598493085333971064),(2102,108207236208800712819785766),(2103,3023169),(2104,1013430327111729287),(2105,945879886451055143739527192598),(2106,1072180900298019008480486547478),(2107,108203030288100962167349295),(2108,1013431426018943123),(2109,13577312604388730724400),(2110,1148555357825917087),(2111,9445872500154972758173),(2112,1148557008704381135),(2113,132506520756388),(2114,5172633491494854327299237135769750),(2115,74959267587872811111186552),(2116,9150598490336890830968),(2117,4612172453919945277469),(2118,2535563671855448907461402672087084),(2119,6752310067929776644246),(2120,1153054011597365424),(2121,111225344864159682556985361),(2122,7637744768021773295752),(2123,38387453479833145385943057),(2124,9335169517714511872120),(2125,13577312605488510992431),(2126,14093884491596093440031),(2127,8818399452329718177942),(2128,419247152002633912475140212972383449022470),(2129,125907370049669),(2130,4848082714518851612796906927161382),(2131,1040455772025315463),(2132,314472437090649410864499040297),(2133,1040457420286337199),(2134,1441221702901375008),(2135,9445818463005819134127),(2136,279807698323486957053413761044),(2137,1139540462795194525),(2138,1130507972356915350),(2139,115457101777678691008405551),(2140,262463237855265752722788368388),(2141,139104931807316),(2142,589388335463103144206827516689917627498502),(2143,13577871053491706396720),(2144,9445872513899338244253),(2145,122113314269304002955354144),(2146,1148544913941913775),(2147,1139536613564719249),(2148,123708817047688),(2149,855784546461073431),(2150,93091900318791571029205033),(2151,34155880916661280966942740),(2152,2287666510257906286612),(2153,1004404982089474194),(2154,314474553079592963810383011860),(2155,14093884498194371297374),(2156,1121528813467713696),(2157,111225861422538290866479152),(2158,123709689569413),(2159,8302025738897511932049),(2160,10604380193),(2161,101167352012950),(2162,14093884496544902553647),(2163,67103020796430335752716433),(2164,68009715161141307633746065),(2165,1139534415615606868),(2166,59157217600373864397638679064431853572),(2167,1139534412997656630),(2168,314471832295513545044687839252),(2169,1139534415614607388),(2170,11363716799951167463444),(2171,123708212650120),(2172,8302016732800721494100),(2173,11807303344999421444116),(2174,391846156621488159),(2175,16643981399),(2176,8523413689382341042342),(2177,136349911539740),(2178,14362632313),(2179,1396180759362314271),(2180,92368641335345),(2181,62870046294216368882516103),(2182,1076480171736342663),(2183,105015575683230),(2184,9445872508951536099516),(2185,15089733899766565249030),(2186,132505044304008),(2187,1153045214430683343),(2188,1153045214564942029),(2189,65894242622850078675615876),(2190,633902378027517747959585759394),(2191,8892168410377017901201),(2192,123155772080161),(2193,122113314206249756794478624),(2194,14093884491596093415511),(2195,435580207154399965940830382027568541188128),(2196,125909249695949),(2197,65894242622850079749456006),(2198,1396185709312139317),(2199,8523251546600273862791),(2200,132505782591621),(2201,3969701444668399836492560084647791767146840092),(2202,1139535514053419196),(2203,9445872508950931792053),(2204,1080995317645107374),(2205,38388007008285837146628127),(2206,114852565098909483380678705),(2207,70620024491752322905369726298567811110),(2208,111225787599531549271654441),(2209,208915598762037),(2210,8781690634856698331304),(2211,77078356133924276428062926),(2212,11843318662559812943920),(2213,1400666217383387189),(2214,1085494519158923462),(2215,314473344264642960957980794909),(2216,7748766872050815134043690043424806),(2217,1013428127551381666),(2218,68010121102126211715580016),(2219,119861130412236),(2220,1071983719068778662),(2221,8781690632659889864870),(2222,124809469681862),(2223,8449608703087040037028),(2224,1153060607929049303),(2225,7932987261437885997188),(2226,886400735277397600360252645383),(2227,968374535534575763),(2228,122060220711091),(2229,8191322731717166416004),(2230,12214526006),(2231,14362787894),(2232,97020761667621763777224726),(2233,38387748731338709361197088),(2234,34155880885129485901602836),(2235,9297667975438481661993),(2236,9371657626911563743285),(2237,1441220604396478512),(2238,38388006967746290587762729),(2239,15503482966),(2240,1013431426018992285),(2241,1139543212379906212),(2242,8302034744997187920017),(2243,1148557009174143191),(2244,8302034753246612160657),(2245,172881887584468717800025651669693069017118),(2246,77076953830054865602134148),(2247,4685981958111477760031),(2248,616566683636723465278641782950),(2249,9408979012556504359093),(2250,77380661375804228358594766),(2251,1148557008301703387),(2252,9298240002969432539332),(2253,7748791630851859145610763730280496),(2254,1080987620258488526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752789,get4 s2752789 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752789 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33da8cfc0752215 0x2abc67b4e1f9c3e 0xe6c0da91a18e8a 0x46962168dc4a347) (w 0x469e16b81b107f5 0x2dca8a6c4372299 0xcea5b9c2130ba2 0xb64787433b8426)) (q (w 0x46a62ce8f209e1f 0x276a8d5c2d922f5 0x231418b91ad8da2 0x3a0c43f887b0f5e) (w 0x217218bc6f50c6a 0x1c528d7c11b0242 0x12ac28851b18f2e 0x429c70b51b3894e))) (q (q (w 0x30ce21b8c32a14f 0x5ca36cc5d10db1 0x55a8dac0cd01a6 0x6dc1fd45338a66) (w 0x79436c51b78736 0x46e62c48f208db3 0x46ee26387930b85 0xc527f2c4311fc9)) (q (w 0x30228dec27d04f6 0x3945c74c05980a 0xf1c8dfc2f7036a 0x3b2a8e0c39b0dea) (w 0x1e2c6b34ecb8362 0x470e32990909acf 0x365e6cb842b001d 0x25a422984a32349)))) (q (q (q (w 0x148c4d051c58c06 0x1e3c29189a4a38f 0xf1c31751c98e2a 0x18547ad8b64a397) (w 0x3d6e33387050426 0x2a1e22b8567150d 0x2fac768852d0501 0x29fc3f4889f11ae)) (q (w 0xccc4078813102e 0x18b41c486350e42 0xb64465866d0cde 0xa0630d8709078e) (w 0x3f28e6c2c3015d 0x2d1273fc7051cfe 0x47461cd91cf879a 0x1c847688cc31c91))) (q (q (w 0xe241cc908c9c93 0xb64465862d0cda 0x474e30d8709078e 0xbca8eac66d2119) (w 0xb0413b51d784e6 0x476e0c585caa3b3 0x82c2108b0906a5 0x1fca584c5f90bee)) (q (w 0x349473f4aa19542 0x222c40b82130e12 0x83c31040fd81fa 0x227c6468d930d3e) (w 0x15fc2c28b131526 0xfe43b3881f104a 0xb6438281af079a 0x26848e489b28c43))))) (q (q (q (q (w 0xf1c1098bb09a4b 0x111a5d8c6150e0a 0x2a2440f4e7f9b2e 0x48408d916aa393) (w 0x221439551dd9b82 0x48c1ae51df902e 0x478e0e385cca3c3 0x46d28f2c5572345)) (q (w 0x72c23f8df30706 0x110c46a8077103e 0x2bd45448e491246 0x15cc2c985b90b76) (w 0x142c4cd900901fe 0x1c5466084031596 0x1a5c2eb91c50dc2 0x36e42188d25136a))) (q (q (w 0x88412989dc9c93 0x269c38d8c2b1ec6 0x277621886971c92 0x3c6c2e9915312d1) (w 0x23544534e498862 0xd74092811d0b72 0x1c5438d8acb0a16 0x277472491c50dc2)) (q (w 0x277634b89470862 0x235c5a8c1af16a1 0x15cc2c98a571246 0x80c2f24e499a4a) (w 0x1b8421c903722d6 0x14342888a8b2012 0x48c78a91b90407 0x30444818fa51246)))) (q (q (q (w 0x235c2588f671052 0x30944cd89a70c66 0x2ec47f18bf114ae 0x1a5c5868d25128e) (w 0xb644d486150e0a 0x14ac101443992fa 0x218c7b381231e2a 0x18cc31d84b1134e)) (q (w 0x1a8c8a08fcf1336 0x221444f8f5b0d3e 0x26744a388d111a6 0x140469285ab1356) (w 0x26a430a8697161a 0x248c21c897d05b2 0x144477d8a8a8407 0xeec1e3899b0246))) (q (q (w 0x205c10149478386 0x34944a38a8311ae 0x328a101c9231352 0x1b0431d88630a8e) (w 0x48c584869f1f9e 0xeec5898a7f113e 0x207c41088251336 0x330c60891cb0c5e)) (q (w 0x267449182031206 0x140469285ab1356 0x18543828697161a 0x10e44be82d91352) (w 0x10e61e68b268407 0x349416c8203035e 0x4762101c97d1352 0xdc435d86b90532)))))) (q (q (q (q (q (w 0x436c13d8e829207 0x35a24a3c6eb0c72 0xbcc4d4499d8c1a 0x28524d5c4210862) (w 0x23746bf4a8b85fa 0xb6c7cd41e783ce 0x235c8ef88d085b7 0x1dea46ec7090ec2)) (q (w 0xc3406d4c258dba 0x3e6e3258e629eb7 0x144a5c1c8b11705 0x12b48e64fe38246) (w 0x417e82f877ea397 0x127c53bca8514ed 0xf1c6ed51cd8946 0x1eec7ca88929bb7))) (q (q (w 0xabc6a0873f1aba 0x1d9435e8705093a 0x29fc549818514d6 0x21cc436886b0fae) (w 0x1c842bd83cd0b66 0x2c4c5498fb6855f 0x22c4651449d8cce 0x38ca2d9c6e90dfa)) (q (w 0x46c453486b809a 0x1b941a3851290db 0x224e6cb851090e7 0x1b4c28584210bed) (w 0xafc30346d389c6 0x1a3434984310ba6 0x38ce26d8eda914f 0x32927dbc591228d)))) (q (q (q (w 0x114c7935147a366 0x106404b84869e4f 0x26c629289b0a3b3 0x354e33f85a11aa5) (w 0xd3a2dac1c10b69 0x2aaa8efc30b023a 0x479e38282730c1a 0x4022436c12110d9)) (q (w 0x3e12804c5890b1e 0xb045a94f858dd2 0x2d4e396877b1cee 0x171273bc1c70b89) (w 0x312223cc4790906 0xf1c33388dd0d9a 0x29fc61344838e1a 0xb043494c2790ee))) (q (q (w 0x143c0698174a3d3 0x21228f5c4ef186e 0xb7425e84291032 0x39d45f8804f0916) (w 0x183413985f923ce 0x1c842e887050cce 0x10fc78548198c6a 0x174c12982550c0e)) (q (w 0x3e6423787fa9093 0x1d843a087430b02 0x2a4c4648dc31c0a 0x1c8438388010f5e) (w 0xcc02988469b87 0xa2c1eb4e75819a 0x13bc09343d786e2 0x16442858c7523cf))))) (q (q (q (q (w 0x2e7436890cca3db 0x29fc45b87af0dea 0x13448cf50cd915e 0x47c6072890aa3df) (w 0x1b942108fc11b0d 0x3f06091850d0a22 0x47ce08081050f3d 0xefe1e483bf0f39)) (q (w 0x2cda1e4c4351fd9 0x149452f4b3789e2 0x8042f28299061e 0x18128faca090ba6) (w 0xc9c1a08b0323d2 0x1ea28fbc3030702 0x1ea61818327068a 0x8ac62382c106a5))) (q (q (w 0x6445991f6988f 0x181c1a984a706e2 0x9ac00b83030ba6 0x35406884ef0dba) (w 0xd0419351f789e2 0x628fcc30306e2 0x179423e86611d46 0xea418f91fb8bce)) (q (w 0x9ac2e9838114ce 0x13c406a84ef0dba 0x47e48fb86048703 0xe062e980d10702) (w 0x129c57b88b30031 0x2e5439b86070c0a 0x174c18183810dce 0x47de1358271002e)))) (q (q (q (w 0x334533832123f5 0x1cdc1bd91f70f52 0x1b9c1bf873106ea 0xc0c2e9826b0702) (w 0x116c752873886eb 0xe061cd890886ff 0x245c4ca91e514b1 0x10f42e1851b140e)) (q (w 0x1a4c3ca89691ec6 0x6429885350e66 0x3448fa86e706fe 0x1934195830f01e6) (w 0x179423e86330532 0x9dc1008f5d0bce 0xc0c2e982250456 0x47a21bfc375002e))) (q (q (w 0xc843b885e50c9a 0xd4c1a786e704ee 0xc0c06680d1188e 0x181c2538375002e) (w 0xc862e9837f0c0a 0x8042f282990655 0x2d9c39780188a63 0x28a428a8a188e63)) (q (w 0x10f42e1851b140e 0x363c22b853516b6 0x1b9c39887950e72 0x311c1ab811d01aa) (w 0x9dc8629063190e 0x181425383210a62 0x5c1ba837f0c0e 0x2832190c3030ba6))))))) (q (q (q (q (q (q (w 0xf221bac9f90a46 0x1464434437f8ba6 0x1cc6190837f108e 0x1cc23b8c52513f1) (w 0x1012398c5d31db2 0x14c42f380410792 0xc8418185d30402 0x1ea66f988668a63)) (q (w 0x3fb2354c6a90885 0x19ec330443b8876 0xcac2f2800f0752 0x10140208d79083a) (w 0x1aa4433467b8ba6 0x179c2f18205112a 0x14c413b8b4b0cf6 0x181c3018bf50456))) (q (q (w 0x1cc421d83210606 0x8ae39884310ba6 0x2e120ecc1d912dd 0x10742f4432189da) (w 0x149450c4531840a 0x5342c68dde8c0f 0x1aa639a8c2e8cf7 0x1cc639c845b0d25)) (q (w 0x219e4c38b9b142d 0x1ea24b7c1af11f5 0x261a5c2c0f301ea 0x2fd64c28b9b8a32) (w 0x182e30591e906a5 0x281c623c5191431 0x377e3c487169b1f 0x1a6424c852d169d)))) (q (q (q (w 0xfd465f87610546 0x2a4c45b88290dfa 0x11bc39d8d39115a 0xe54651872117ae) (w 0x32fe4578a7f0dd2 0x112a7aec2d7236d 0x3c045b24fed899e 0x3c0637e86d10d7e)) (q (w 0xf543898e890665 0x2d32744c7030dd2 0x16cc3a0867508de 0x14b439086fd0dd2) (w 0x22dc41487210e86 0x22b454988af14fe 0x126437486fd0e26 0xb233acaad16fa))) (q (q (w 0x4b41fb402d838e 0x2d363c28b52825b 0x3b3c3bf51f58ad2 0x1d02767c71f0d9a) (w 0x9fe1cc83f504fe 0xe6c1fa8aaf1945 0x52c0d051f7878e 0x465e2c591968297)) (q (w 0x3a7a874c1c521d1 0x13b48384e9f8ad2 0xee60e283b8a0e3 0x47321e7c709079d) (w 0x1bcc7dd51cd8b42 0x31e5cf80c69f77 0x191a5cfc5a71ead 0x2c54346478c46))))) (q (q (q (q (w 0x240e1eb8902950f 0x1aa253bc5a114ed 0x18946cf46a98db6 0x31ee0e08c7a9b3f) (w 0x46427abc70322e1 0x117c8aa51718ba6 0x11ce23e8472a2ab 0x1b628c8c4532349)) (q (w 0x1c1424e46d98c22 0x42a638690a8893b 0x21aa5b9c61116e5 0x1b24369486b8e1a) (w 0x1b4e37a913a8d93 0xaba1c7c619071d 0x105c22542af8366 0x469607689b2a277))) (q (q (w 0x45127cdc4171f35 0x47e635a86050566 0x3a9e3c587331d4d 0x334e2b0858d19a5) (w 0xb4a8fdcb031965 0x96458151fd8732 0x2c8e5918b9284b3 0x1b6c5ca82b30c09)) (q (w 0x5340a48fcca3ff 0x36e420b9154a403 0x480e34b8fe5229a 0x48164ff86171309) (w 0x2332640c2671901 0x1d0a903c6ff0c2e 0x2d32904c7230a5a 0x47247434b4d8b22)))) (q (q (q (w 0x482e28c89fc9d0f 0x2fa65f48adb0395 0x26604c8653090d 0x48362b483b102f9) (w 0x2a925f5c72117d5 0xcda552c6f50742 0x47ba907c36906ce 0xf1c46e51ef8122)) (q (w 0x2a4c66686b4a423 0xfdc5cb881f0c66 0xf1c67c8dda999b 0x10f48fc4cf9836a) (w 0x39842e9860303f6 0x1ba490351f99cc6 0x474e8e98beaa40f 0x38026b0cd610555))) (q (q (w 0x14944ff4e0189be 0x48567618a432427 0x1256249849521ad 0x5240b983d70341) (w 0x164c49e40cf819e 0x435e89685051436 0x1c52896c2530891 0x291484e8ce999d2)) (q (w 0x3b409e80651d9a 0x41c3e388d71412 0x403c40a8817035e 0x16242c790d7127a) (w 0x435e2d585730b26 0x171422485611b2d 0x136c0e3807f08c2 0x16142bf88f7224e)))))) (q (q (q (q (q (w 0x3e943b282dd059e 0x29e440b881f11ae 0x27c452881af1c5a 0xf1c38482f712ee) (w 0x5e401c8894a24f 0x46a42b0811b02ee 0x2b4477d9201201e 0x457201cca5b0386)) (q (w 0x485e6b8915d8862 0x449c3328667148a 0xc44197871b06ba 0x449e86b8ed314b6) (w 0xe0c86b8039127a 0x371201cced311ce 0x4866229842b0982 0xee476481bb11ed))) (q (q (w 0x403c8d4856101fe 0x449c49e81c31df6 0x486401c91bf1232 0x1c2417b8a390df2) (w 0xee290cd0d7078e 0x24f447b89190ac2 0x3b240d781bb036a 0x282290dcf2101fe)) (q (w 0x1fc47b81bb0faa 0x116290ec4170896 0x235422484ef00ee 0x48748078d970806) (w 0xbdc4bb921b2022 0x486e197831106ba 0x23542778ad108b1 0x10ac20184c1127a)))) (q (q (q (w 0x486c4738039224e 0x1c244bb871b2432 0x298a01cd0d7078e 0xe601c88e790ae) (w 0x172a6f3cde71011 0x46e42b850d7a39a 0x171c23a85caa24f 0xd6401c89cca433)) (q (w 0x207c7d24039932e 0x974218812aa437 0x104019803f088e 0xfe0668c7f01f6) (w 0x24f207dc5191435 0x234c839412b959a 0xf1c4458887102e 0x234e24e881e84bb))) (q (q (w 0x2e3a566d1630a1d 0xe44d9507385ee 0xe64cb871b06b6 0x48760dd82dd16d1) (w 0x33a201cc03917f1 0x18cc89f4ce98b56 0x84c38482d90906 0x2852241c6150cce)) (q (w 0xb6430d8d7f138e 0x487e2418812a27f 0x4ae07f81070255 0x24f207ec66701f9) (w 0x15cc2c98a892436 0x10c4370850b0256 0xcbc01c82371dc6 0x1b4490f8b648257))))) (q (q (q (q (w 0x185407e88dd1472 0x486e1e382130cce 0x487e221847b1b89 0x486c522812b01f5) (w 0x239c01c82d91412 0x11ac32340fb99d2 0x3da44eb89908257 0x1f8c57c88771626)) (q (w 0x1844382824b0fca 0x10842188a450ba2 0x38ca473c9f114a2 0x185464949918f12) (w 0x3ec71089cc94a3 0x173c319883e9927 0x179c2f5883f8842 0x404480784170886))) (q (q (w 0x3e9290dcce90072 0x24f4469c3cd11a6 0x3c8461a81230842 0x1854333921b0b12) (w 0x229c7b18a450e0a 0x7740f28a3922a6 0x1a5c07d89cd12ee 0x324c4d9885714c6)) (q (w 0x488601c8ce905b2 0x486c42684171815 0x46e47b39011201e 0x234c49e81230b26) (w 0x1c1416c84210866 0x298c33380390c2a 0x25dc8a98ce910ae 0x110a469c0fb139a)))) (q (q (q (w 0x30d4808900f082e 0x27344bb915311a6 0x1bc47b48d381f6 0x403c42688e71c16) (w 0x46e454e8f670a22 0x3bdc09185931412 0x29c43108639127a 0x199c4698a390df2)) (q (w 0x3ec4e689f10c2a 0x324c4d9885714c6 0x488401c8ce905b2 0x2b34221403997f2) (w 0x25a480886e111aa 0x25dc2188db922a6 0x33a434b80fb139a 0xe452248d390ae))) (q (q (w 0x282201ccbf911a6 0x3ec4e68e21234a 0x3bec6cb40398072 0x5342b0853c81f7) (w 0x205c4148fca91a7 0x86208802091cf 0x25de399814d20bd 0x26ce399859f0ef5)) (q (w 0x429a4f8c1e30f4d 0x13b42ce85131fc6 0x2b362928a089473 0x4772605c303069d) (w 0x10bc2244c938b26 0x183c2e88d5e99d3 0xf546984d5f8dd6 0xa6c24286629f97)))))))) (q (q (q (q (q (q (q (w 0x403e3c58e948537 0x3f72808c2dd236d 0x38761c483c11c3a 0xf4282fc4351b79) (w 0x83c2fc43d18ae6 0x3b5467b51a58cd6 0x26968e389a49dab 0x46de1c482fd1d91)) (q (w 0x39b25f9c50117e5 0xbac88f51c7990e 0x315e0e18c56a23f 0x268c4d48e490405) (w 0x1c543c489b517e6 0x3b4c4d7897d05b2 0x1bcc2ab91f68407 0x26a64a787f692fb))) (q (q (w 0x373a724d08d0e7d 0x330410151f78aae 0x268c76989af13ba 0x486e38a878917e6) (w 0x330c0e390790b89 0x143443689231dfe 0x105c44a900909de 0x10cc21589a70836)) (q (w 0x1fc224844b1356 0x221490e88e309b6 0x376c46b88d11052 0x2c34101921b1336) (w 0x1e244da872113ba 0x268c76989af0e2a 0x112a101cd2517e6 0x2692436c41b00fa)))) (q (q (q (w 0x1b848cc42038406 0x11dc2f548e38a16 0x105c57a844304aa 0x11de31f8c4484ab) (w 0xe641688ba91fb1 0xf1c78f49238de2 0x91e32682469337 0x1dfa401c08f1005)) (q (w 0x2e545bc49a3a16a 0x18043bf49a584ee 0x80c4d846018a26 0x82c4d142039342) (w 0x26862fb85fb0cca 0x9224d1c0910181 0xf0c3ce49a79406 0x20ae41584149357))) (q (q (w 0x185c6ac8dcb0665 0x22dc40b83c70426 0xf140d88b10935f 0x116c8ca49b18e06) (w 0x117e22f8d96936b 0x1e4458b44a98952 0x280e24985f693bb 0xbdc1c98ac70631)) (q (w 0x21ac08787a2958f 0x1f743ce82fd066e 0x9ec01781ed0fb2 0x21dc58985dd0bb6) (w 0x22dc45788ad102e 0x11a45d645db8ba2 0x162c2ca8daa88d3 0x84c78088dc8fbb))))) (q (q (q (q (w 0x3b0c50c486b878e 0x285469e8866961b 0xfd41fc8d7f126e 0x20a440b87ed10ee) (w 0x275450988d7119e 0xbfc36a86c5046e 0x3394140486785fa 0xbdc3f983a5142a)) (q (w 0xd82140c2fd05fe 0x286c6b083251d86 0x69c14082791996 0x20a43f683f91afe) (w 0x8dc19789d51426 0x2c4506815905ea 0x411417b82030bae 0x1a5c16c861b10ce))) (q (q (w 0xe0c36883c70e12 0xa0431a81e69623 0x2c4443f89372266 0x1b5436289d51426) (w 0x41140ac82fd05ee 0x1a5c16c861b10ce 0xa0636883c70e12 0x208c5858fb51619)) (q (w 0xa0431683f51436 0xb642eb80b1141a 0x80c1e387090c36 0xe8c00a428185ee) (w 0x174c72f43a3a0e2 0x219e2a58a088d8b 0x7040d081671c29 0x19e44304167814a)))) (q (q (q (w 0x2c363c88b1c90c3 0x2c462c685971015 0x2c5e2d1859d1015 0x287a05cc0b9095d) (w 0x22ec0614b1d8a3a 0x15c05c48bb8992 0x2de628a8a1e8173 0x2c5c50789fd1622)) (q (w 0x5c45974b118122 0x211439b8151061a 0x294050880b04ee 0x2440478961014e) (w 0x2de20a8cb110116 0x4840298a0f1176 0x52413b880b108a 0x6840a581a3029a))) (q (q (w 0x23c0e0896102a2 0x2c444fe808b0122 0x48428a8a0e82a3 0x127c2648063143e) (w 0xaec15a80b90186 0xf7481b827707d2 0x1464507406392c2 0x2dd40b8c1210173)) (q (w 0xf7481b806304e2 0x5c40ce406392c2 0x704031880b029a 0x54458889fd0122) (w 0x46c05c4063811e 0x18c4228149033a 0x2c4404589fd0382 0x36c0b7853c80c7)))))) (q (q (q (q (q (w 0x2114278837b06ee 0x2840c9880b04ee 0x18c0ca80a7014a 0x2440458b1102a2) (w 0x287a031c961011e 0x41146ce41518a46 0x29ac3b084990f7a 0x126434c8d9c82df)) (q (w 0x29ac3b083f517ae 0x1ebc54988211192 0x283a0b8c80115f2 0x29c40585191e42) (w 0x4622138c9fd0332 0x27f4138815120f2 0x9c60cc80a70382 0xad63d788e716bd))) (q (q (w 0x7040ce8b170171 0x159c0a8430d93fa 0x542186c9fd061a 0x5e41eb80c109b6) (w 0x258413889fd061a 0x5460a480630382 0x30458e84c920f1 0x46c0678175141e)) (q (w 0x5440ca8197019a 0x52403181c112c2 0x29c2cb81a0819f 0x283c28e8a1f20f2) (w 0x704066811b02ea 0x18e067814900c6 0x148c50f85930171 0x704031819f13fa)))) (q (q (q (w 0x342a031c0cf0292 0x1ec8b540b98b42 0x136c61c84451b46 0x313461140cf8862) (w 0x5d617f8a8a82a3 0x1b620cac59b1369 0x8617b8f690042 0x4f20cbcce50ae9)) (q (w 0x3bdc3d441ad835a 0xc362c688d284e3 0x19cc10b87990561 0x29b2153c3d3054e) (w 0x1f2a158c5051022 0x1c0c5468339054a 0x46cc53b437785ee 0x166c790437b9b2e))) (q (q (w 0xfa601a844487a7 0x1ec810449f9af2 0x49408e87a88a2b 0x1cde2c891fa8aeb) (w 0x23523ccc8b11f09 0x15c488b480b8862 0x10ac2c784ae908b 0x22c62928a0a895f)) (q (w 0x211245dc5251211 0x3dba422c45308b6 0x1dc2469c203174a 0x145c48447718a3e) (w 0x396463248e79216 0x101c2214961845e 0x29b6092811d22c6 0x5400c84050885))))) (q (q (q (q (w 0x454c53691b91b2e 0x30e48dc8d96880b 0x162474a4a8b823a 0x2c5e14283149623) (w 0x242258ec39f1f0a 0x27fa597c5490aa2 0x147c5064b7581da 0x71426d80c496f3)) (q (w 0x2324414827511ca 0x45c45eb892504a6 0x273c3cb87210da6 0x25244e482670e2a) (w 0x17941478633202e 0x41844e6839503ee 0x1c6c1ad82030ba6 0x2e9625f89be83ef))) (q (q (w 0x7de0fb8ba990ae 0x229c277856d0a15 0x1c6c6f988490862 0x26fa2b6c5d31eee) (w 0x2fce3c78bad8a46 0x3c2c2f2847d0cc2 0x26ec0fb87150ba6 0x26ec5f9871483ef)) (q (w 0x370c64989bc97e7 0x23240e58b9d124a 0xc5457c87af1042 0x27343cb83950e42) (w 0x934302866517e6 0x1bec0fb81dd03fa 0x2ea44e789bb203e 0x252c08a85d31392)))) (q (q (q (w 0xd6c1018715138a 0x1e4c5d241f78e36 0x45ba0fbc71503ee 0xfea0fbc1f71e36) (w 0xe14539424da292 0x1ce629a87389297 0xc2c2778e8b0a1a 0x27e421d91631af2)) (q (w 0x10c13585230a3a 0x178c2f28f3703aa 0x247466087150d4e 0x7562e98b390456) (w 0x238a353cf6713f1 0x1ea44fc84310836 0x2ce43b686a706fe 0x75438a87970ba6))) (q (q (w 0x75628e85230b56 0x174c218841b2331 0x1a9e2788e8a86ff 0x3545c048e38e66) (w 0x196458189a5040e 0x6420b8e631e16 0x174c4ad90c511c6 0x3cda06ac30b0456)) (q (w 0x3ac471146598cc2 0x87420d8ed7006a 0x388a471c5d303aa 0x238c3d48e4f043a) (w 0x7dc2e983c903aa 0x7560fb81d51c4e 0x35e418584ef1d15 0x225a1e4c5d30876))))))) (q (q (q (q (q (q (w 0xd475848978b3e 0x8ac7318295040e 0x1e3c8b048e39e16 0x2696133865892b7) (w 0x3c695832115ee 0xd1461584370a0e 0x174c38a871b067e 0x1c6c0c385750456)) (q (w 0x238c2e98575083a 0xcfe20e800e830f 0x99c677876915ed 0x174c2f28f370792) (w 0x386a20ec7150456 0x28b42b9892f035e 0x3d3c1e98f212352 0x2e064c48a2705b2))) (q (q (w 0x19644b4826715ed 0x11f45c0878f10ae 0x199438a91b3083a 0x174c47181871ec6) (w 0x61e0fb81d50456 0x261c4fc91e51215 0x1b44789441d942e 0x33dc471cb991042)) (q (w 0x25a61ca86f505b2 0x28125c0c5191309 0x2e044b48ba98a32 0x71c20e820311a6) (w 0x2c4b080c1034e 0x116c25686e709e6 0x1a4c7148731067a 0x99c135828f22e2)))) (q (q (q (w 0x1e3c01c89490cb2 0x1c54115871b0ba6 0x8743cb441d8c66 0x11f420e445b941a) (w 0x4f428c8c3c883b 0x1f0457c8fae89e7 0x13ce10188d309e6 0x27e448582d913a5)) (q (w 0x71c2798a17130e 0x69403280c1034e 0x1b9c06c844912c2 0xcf41a084ab095a) (w 0x45c43498e290e62 0x10c133826b15ee 0x179479b829303ba 0x1e3c01c841d0512))) (q (q (w 0x1c6c38a85d308b6 0x2f5a06cc22b0406 0x1e245fe42898da2 0x269206cc71501b2) (w 0x35422d8af70f1e 0x17c20b841b080e 0x174c06c83451856 0x1c6c38a81d90456)) (q (w 0x174c2728b5a81ab 0x398c14a8207006a 0x283206ccf0b0456 0x4342149c21d0f1e) (w 0x18cc1e685e503ba 0x69c0e18b99125a 0x14d406d85c501f2 0x13c459b8e8b0a76))))) (q (q (q (q (w 0x27e46d5840701da 0x105c20d842d087a 0x285c4c3839505b2 0x8ac10181d90ba6) (w 0xd0601c872101b2 0xe5428c8be91255 0x36c2e280f90386 0x13c4745853b0a6a)) (q (w 0x10f42038019166e 0x174c20b841b085a 0xe41a0820303b2 0x8bc1a2833d08b6) (w 0x18143018e3f180a 0x1c6c14980d901aa 0x35611585d30e2a 0x283206cc0391455))) (q (q (w 0x61c06a40db8a32 0x1b4a06ac1f703aa 0x1ce46e041878e42 0x179402183c922c6) (w 0x2474135864d0bc6 0x2d2c7a7433d8ba6 0x3cdc13b864b0612 0x369c115914d067a)) (q (w 0x3b4c4ae8e270ba6 0x7dc06a8ed317fa 0x3560fb8cc103aa 0x9320eaccc11759) (w 0x7544dd41f785ba 0x10c48b741d59982 0x239403f84db0892 0x34ec464882904ea)))) (q (q (q (w 0xe544e480d51382 0x3b0c4e6835b0406 0x273a126ccc103aa 0x33040ea824d10ae) (w 0x13542e641d58e36 0x144437090a6849b 0xcf621b858f1866 0x22548f291eb1209)) (q (w 0x235431a805308fe 0x273480684491ce6 0xcf42dd85b70b72 0x3544e08ec31b72) (w 0x10c4287850b12fe 0xd0677187150dc2 0x26fc1e4c0b106b9 0x7544bf89bd0682))) (q (q (w 0xd064dd80d51392 0xd0220ec31106b9 0xd0638d89bb0a32 0x2cb222dc3990ff1) (w 0xe5437a86d70d9e 0xa2614483188957 0x215442987af118e 0x2662256c3950dea)) (q (w 0xe5469d84f190ae 0x102c8e244f39d1a 0x10c442b88d51872 0x136c82f8519130e) (w 0x2324414827511c2 0x2614746839509e6 0x30e46f944f39d1a 0x136c218905f11aa)))))) (q (q (q (q (q (w 0x14d64fe8519141e 0x2b2c42b86e12389 0x3fc28c8a0f0862 0x9d441187c3027a) (w 0x14ee4fe81bb00de 0xe5429d853511dd 0x13cc4c589fd01da 0x13ce1a081d501aa)) (q (w 0x13cc29ace210405 0x164c83f44f38682 0x196676180388a77 0x235453644f389e6) (w 0x455437084cd1596 0x36e442b9153238a 0x7645d48a170862 0x13ce1a080d509e6))) (q (q (w 0x289a369c3e118b9 0x1ce627987319a7e 0x388a42ac51d13f1 0x11c12548c78a3a) (w 0x1f9467b83f916fe 0xb6430d81e51042 0x247621891c4808f 0x142c20584a1001d)) (q (w 0x10c46d88e731872 0x1b6c3aa856b0dc2 0x177c206891d2166 0x3da43198ded0daa) (w 0x2be443b88c10706 0x79430d8047166a 0x80c06a85ed0df2 0x1404085834106ae)))) (q (q (q (w 0x23060de8739118e 0x25862d086850eed 0x3a7406a88c1106d 0x3c9c270483783aa) (w 0x102c091807b0942 0x3ac47398c390a16 0x1b842188db11596 0x23042e78c5e9183)) (q (w 0x186c0f286f9123a 0x3cba4b4c0ed13fa 0x25ac3a9856312c2 0x25a43c0872d0766) (w 0x26144fe804710ee 0x3542f6883701da 0x80c27981d503b2 0x1404085834106ae))) (q (q (w 0xece0de8739118e 0x148c4fe91751211 0x6f41d988d31d3a 0x80c39c81d501aa) (w 0x27f21d9c34106ae 0x3a742918837a2ee 0x80c39c81d501aa 0xece1a083b306ae)) (q (w 0x80a469c7811ac5 0xecc38d49618162 0xe141e0862a8767 0x12c446a496985f2) (w 0x2cb62a891a2934b 0x1bc443b8a7f16c1 0x14cc0b94b378c6a 0xe4c07290ce96b7))))) (q (q (q (q (w 0x2eb63708aca96c3 0x24bc8f088d3123a 0xd5c10e8a0d035e 0x2ade3888ab691a7) (w 0x173c460887718bd 0x10c43ac91c5008e 0x87450688d3156e 0x79437c8e8d1456)) (q (w 0x186c38d83570406 0xecc50f8a231312 0x7541a084f30e72 0x2282023c0d50bda) (w 0x23b46df84dd11aa 0xc5457c88211562 0x10c406c8c39072a 0x27ec0f280ed1c4e))) (q (q (w 0x35450f89bf008e 0xd06562831483ab 0x2ff21d9c0ed1562 0x33044df41d583aa) (w 0x14d40ea84f39312 0x158400741d5937e 0x3b4c02347398ace 0x1bcc37889fc9183)) (q (w 0x75646081d491a7 0x2f5c29f863312e1 0x1ebc41088c91946 0xe5439084d915f2) (w 0x25c66018a0a9183 0x40325f4c1af21e1 0xaba261c4c3099e 0x2b2c49284b101fe)))) (q (q (q (w 0x115c276859d1b8a 0x10c44e281150a56 0x21c2157c9bb0a92 0x21c25f9c0530236) (w 0x143c37084ef174e 0x202c8c885a917e6 0x35415784c31b9a 0x273c21881d50b56)) (q (w 0x35602389bd1bc2 0x2b0c26182531b99 0x1c6c37084ed214e 0x10c406a85110a16) (w 0x75428e8047137a 0x35471389cc81ab 0x106473940d5808e 0x242407a8cea855f))) (q (q (w 0x21c671080d48987 0x10225f9c52303a9 0x10ec79786ab055e 0x144437085a31672) (w 0x24ac0918acb2352 0x30e45f98a090302 0x231c280843122fe 0x1c543c680d503aa)) (q (w 0x3564388203008e 0x752157ca6d1595 0x1c543c380d51c06 0x1aac7144047808e) (w 0xafc02a80d58892 0x11c1978c2b1c2e 0xb648a041d58ba6 0x21c62b491e28f1b))))))))) (q (q (q (q (q (q (q (q (w 0x1f1c49f81070279 0x23e44048d910376 0x1fc53a80ed10ba 0x11241ca806500ee) (w 0x3b0c8098a6311aa 0x80c2918a2d1b72 0x300c21880471552 0x47948f5891a94db)) (q (w 0x18d423f805310ba 0x297473988d50892 0x16ec2dc8a631a4e 0x3b0c19e8ed30b6e) (w 0x1c544cc8a3b1b72 0x3b8c370850b1596 0x10c4023832f14da 0xcbc1e44b399806))) (q (q (w 0x1c6c59c8a2d1332 0x300c280804714da 0x212411080d48793 0x1c5438d8f1b1e82) (w 0x300c21883c9180a 0x217206ac047065e 0x28b21e4c07b00ea 0x3545054a6d9da6)) (q (w 0x2ce623087fa81ab 0x1bc443b8a7f1769 0xe547764bb58c6a 0x30161de91b697e7) (w 0x111c304910d0891 0x31361e28ec8987b 0x3b9a62ec3c721a9 0x15cc07f87651022)))) (q (q (q (w 0x317e1e3850b0a1e 0x11c21886090cca 0x3fc1058df698cb 0x3192649cee716de) (w 0x2bdc0ea4ccb8dc2 0x174c023832f228a 0xf0c33b4af78e2a 0x19bc8e94ceb878e)) (q (w 0x45438483c71196 0x342e30d82d9065e 0x45419b81750665 0x18ac3214175865e) (w 0x2d3c44782630592 0x14b423784990ff6 0x352a131ced10ec2 0xb2600780150032))) (q (q (w 0x98c5eb462b8aca 0x232446b8ca31a72 0x4543848721056a 0x1bd41ca82f7065e) (w 0xad61c1862c84c7 0x323a131c3c704c5 0x1cec1314643974e 0x182407f8fc484c7)) (q (w 0x2eb4771488f8a1e 0x367a5a7c047065e 0x2d4a5d6cd75215a 0x2e146ff4c8f8f02) (w 0x24bc0d38aff0322 0xb6440f8fa516d2 0x1e3c0588a271512 0x2ad406a8e270e2a))))) (q (q (q (q (w 0x3fc3718f1b0a02 0x1b842858573169e 0x2aa4023832f1dc6 0x1e3c75c83b10862) (w 0x36ea0c8caa90e2a 0xf1c54482d9036a 0x3ae40588a27121a 0x3fc28585730322)) (q (w 0x3b8c2188b4f0dc2 0x11c19785011e36 0x389c38a878f1552 0x1a9a0c8cab501aa) (w 0x455c3d4872f060e 0x2bdc5b3822d0d12 0x2aa42e98e6f1db2 0x6445fe8ab51c4e))) (q (q (w 0x2ff44db87150f1e 0x2aa43c7819117ea 0xf940d041918e2a 0x2edc638422d814a) (w 0x3cc0a4822d19e6 0x5cc0478cf287cb 0x47bc22a4689845a 0x75460446a79c16)) (q (w 0x205c525817483ab 0x38740f388cb0732 0x18d430d862d1192 0x471450785cf1a16) (w 0x284c197811503aa 0x285c16c89f90de6 0x3541e38709130e 0x35fc50a41e7808e)))) (q (q (q (w 0x205c3f68d0516ca 0xa044648e1d0732 0x342c31a861b0c5a 0x1bcc509832f022a) (w 0x25f448583c70e12 0xe0c5ee428185b2 0x2da4519892d034e 0x26de1e382d91f4a)) (q (w 0x24b407f81490349 0xaf415d879b0666 0x15cc33286050416 0x29e45498a6b0ec2) (w 0x101c83c89b7103e 0x283c2e98af71db2 0x10b421a8b850502 0xf1c4be890b03ce))) (q (q (w 0x35416c87090e42 0x261c7698857142e 0x11c4ac8a0d13f2 0x6445fc87151552) (w 0x174c1c18dfe83cf 0x11840e192010e82 0x381c4958f950c0a 0xbf410586650c4a)) (q (w 0x15f42c08b9d05ea 0xccc3b090450a32 0x2a2453f8f3d066e 0x207c4108a791526) (w 0x434387832f022a 0xa065c283c70e42 0x181639c9079080d 0x26de65b85191255)))))) (q (q (q (q (q (w 0x133450ad1d908a9 0x25244db92010292 0xe0c302817d02ee 0xa045b48a33034e) (w 0x7642168435170a 0xa0616c8cb7078e 0x23a24a4d0dd11a9 0x15cc3b385190376)) (q (w 0x37143048efb0cca 0x34bc1bc807500aa 0x70c0a689491be6 0x26da525c047078e) (w 0x52452549b785b2 0x2bde8f486089497 0x14402a91910336 0x2524697837900a6))) (q (q (w 0x37fc15a80628337 0x66c5c2840b0102 0x292c18689491a5e 0x1b8c37089b70386) (w 0xa040ea91c50db6 0x79c5fc8aa9008e 0x1c543cb80d5118e 0x18e16c82030322)) (q (w 0x207c28c83811465 0x66e1e3810d1512 0x3cf419b90451461 0x208453c8a9314fe) (w 0xcbc08a83f5103e 0xe02140c3c70e42 0x15f42c082810a32 0x2fe416c80630336)))) (q (q (q (w 0x79c086870f0322 0x3540238203118e 0x80c46381e71752 0x231c0f38aa91702) (w 0x7546e240638406 0x18c3c98bfa8337 0x80c46381e70e2a 0x18c3c48bfa80c7)) (q (w 0x80c38a88c703ce 0x2284898880a80c7 0x48408d859d0f2e 0x205c44741d58b4a) (w 0x3b440cd88d70d56 0x15cc06a87971e4e 0x75449783c501b2 0xcbc77186e10a16))) (q (q (w 0x79e0238b4f0862 0x182416c820b17ed 0x79c6f0876d144e 0x75449783c5035e) (w 0x142c5a780ff1312 0x11c1978ee30dc2 0x2c474e41d58862 0x11c1978f1b0a02)) (q (w 0xb0c06040b19552 0x3020f3cf330d26 0x18247ce824f057a 0x11fc029808103ce) (w 0x252473984490336 0x36e419e85b90b76 0x2c40ea8ed310ae 0x10c45a786e10a16))))) (q (q (q (q (w 0xcbc0c880631dc6 0x1c6c38a8aa9008e 0xde489540638406 0x111a058c4cd0982) (w 0x446a0c8c435174e 0x40944cb419b801e 0x14c02e8c3c83ab 0x93e16c8c1083cf)) (q (w 0x4f2140c39b1215 0xa3404e42b59c22 0x3f3204ec0c3017a 0x33940ba428d802a) (w 0xcf63f68d7e8587 0x10d611d8639182d 0x159c83c85610519 0xa3600c828c8afb))) (q (q (w 0xa32126c1c70499 0x71c1268c591d6e 0x1a4e26a8e768b73 0xcdc387c8111bb5) (w 0xf1c38486d70d9e 0x223e00a819a9023 0xa32463c66d1f29 0x1e044b587530a5e)) (q (w 0xe4c8df452f8e5a 0x158c2b5828c936f 0x1a642068dfa8ac7 0x1ec4223880f0d36) (w 0x317c105825316da 0x1c240de8c65078e 0x3541ae86e10b9e 0x1c6c2188ab5238a)))) (q (q (q (w 0xbdc19789f9140a 0x389c188821d008e 0x15ae03186f90bae 0x42ea34cc385171d) (w 0x205c282456b8ad6 0x229c4fc469b91ae 0x39bc55a8e27043a 0x15ac4fe8ec313f6)) (q (w 0x128c8968c2a9463 0xd747378a31086e 0x27f438d8ec313f6 0x11c197856b13f2) (w 0x8760318311043a 0x158c796456b8a46 0x2c25084e1024e 0x94c57a8d2f0892))) (q (q (w 0x3194285803f044e 0x389c48e86e11596 0xcbc38d835d156a 0xf1c4db890d0862) (w 0x1bec1888293156e 0x18c38a873b043a 0xfe761856b008e 0xfc72b856d1ec5)) (q (w 0x2ad41498a2706ba 0x15ac38a8ec30e36 0xc44023832f1c4e 0x38e4146403f80c6) (w 0x112435584a31c52 0x3d0412a88490442 0xcbc2188f1b1ec6 0x87638a871b008e))))))) (q (q (q (q (q (q (w 0x27ea06dc52301b5 0x87406dc0db10aa 0x2b0c1298eb0844f 0x11c197835d01b6) (w 0x38e212ac0630622 0x3712149c0db0862 0x1e5c60986030d56 0x95420f800f0526)) (q (w 0x1c6c38a8227007e 0x3a8c752879684ab 0x95601f871504aa 0x2b2c285859d024d) (w 0x354158892e8527 0x3647a78e390b3a 0x15cc01f8063008e 0x354158892a89c3))) (q (q (w 0x28247978e390b3a 0x15cc01f8063008e 0x371425084e10a46 0x89c06d84310a16) (w 0x3b32113c2550dc2 0x89c06d8ac304a6 0x46c2d442558e36 0x1dc304840b0eda)) (q (w 0x2b2c285825300fa 0x1b8406d84311d9a 0x1c6c113845708a6 0x3b9a06dc2550e2a) (w 0x11a113c7210e1e 0x36c0318311181e 0x28143c9903c81b7 0x35dc0768665058e)))) (q (q (q (w 0x1bd40868b15044e 0xfc01c83c7072a 0x230212ac04700c6 0x27e450b8a750f26) (w 0xe5437a804704aa 0xfc06d803900c6 0x281428c8a1684ab 0x95406a8de10563)) (q (w 0xf1c42b80d484ab 0x44f411344a1808e 0x45ec4c880d50e42 0x6ec53f881f11d2) (w 0x3e0c594880f14f2 0x43f428c892b0942 0x18c1ca8047021a 0x89e01f80db0072))) (q (q (w 0x12844c890d501a9 0x3bfc13a892d11d6 0x3b453a8af91042 0xe5412a822713f2) (w 0x36c01c804700c6 0x94c665403f807e 0x215c1ae91c501aa 0x11c197871b1da6)) (q (w 0x87469780630622 0x10c406d8db91292 0xe5462e403f807e 0x2084464827e808f) (w 0x151457c87af02e2 0xcbc08a8a750aa6 0x1c8438483950dea 0xf1479d4063878e))))) (q (q (q (q (w 0x1d045958eec81ab 0x476c8d940db8dea 0x16447db9187239a 0x8761ad820282e3) (w 0x29fc3a185571375 0x1bd43908c23119e 0x27244828fab139e 0x2aa466082031386)) (q (w 0x33044e74227807e 0x1fc13a88f084ab 0x15cc113803886b7 0x33044e4422790ae) (w 0x128654a8d3a86bb 0x46fc48844e194ae 0xfc06383c71986 0x2aa401c82030dea))) (q (q (w 0x2b1413a456b844e 0xe6c03f88f9154a 0x1634532893e8adb 0x422c50545a99042) (w 0x18d4554820305ee 0x6dc4e98a0a8c07 0x6de26d88f905ba 0x282c1468be10b51)) (q (w 0x112c2248417094a 0x80c17b856d036e 0xe6c3018a3b1552 0xe442b856b1236) (w 0x20a477941b7844e 0xf1c768839b11ae 0x89c0db8a5d122a 0x6de01c857310ae)))) (q (q (q (w 0x332426d807f1d79 0x6ec2cb858d11e6 0xfdc49c82c7034e 0x80a113ceff07ea) (w 0x15ae1ca84a59552 0x3b4446b8829044e 0x29741ae8573078e 0x6de0db803910ae)) (q (w 0x89e4988593141d 0x136c03f913b2019 0x23944e085970b1a 0x72c13a8d3b124a) (w 0x235c467882914fe 0xd644e189cf14ae 0x6dc2b9803f0e36 0xe42b5803910ae))) (q (q (w 0xc6427e874486bb 0x1bd457c8a7f184e 0x3ef47f78aaa89fb 0x3fa47dd8553211a) (w 0x15ae30686350e8a 0x15ac46487af14e9 0x203c441889b1c62 0x1bd4197811509fa)) (q (w 0x1c3452a863505ee 0x291c18b81e90c1a 0x3ef22b6c395007e 0x16a634f86a508ca) (w 0x146449f85931439 0x29d455d82f71c5a 0xfc42b8a470e1a 0xd7425283951416)))))) (q (q (q (q (q (w 0x4352301c8570072 0x180c06383c716ea 0xe401f84a5072a 0x6de761835d036e) (w 0x6da1aec7211731 0x198c73e41b79da6 0x2e4c59082b904ce 0x2e8a301c4d91b8a)) (q (w 0x198e3908b97078e 0x1a7c419827b1f31 0x227c7178a831d06 0x231471b8a9310f2) (w 0x2fac55188bd1186 0x199c13985d10e0a 0x1aae390860d0c6a 0xe41ca8b0714e9))) (q (q (w 0x2874554895b0406 0x6ec16e8a0b0a32 0x297426d901311f2 0x1c3e42b8f230896) (w 0x10f6809843d1869 0x29e48d78e2d127d 0x29d451d880110da 0x46e401c83950ada)) (q (w 0xfc523870d12b6 0x2974554820305ee 0x1e3c2b680388edb 0x105c23d8a3b0b86) (w 0x80c52e876d1a4e 0x10ac769843d1552 0x300c505843d0892 0x1c3c42b81b71416)))) (q (q (q (w 0x4f453d8e2c887b 0x46bc07682f7127e 0x13bc286820301fe 0xfc523870d1552) (w 0x217403281b71806 0x23e40dd807d00ee 0x282c42b843d00fe 0x46b427e443d90ae)) (q (w 0x95227ec63514fe 0x112a12ac857087a 0x71426d85c51d8e 0x1bec1ad893311e2) (w 0x26745f3869c86b7 0xd6c33391d70c1a 0x12ac25688c310f2 0x3b431a89db04ea))) (q (q (w 0x72c44d87210df6 0x2a0a1adc3951042 0x10f61e681cb15b6 0x28bc51a80c71381) (w 0x13bc08d850c8957 0x1ea428c89bd095b 0x3084436844900b6 0x16e26d807f038a)) (q (w 0x126c0f780230169 0x482422887db091a 0x1fe43f98e05062a 0x2a4c57c8a7f0f6e) (w 0x18f431d83c10796 0x18bc40f8821104a 0x6ec16e827506ba 0x2714492805b11ca))))) (q (q (q (q (w 0x1c140638667087a 0xe5437d80ed046e 0x16e01f84ab022a 0xfc02d8c5d1385) (w 0x2cc202dc39501da 0x29244e48eed00c6 0x1c8437d80ed00b6 0x3d44286405b872a)) (q (w 0x20042718a79091b 0x14647768ec1142e 0x272438285d105ee 0x1bec076803f1482) (w 0x95402d83950e42 0xd6a255c857036e 0x16c25589db14fe 0x1c840db8857007e))) (q (q (w 0x3304769839504aa 0x2a9202dcec30072 0x1bec2ab83a11662 0x16e02d84a4836f) (w 0x3cea1adc78f20fd 0x31c7a644a5878e 0xe438a8793140a 0x27fc55482031d86)) (q (w 0x16e12a803f00b6 0x2e3a12ac1b511b1 0x33a2255c2f7078e 0x29c22b6c28d06f2) (w 0x18e616a863903d2 0x1a766cb85a3228d 0x2622387c2131e1d 0xef44d5476d89e2)))) (q (q (q (w 0x21762b3824c9093 0x4062147c28f10bd 0x17342e384cd0b12 0x1e3c75c485f9c82) (w 0xc246cc9971183 0x162c4da491da23e 0x183469a4991807e 0x1a6e34d8966933b)) (q (w 0x439a2eac5d50405 0x8644d445a78b4e 0x3f044904967842e 0x26ae6dc89489353) (w 0x26524e2c6651755 0x22b2518c98d007e 0x1c241e388b720ea 0x24040ea91f69497))) (q (q (w 0x24040d58a658e76 0xde46de41ab8de6 0x264c61a8b272212 0x26244c38ed30866) (w 0xfc4c685230a32 0x80c7338525132a 0x1c2408381af094a 0x6ae4c281ab07aa)) (q (w 0x14941bcc8571329 0xfc4c64a7b9332 0x26644c987950cce 0x2a8e2c791ba952b) (w 0x1de2554c4d31619 0x37523bcc6811e0a 0x1bd43d54ab78b4a 0x399c532897e8f57)))))))) (q (q (q (q (q (q (w 0x299637981210246 0x80a561cde5103d 0x58c0d14ac5978e 0x1b7483e4163834a) (w 0xc1c10141a59a36 0x10e60d88438860f 0x143256dcbc10405 0x3d9c09191a90162)) (q (w 0x381c29f85c5130e 0x29fc52b8ca30ae6 0x18ec40f88211526 0x1bd45cc83fb0c7a) (w 0x1c6c1ab8203072a 0x1c844a1898f1302 0xf2c1e084391242 0x480221cc98d164e))) (q (q (w 0x67c0d191850142 0x39487d4b07a1d2 0x356c7974b15836a 0x1c443ca85b89643) (w 0x43e2594c7591212 0x164c3b84b4f89aa 0x2d3c438878f140e 0x7148798e990b1a)) (q (w 0x334648487182b2 0x2c48ec40d181a2 0xf4c2be87a9051a 0x76454e8ad71922) (w 0xeb61d682028163 0x80a0ffc1ff0405 0xc9410141f383e6 0xca61948202864b)))) (q (q (q (w 0x80a290c5210405 0xc9c1014a6794ce 0xd5e1ab8202864f 0x80a195c32b0405) (w 0x2a64101432d865a 0x29a653482029533 0x80a07ac0f50405 0x7e410140f381e6)) (q (w 0xd561aa820283f3 0x80a181c3030405 0xe9c1014305860a 0xea61d48202874f) (w 0x80a0fdc1fb0405 0x81410142018402 0xd8e1888362840b 0x81a1afc31106bd))) (q (q (w 0xc441db42078622 0xc7e18f8202876f 0x80a1d8c3b10405 0x2ebc10143af875e) (w 0xc3e1878202969f 0x80a5b2cb770405 0x2edc1014b019602 0x2e4e5d9820296ef)) (q (w 0x80a06bc31101ad 0x30741014ba398c6 0x2eae5e18202974f 0x80a5aecb5d0405) (w 0x326c1014baf9942 0x2ede64482029767 0x80a5e0cc830405 0x25441014bc399fe))))) (q (q (q (q (w 0x2f1e681820292a3 0x80a5eecd490405 0x336c101495392a6 0x2fee6ff820297cf) (w 0x80a601ce0d0405 0x2d641014c0998a2 0x303e740820296b3 0x80a191c3230405)) (q (w 0x3cc41014b6396c6 0x3e618880f89827 0x3dca60bcf750405 0x293c1014c1d8622) (w 0x30866458202949f 0x80a58fcb1f0405 0x3c941014af195e2 0x30f667982029857))) (q (q (w 0x40ba5f7cbef0405 0x2bac1014c518622 0x317681a820295d7 0x80a577caef0405) (w 0xaac1014c5f9b52 0x318e81482028557 0x80a632ced90405 0xc441da456f8ade)) (q (w 0x31c67d48202876b 0x80a641d1370405 0x1c5c1014add95ba 0x322618891e08e2f) (w 0x80a188c3111979 0x377c1014c8ba326 0x14c629882029937 0x80a650ce5f0405)))) (q (q (q (w 0x8ac1014b85970a 0x32f68fc82028457 0x80a661d20d0405 0x37d41014c0b9816) (w 0x130e26182029993 0x80a362c6c50405 0x1a2410143e587ca 0x80e53282028d13)) (q (w 0x2996503803f13fd 0x1dec1dd838113d5 0x31d40d386dd0c0a 0x3a1456b8a9d1922) (w 0x1e2c2c889551d2a 0x185c37f86058dd2 0x142a665ca0713fe 0x14c44fe8aab0842))) (q (q (w 0x19945898f2f0ca6 0x22b436d86dd0e66 0x211c754877b0efa 0x49439b83430e26) (w 0x332c1b18361023a 0x16444aa82370c2e 0x281c37f86e90f16 0xbdc755465393fe)) (q (w 0x17443338e2e9997 0x33a624c886299b7 0x33ce390876114d6 0x227c4568a932335) (w 0x105c2434cff916a 0x77c18a4d038122 0x47c08c886883bf 0x85c16787b09a17)))))) (q (q (q (q (q (w 0xd9c6a38a529a4b 0x1e64762869f147e 0x22d444f88af14fe 0x22b45498e05155a) (w 0x1ba437e87131f22 0x1bbc8a74a3f8e42 0x540078f0c94a7 0x3edc1a18a9c9a57)) (q (w 0xb640814d359fa6 0x1a1484c8b4c9a73 0x36042b64b4da30e 0x5c48b0859123da) (w 0x1e147db84a708a6 0x454c0b8cfd3230e 0x7646c78b4d1f6e 0x2652253c65914be))) (q (q (w 0x208413a4b4d99ee 0x33dc3d588209a77 0x3526260919c9a7b 0x3fa489f80e10279) (w 0x208c53f87e70f86 0x41c1fc8bf71042 0x23d449d806f078a 0x27b452681c70386)) (q (w 0x26548f2891705b2 0x123c33b40e18c6a 0x3fa44e3878d144a 0x209453f87e7113e) (w 0x352e31a88211046 0x14fc0ee8cdd0f81 0x253c5f3832d027a 0xfe460083830662)))) (q (q (q (w 0x8341088d4b169a 0x341c4f68a4d0426 0x479448b8e8d05b2 0x28dc0708635132a) (w 0xcb429f8e78929f 0x13dc6134c0197ce 0x30041c18cdda342 0x479448b8e8d1a0e)) (q (w 0x352e51b8635132a 0x9141c181dd0659 0xb6441087e5169a 0x3a346838d4b132a) (w 0x2cda6a5ca37132a 0x356631a8c010706 0xe241cc848f19d5 0x2d341fc878d144a))) (q (q (w 0x8ec6ac88211136 0x3846a58213129e 0x29343ac89cb06c2 0x245c74682d91a0e) (w 0x28dc31a899523ca 0x1cd46d98bdc81c3 0x22543bf90650e66 0x16447b391531b46)) (q (w 0x9940bf85191432 0xe641dd8665055a 0xfe43c683830712 0x1d64410889b169a) (w 0x245c74682d9149a 0x28dc31a899523ca 0x296450380e1065e 0x76425388d310ae))))) (q (q (q (q (w 0x123c4bc87bc8477 0x18d43c68a25055a 0x1ef42078bb4855b 0x18d453f8fbb211a) (w 0x9140ee8bdc912b 0x29644ca82d9054a 0x1bc04f80b2848b 0x28642c88e9b11ea)) (q (w 0x113428c90650112 0x1fdc44a87b50912 0x1ee46bf824504ca 0x1d6415688a30fda) (w 0xb6468389ed149a 0x26548f289171d1a 0x3fa443b80e1065e 0x8ec53f8fbb11a6))) (q (q (w 0x296451b8635140e 0x129c42b83990706 0xaa442589a68167 0x123c4bc88950fe2) (w 0x1f9c44f878d144a 0x2cc1fc8823104a 0x27b452685ab0732 0x21dc4ca82d91a0e)) (q (w 0x29fc7dd88d31fd2 0x28dc31a8a070476 0x3374253885714b2 0x28dc31a8a070476) (w 0x29644ca8d07094e 0x30b461e40b390ae 0x13dc3a240e196ee 0x8ee53f8635184e)))) (w 0x99c045905318f5 0x122c0e102fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,55314223014629288371585052),(16,31133566480215799031472148),(18,1148557009174143198),(22,77077913344508114605678737),(24,7674638256168252850309),(28,138555177050236),(30,7674732831760427630725),(31,2040039),(35,4686036006801745813524),(38,108203214755541699262603271),(45,16711950505),(48,7342659925882862485639),(49,314474552821509701708244508725),(57,6383334645262242160775),(67,262466260059102798556430442500),(74,56825896815999337094086789),(76,72845898136035275568423069),(77,130302598054029),(78,515044717463179285298995593348),(86,113260906021007),(88,631421964292597448864139755666),(89,631421963997449517845659451424),(92,9408956492909435781240),(99,4686036006804967055413),(101,126033542186047456325828627),(103,571996308418521760305819959441),(104,1148541614467227795),(106,37783285542285675875000342),(107,100067571884085),(108,138555176222816),(109,37783433354932895636430868),(112,42373604926609097886983108837594243124),(113,314474552710761668426156384304),(120,1153060607929073883),(121,86321663205428),(122,86321663090740),(124,10470203445),(125,557140121105158535093331165341),(126,38387564200851425773150249),(129,31132127499066211769253910),(133,7181353014),(136,1396163717401862163),(138,1491011),(148,963857191810539654),(149,37480722248659472879042604),(150,1441185969645740053),(162,703177750965524787600768081940),(165,67102393593621030745907342),(168,7748766872050815147554488925798470),(169,262470492037476332791379714052),(170,981889732597473426),(173,708130115659372115451963482134),(174,14093884491596093177907),(177,67102393467518591308046478),(178,16644751444),(179,4888610422728648514998616997470353),(183,285857938298936282707408083334315654616395251412582444),(184,77078356133924276428005558),(186,6287839163020111044943508718927876),(192,572025878662783007),(195,572025879400980511),(198,557121078272726585324201902213),(200,127008761217159),(202,9445881515601102069975),(203,2576128492272046993798201084141572),(205,8043730788922128744582),(210,1148536116372431007),(213,50780382125574266628145183),(214,10330316304961767612424),(219,4612235504314728464413),(223,1441214009675595793),(229,175930383761439),(230,94001324810660692282327078),(231,1139543211977056432),(232,13872496543863466238055),(233,13872514559911377379369),(234,1134999475543580712),(236,1966243),(237,1261090910939283464),(239,11363464594522804396052),(243,1040451373978804359),(245,6247244631740855176926266120110086),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599370608644),(249,95119098552372),(251,34156213174242234534723601),(252,92919806599220),(253,125905424130100),(255,95118829854772),(256,125905692565556),(257,292670752565195591721485741226564178477088),(258,125905155432500),(259,774711505958502453),(260,1026915284316102788),(269,10846928735012546469894),(270,136901614182452),(275,8412728730129971986462),(277,127008962437172),(278,77077212143019243320066193),(280,819750800968704134),(281,1035923583082487942),(282,1035927981531652230),(285,126035128889807458127224892),(290,190836309520983510756264826476584408298195755560009780),(291,9445818459157528158353),(294,9445746396615486447761),(295,1441220607818932253),(296,126455716831369),(298,10470162465),(300,1148522920622260345),(302,13245334266954702577686),(305,38388006963242140734758953),(308,9408807852129016660127),(310,77078245444448234050519202),(311,38388006967746293205008432),(312,8855450583504914628740),(313,13245334270803194994789),(314,175929444237329),(315,102266259734690),(319,114859759342613977125863469),(320,963856090553565245),(323,111225344864159680141066285),(324,940927521757207830731604533268),(326,131956026753228),(327,1031432078687051909),(329,571994494771515404431431712902),(333,138554371768461),(339,70622499146272975151635090492348579887),(341,626466576951911978840079106100),(342,284383377066461887832234627631502689495619736590188585),(343,69823399128566813185818756),(344,16107880560),(346,38386863008365906860605448),(347,594274089346039146732810502280),(353,65969227129989470451501852709714468868),(356,119860593524849),(361,175925887344657),(365,10920981455571303841809),(367,277330607474187983474303238160),(376,131953274978448),(377,13208440776058035019846),(384,14646976032994075500562),(385,12282388532),(386,12550823988),(387,12013690932),(390,9224385467181551575197),(391,1121499673590530100),(392,851272699623800885),(394,1387141674136010772),(395,37783101291044111051563044),(398,14130714927699797540944),(399,103916265316404),(400,1139534965237276850),(401,626468994951359375908891959348),(402,846777896962129972),(403,846777896961998900),(404,828760198978109492),(405,846774597487591476),(406,846777896022474804),(409,1396149973036613654),(413,93696104915636158239940630),(414,15975348797722276995077),(415,1031444175261311109),(416,1445688469291827220),(426,101717107875892),(427,136901614297140),(429,9335174021314205966493),(430,4686036004052832485408),(431,136351858475061),(433,136351858360373),(439,1032478867289171909012273487901),(442,15034138710),(443,3456780220052196516919280683034774613589639172),(444,1148541611312873512),(445,633902377178863937228633292950),(446,105015844151461),(447,9298240004069145632901),(448,85770296262717),(455,62642445476905408454064726708182335517),(462,11363433064927097757716),(465,1013428127752880263),(466,307041168527758110209454997532),(467,103916399468596),(468,139100906020916),(470,103915459944500),(471,139100905906228),(472,139100905775156),(473,3136216737648075898897),(474,860291444220592181),(475,1135011022429847605),(476,1013430876867125393),(479,1751958533391613983),(484,1143994579432841342),(487,1720444884026351671),(488,14094316844857908748319),(489,140202431144086),(491,105016045478050),(494,1148522919883980959),(498,5172564143276018035603335202086964),(500,936857587298902149),(503,51177853966212741009640274432440303622),(510,13134550210372281212969),(511,1010274529158647972564272996414),(512,4686036011203080773682),(513,123709488251087),(514,68010010390135471145762948),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(521,1459212463857246212),(522,1459221259950268420),(526,101717040758837),(527,125358017388676),(532,1468220762757849094),(538,59152998851748664614266525761457676297),(540,22747184122944547413295311498437250957222418317329),(541,1040455773166428295),(542,4686036006804967096351),(552,15053020595190753755202),(554,923326993851793540),(556,932334193106534532),(557,15089999660526044921902),(558,986377388634980484),(559,981902930092851399),(561,37783433336941040001228877),(564,14020088513050675093573),(569,76775681912113108056670382),(571,21104030009141631691574042389962506284),(572,1013431975707672717),(576,1067476821644779680),(577,128456817514859390782857257),(582,93699942342891865209495605),(584,314468205850073573737623715848),(586,14093884498194371043399),(590,124826276857169123924820030),(591,7674737338108901113989),(592,14130777986341253455932),(594,38388006990237899841339414),(595,1148549861475319928),(596,981902929958592655),(597,38387674687635794681921556),(598,122060220391571),(599,8781663607213365256334),(607,12214607926),(609,671110017394835484),(619,72845344589573134576918664),(624,38388006967746293205286972),(626,130305886814344),(627,756690505009790997),(629,1126026365982359730),(632,1121520013548699688),(633,1121519458960457768),(638,1032479775865302696978226315317),(642,1396185707164639263),(650,7231862353554629075077),(653,15034138745),(656,828757449729155124),(663,77078356174462170498187452),(664,8707894651364148551732),(665,995397782834733202),(666,16711606324),(669,9445872500154502996125),(685,2211045119104011747347490360803356),(686,2515281263158786803703400460992540),(689,1139542661952815261),(693,2329668625111143496595337990300300814104446701634192785452),(694,8855450585157201887367),(695,9408979020804116463668),(698,1080982120351064196),(699,77380144826425120776323206),(700,106389051208812818512216095),(702,1080987620459790493),(705,1148541614467727558),(723,77076658808251026444042385),(724,500914421643819640010615308132436888911916),(727,15436906723),(729,4686036011203080978492),(730,549710363957796167558068674705),(732,77380107905922524633079953),(746,846777896961876020),(749,18932462258632889445759925855463530743985767965831639458971679),(766,108202919607636518030991401),(767,108203546823956623799140390),(768,5172633488774476053746941877870742),(769,633902076201904736819895607500),(770,42374030983496676477192669951402246228),(771,136353803845717),(773,42207857216472565425201906767791177878),(784,2576145827361938065879353392439327),(787,67797767473017683897890858555283095584),(789,9335065932723857768561),(790,38388006967745190941876272),(791,38388006967746290587762736),(792,3456759802610970293228846919682433648594952196),(796,35063018228437495063158829),(801,127008761315463),(802,13429788193594314162220),(803,37480722248663321169739820),(809,42374172999982519535258331446076145705),(811,9445872502354264948909),(812,16711950460),(814,1135039063399366828),(815,1842034377115516977),(816,1135039063399170220),(817,5152182697259080076888972078841888),(826,21104030033901339282340340698035241020),(827,311994441502579288907440308268),(829,68010157743385838343037070),(836,347124904149734410570257239487897364734004),(838,1144046262788341966),(839,1144046262788341934),(840,1080995317645164718),(841,8302034753246612136081),(842,1144045712428351662),(844,35061136430830904479580180),(845,4685968444011242233887),(846,539806844529100956085009957009),(851,61963425720992989189390481),(852,77078282306397989200248994),(853,2576175539736601699333122248376406),(857,7637672709877039988872),(859,77380144848943670346776751),(865,169330361147421),(866,1085494519158644788),(868,108207052178212438181470291),(873,9408879910273146044591),(876,31133566403653505653219348),(903,10920981455022487576612),(907,140754199961652),(914,37783470270965980770877486),(916,38387674912839417496821815),(917,7261870196599025378302320429162534),(920,16107962480),(923,633902378027459205012183679138),(924,1013431426018943109),(926,16912449633),(930,1711436585126035516),(931,63140865368410444705342629295335899156),(932,1148544913740849359),(946,1720444884026638398),(947,4685968442362444513312),(949,1157563659545469103),(950,1121488674648490024),(952,1753209),(956,77380661420846272885686447),(966,13577366650333441073193),(972,314474553374993101358751350844),(973,1396185707164516383),(974,1751958533056086060),(975,1787965337157812228),(976,4503148070659668846165739286274198),(977,1823994134176776196),(978,3318039),(979,1842008532686258180),(980,131951194325124),(981,15385147558008749203476),(982,3514653),(983,3547445),(984,4685720720192743718944),(985,3318025),(986,3318029),(987,3481873),(988,3547409),(989,1769972931565568044),(990,262470492037476332793191841836),(993,3449113),(994,10367538570177045381128),(995,3514649),(996,3547417),(997,17614360195764928077432756408097587204),(998,3318043),(999,3416349),(1000,7932955736791659724959),(1001,3547421),(1002,3136225748696426758176),(1003,3547423),(1005,3252517),(1006,9408852910117939150934),(1008,3252519),(1011,3449129),(1012,3481897),(1014,3547433),(1015,59156568563266547544185103954687098884),(1017,1783483730447679532),(1018,9408924968811890991249),(1019,1819512527466643500),(1020,1842030525603495980),(1021,14942340130748496445506),(1022,1144014372185038888),(1023,126035018231867610875183154),(1025,72845455256526777952116878),(1026,3023157),(1029,127008023117957),(1030,2924855),(1032,572017631386066966),(1035,3547447),(1036,2576175538829538377218829278953548),(1037,2031713),(1038,9408924972110560551080),(1044,3547457),(1045,1787984032748314628),(1047,3252551),(1048,3318085),(1049,3318087),(1051,9298185895992699035689),(1052,3318105),(1053,33550864654078496276004868),(1054,3318111),(1055,586852192503869008730070507561),(1056,119688268305299409180672066),(1057,756685010740740136),(1058,9445867996554876018844),(1059,80273342496852),(1060,1751958533391704108),(1062,1134987379439861884),(1063,3416405),(1064,3449173),(1065,3514709),(1066,14362091604),(1067,17114800353),(1068,13135216812939207835715),(1070,1153045213423575185),(1071,77379554481079563276517416),(1072,77077913371531361771774111),(1073,2150173131189928875084353894891550),(1075,1134975282328608797),(1076,963850593599782998),(1077,38387859380283454536474665),(1078,125908041408645),(1079,3514721),(1080,9335065898634903167060),(1081,8191322751510859112615),(1083,3416421),(1084,3449189),(1085,3481957),(1086,125907236061293),(1088,292187098531873319065309487142),(1090,3449191),(1091,3481959),(1094,1148557008368713906),(1095,981900731069595794),(1097,8191336271656999207062),(1098,4649875533854591027643909413584288548213080108),(1099,77077101530108795473338518),(1102,314473646274736963223181254703),(1103,3481969),(1104,1008886589873487968),(1106,124826092412252981700476978),(1107,9372026984762030350542),(1108,657604719426961424),(1109,136349240836228),(1112,17046683769),(1113,132506520928461),(1116,38388006967746293205008422),(1117,10469974044),(1119,1148548761762881695),(1120,1157564209166614568),(1123,2576175538829833561149505236582446),(1125,2576175540341064627155385100779568),(1126,36574359997418663395590176),(1130,13960265861),(1132,1157562004707180584),(1134,314473646274736963220564008998),(1135,38387859407305048609521695),(1137,6510963002844841086945077695348756),(1139,117658214146076),(1150,9298240002969432629444),(1153,9445818447611515347106),(1155,419247152002633912475140212974032112369668),(1166,596749969941091719748711989381),(1169,4612235513110284541984),(1172,711649014467035166),(1179,107598678058756990325727277),(1184,13245334269153927553118),(1186,1013406683718885509),(1187,911231467998003576728762228781),(1188,123709689479301),(1189,169330495414325),(1190,419247152002633912475140212974033521770502),(1192,68915560921586090655162420),(1193,1121500773101920308),(1195,13208413752811003355174),(1197,1139547610023682263),(1199,8523364128893101547655),(1200,1026874047126208553),(1201,11363757363134139375652),(1202,1117012568181407864),(1203,2150190459327278751542655389589525),(1204,4685927890723740713001),(1205,1148557009912176828),(1206,4464580473187998277652),(1207,86871887847452),(1208,17047404670),(1210,175925014814737),(1211,5172608729671458909241187981582493),(1213,4686036011203685048382),(1214,4686035991408582983709),(1217,11437512784544772055078),(1224,9445881520549575532763),(1229,11806488217657130016797),(1230,13134644792563942072388),(1231,125908041138309),(1232,487326723076314928412491327386425123160134),(1233,62871706577752443885592718),(1234,13288644689),(1236,3992135597005663833371590565925870416920117278),(1237,1040455223410737285),(1238,262463237744567271133242507268),(1239,933473892936837314568285249577),(1240,36574286196931569339588625),(1241,1153061707037786271),(1242,9445881515601102094555),(1243,522451645326860317),(1244,1085493419378278533),(1250,1085481871217647725),(1251,10920940921525658525704),(1257,4612068853535994019869),(1259,107598235323386772274356229),(1261,14020088513050473963580),(1262,9335137999664482885840),(1263,9445818464106740195533),(1265,307042076661112988414421516332),(1266,1720444884563640379),(1267,77075810226508334890238102),(1269,36574359997418663529906208),(1271,1116972980930379896),(1272,123615100264526885496700934),(1273,36574359943347429515198493),(1275,38387859407305049414828063),(1281,886400735498763035597200941135),(1290,584374197137547156014759035014),(1298,13577312604388730732585),(1304,92367030632488),(1305,1441214007326769193),(1308,69823804997472680739668127),(1311,2576175541247758991868556340953154),(1317,1697926885889466390),(1319,855784545856962612),(1320,111225861386506744732450857),(1321,38387859353233814460817437),(1323,14093884498193834369118),(1330,8053899348),(1331,855785096552300596),(1332,6936804526965497307188),(1333,14093884498194169839678),(1334,1144051210724032608),(1335,15301812341),(1336,287236245327382478658266857508),(1337,1387155418501308469),(1338,1387155418501275701),(1339,9445881514500583710918),(1340,3383607),(1341,1013402283591508008),(1342,4686035998005652668447),(1343,3416445),(1344,7564052382712138514580),(1345,14093884498193834369086),(1346,1153061708313116883),(1347,68009641239055924328562821),(1348,1860056471401062422),(1349,8302003219251651166355),(1350,11437512784544503603222),(1351,13577312605488242360361),(1352,1148557009912430812),(1353,3383679),(1354,77682855991268427694989352),(1355,314474553264204533479919493149),(1356,56825417196149820548546612),(1357,118211392823446),(1358,123709488226454),(1359,1261054626854256648),(1360,3991994022093203360272890240274414771796033580),(1361,9187564039927376830671),(1362,1387177408264028189),(1363,1067421288924741716),(1364,1139543211977195725),(1365,108203214782563847118823494),(1366,4686036011203483729982),(1367,3121473),(1368,175925887311889),(1369,1148557009912299708),(1370,17114833145),(1371,77380661380299578292846751),(1372,111225640025578959729721392),(1373,2548021),(1374,9445881521099398504638),(1375,9408668240539762811030),(1376,9408668240540568117398),(1377,11843381721201604542526),(1378,1121500773102043188),(1379,287220829493792815807532867604),(1380,18740564052032768300023828),(1381,127008023134358),(1382,16912449657),(1383,1153061709319864508),(1384,122060220391559),(1385,140202162249863),(1386,1720444884831944759),(1387,1148541614467235975),(1388,1860056471401062438),(1389,1121499673590276148),(1390,77380587593326032367927348),(1391,2629943),(1392,1139531116677685405),(1393,762659319474357768217977749508),(1394,2393604140929220610521119093997616),(1395,114852565098911131306205244),(1396,9335137994716412084412),(1397,846777895552704564),(1398,968383332164452484),(1399,631407152995700067127346233396),(1400,77380661434346622581719092),(1401,9445746396616425996447),(1402,13758939272),(1403,76775645023129110087983270),(1404,3416373),(1405,9445872508950931939516),(1406,9445872508949925167261),(1407,118211594150023),(1408,9334881264244320411700),(1409,1148522920622260386),(1410,210560637861920),(1411,4868335444996472794894335831359633),(1412,59487313999912299240833095701996822626),(1413,3449209),(1414,9335137992517187403981),(1415,36574286156374983437443101),(1416,9445818456959310586071),(1417,3383655),(1418,1441321209106374685),(1419,11363685274753373151252),(1420,8191322743814277611670),(1421,9335052421375286984858),(1422,940927521831035346569444827156),(1423,9335178533710127669300),(1424,5192893613644031871412595028369492),(1425,77380550699847784177729733),(1426,124825944802264998271008838),(1427,38388006967746290587664416),(1428,41875550202669242928624641516539379740),(1429,3121461),(1430,4612194984565418565661),(1431,85770296369245),(1432,11400650854583918886972),(1433,309521886338902304169849552916),(1434,34155880916661280966967316),(1435,126035128889807458127020068),(1436,14942785995908504469570),(1437,11843332145867213127700),(1438,572017632325533727),(1439,13960249353),(1440,552159645380695914853813379110),(1441,4685896366076239069216),(1442,38388006981251042155921440),(1443,257509664014224383754369138696),(1444,11843278096073809510408),(1445,1017933926738911410),(1447,846777897297674292),(1448,238052790632479),(1449,9445881522747390787746),(1450,38387896201690914952200230),(1451,10846928735012546469897),(1452,8449437548707335872564),(1453,4482878044082744748514611005898892),(1454,1139514621251829812),(1455,11363716799950899028004),(1456,508962286787174429),(1457,828762947757178932),(1458,6789226065278165745716),(1459,139103590695117),(1460,1441221703438303264),(1461,881448370989392170525762625604),(1462,11437512784544503603238),(1463,1396185707164639270),(1464,1139514621251829917),(1465,287234733911821991750637264932),(1466,126450682732565),(1467,851275997957562420),(1468,123159664599136),(1469,114362363814021),(1470,4686036011203080994878),(1471,10920981453922841731110),(1472,11275001896),(1473,314474553374993101358751350876),(1474,1080950232232017972),(1475,1387177410411552821),(1476,8855464076159572877366),(1477,77380661434356521609445582),(1478,1441214007326769197),(1479,35061136435334504106950676),(1480,1153054011731607725),(1481,1121496923536261172),(1482,1148555905367113890),(1483,37783433390988081404280864),(1484,4612235516959112167456),(1485,117659019157544),(1486,14020088513050675388461),(1487,77076954032733892203765910),(1488,8117414155484147056661),(1489,846777894210412596),(1490,15033876534),(1491,9445872477611964604468),(1492,16107044951),(1493,828760199582089268),(1494,53171696006935162518226996463218794528),(1495,9371774752391269875764),(1496,4685981958111276490793),(1497,77075810226505035684167732),(1499,828762948495392820),(1500,118211459817607),(1501,1013430876330262687),(1502,75566055071195379098968221),(1503,9408830389920510238877),(1504,8449437545956878884916),(1505,968361341596360756),(1506,1387155418031472676),(1507,77078356138419625489850420),(1508,1139536614974136484),(1509,115466288296764196480933943),(1510,1720444882952634419),(1511,1148548761561579679),(1512,8302025743298779676831),(1513,77380661434356521609183406),(1514,38388006873147058443042848),(1515,1711436586065690677),(1516,940927525594490895382987841556),(1517,9408965508355497320607),(1518,9150431829659867054132),(1519,62870636653085369849487502),(1520,1878069769794920477),(1521,15790975927630359339028),(1522,8855464076159304409142),(1523,4624934140076169104380334099824692),(1524,38387674840760930791579668),(1525,14020097521898996146268),(1526,14093884498194169839647),(1527,57732997090154069860974644),(1528,314474553079800153585719427120),(1529,1387177408398270484),(1530,14362673192),(1531,2287643989510319243286),(1532,16913186940),(1533,4624854908890749959165362425724980),(1534,15034138720),(1535,17046683735),(1536,38092928963812205373011450295936872504523666268212),(1537,9408807852679107960884),(1538,4612217475622701891606),(1539,130857387614374),(1540,5152348602384162128301070320984116),(1541,828762947891413044),(1542,123151745196053),(1543,8449437545957482864692),(1544,175930249445405),(1545,631422264347052794260856381492),(1546,175932665479228),(1547,846777346602336308),(1548,1080989263015518292),(1549,85772041625732),(1550,103915594154037),(1551,9408771818932743168154),(1552,626473526762809309505466318900),(1553,14093884496544566927454),(1554,1153061707239284926),(1556,139650795937950),(1557,1040432130579152948),(1559,631419243840446821342454792354),(1560,3121509),(1561,1040455223410835663),(1562,123709756727494),(1563,118210788761747),(1564,118210789040275),(1565,9150553435095270719608),(1566,77075441242078467832651828),(1567,9445881521098324369567),(1568,60150848751903525773131908),(1569,14093884496544566927422),(1570,314470321470415540720478142508),(1571,136353804124245),(1572,2393604140929220610521119093817382),(1573,1080990369707925609),(1574,35665525535645875243835414),(1575,1153060607928934560),(1576,1080925488924762133),(1577,9445746393866908729503),(1578,9445818456958974943392),(1579,9445746390018416697501),(1580,9445746396066401747101),(1581,136905372737720),(1582,1031427681043161140),(1583,77078356169959117941571636),(1584,107601666485341776404848676),(1585,1139511871331786804),(1586,125909249073204),(1587,16912425077),(1588,74961592138865116760277112),(1589,1148557009375502524),(1590,1080990362929848404),(1591,1085493418036592804),(1592,1040435979809529908),(1593,1031448570488758405),(1594,1148541614467629206),(1595,1080989266169765993),(1596,8301827554674377605256),(1597,549700692145365843257385468049),(1598,614081130122138649675026276472),(1599,1040456869590769799),(1600,138551150108828),(1601,9445872508950931791924),(1602,1153045214563803169),(1603,1076461478293684399),(1604,7932933209995819016245),(1605,9408979012556504358964),(1606,108203214782563847118823462),(1607,9408979025201693687970),(1608,1148541614467727510),(1609,767592648014341266779396300853),(1610,7464558159129905195981896342634544),(1611,131951059410985),(1612,828762948696850495),(1613,1148554809278128180),(1614,66497856797758229383905413),(1615,1080961229026295973),(1616,1085493419445690420),(1617,14020097521899197399100),(1618,8781650092015765151889),(1619,132506252263560),(1620,6494006103054195196039),(1621,10470203527),(1622,4612208498112744235040),(1623,14093884498194169970750),(1624,207262102978592),(1625,77380661380303427791585442),(1626,1135033560404377661),(1627,572025877991653407),(1628,1130533264211607716),(1629,77380661294708645384437919),(1630,72846562344937014544482356),(1631,933445177628180501812059029557),(1632,16711606441),(1633,76472859846120726573711412),(1634,138553766912117),(1635,9445818456959444811983),(1636,1130504672546816052),(1637,93091568137790504435097629),(1638,328066765209693651387494501752011154227232),(1639,35061062616831362475524128),(1640,7563957791726800871560),(1641,9445746396065931976861),(1642,1139543211976999088),(1643,1148538315932745878),(1644,1116968032187777040),(1645,59489565191378213216601385787728773198),(1647,113812742217864),(1648,2150190453584585897409895756611588),(1649,8523220018653901873302),(1650,1787965339640979460),(1651,7261716721353888740840251425882213),(1652,2251609938311388875172779078991902),(1654,112713230590085),(1655,138003139313814),(1656,127008492937366),(1657,4259615217133325877717608864581077478777798686),(1658,115463853326544816277217311),(1659,1441214007192395808),(1660,4686022494353931821085),(1661,61147003104702867452716371966354128924),(1662,9150242661430939549736),(1663,933445177628180507861923258416),(1664,4807223265279966923562076994928678),(1665,71335072956955161271705745),(1666,1396180759832092691),(1667,1117018059497611305),(1668,1080994217999442092),(1669,7896030709700805820502),(1670,1459226208289464324),(1671,1026918033095172228),(1672,108202698242201285109932073),(1673,886400735277397602011667947561),(1674,13134545706772720951337),(1675,31132127499066211769253919),(1676,9445881522749269713084),(1677,140202162667727),(1678,74961333834901890245099640),(1679,74961333861926786544353400),(1680,118211594543263),(1681,16643981409),(1682,38387564200826136200339488),(1683,1144034165945630846),(1684,7674638256169058181253),(1685,981897982155931678),(1686,77380587539285585618550941),(1687,125357614235780),(1688,11437512784544503578655),(1689,115758115495227372037423126),(1690,631425893449107672498221555895),(1691,9408960997608909955229),(1692,34155954712645874571542550),(1693,228706002370577),(1694,309519165370220336678976094228),(1695,16107044961),(1696,1711436585662906427),(1697,9150553421901131186296),(1698,1116961435118477405),(1699,14093884496544902029359),(1700,131956496613585),(1702,9335178530961348853917),(1703,127008492937426),(1704,9408852905719624155286),(1705,1148557009375387855),(1706,1148557008301383839),(1707,1148557009375445182),(1709,77380144799411770892746909),(1710,14020088513050675216429),(1711,4464643549974282149956),(1714,11437841578103627202598),(1715,9408924972110761820336),(1716,107598678076773038438522948),(1717,5132068668962635871980456785469597),(1718,1720444884764835899),(1719,1085498367919128721),(1720,130857387704535),(1721,1148550411634622679),(1722,1441221708136013856),(1724,108312969494662),(1725,1441220604194979871),(1726,122060220457095),(1727,10920940921525859852293),(1728,122060220211335),(1729,11474343214599618478097),(1730,122060220809351),(1731,7932955736241568268447),(1732,118210788769887),(1733,122060220555414),(1734,118207567093831),(1735,16644751480),(1736,1040455223410417811),(1737,14093884494345342009403),(1738,1148557009375469775),(1739,981902929958592674),(1740,72845418376549429549342860),(1741,633902377326298265033976938658),(1743,33854018585804027250196524),(1744,262470492332633250670230126598),(1745,122060220588167),(1746,1819512527466668073),(1750,31434358922440823179313160),(1751,1148548762098712766),(1752,118211594346631),(1754,76473265944715673285705885),(1755,9150553435095270621214),(1756,127008694296791),(1760,8523395679379461947524),(1762,125358285881542),(1763,11843381719552337100862),(1764,13208332683068297371689),(1765,122060219670551),(1766,127008023117960),(1767,38388006981251042021662752),(1768,9445872508951535780027),(1769,2941239),(1771,122408425186410819356295234),(1772,1724943532630138899),(1773,1720444884832075831),(1774,1004420922860011550),(1776,17114800369),(1777,115460939060763134205345854),(1779,1391629878520086536),(1780,1400637077774827528),(1781,9408807852679108116639),(1782,1148557009912430780),(1783,1148557009912316094),(1784,111225787599528250737033264),(1785,80273342496881),(1787,8523395679381877997718),(1788,9297978721614351212598),(1790,8412652158497523302532),(1792,72846082454832482526281868),(1793,17046683745),(1795,2576128491667288936085707345477676),(1796,114362967720069),(1797,13758505093),(1799,80273342496865),(1801,15435874401),(1802,72845455265533977341075596),(1803,8523413684433464918150),(1804,11474446838078146199614),(1806,4686036008454570074160),(1807,1616854392659845152),(1809,14362091606),(1810,13959757895),(1811,16980582641),(1813,886461786547801479550077362208),(1814,1396180759362289695),(1815,7261909810680282510471119617310798),(1816,1396172513025081391),(1817,1153061707440185489),(1818,421967749342159459622661963987299036446724),(1819,108203214755541699263078479),(1820,140202431144134),(1821,1441220606745362485),(1822,170427993604127),(1824,1153045214095073440),(1825,1153045213557817503),(1826,14093884494345342009395),(1827,139104932864184),(1828,4237311749177358828784596970818876761342066732),(1829,140204444491960),(1830,66800826099900788803485832),(1832,115461677007078480159907902),(1833,9445872513900143747292),(1834,107603142224867673034735684),(1837,139104932995256),(1838,14093884491596093440062),(1840,129757876101284),(1841,129757876101316),(1842,52896666541324006669254792),(1844,1013429776952729733),(1845,2941237),(1846,69520245219352135872135336),(1848,1008927827197288604),(1850,83023128240212),(1853,1035925232349929606),(1854,1153054011597529264),(1855,8043748802220589858952),(1857,107598678099293235598630948),(1858,1153054010859307168),(1859,38386863030896550052356118),(1860,314474553374930017424165298198),(1862,563012082606710825),(1863,1711436585126035509),(1864,1441182120549810207),(1865,9445881516150320652447),(1866,1153054010859307228),(1867,1139543211977195740),(1869,1013431976714281105),(1870,11275083816),(1871,9335137992517186986129),(1872,991299),(1874,140203236540623),(1875,1148550411634614491),(1876,9445881516150522241214),(1878,11275280424),(1879,9445881514501254660255),(1881,77380661380295180246335647),(1882,16644374568),(1884,15033761832),(1885,118211594543254),(1886,62871706577752443885592712),(1887,9445746389465640984721),(1889,16980582625),(1890,933445177517486532621052477519),(1892,35665599345142918205931542),(1893,1441185968370737169),(1895,7261734054629726861080875672330310),(1896,1720444885033271351),(1897,16712081633),(1898,1607847193405104160),(1899,125909249327237),(1901,9445881507353287975057),(1902,999917328669073543),(1903,1441205210763886623),(1904,93393873465262491872837670),(1906,1139543212245663908),(1907,1396185707164639254),(1908,1143976435209003075),(1909,1616862088905768998),(1910,11363757332347545362452),(1911,11363716796102272589844),(1912,136905372270632),(1913,175926021685277),(1914,35665599345142918407258143),(1915,123709487833223),(1916,11363739317949035880468),(1917,1013431975707672733),(1918,16174612520),(1919,175925887426591),(1921,9445881507354093740240),(1923,11275206696),(1924,8117288054694580748349),(1928,1441221703773904944),(1930,8302034746649542385821),(1931,127008022642835),(1932,1135039063399170237),(1934,1157562001754292308),(1936,122060489285782),(1937,132506252247176),(1940,262474118076966323544475885574),(1941,9408663734191356371094),(1943,119860593524820),(1946,1080990362929848399),(1948,59488916131983744046680402108340305926),(1949,37783285573811974187515926),(1950,1396180210076278806),(1951,1022576255735541137062188507191),(1952,127008962699430),(1953,15385147558008279416877),(1954,131957436235919),(1955,11400551742402673942569),(1956,309521584181342487388310724637),(1957,262460819745340580137078677510),(1959,1008926177124515936),(1960,1396198906136027189),(1961,262474421489161483201370275844),(1962,1441185969176043549),(1963,11843354688055209811990),(1964,1148550411634647255),(1965,7748474768760792842387),(1966,1441220602986995729),(1967,136351858475049),(1968,138003609215126),(1969,130857387729111),(1970,14094316844858177626215),(1971,122060220588179),(1972,11363649242107862130708),(1973,20771398479259925572409333558976823340),(1974,139653412757623),(1976,10469416981),(1980,10773389486384832880644),(1981,1400652473152299037),(1982,35665525535645875176710166),(1983,1387155418031472669),(1984,175934679556156),(1987,11437445230550093045801),(1988,11437445230550092947487),(1989,38388006967746293205024816),(1990,2576140873485828577022894038941727),(1991,4259615217133407037068699517697311712884391967),(1992,933444573054567718107344601165),(1993,12027664488512300064777),(1994,309519165997544756919495245870),(1995,31435871618512959398289430),(1996,1819524075560099884),(1997,132506655170765),(1999,38387859407305048609513501),(2000,4686017994055792066591),(2001,175926021586975),(2002,175930383663135),(2003,1842030525804879918),(2006,2150190453584401461496005454520324),(2008,9150440845105727586454),(2009,175928370511920),(2010,1693419988264484965),(2011,77078356133924276428005582),(2012,1319612968828518444),(2013,1711436585126027349),(2014,279808000370424893023302664236),(2015,1072087508048020365558646218760),(2016,59487456038678643604649163526769541223),(2017,59486685227873450670415155984895361087),(2019,108203399286036679835312166),(2020,124826276857169123925016614),(2021,11437553347727475490847),(2023,13577312602189103489072),(2024,36574359997423614150819857),(2025,1148557008301646014),(2026,5172583969358076896419974768468118),(2027,440756830163169145189180882972),(2028,14020088513050675290157),(2029,10920981455571303825425),(2030,14020088509751603200059),(2031,11363649242107258052628),(2032,1387164214124453908),(2033,8191322758108935544991),(2034,1085494518890553540),(2035,1139543212245655728),(2036,1711436585663037499),(2037,1657456612388724777),(2038,132504910069896),(2040,1387137825308483604),(2041,7748194942240954539450896461873196),(2042,14093884491595489198127),(2043,1148550411634647238),(2044,1139543212245418148),(2045,8302030215556687446044),(2046,1711436585126035507),(2047,1035923583082487951),(2048,2194621922925911223719463556997246591612496477750804234244),(2049,32702415028987521927355516847590023453765615820804),(2050,3991994022093203360272889059534160422334963716),(2051,104465954168995),(2053,1819512527802261548),(2055,1148550411231936732),(2056,1441220607818833937),(2058,1035947774888738918),(2060,981897982156013608),(2061,7261984087989334016012984156299305),(2062,549700692145365843807275499662),(2064,59243416400319521383055493),(2065,1819512527668027438),(2067,314471832295522556093642571796),(2069,107598678058758090038738980),(2070,9445872513899338105005),(2072,1153061707239112815),(2073,1400723392122191904),(2075,860288145685758111),(2076,981897982155915292),(2077,1387155418165714973),(2079,9371648620262064889941),(2080,111225344837137533896097839),(2081,8264965591174996852832),(2082,115457101795695841719599151),(2083,61150735102737399132749221370119209005),(2084,76473450434699699634307231),(2085,115464222261428491102158895),(2086,13577375657532561621039),(2087,1139547610224033888),(2088,6247705149970195509013553187291140),(2089,9150409306713055330424),(2090,9372026980363782176934),(2091,1116978477548609557),(2092,623994323798500117755466940549),(2093,1008892084881104917),(2094,1013422629388877957),(2097,1085494518957334694),(2098,9150598491985956544632),(2099,9150598490336890331256),(2100,9335137992517052792977),(2101,9150598493085333971064),(2102,108207236208800712819785766),(2103,3023169),(2104,123709756727431),(2105,35061136435335603819905044),(2107,108203030288100962167349295),(2109,13577312604388730724400),(2110,1148555357825917087),(2112,1148557008704381135),(2113,132506520756388),(2114,5172633491494854327299237135769750),(2115,74959267587872811111186552),(2116,9150598490336890830968),(2118,2535563671855448907461402672087084),(2119,6752310067929776644246),(2120,1153054011597365424),(2121,111225344864159682556985361),(2122,7637744768021773295752),(2123,38387453479833145385943057),(2124,9335169517714511872120),(2125,13577312605488510992431),(2126,14093884491596093440031),(2127,8818399452329718177942),(2128,419247152002633912475140212972383449022470),(2129,125907370049669),(2130,4848082714518851612796906927161382),(2132,38387195256953955764576297),(2133,1040457420286337199),(2134,1441221702901375008),(2135,9445818463005819134127),(2136,279807698323486957053413761044),(2138,1130507972356915350),(2139,115457101777678691008405551),(2140,262463237855265752722788368388),(2141,139104931807316),(2142,589388335463103144206827516689917627498502),(2143,13577871053491706396720),(2144,9445872513899338244253),(2145,122113314269304002955354144),(2147,1139536613564719249),(2148,123708817047688),(2149,855784546461073431),(2150,13909408043656387338281),(2153,1004404982089474194),(2154,314474553079592963810383011860),(2155,77380661308245835431665824),(2156,1121528813467713696),(2157,111225861422538290866479152),(2159,8302025738897511932049),(2160,10604380193),(2161,101167352012950),(2162,14093884496544902553647),(2164,8301967182756440096913),(2165,1139534415615606868),(2166,59157217600373864397638679064431853572),(2167,1139534412997656630),(2169,1139534415614607388),(2170,11363716799951167463444),(2171,123708212650120),(2173,11807303344999421444116),(2175,16643981399),(2176,8523413689382341042342),(2177,136349911539740),(2178,14362632313),(2179,1396180759362314271),(2180,92368641335345),(2181,62870046294216368882516103),(2183,105015575683230),(2184,9445872508951536099516),(2185,15089733899766565249030),(2186,132505044304008),(2187,1153045214430683343),(2188,1153045214564942029),(2190,633902378027517747959585759394),(2192,123155772080161),(2193,122113314206249756794478624),(2194,14093884491596093415511),(2195,76170628665968536145068182),(2196,125909249695949),(2199,8523251546600273862791),(2200,132505782591621),(2202,1139535514053419196),(2204,1080995317645107374),(2209,208915598762037),(2213,1400666217383387189),(2214,1085494519158989007),(2216,7748766872050815134043690043424806),(2217,1013428127551381666),(2218,8302016736099391078512),(2219,119861130412236),(2220,1071983719068778662),(2221,8781690632659889864870),(2222,127008828539095),(2223,8449608703087040037028),(2224,1153060607929049303),(2225,7932987261437885997188),(2226,886400735277397600360252645383),(2227,968374535534575763),(2228,122060220711091),(2229,8191322731717166416004),(2230,12214526006),(2231,14362787894),(2233,38387748731338709361197088),(2236,9371657626911563743285),(2238,38388006967746290587762729),(2240,1013431426018992285),(2241,1139543212379906212),(2243,1148557009174143191),(2245,172881887584468717800025651669693069017118),(2246,77076953830054865602134148),(2247,4685981958111477760031),(2251,140204712927451),(2255,7674566198024459092103),(2256,37783101313557161385992224),(2257,4612194984565083021341),(2258,886400735609443500039457857577),(2259,1441184868859109393),(2260,120410952949910),(2261,11806479219254102499369),(2264,1144052860529279200),(2265,131406069620886),(2266,6936696433976968110220),(2268,123709756727446),(2269,9187564039927511089359),(2270,1387137825576951828),(2272,572025875844210717),(2273,1153054009516753069),(2275,72241804080033096134967464),(2276,1445725305682976790),(2277,131402243891334),(2279,38388006981251042021474335),(2280,38388006981251040142417949),(2282,172884213875458018691234231915361341915180),(2283,4686036006804967432262),(2284,8707854109071897763973),(2286,8523395679379462021252),(2287,968375087236694163),(2290,4612194984564613259293),(2291,7933050311282644934790),(2295,7563885733583007129735),(2296,963856087936049173),(2297,1787965338030366724),(2298,9408979012007553679517),(2299,314474553190377011044069670941),(2302,175930249420817),(2303,77078282337941328869294242),(2305,1085494519159070935),(2306,1035920281392980052),(2307,37783396438926749610614816),(2309,15301640279),(2311,11437512783995016241174),(2312,38387896273771601955577894),(2313,15436030054),(2314,139103657795686),(2315,130857387671767),(2316,1153045214564819104),(2318,1441221707330674705),(2319,125359158329542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752789 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c05e807b20a5 0x9142be81690b4e 0x1a24600836107c6 0x341c0ec823b0706) (w 0x26548f289171d1a 0x129c52c8a370c6a 0x24ec2cc81a7140e 0x6ec47a84db035e)) (q (w 0x2f20b4c8570166 0x10bc4f7808b00f6 0x285205ec0a7194a 0x19740a6896523de) (w 0x41940708267045a 0x226c3c68665017a 0x16641f284db02d2 0x6bc0dd893b11ea))) (q (q (w 0x479448b80b3034e 0x281c0ec89951d1a 0x296451b86350e76 0x31c2059c4a710ae) (w 0x1743d440bd95de 0x293c1a58a6901a6 0x764577830306aa 0xb74471827480bb)) (q (w 0x15aa070c3950376 0x1b4436383191656 0x226c441831703d2 0x5361ca860d09fa) (w 0x1f8409e8b5722c9 0x7ac36587f3009a 0x23243d7831914e6 0xb3c0a680db17ae)))) (q (q (q (w 0x1744076863507f6 0x1f04410831703d2 0xe5430684fd1106 0xc141d3832a81b7) (w 0x5a65e18270829b 0x26d20f4cadf1c79 0x172c7428d491b72 0x42242e641eb8b22)) (q (w 0x8ee720906518b2 0x116a122c6c71f8d 0x1b8475242658712 0x45aa138c4310a16) (w 0x142c2778d7d11aa 0x8b45bb43178862 0x3ee47bc422d8d12 0x2f521b0c6350c7a))) (q (q (w 0x30c43a343e58426 0x1d0a217c6f11ad2 0xa2222dc39b0de6 0xa2637a8af914fe) (w 0x24ea244c591201d 0x4552247ca6117d2 0x6a452942c98592 0x13de0668126894f)) (q (w 0x49c8dc845f0a1d 0x14f21d1c4030746 0x1eac457445f81a6 0x3941d084fd8e26) (w 0x19762148d108ad7 0x3a344c7211f1d 0x26e401a90832372 0x157c2b28d968e8f))))) (q (q (q (q (w 0x24241c08ef28fe3 0x46c46a884691a7 0x17142b080fb0a22 0x13642c989550386) (w 0x3b4c50348e39dee 0x27fc47482d7240e 0x164c3c5881d1db6 0x238c1c0898509b2)) (q (w 0x15642968862929f 0x29ac4ff849907ca 0x207c3328a93242e 0xf1c39088d319f2) (w 0xe044a78a0b0e12 0x5fc2d589d11402 0x6d44c285930a02 0x12424a7c8e31212))) (q (q (w 0x27fc902806f05ae 0x354c2bb88e91416 0x172c5038f2f038a 0x1e4471380f1161a) (w 0x164c0da894f1412 0x238c4848ef709b2 0x23a22bbc32f130a 0x16cc7ae853f0772)) (q (w 0x22dc50588290b97 0x1bfc90287130c0a 0x282450383810dd2 0x365c4ff8b0d1da6) (w 0x48c2888f210862 0x25544c285771376 0x238c48484d90b26 0x18162a3918a8aef)))) (q (q (q (w 0x253e2d98aad16fa 0x3bdc43684ad108d 0x48144fe8a0509b2 0x17b42c9860f0c26) (w 0x253c2ac85b290db 0x238c63645b38736 0x27442d989090bda 0x5fc28085ab1402)) (q (w 0x16ce43683c7155a 0x1ea2436c1c31ab5 0x1b54688494f8292 0x22b440b8b13066a) (w 0x190c0934979916e 0x144428586e109de 0xcbc3b88431099a 0x2c824d3ca6513fe))) (q (q (w 0x28563c58cd30b32 0x26ec7a582371f61 0xeec10580ff0662 0x30942c143319402) (w 0x1254505878b0b22 0x2ae46af8a050c8a 0x27ec2268e370826 0x147c4fc881b1c5e)) (q (w 0x108445a889f1526 0x1fdc41988310776 0xd9c50087f91122 0x22bc43b893707da) (w 0x20a471585d10dd6 0x22dc4568b131556 0x1256388860f1f6a 0x31d477b811b108d)))))) (q (q (q (q (q (w 0x27ec529ca0b1256 0x1dc440d8a4b1d22 0x125400e8d7f0436 0xd9c3f987e10662) (w 0x1fb43888a0107da 0x2aac2108957009e 0x2c4c45b88291c56 0x22bc43b8937115a)) (q (w 0x1744375860f1f6a 0xffc0c28a528437 0x27ec2268493092e 0x1dc428f881b1c5e) (w 0x1f5c2e88711003a 0x2aac2108a93116e 0x183c7da88ad1626 0x8e422690ec8663))) (q (q (w 0x341428f8f4b1c5e 0x20c441983310f46 0x274450087f70ff2 0x2aac4ab804f102e) (w 0x24dc4568b131c56 0x174437588af10ee 0x22dc414821b07f2 0x2232198c60f1f6a)) (q (w 0x282c504830309c6 0x364c1c489bb0ffe 0xe14907836b06d2 0x16bc37585d10662) (w 0x205c45785ed0bae 0x3ed44568a93116e 0x144a198c21b0c1e 0x27e44dd81071bba)))) (q (q (q (w 0x282427185031916 0x364c1c487ff1416 0x10841c2836b06d2 0x3774288436781fe) (w 0x124c293858686d3 0xda46ed87650e4e 0x1084086810713f2 0xd9c3fb883d01fe)) (q (w 0x2a4c555821b0662 0x38ac2f685d70b5e 0x22b458988b71052 0x3ed44578877126e) (w 0x28042e886eb0c1e 0x258432989fa821b 0xd3c495810913f2 0xe5450583031e56))) (q (q (w 0x177c2358645155a 0xb6411c901b140a 0x224408689bb1e96 0xcc407f83670ff2) (w 0x280449b821b07f2 0x16bc37585d10e22 0x22bc43b85ed0bae 0x255c027820b1526)) (q (w 0x22dc4148e2b1556 0x183c7da88ad1626 0x1ccc2cd87768213 0xe0c29f8dce821b) (w 0x334069832b0a7a 0xe8c79785892372 0x1b6c37186e10806 0xcbc0fd85e52106))))) (q (q (q (q (w 0x2df47c68aac819b 0x27f430786410c7e 0x1ba44e88633019a 0x3362d9892b078e) (w 0x42446f86730bb5 0x2744500860f1f6a 0x4260d786e90e06 0x86e37283070745)) (q (w 0x130c2198077194d 0x7ec841821b0656 0xe0c1cd810913fa 0x16cc49581af0cc6) (w 0x8dc388881b13f6 0x1dc43748759065e 0x30143b880cd078e 0x27ec0d78703020e))) (q (q (w 0x30dc42340cd8a4e 0x202c901843118fe 0x13643b880cd13fe 0x2a02084c52713f6) (w 0xe0c1c0823981a6 0x15cc2778e871596 0x371403b89a7108e 0x480c2188dcd1fca)) (q (w 0x33408489ff1016 0x136408381af0ee2 0x336495852713f6 0x3d5c2c282131759) (w 0x248c5be8aad1d12 0x4261e387210c3a 0x27fc90282131d11 0x261408489fd2406)))) (q (q (q (w 0x41c29389fb019a 0x1dc434b892b035e 0x42629389fa819b 0xd9e3b883318b66) (w 0x10c47cd8a391e5d 0xda64ff85d3229a 0xda44b0857713f5 0x1a5c4c2836704c6)) (q (w 0x27ea131c7710a02 0x20a4469877111c6 0x149c3748713116e 0x40821b3c703078e) (w 0x13240fc8079007a 0x15f442384c3014e 0x3f444748b2912be 0x70c5e18367140a))) (q (q (w 0x27ec41488d302b2 0x1c4c29388b7197e 0x1ba439d870313a2 0xf64ff83c70ee2) (w 0x229c2d1837f23b9 0x1d644aa8c191ec6 0x46c78b43678e76 0x10c46978077108e)) (q (w 0x4221b4c9ff0ee2 0xf41b383692406 0xa4a1b4c77113fe 0x1f4224913109da) (w 0xda41b3800b0012 0x1dc4218832f007a 0x14fc594403d93fe 0x25844748b8313f6))))))) (q (q (q (q (q (q (w 0x20dc1c78fd10c6a 0x98c30e8a050e26 0x2744500803d130a 0x1404374873b0e06) (w 0xf64fe83c70ee2 0xe04131c53f1d35 0x27ac4748b830ae6 0x30644d8863516fa)) (q (w 0x3544fd80cd140a 0x24ac0d781070a4e 0x1ba438189fd007a 0xd9c495403d878e) (w 0x205c4fd879b2406 0x2ab46ed88d71036 0x3d047b1820b0cca 0x1c8438889ff007a))) (q (q (w 0x2ab201ec3c70ee2 0x17b45028c6d0c26 0x41c06a80cc8527 0xa4c381892b035e) (w 0xf419883c7007a 0x3c4146403d8ee2 0x3d8a066ce41189e 0x1b843054293914e)) (q (w 0xd9e2c890d68663 0xda6109870d12f1 0x2c4c1dd90310bf9 0x245a1b4c8ad06d2) (w 0x2d6c0be436b91ce 0x315484c85cc86ff 0xfb62c28d9e8747 0xfdc773920f0749)))) (q (q (q (w 0xf1c3848829102e 0x3f61e380fc87ff 0x912226c4a11505 0x2374235c6d11dd6) (w 0x91224bc3c7092b 0x199c40988dd110e 0x4842250c3c716de 0x11cc20f44e38426)) (q (w 0xb2e165904088e7 0x140e2198d81088d 0x2d7202fc05f00c1 0x34f2030c74b215e) (w 0x278c3524513872a 0x2ddc0ff8bdc8aef 0x176e3c58ea88b67 0xcaa2efc1ff0655))) (q (q (w 0x1bbc777460b8402 0x1d2e6a485c28cc7 0x170c21e87891331 0x263474d84db03aa) (w 0x26523bbc997007e 0xee45cd47e19d86 0x10f413a892111c2 0x15244c488d71052)) (q (w 0x295c4678a7f1946 0x7423ffc9850de6 0x16342b641d18e0a 0x248435380751d36) (w 0x250c90e81ab11c2 0x14d44bf41ab8d2e 0x2e1474e89890356 0x3e920d5c0f30d2e))))) (q (q (q (q (w 0x70c0e389212212 0x40642c78b9a8d4f 0x238474d80910a6e 0x1c6c1ab897f243a) (w 0x1a9c0d5817d02ee 0x26241c181d5072a 0x7444ca8e9d0ffe 0x20a44c286f30e76)) (q (w 0x295c4688b0b11ae 0x3d2c82383028357 0x1ff41e3804f1b0e 0xa9449086d10776) (w 0x308c3b281510416 0x3f2444f8d6d213a 0x22d43d78b131526 0x184c0e888b7115a))) (q (q (w 0x1d644c2898f0dda 0x2c220e8c6670e0a 0x308c36687051626 0x427449081230776) (w 0x1d6433387650ffa 0x13c7a542a5930e 0x14de1c290f4809f 0x265c4c381d10fc1)) (q (w 0x3ae40d589850a32 0x74629189888357 0x26520d5c1ab1e0d 0x155c22d46ed8a4a) (w 0x1f862c8911888b7 0x40623ffc5911d29 0x1f843ff8195222e 0x1c7c64a47e18bda)))) (q (q (q (w 0x2e7431e82d507ba 0x1e2475a427984f2 0x266474e89890fc2 0x145c1bc47e18356) (w 0x3a744c487e1130e 0x6ae4c281ab1332 0x5f21bcc3cb1fe9 0x2d7a3f0c08b01ea)) (q (w 0x352418b427b84f6 0x3ad218bcdb90b22 0x105c54547ff807e 0x190c22188431c2e) (w 0x36e49018d491292 0x202e21885d31286 0x6ae0d587ff1319 0x1d4c2e383831829))) (q (q (w 0x1d844cb871f0f1e 0x20a433387051506 0x20de44c8a931146 0xeec1e689a90ff9) (w 0x1d6444c8b13106e 0x114241bc6670e0a 0x38ba41ec57f0b0a 0x1d843dd86cd106a)) (q (w 0x912446c7051b26 0xa7e3828d47053e 0x234e2f18d790bc9 0xc7a460c8c10e29) (w 0x178c2f2841b0622 0xc7c01a83108bcb 0x105c2f384cd0896 0x139a2f2c5e51e32)))))) (q (q (q (q (q (w 0x20a43e4813d0d4e 0x112c46481a700ca 0x17843a084cd0902 0xe0c4c986331e32) (w 0x265c39089850de6 0x14f46a4448181fe 0xedc01a83730896 0x17ac18f83110522)) (q (w 0x406422f840a8523 0x120414884170836 0x1b84201850d1b0a 0x23043cb85e50db6) (w 0x3bc43ac81ab0ae6 0x3ab44ca87150e36 0x1ddc8848b268523 0x46c3fe8921035e))) (q (q (w 0x1d6420585750623 0x1b846c2850d1326 0x10f449043738e76 0xede38d83951912) (w 0xee41018b8504a9 0x2b6c10281270656 0x1e5c1b9800b076e 0x14346c288d90e76)) (q (w 0x15cc4c286e30dc2 0x1d643ff898d0356 0x265438a8ef11326 0x37ca101c2911d5a) (w 0x1e5c63285350622 0x361446c873b076e 0x26340d585730a1a 0x3bc44c987590ffe)))) (q (q (q (w 0x80c75689950e2a 0x15b42bd89888523 0x2b446c084171242 0x457a188c5730a06) (w 0xdce20d90a3006a 0x179c6cb803509c9 0x102420d85e306e6 0xa4427784ed0622)) (q (w 0x3ab44ca8ef10406 0x6ae0d585731286 0x3ab44ca8e9d0ed9 0x6ec21c41ab8356) (w 0x3a6c4c988e105ba 0x2fd2101c03f21b2 0x81419541ab8356 0x2db40258a8c8523))) (q (q (w 0x1b3c7b286c88097 0x1d420443118cce 0x100c4a4844909de 0x7542b0857d01f6) (w 0x29fc90e8ca311c2 0x376c46b88cf1052 0x25fc2db85bd0b7e 0x3ab44ca83570e2a)) (q (w 0x1c8477e89930cce 0x26144a1873b0de6 0x202c4c681ab0a7e 0x3a744c48b81130e) (w 0x265c76186ec83ab 0x3a744c4898503aa 0x3a744c4898514f6 0x159c2b0901883ab))))) (q (q (q (q (w 0xdce74e89890356 0x7560ea871b1d69 0x265438d91530839 0x26144a183730a4a) (w 0x2e044c38e9d1312 0x382c421437383aa 0x368c7b39109224e 0x16dc0da89d3076e)) (q (w 0x264c3b6841d132e 0x3b4c38d8ec30e2a 0xdcc4808ead132a 0x26340d5898503aa) (w 0x26245c089871016 0x19fc53b41ab9d3a 0x365c90f41d59b2e 0x6ac4a185670ac2))) (q (q (w 0xede3c486ec86e7 0x16444c283730b86 0x36e41db89b486e7 0x26142c883731a92) (w 0x7464c281d11dfa 0xdce4c6803f0dd9 0x262c4c285731032 0xede4c985010356)) (q (w 0x262c63b860d1461 0x16a2205c9930356 0x260401f898d106e 0xedc74d91090dda) (w 0x2e747dd8fe90aa6 0x26244c286f717d6 0x262c31a840b1d3a 0x1c8477e89930356)))) (q (q (q (w 0x80a1dbc1d11332 0x26344bf8a570ae6 0x265454a803f1bb6 0x2a4c353852510be) (w 0xedc46488bd1052 0x262477e8993130a 0x26644cb87211d3a 0x1aac1b9420383a2)) (q (w 0x263c4cb82030a7e 0x26140d5898b0dee 0x266477e89930a02 0x2a4c152420383a2) (w 0x1a9c2e1881f0ae6 0x256c4c6885f1a92 0x264c280803f0f1e 0x3bf420581d11332))) (q (q (w 0x3a744c482030ad2 0x1d520e8c9850dda 0x80e38f86cd1caa 0xa963c883b10ead) (w 0x13c20e8c1d117e9 0x1bdc4c785570d56 0x24044c281ab1316 0xfc4c68b8103a2)) (q (w 0x3b0c4cb41ab9326 0x39c464741ab8356 0xfc3c081951716 0x6ae0d58eb883a3) (w 0x13fc36b86cf036d 0x6aa1b9cbe310a6 0x1d2a0d5ceb51de2 0xede2c88785232e)))))))) (q (q (q (q (q (q (q (w 0x2bea205c55f0c55 0x313c69344398aca 0x405222fd1611c82 0x2592240c965007e) (w 0x41bc54744e58b12 0x2f4c60e875289cf 0x250417944f18e5a 0x1d4468487528a07)) (q (w 0x27941e58e068a7b 0x199c5418a571f22 0x29fc5ce88ad1526 0x423a2b6c721115e) (w 0x310a114c1250452 0x199c5898a93048a 0x15ee0e981aa848b 0x13a2dfc0fb0a21))) (q (q (w 0x17862fc85f7059e 0x6aa2f2c5911d35 0x1c8c573462b98ba 0x1a9e3748f488cff) (w 0x1aae17b80e50cc5 0x2462364cdf91375 0x31ba376cb2f10ce 0x160a19fc00f067e)) (q (w 0x9143f1474b8862 0x388c7618a0c8edb 0x936126828c8eef 0x58a18ec31d0ec1) (w 0x3bc1b9416380b2 0x161404f818281df 0xdce3eb88d68307 0x28623fecd330ec5)))) (q (q (q (w 0x202e3bb87ff8ee2 0x6aa130c2610355 0x374c68841fb83f6 0x20de3788a369033) (w 0x305a421d15d1ae5 0x19f4603485f83e6 0x17446e4865c90cf 0x168c2ce8f4e8cbb)) (q (w 0xf0416887f89183 0x42b47d383f707f6 0x67c050908691b3 0x12646cf48dd8346) (w 0x238e233864691c3 0x6f44968c3f1419 0xfc50848e7835e 0xd2c10f8b769203))) (q (q (w 0x24661aa8303200e 0x8ca490ca9319e5 0x16d40d182670142 0x39b249bc3e30b4a) (w 0x250618185d51902 0xdfa26ac4d51345 0x9ac1d6808f236a 0x293c0528ffe84d7)) (q (w 0x3f5c2cc83e30346 0xc0c197825511f6 0x6d40d78759034e 0x9240328c7886ff) (w 0x24e445b82d90fda 0x24f43c586e90e26 0x34aa012c0250efa 0x942c5859509aa))))) (q (q (q (q (w 0x2b1449d86170dfe 0x39ec1f082bd057e 0x24cc0d5820b0466 0x24aa012c3031faa) (w 0x16443b988e70a2e 0x2e1226ac1af0ede 0x24b22c5c17d005a 0x34ac4958517153a)) (q (w 0x13542c585610ace 0x2c0c49d83ad011e 0x941a7835306ae 0x3f5448f90e1034e) (w 0x960d7830306fe 0x132405180751c99 0x159c299801502e6 0x23c1d680110ac2))) (q (q (w 0x145c6c2892c8993 0x26d429c87891276 0x24ac8698157005a 0xeb404784c902f2) (w 0x3f5448f8b0307b6 0x35f2016c0110606 0x24ac28b892d0b22 0xb41a98ac51276)) (q (w 0xc0c7ea90e1004a 0x961bf81af034e 0x88c29080f31251 0x438c1a78bb315de) (w 0x941aa8a4f1582 0x960d7830306fe 0x24dc016cb791451 0xf8c7958ac5149e)))) (q (q (q (w 0x24344ae88ed125e 0x6ec0d38303004a 0x960da81af037a 0x8cc052807b0175) (w 0x410c045811f1cf6 0x30f45bb85de8177 0xd2c1ab802c82af 0x48c1f183030176)) (q (w 0xd5448c8a688177 0x24bc82183e30176 0x30f205dc90d11da 0x401c1a5821f10be) (w 0xf8c18183551232 0x145c1ab8c7c86ff 0x460450a91c71826 0x176c3fa84df1d5e))) (q (q (w 0x22a43d488690f16 0x13261bf83e30606 0x176c43689b3001d 0x3a29cc5990f16) (w 0x1a2c0ab458ba432 0x342cc8eaf0b16 0x634178415781ea 0x30f45fd80ab058a)) (q (w 0xcac0ff8035040a 0x437a2c5c0f5001a 0xb1460f82f102d6 0x1da42c58b770156) (w 0x16cc61e40ab801a 0x3d400680ab20fa 0x166429c897702ae 0x145c47440ab834e)))))) (q (q (q (q (q (w 0x1ec0abc8eb11ea 0x5f418f8419008a 0x2ac0078739012e 0xdfc1818357068a) (w 0x132429c897701ea 0x1664091811f0232 0x6bc0da80250176 0xf8c0d381bb037a)) (q (w 0x25440c681568157 0x3abc15e87890342 0xd2c8e38e6d181e 0xdfc26480f50156) (w 0xf8c091811f0232 0x9405d83030b32 0x6ec0de81af036a 0x326c49d40ab834e))) (q (q (w 0x5ae496892b0a2e 0x2a6054868b095d 0x1748e582ef0061 0x2ddc5ca81730efe) (w 0x1ce473485db0152 0x9ac58185e50ac2 0x49449480f50116 0x247c0b58591023a)) (q (w 0x9405d80ab21c2 0x6ec0de81af036a 0x1464484405d834e 0x242c64d91028153) (w 0x2ec02e88fb0246 0x6f40d781b5004a 0xdaa012c1a70376 0x176012803f036a)))) (q (q (q (w 0x22fc14e85b304ed 0x3fa483d86650cee 0xb643ac86350f1a 0x3fac4fe82790356) (w 0x22bc45a8a7f113e 0x17b428b87010af6 0x6ac01f81d90456 0x16644308b8518e2)) (q (w 0x2cc18183e3225e 0x21845c28c710456 0xc0c1f1912f0b32 0x296428b8a048157) (w 0x331441b40b3807e 0x3554115803f0156 0x341c2cc88610166 0x6ac115803f0166))) (q (q (w 0x21841f18c7117f2 0x632055cd550b32 0x2ac475822d00f6 0x1ea402e8b850376) (w 0x48c08c886103b2 0xc0c2cc83e3225e 0x24b202ec025034e 0x6bc49d80ab8a3e)) (q (w 0x2ce02e8025007e 0xada05dc1b512dd 0x1e2c5f38ba30b7a 0xc0c3698d9b16ee) (w 0x2f604580bd0456 0x14cc34287350efd 0x22c3f081730e72 0x1e2c21b828c82d7))))) (q (q (q (q (w 0x1dfc3be87330d52 0xd140b58b770d0e 0x2a1c1358b03017a 0x247c49490e101ea) (w 0x47409280bb035e 0x69c02e80b30b22 0x6bc497405d804a 0x2f609180b3837a)) (q (w 0x2f401f81bd0059 0x4482016c02500ba 0x22ec48b405d837a 0x9401f816b836a) (w 0x5242ef87a88343 0x67c3d08b77170a 0x3cac2cc81d710c2 0xc0c1f1912f19c6))) (q (q (w 0x145c18b892c833f 0xfc49d891f1256 0x107c067892c845b 0x14cc495800b0a2e) (w 0x247c0b9817d0ace 0x33e115803f1276 0x24ac28b8ad71259 0x2ddc04780cf170a)) (q (w 0xf6c1f08b0309aa 0x4384181822d06a6 0x67c01f893b123e 0x940d781a7005a) (w 0x2ac2c8881c819f 0xfc0d7893b019e 0x94016819f1856 0x1452055c1a1034e)))) (q (q (q (w 0x3d43f081ff08f6 0x23c7a78a991142 0x6ec0de88ed0b4e 0x225c0eb8c3d16ee) (w 0xf8c8978ce31e56 0xc0c0d080ab0166 0x96012802d034e 0x6bc016c5251255)) (q (w 0x23c26d919e8157 0x2e8c0c68172819f 0x15488541738116 0x1484620851082fb) (w 0x2f0c8718a67206e 0x2ac3b881230b26 0x6f447640ab8606 0x67e29289fa831b))) (q (q (w 0x32a2055c0ab037a 0x23c450830f06fa 0xf6407a80f316ee 0x2ebc1a78bb7206e) (w 0xc0c4ae8a29158a 0x2ac01281a7037a 0x6860dd818d0166 0x2ddc01a8e650695)) (q (w 0xc9c194808b206e 0x257482180f51756 0x6ec0c681a1037a 0x6860d383030166) (w 0xc605284db0061 0xc48298c5b0f51 0xd2c08c811f0566 0x5ca018c30307be))))))) (q (q (q (q (q (q (w 0x11648ab417381ea 0x2ddc0b9845d08aa 0x5ce08c811f0246 0x5cc0ec8c5b12e5) (w 0x6bc49d40318062 0x684018871b02e7 0x23ca018c0ab034e 0xd2c10588b918b6)) (q (w 0x23bc01c90370706 0x2f0458085210baa 0x22a4478800d01ea 0x23e408f8119007e) (w 0xc40dd90e111ea 0x68405580250606 0x302428c88ea8063 0x2d6447488a90446))) (q (q (w 0xd3c81b80f501e6 0x23d45628baf21c6 0x9418181bb21c2 0x75e01881a10156) (w 0x1641118c9f18f1 0x3d40d387a900aa 0x316c5bb830f01e6 0x2ebc871834f176e)) (q (w 0xc40d080250606 0x2bac4f7405983ae 0xf7c81b8b770a42 0xc920ffca6712e6) (w 0x2d640398bdf1a1e 0x299c1ef903716ee 0x24050867b20ce 0x16449d897303fe)))) (q (q (q (w 0x68401881d7035e 0xc60d383030156 0x2d3a02cc1b5122d 0x40e404980c106fa) (w 0x440aa819d0b2e 0xf640099037023e 0x1541a740738142 0xc0c0398457013a)) (q (w 0x26050811f0012 0x2414582970181 0x6d412a80a109b6 0x4c81b805d034e) (w 0x47c53380310176 0x22ea004c0310176 0x2452039c031036a 0x23401980c509be))) (q (q (w 0x40dc5f783d722fa 0x25041c18c810776 0x244447f83030baa 0x2edc11940938356) (w 0xe204ec303069e 0x27400d803f0126 0x246c723805b007e 0x1cc02c81b504aa)) (q (w 0xc405d805d0012 0x5aa004c025034e 0xa9200dc00906ae 0x3d82018c5690ca2) (w 0x16e00485930686 0x353432d8a9d0519 0xd0c01883b100b6 0x16e00d8ae10012))))) (q (q (q (q (w 0xd5c02d87711b1d 0x1494502405b8012 0x164c0b1835280e7 0x33c0ab4093823e) (w 0xc0c1558b850126 0x1b6c5e440318062 0x16c0188d6b0402 0xd5c1aa81a704ce)) (q (w 0x6c2b481bb0012 0x363c29288708063 0xec4a7405b82ae 0x2e146618bdd02ee) (w 0x1e82049c5690762 0x47c02d85930452 0x3f8a02dc3030126 0x6400a84070b26))) (q (q (w 0x1cbc327800f22ae 0x2c7c15290490dba 0xd540d3803100b6 0x15a40dd800906ae) (w 0x164c74f40318036 0x25cc28f88a912b2 0x5c006801303b2 0x6c00483570062)) (q (w 0x66c28640318376 0x3bdc54e8efb2352 0x69c0918bc30b26 0xeb43f0405b8036) (w 0x27ba049c8dd18f6 0x38545bb87e102fa 0x4194049906b0122 0x137c181835321d2)))) (q (q (q (w 0x64c83281788127 0x23c17588031b32 0x137c1ef903716ee 0x1f848298092813b) (w 0x2448354093813a 0x2ddc0b380a51c02 0x52c48e40ab89be 0x41ac87480a720a6)) (q (w 0x2ee26f856720ca 0x24c0a480f302ed 0x23d404e80ab0176 0xd5c00d81bb0ee2) (w 0x24e02d81a70012 0x16c049910512e5 0x93202dc00906ae 0x69c75f857d15e6))) (q (q (w 0x16c01287950036 0x24e00483570062 0x15f42e3859302ad 0x23c411588ee813b) (w 0x6c0d3809c8157 0x9402d80310f2a 0x241ab81bb0126 0x199c31a80aa8037)) (q (w 0x165c6428a8f144a 0x1c4c45a889f0036 0x23dc30f86e90dfa 0x24c47a88f311f2) (w 0x94018805b0f2a 0x241aa81ab06ae 0x67c514401b8376 0x241ab801b004b)))))) (q (q (q (q (q (w 0x32947a7401b837a 0x25748638d971182 0x14940b9403195c2 0x24ac00d800906ae) (w 0x24ea004c01b035e 0xb61ab801b805a 0x24f40168e470035 0xb666081aa8037)) (q (w 0x16e293871b1275 0x16c1ab85271275 0x277200dc01b125e 0x1e4421c405b89b2) (w 0x2763968d188127 0x2ae2cd85a10519 0x2ee3d48e271155 0x211c769852513dd))) (q (q (w 0x1e2c78140cf8f52 0x33c70788a08293 0x2ee05d884c8297 0x35220aac019111d) (w 0x5c05d415789b2 0x58e2c887dc8177 0x3b720b3c7891321 0x48c685416b8b46)) (q (w 0x5e62c988c082ef 0x47ba0bec1bb0319 0x1bd44b1418d8382 0x66e26084ae8327) (w 0x9c20cec5670d25 0x1bcc33f41a18b42 0x7663788fd883af 0x46920ffc6ff1abd)))) (q (q (q (w 0x1e2c39b42298c2a 0x93637d8cca845b 0x332025c7030095 0x185416540cd9d0a) (w 0x9ae0d78e9084ab 0x972138c6731139 0x1bf45c1425d8e12 0xa2e37e879884f3)) (q (w 0xa7a14bc6f90c71 0x19bc463429f8546 0xa261ca82888547 0x4352152c62306c1) (w 0x1bf41c742ab872a 0xade3638ece8567 0x21aa15ec59f12ed 0x1c8482542c58c2e))) (q (q (w 0x54638281508597 0x182177c70919e9 0x1afc10140618e9a 0xa9e38282a68407) (w 0x3ba178c60d19b5 0x1bd45ec40ef8742 0xc7e3338620862f 0x6aa173c2e70355)) (q (w 0x7d40d542e985d2 0x7ce0f981aa83eb 0x6aa192c3590355 0xb8c0d542ed85da) (w 0xb8617081aa85c7 0x6aa03fc07f0355 0x1dc0d5407980f2 0x7e60fc81aa80ef))))) (q (q (q (q (w 0x6aa1a1c3550355 0x8840d5421f843e 0x89611281aa8443 0x6aa0fec1fd0355) (w 0x94c0d5407d80fa 0x88e11181aa84a7 0x6aa10ec21d0355 0x97c0d5425784ae)) (q (w 0x6ae12d81aa84bf 0x8ca118c2370461 0x8dc1044233846e 0x81e11b82068413) (w 0xd8a040c2370101 0x8dc20e425b846e 0xd563828688846f 0x5ba1acc7050ad9))) (q (q (w 0x55c221416f8c46 0x179c14a820686c3 0x87438d42958bc6 0xb7e6a382de86c7) (w 0x3121b5c4d91b99 0xdf604682e700f2 0xf740c783ad0129 0x30f204ac0f50316)) (q (w 0x3d42908cc920fa 0x17ac20b8d1e831f 0xdfe2f5841b1a86 0x51648b90570289) (w 0xe3e526803f1479 0xf6617482e304ed 0x10521edc4b30af1 0x20c4747863b0c6a)))) (q (q (q (w 0x2e3c3d7900b1192 0xe5417b8bf3195a 0x2cec89143df8dea 0x7f420d9058880f) (w 0x1076026813c882b 0xcda21bc58f09c9 0x1fca21cc3c70e12 0x110e7f88fdf1056)) (q (w 0x11564fc85931255 0x302050c0a10465 0x17a2028c0c500a2 0x2e3201dc4850076) (w 0x128c46a40c18722 0x190c46a814a88af 0x3d8c2e988a70946 0xbec18d44598862))) (q (q (w 0x53c7ad445d81be 0x11ee1e29072829f 0xaf47a78d9719bd 0x29e47058a8d0776) (w 0x46c03f8801231a 0x2cc0be8eed15a6 0x3fc4ae81a7026e 0x2ad4515821d072a)) (q (w 0x1c6c19289bf0e1a 0x67c514803f1442 0x9d410c8070857b 0x1f1c4108339027a) (w 0x202457c87b314f2 0x3b45c384071002 0x46c8c689fb003a 0x3b241e2892f15a6))))))))) (q (q (q (q (q (q (q (q (w 0x25743c38a27057a 0xe5437a80ff1446 0x28843868ab51456 0xc944df82f7007e) (w 0x67c514871b043a 0x1c60cf8a290e2a 0xcbc15ec2370e35 0x288430a8f968673)) (q (w 0x378451382d9007e 0x1c40cf8a2901fe 0x19740348248880f 0x225441987e51106) (w 0x31240f086692016 0x1c342e8863516e6 0xf0c16c86150426 0x36ba1e1c6f3077a))) (q (q (w 0x31942f585cf214a 0xf0c50f841b040a 0x46346f789fb1456 0x24bc56985a50236) (w 0xb6420383bb078a 0xce46f08a270c2a 0x1404511895d13b2 0xfc51082130e1a)) (q (w 0xf0e038819f1452 0xc5a203cde1144d 0x106c57c8a7f181a 0x3a3467b8a1f1042) (w 0x289c38d8357072a 0x1c543c087871456 0x474092814b017a 0x28a403883c3137e)))) (q (q (q (w 0x2cc68b4071833e 0x1c5451443c3925e 0x17d44d04485833e 0x169412485f30be2) (w 0x4ec8d580b30776 0x220c44d8cf70d3e 0x185414488210fca 0x234a257c39505b2)) (q (w 0x16942868f670dc2 0x3ef480144c195a6 0x1b2c36a82f90a8a 0xc5418c89fb03c6) (w 0x207c4108b1315f2 0x13040598cf71a7a 0x12bc319863b0c7a 0xe547468a1f181a))) (q (q (w 0x12143c08a2b0dea 0x288451189d90c2a 0x1c438d8237007e 0x28a4203819f1452) (w 0xec46f64485833e 0x13067b09084895f 0x24bc0d383bb0b4a 0x209471e8cf71466)) (q (w 0x84c3f187e914f2 0x1326513803f1442 0x4ec3ec88490205 0x92401181f1026a) (w 0xb6430a82130e1e 0x1b842988d9683e3 0x2f0c28685110296 0x38f44978ad30b4a))))) (q (q (q (q (w 0x287c0f887e314f2 0x12bc51586350c7a 0xf4c511895d0c66 0x26fc1098de1144e) (w 0x1c438d848506ae 0x67c514803f1442 0x365c7dd8b38895f 0x16943fb851113f6)) (q (w 0x1a7c83d892f0cd6 0x228c1c483991c7a 0x1fb42648a7f14f2 0x25744ec87e50fc6) (w 0x185410983d31446 0x289c16c803f1442 0x16940e084c08993 0x40c1dd83c5125e))) (q (q (w 0x1bc09a813b11da 0x26fc10984c90492 0xfc510861506ae 0x12146f08a2705b2) (w 0x67c51480710e36 0xdec2b144af895e 0xec43c08ab312d6 0x12146f084af01b2)) (q (w 0xf4c0cf8a2912ba 0x1684288437b80e2 0xf4c4ae8d971e9e 0x1f403b814a890b) (w 0x143c57a84ef095f 0x2be469d88ec8983 0x27ec0a58b871c16 0x352264c39509de)))) (q (q (q (w 0x169449780b3020e 0x2ad451584c90a1a 0x28a401f8a210e1a 0x29e488340d5890a) (w 0x35420344c99002 0x26fc24284c10866 0x1c6c1bd8325043a 0x2ff40cf8a2900e2)) (q (w 0x3564108cf680e3 0x1dfa1bdc6ef09f9 0x344433286d51aca 0x1c3453c8b130bfa) (w 0xb1c0d544078426 0x13561768260890b 0x84c0838de91c79 0x13f653f831689cb))) (q (q (w 0x16a228acab51455 0x468c7ee872303c2 0x1bc431a89db166e 0x208453f82d90c2a) (w 0x6d467b8825113e 0x40cc71e45178736 0x1684497852f078a 0x6d44ae81d10b4a)) (q (w 0x1f9c0f841d1921a 0x33dc65685171046 0x28ac37985570736 0x26fc16c821303a2) (w 0x6d438d8357043a 0x288c4ec8de1144e 0x14645068071121a 0x1494514803f1442)))))) (q (q (q (q (q (w 0x274c28a41d193f6 0x289c48689fb05b2 0xf7c014816083e3 0xe4c81d88090f5a) (w 0x155c07784f30aae 0x289c0f88ab51456 0x1bec4868a231bc2 0x3a3406d41f193f6)) (q (w 0x24340da81f081b7 0x28a40e889fb20b6 0x1c603889fb0a4a 0x2b44288811b1141) (w 0x2a4c7228d3083a3 0xf5445b88ad102e 0x1afc70c8f3c83e3 0xf5408381f10e26))) (q (q (w 0xf7e20b8fec83e3 0x25747a78d972229 0x39746c6849c89e7 0xe6c8fb45159526) (w 0x37606e8bf28a5f 0x10e2299c7e30491 0x10c223453981fe 0x82c2ff84211a5e)) (q (w 0xf922b6c25f04c2 0x28b4486805d0736 0x3894688457980e2 0x204c476888709ba) (w 0x1844081833305ae 0xf1c38d821d0426 0x1c45168535137e 0x15ee01f8a210ba2)))) (q (q (q (w 0x1e5c69c821d0e31 0xfc510857b144e 0x28b429a89bf078e 0x734224457b80e2) (w 0x84c30884dd0666 0x1c6c38a821d0f2e 0x1c142e8857b02fa 0x26fc1e3803f1442)) (q (w 0x7360388a2d0a6a 0x2f0c26e899f15d9 0x35ba2bdc0b302fa 0xb5c39f88ed0c66) (w 0x3014081908d058e 0x19cc2b9850b0af6 0x32bc76886650ce2 0x29fc40f88d704fe))) (q (q (w 0x13b44078a79102e 0x27ec27983330de6 0x1e5c10e83df0426 0x73450f87150e36) (w 0x25744ec8a2b0e42 0xfc51087051446 0x28b429a89bf078e 0xcca0e6cbfd00e2)) (q (w 0x87410984831026 0xd8a13fc3c70e36 0x289c13f8a1f01fa 0xfc51081cd1c4e) (w 0x1c45168535137e 0x13cc0e084d6839b 0x289c16382d711da 0x28b407e86110922))))) (q (q (q (q (w 0x3f601f8a2100e2 0x124213fc3df09e5 0x9fc51382d90c2a 0x24bc8d480fd143e) (w 0x3fc09a8133020e 0x28840388a2d039a 0xd8c29a89bf007e 0x155c4fd40fd97fa)) (q (w 0x243401f8a210af2 0x185409a8490839b 0x389c5138d3905b2 0x3f402e81cd1456) (w 0x14d44df83c706c6 0x1c4516803f1442 0x1f544fd40fd804a 0xbdc0388a2d078e))) (q (q (w 0x7740d5448381fa 0x2dbc5e284918416 0x235c16388170f5e 0xf1c5d88e5d0ece) (w 0x12422bcc66705ee 0x2dbc7c38bc5058e 0x20a440b87af16d2 0x2bb2248c2f7078e)) (q (w 0x740e8850d09de 0x341471a892f01fe 0x25744ec91071dce 0x28b41e387091446) (w 0x288407e82f700e2 0x421441d1807e 0x17fc306849315c6 0x8dc0d5820b0942)))) (q (q (q (w 0x774333832f0e36 0x2da416382f7178a 0x203c53c8af9103e 0x235c62186cd03a2) (w 0x15e42b984911116 0x20cc41c87d90a52 0x289c69290230f3a 0xe441c28a2b1c4e)) (q (w 0x14045118483072a 0xbdc0388a2d078e 0x28a401f8a2101fa 0xe160188a1e83a3) (w 0x8d425082bf0c1a 0xcbc0388a2d0416 0x41dc44644839442 0xc450f860d1f9e))) (q (q (w 0x120c0d582e10d1e 0xc6c56883f103ba 0x1afc36685730632 0x199c0608c431cba) (w 0x2fcc5158e27144e 0x221c44f881f11ae 0x204c53c881715f2 0x17419c8a8d101e)) (q (w 0x4cc09b80b302fa 0x28a401f8a2103a2 0xf1c38485011446 0x3f417b8071145a) (w 0x1c48d84031833e 0x21ec630844a8183 0xc54476880709ba 0x3b40f286110766))))))) (q (q (q (q (q (q (w 0x10c239413381fa 0x74612f8261043e 0x29fc55581d71889 0x207c41084211626) (w 0x11241b2863f0c82 0x1abc1ec8b9907f6 0x1c141ca8721058e 0xc542108ee086cb)) (q (w 0x74410581dd088e 0xe541b2825f04c2 0x42321b2c5d10e0a 0x35d41698ca30ce2) (w 0x2084464856d0596 0x2be43d78b131526 0x9840ee83151002 0x276426e86af11da))) (q (q (w 0x1c451687051446 0x287c09985d101da 0x3f41ca86f513f6 0xfec2ec83408597) (w 0x112c0e882c71732 0xc9438e83650596 0x25744ec8a1f0266 0xe540388a2d0e42)) (q (w 0x3b401f8a210dea 0x26fc4fd80c101fa 0x28ac0cf8a290062 0x15cc5f4892e83a3) (w 0x22848b18f672352 0x1c4516895d0836 0x26fc2768db101fa 0x7741d942cb8062)))) (q (q (q (w 0x137435688ed0bd6 0x9fc19282cb0896 0x3040e887150e36 0x67c51489fb01da) (w 0x3f451583950dea 0x920e8c031137e 0x257473f42cb9c4e 0xeec0918b0885a7)) (q (w 0x2c4c7d283f9125e 0x1a8c45188991052 0x12c426888ed05ba 0x1c451686670e0a) (w 0x17441658a270c1a 0x1494514803f1442 0xc44df81d113f6 0xbca1a0c44b143e))) (q (q (w 0x2a3a1b2cf691cd6 0x112c2588f69100a 0xd04169832105ea 0x199c2d780fd01da) (w 0x28843068071145a 0xb2c5138a1f007e 0x27ec2928a29005a 0xb4e01889bf03a2)) (q (w 0x1b6443f833d1f59 0x2204169840d1a2a 0x183414b802d05b2 0xfc51087050cce) (w 0x27ec29280ed1452 0x28b451189d9143e 0xc44df80fd00e2 0xb4e0e882cb144e))))) (q (q (q (q (w 0x224a19ecb050ec1 0x106c2ba81792352 0x15cc7e04341882e 0x3e940a883bb125e) (w 0x20a45898a93093a 0x12c454788a31132 0x26fc223844b0842 0x1c1430a82d90062)) (q (w 0xfc60388a2d0cce 0x3e94223c515103d 0xd042ba892f079a 0xb6430a83f10836) (w 0x257401f802d1442 0xc44df8071145a 0x74416982cb144e 0xfbc28a4025804a))) (q (q (w 0x92c3f287e315f2 0x1c1444081e5042a 0x74630a82d90cce 0x74450f834107e1) (w 0x25744ec8a27005a 0x3f40388a2d1446 0x2f405981370276 0x288401889bf004a)) (q (w 0x4de0cf8a29007e 0x135c4fd813305d9 0x13cc50f83950dea 0x4dc713827f1456) (w 0x67c514803f1442 0x5f402e80bd2352 0x26fc01281a70166 0x965fe80fd0062)))) (q (q (q (w 0xf1c255812f1d91 0x389c513403185ee 0x1d9c1ca86671456 0x3b437d83bb204e) (w 0x1c4516853506a6 0x28846c0857300aa 0x143c372817d007e 0x15c02985251452)) (q (w 0x1dc03a88ed05ae 0x207a02ac02513f6 0x26fc1098b6915b2 0x23b40be82d700aa) (w 0xfc03b80751442 0x1c451685251452 0x946c0857313f6 0xd3415d823280ab))) (q (q (w 0x15e185811d23be 0x173c2e88295143d 0x9243f18b130bf6 0x2884382802500ca) (w 0x1de0388a2d007e 0x5e45158187125d 0x17ac8418ff90c66 0x184430a8a1f144e)) (q (w 0xfc5108071145a 0x2f64fd85251452 0xa24373888320d9 0x1ad4515876b0c66) (w 0xb645138e270d72 0xafc10380bd00ee 0x82c128823304ce 0xfc5108705004a)))))) (q (q (q (q (q (w 0x1c451685251452 0x228427789fb01da 0x664401407780aa 0x24bc0d380bda06e) (w 0x2a5c5f49027121a 0x25747138a2b072a 0x28b401f8a210e0a 0x14d437d80ed00e2)) (q (w 0x15cc4fd85251452 0x7441c240fd8776 0x199c3b380b300ba 0x289c060868d05b2) (w 0x1dc1a983bb01fa 0x15cc210843f0882 0x3d9c61c830b1d76 0x228404084ef023a))) (q (q (w 0x1c45168a2313b2 0x288402a802500ca 0x28a429a80ed007e 0x287a02ec9fb0a4a) (w 0xbd43718b6706ca 0x18547e4853280ef 0x143c21080768103 0x20410583530dca)) (q (w 0x24bc09181790182 0x199c3b383bb079a 0x1940388a2d144e 0x14d4076803f1442) (w 0xb5c0be85251452 0x27ec02e807b11da 0x287a03bc573004a 0xecc31981e50bd6)))) (q (q (q (w 0x389c515839506ba 0x28a429a8071145a 0x5f401b80350a4a 0x17403d88ed05ae) (w 0x457a060c02513f6 0x3f62f385eb107e 0x33843f28af908b9 0x25a444082970496)) (q (w 0x185407e8a1f03ca 0x30451380770cce 0xdc03d88ed05ae 0x1bec02e801d006a) (w 0x19451189d90a6a 0xfc5108705004a 0x28b44fd85251452 0x1db4124403780e2))) (q (q (w 0x357202ec2d90c2a 0x19c453f87f31082 0x208467282fd0ce6 0x2da45fb87b1067a) (w 0x52c00e807b02fa 0x27641e180e31786 0x1c8438280551446 0x389c51586f3039a)) (q (w 0xf1c109805d144e 0xfc5108037137e 0x1c4516802500ca 0x1de4fd85251452) (w 0x235c39f89c5195d 0x203c40b84f914fe 0x24bc0598f8909ca 0x84c02e8a270e0a))))) (q (q (q (q (w 0x19401f8a21078e 0x1c842928a29004a 0x2ce3798071145a 0x143417b857316a9) (w 0x13bc059811b1786 0x23b403d84dd1142 0x73403b82c705ae 0x289c7138a2b0e42)) (q (w 0x26fc1e3821300ba 0x1940388a2d006e 0xfc5108055004a 0xde4fd85251452) (w 0x15cc1a683bb204d 0xc9408e8f670616 0x28843828031137e 0x22840388a2d007e))) (q (q (w 0x1fc0be805500fa 0xd8c37d80ed004a 0x27ec2928a29006e 0x29e42b9848c80bb) (w 0x48741e3881f0ece 0x289c4df82dd0cce 0xe545158e27005a 0x23b40be84ef00ba)) (q (w 0x1f403f83631142 0x28a401f8a21006e 0x28b44fd80550a4a 0x2ff4012c02500e2) (w 0xd4410f8276806f 0x1564f38b030612 0x1d0a02ec2e904c1 0x3f0c24e4077856e)))) (q (q (q (w 0x2d8a059c6671626 0xe3487a40c183f6 0x64c4f8845081c7 0x260a07ecf950c76) (w 0x4be1688da52016 0x2d1a03cc07909a9 0x1282036c06d03c6 0x1de2099c6150426)) (q (w 0x2743a78b5d08ea 0x2ea04ec72d0c9e 0x6aa05dc00d0026 0x884831413783ea) (w 0x443c1b8853c8277 0x84c395417987ce 0x22b458988b7102e 0x15942af82c882fb))) (q (q (w 0x6662c78cc68327 0x1ac40cfc2e30d29 0x444477241cda122 0x2ec0fd806103a3) (w 0x10c10340bb8e76 0xba435d42518cae 0x2e448ff427f8c9a 0x540a542959ace)) (q (w 0x1ccc007c00f0032 0x164400ac5db0ef6 0x3fc5428d508033 0x5f419984210cca) (w 0x205c2c8821306d2 0x4c0a542b7916e 0x93215dc017001a 0x294050424d8742)))))))) (q (q (q (q (q (w 0x2960f98b4e8143 0xb2e2d283e32109 0xd0c11181251815 0xd0c1d780a48447) (w 0xb4e32f8450814b 0x58a17ec3431805 0x1cb43c291f52182 0x15a425185c882c7)) (q (w 0x16443c28fb7230e 0xd9621285f68613 0x30c04880a30519 0x70c46d40a380a2) (w 0x3e041b34371838e 0xe163c28fb71fa6 0x3a1c6cb3713f9 0x36540c943af9552))) (q (q (w 0xf9e327800e8787 0xc321f7c9b3001d 0x33a1f8c73309da 0x3600b800d0026) (w 0x142a009c19316a5 0xb7484940178dba 0xb9c1058256819f 0xaec1dd83dd16da)) (q (w 0x10fe0ab8bd0884b 0x110647489b11255 0x2f6c4748665019d 0x1d644958ddd0382) (w 0x11d6292810888e7 0xdf448485b51255 0xdf60d381b5035e 0x1b547de83651f29)))) (q (q (q (w 0xa2448385470ab2 0x3dc42b58aa501c6 0xb1c16a89451212 0xdf44f588cd0542) (w 0x368c7b3814b003a 0x22bc4e88a010576 0x136c4568b130f5e 0x22dc414827511d2)) (q (w 0x1bfc37786130e26 0x35047a1837681c7 0x1094583853f01fe 0x3a406f81dd1d36) (w 0x2d7c484892b06e2 0xbdc3558e2d12da 0x1fc07189bb06be 0xe1413a8a0911d2))) (q (q (w 0x16444e88a010e22 0x22dc3d788171052 0x1bbc38988af14fe 0x1bfc23a8a050c26) (w 0xeda071c52513fe 0xe541c98a0921e6 0x38e23a852501c6 0x24241dd85670031)) (q (w 0x1e2c377856b13d6 0xf0c50483950a7e 0x24ac1dd8ef48033 0x8b455b8cb31376) (w 0x6430789fd04fe 0xf0c0d38a09072a 0x13643c5814903d6 0x1bfc23a859101c6))))) (q (q (q (w 0x1dc415d852513fe 0x38e20d90208033 0xd2c2ea821f16b9 0x2944f382590aea) (w 0xc8212cc3030686 0x16bc007859b15e2 0x354c3c1856f013a 0x7cc02e42a1978e)) (q (w 0xd962078b6a80bb 0x966006825902e1 0x71c224856101f5 0x3426d807f1d36) (w 0xdf603e841486ef 0xe1677b8169170a 0x31948a986911b5d 0xd2c10f800d0b22))) (q (w 0x9821e1c3030686 0x3431583c307ae 0xf0e0fc807d0686 0xcb41368c8716ed) (w 0xc0c5c285211992 0x82b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1769950938648330244),(4,12281348129),(6,1843363),(7,14631420108),(9,633902378470181066631651377314),(10,77380661380305079206772926),(11,138003609215174),(12,1148544356937277480),(13,824245601549320222),(16,31133566480215799031472148),(18,15034146912),(22,16711606312),(24,38387748726816417566335008),(27,1835104),(28,138555177050236),(29,8449626711987856711813),(30,572025880273649719),(31,2040039),(35,4686036006801745813524),(37,11437526295343385714695),(38,108203214755541699262603271),(39,262464748901864310168371920935),(40,7674638256168252833927),(42,77075810226505035684167720),(43,69521167556555819269013545),(44,136349911810081),(45,1139543212849668321),(46,8892159400976323084328),(47,896320791733747847),(48,626470505813431943620986159156),(49,314474552821509701708244508725),(54,31434285157986374969884677),(56,17114595424),(57,16107118704),(59,4237628914443894711802668284304515030699262012),(60,8892159396029125402664),(62,9195003944),(63,9731907624),(64,314470925933343347038734303240),(67,262466260059102798556430442500),(73,1139543211977056444),(74,631407152220891777286089515060),(76,72845898136035275568423069),(77,130302598054029),(78,77380661434357069687046196),(80,8486254462465070981161),(81,4868318109604165922084120947654791),(82,1139511322648936488),(84,10469695516),(85,1148549861341847756),(86,113260906021007),(88,631421964292597448864139755666),(89,68625127698894747628706256595983327302),(92,9408956492909435781240),(93,5192923329040936266926642786893864),(94,40047516865402994296574522918041788561),(96,8449437548705657290792),(99,4686036006804967055413),(101,126033542186047456325828627),(102,9445872500154973216928),(103,13577312605488242499601),(104,1148541614467227795),(106,1873559571419963424),(107,100067571884085),(108,138555176222816),(109,20771540473459823321091082478567202848),(110,1387190607235440693),(112,37783212016548397403242513),(113,69217054412140212074381445),(119,37783211921960161851645981),(120,1153060607929073883),(121,86321663205428),(122,86321663090740),(124,10470203445),(125,557140121105158535093331165341),(126,28135300469020532069232304747031250388287192449030),(129,31132127499066211769253910),(132,15033376852),(133,7181353014),(134,1153061708313092311),(136,1396163717401862163),(138,1491011),(148,963857191810539654),(149,37480722248659472879042604),(150,1441185969645740053),(151,1000349247847516409075345989670),(153,4685981958108659228713),(155,6494033127949890265128),(157,1085494518957334568),(162,47192624274219782528588158063958294559),(164,9408924968811891450064),(165,9798992004),(166,842263300809064500),(167,7748474770410060284051),(168,945894393560867997995703713862),(169,262470492037476332791379714052),(170,119860929085644),(171,15101280465),(173,708130115659372115451963482134),(174,14093884491596093177907),(177,77078356084381927519526998),(178,16644751444),(179,1148554810285105371),(180,72543851180072261376835636),(181,118211392823431),(183,34894767858756870447681648983888226573354873077804),(184,77078356133924276428005558),(185,136350046027809),(186,6287839163020111044943508718927876),(187,824246153117728854),(188,5192923331761425220945029906153630),(190,933442456991607486040951414825),(192,572025878662783007),(193,708140088780875086135868735505),(195,572025879400980511),(198,923325345322639495),(199,5172527011724079069540037430386740),(200,127008761217159),(201,1139534415615680718),(202,9445881515601102069975),(203,2576128492272046993798201084141572),(204,9445818456959310553295),(205,1071980420802404494),(206,1013431975707648145),(207,76775681952659249202339880),(208,140203236450511),(210,1148536116372431007),(213,792724804889280552),(214,10330316304961767612424),(219,4612235504314728464413),(223,1441214009675595793),(229,175930383761439),(230,5192925804921273132636621099343912),(231,1139543211977056432),(232,9445872508951535780004),(233,13872514559911377379369),(234,633902378027427679816402960546),(235,1711436583985127484),(236,1711436586065633325),(237,1261090910939283464),(239,11363464594522804396052),(243,1040451373978804359),(244,176475307556895),(245,1153061707440644256),(246,10773132750418941878276),(247,10773348923201055662084),(248,38387859416315550157430815),(249,95118829191208),(250,95118829854760),(251,34156213174242234534723601),(252,90718635196456),(253,125905154768936),(254,125905155432488),(255,544994935452770372),(256,125905692565556),(257,881489780646695517812570234948),(258,125905155432500),(259,774709854475821097),(260,1026915284114505769),(269,68010010372108977739907124),(270,136901613223976),(271,100617059360808),(272,127005338427432),(273,968374534258720808),(274,127005875298344),(275,8412728730129971986462),(276,108203214796074095909134377),(277,127008962437172),(278,77077913344504263832076450),(280,819750800901324841),(281,1035923583015108649),(282,1035927981531652230),(283,101717039816745),(284,61964717119177838510112915),(285,77380403053824951515848824),(290,124826276857169123924754470),(291,9445818459157528158353),(294,11363757346091440709661),(295,1441220607818932253),(296,5192923325414048123108663245578281),(297,101716033871912),(298,13577312601638340780073),(299,6789194543930004275240),(300,5172640919135090053105426689851432),(301,136351857418281),(302,1616862092596797462),(303,828759099600601128),(304,828759099466383400),(305,1013431972486324317),(306,1842040974185308206),(308,9408807852129016660127),(309,175925551824927),(310,77078245444448234050519202),(311,38388006967746293205008432),(312,38387896246749454301323311),(313,13245334270803194994789),(314,175929444237329),(315,102266259734690),(316,38388007003782237519675484),(317,93091568025197764837515309),(319,9445818459157528158248),(320,963856090553565245),(323,111225344864159680141066285),(324,1878069771338424340),(325,38388007003782237519675452),(326,131956026753228),(327,1031432078687051909),(328,8449455560355388366900),(329,9372026980363983839438),(330,5192928283823850755915923607650466),(331,4169459613248996679725),(333,138554371768461),(335,115465624213968196416708655),(336,77078356138427875383853108),(337,314474553079813667132507963450),(338,309519165997400627436425879556),(339,8620910540316525224013882622099503),(341,38388006967723750129573908),(342,284383377066461887832234627631502689495619736590188585),(343,69823399128566813185818756),(344,16107880560),(345,7646782895130054720405976321114141),(346,38386863008365906860605448),(347,513188349785211907143672913381992968937513),(349,163),(350,136901411905577),(353,65969227129989470451501852709714468868),(354,4686017990757190131753),(356,1013429777355882700),(357,5172633491494854295770191453479062),(361,279806488733480985624857493553),(365,10920981455571303841809),(367,519972560624373217060127809748227319988240),(368,97318524297256),(369,132503030849576),(371,97318390079528),(372,132503030833192),(374,132503030603816),(375,14094708658023879335967),(376,7261909813400660793041611460886606),(377,13208440776058035019846),(382,9408807852127740657704),(384,14646976032994075500562),(385,12282388532),(386,12550823988),(387,12013690932),(388,631425893449107672498221351069),(390,9224385467181551575197),(391,1121499673590530100),(392,945894396807558010311237492819),(394,1387141674136010772),(395,114859317089171251877290004),(398,2576168112700828914875934930763838),(399,314470925970277396721535623199),(400,1139534965237276850),(401,626468994951359375908891959348),(402,136901614297128),(403,846777896961998900),(404,828760198978109492),(405,846774597487591476),(406,846777896022474804),(408,42207857216468031953378351908386029718),(409,1396149973036613654),(412,136892889079849),(413,93696104915636158239940630),(414,38387896309803694757904416),(415,8892362087703264919685),(416,594280437793142730909717618784),(417,101717106917416),(426,63473212974265539158703144723340951583),(427,136901614297140),(428,62642445476903897112291241387849605186),(429,9335174021314205966493),(430,4686036004052832485408),(431,136351858475061),(432,123709689479364),(433,16710533160),(434,881448370989392170525762691149),(435,9445881507353758130336),(436,7647102322954005687761189808300073),(437,1085494518890553480),(439,1032478867289171909012273487901),(440,1013398437380734992),(441,3137823),(442,15034138710),(443,8302034750494611742760),(444,1720444884227964975),(445,309521584181288437595578474516),(446,9298240002964197515304),(447,614089594558483054609860649080),(448,85770296262717),(450,5111761500558383105498690049441832),(454,1032510906147920165494350905380),(455,8053940326),(462,11363433064927097757716),(465,5192923331156999191128259740041336),(466,307041168527758110209454997532),(467,103916399468596),(468,139100906020916),(470,103915459944500),(471,9335137992517187485902),(472,139100905775156),(473,3136216737648075898897),(474,860291444220592181),(475,9408979020254092689623),(476,1013430876867125393),(479,1751958533391613983),(481,42374010713470707226161669064016429096),(484,1143994579432841342),(487,1720444884026351671),(488,14094316844857908748319),(489,140202431144086),(491,105016045478050),(492,1085469776657268776),(493,106389641527147772424486943),(494,1148522919883980959),(495,132506520756360),(498,314474552710793190325012996128),(499,1139543212782469326),(500,936857587298902149),(502,2576143351784017126993728188547103),(503,9445881496907659329695),(504,9408852907918982635677),(510,13134550210372281212969),(511,71947041444919403689405532169012740118),(512,4686036011203080773682),(513,123709488251087),(514,68010010390135471145762948),(515,8377266591294229977744454587965481),(516,950348591616016516),(517,1139534415615606897),(521,1459212463857246212),(522,347127895602381329468364576944586415448116),(526,59488632178249292923294445953819410439),(527,125358017388676),(532,1468220762757849094),(535,20771378191899166632398626289141383188),(538,59152998851748664614266525761457676297),(539,9150598493086072537208),(540,1396185707164614678),(541,1040455773166428295),(542,4686036006804967096351),(543,8302025744948516880543),(544,391232578208320839042286125111),(545,419245489859174320256521772969475367403524),(547,794822490518613664198306881598),(550,38388006967746293205024828),(552,15053020595190753755202),(554,1013432517476909086),(555,131405532676229),(556,9372026980363983839378),(557,1711436586065502237),(558,1387172460461588499),(559,77380624540860126845993086),(561,37783433336941040001228877),(564,14020088513050675093573),(565,38387933167259749374681126),(569,4103684246086630054753430377127270734631698462),(570,1835129),(571,21104030009141631691574042389962506284),(572,1013431975707672717),(573,35061062625840209923923988),(576,981897982155620454),(578,747687707224186920),(580,1148550411231920343),(583,5152346105344007452123732333994004),(586,38387453524891682654838822),(587,4685968447862754172966),(590,124826276857169123924820030),(591,7674737338108901113989),(594,38388006990237899841339414),(595,4686017987455299608605),(596,981902929958592655),(597,38387674687635794681921556),(598,122060220391571),(599,9799016488),(607,12214607926),(608,968386633115287592),(609,671110017394835484),(612,1391677159734943775),(624,38388006967746293205286972),(625,38387896273771601955577897),(627,11843318662559544508457),(629,1126026365982359730),(632,5192928284428276736200244093747253),(635,819742003734683782),(638,126041880920606571743322132),(641,38387896287281850947977286),(642,1396185707164639263),(649,37783101241478125596180500),(650,1022603457747123634779745738814),(651,37783101291044111454117917),(653,15034138745),(656,828757449729155124),(663,38388006981247193395232797),(664,8707894651364148551732),(666,16711606324),(667,1387172460864380948),(668,1396198906136027186),(669,9445872500154502996125),(685,2211045119104011747347490360803356),(686,2515281263158786803703400460992540),(689,1139542661952815261),(698,1080982120351064196),(699,4103505915361082502196378114310708401317216300),(702,1080987620459790493),(705,1148541614467727558),(727,15436906723),(732,77380107905922524633079953),(735,557140121105158514752231809174),(741,3568425521621356151583980035587682158896291869),(746,846777896961876020),(752,32702415033071574984971967466806770913572894900264),(768,5172633488774476053746941877870742),(769,633902076201904736819895607500),(770,11602063193991935350354824634216382410221104119837),(771,136353803845717),(773,8449455560357066211380),(787,67797767473017683897890858555283095584),(789,1031427681042202664),(790,38388006967745190941876272),(791,38388006967746290587762736),(792,3456759802610970293228846919682433648594952196),(802,13429788193594314162220),(803,37480722248663321169739820),(809,42374172999982519535258331446076145705),(812,16711950460),(816,1135039063399170220),(817,11363739314100409442324),(826,21104030033901339282340340698035241020),(842,1144045712428351662),(844,35061136430830904479580180),(845,4685968444011242233887),(846,539806844529100956085009957009),(851,37783396506504934216425501),(853,1387175209375014941),(857,7637672709877039988872),(859,77380144848943670346776751),(865,169330361147421),(866,1085494519158644788),(868,1135007168165814326),(886,138548934877277),(903,10920981455022487576612),(907,140754199961652),(914,37783470270965980770877486),(916,38387674912839417496821815),(920,16107962480),(924,1013431426018943109),(926,16912449633),(930,1711436585126035516),(931,72846230253995294234689669),(932,1148544913740849359),(933,1148544913673740498),(946,1720444884026638398),(947,4685968442362444513312),(952,1753209),(955,139104932773974),(966,13577366650333441073193),(973,1396185707164516383),(974,1751958533056086060),(975,1787965337157812228),(977,1823994134176776196),(978,3318039),(979,1842008532686258180),(980,131951194325124),(981,15385147558008749203476),(982,3514653),(983,3547445),(984,4685720720192743718944),(986,3318029),(987,3481873),(988,3547409),(989,1769972931565568044),(990,262470492037476332793191841836),(993,3449113),(994,10367538570177045381128),(995,3514649),(996,3547417),(997,17614360195764928077432756408097587204),(998,3318043),(999,3416349),(1000,7932955736791659724959),(1001,3547421),(1002,3136225748696426758176),(1003,3547423),(1005,3252517),(1011,3449129),(1012,3481897),(1014,3547433),(1015,59156568563266547544185103954687098884),(1016,9335065932723656384674),(1017,1783483730447679532),(1019,1819512527466643500),(1020,1842030525603495980),(1021,14942340130748496445506),(1022,2576168112700127722386565512773654),(1023,16644751446),(1025,72845455256526777952116878),(1029,16980295766),(1030,2924855),(1032,572017631386066966),(1035,3547447),(1036,93997819861729392307134505),(1037,2031713),(1044,3547457),(1047,3252551),(1048,3318085),(1049,3318087),(1053,33550864654078496276004868),(1054,123315119551120690450546719),(1057,1148550411634589911),(1058,9445867996554876018844),(1063,3416405),(1064,3449173),(1065,3514709),(1066,14362091604),(1067,17114800353),(1068,13135216812939207835715),(1070,1153045213423575185),(1073,2150173131189928875084353894891550),(1075,1085494518219137190),(1079,3514721),(1080,9335065898634903167060),(1081,8191322751510859112615),(1083,3416421),(1084,3449189),(1086,125907236061293),(1088,292187098531873319065309487142),(1090,3449191),(1091,3481959),(1094,4259929638372505564529667108835480893705797676),(1098,4649875533854591027643909413584288548213080108),(1103,3481969),(1106,124826092412252981700476978),(1107,9372026984762030350542),(1112,17046683769),(1113,132506520928461),(1117,10469974044),(1125,2576175540341064627155385100779568),(1126,36574359997418663395590176),(1130,13960265861),(1132,123624471543818437576171552),(1135,38387859407305048609521695),(1136,33854018585813373099032620),(1137,37480722248666069948809260),(1150,9298240002969432629444),(1152,136903559790678),(1153,9445818447611515347106),(1168,4605276767710550536411412497807127082120495134),(1169,4612235513110284541984),(1186,1013406683718885509),(1187,911231467998003576728762228781),(1188,123709689479301),(1189,169330495414325),(1190,419247152002633912475140212974033521770502),(1193,1121500773101920308),(1197,1139547610023682263),(1200,1026874047126208553),(1202,1117012568181407864),(1203,2150190459327278751542655389589525),(1204,4685927890723740713001),(1208,17047404670),(1210,175925014814737),(1213,4686036011203685048382),(1214,4686035991408582983709),(1229,11806488217657130016797),(1230,13134644792563942072388),(1234,13288644689),(1237,1040455223410737285),(1238,262463237744567271133242507268),(1239,933473892936837314568285249577),(1243,522451645326860317),(1244,1085493419378278533),(1251,10920940921525658525704),(1257,4612068853535994019869),(1259,107598235323386772274356229),(1262,9335137999664482885840),(1263,9445818464106740195533),(1266,1720444884563640379),(1269,36574359997418663529906208),(1273,36574359943347429515198493),(1275,38387859407305049414828063),(1281,886400735498763035597200941135),(1298,13577312604388730732585),(1305,1441214007326769193),(1311,2576175541247758991868556340953154),(1317,1697926885889466390),(1320,111225861386506744732450857),(1323,14093884498193834369118),(1330,8053899348),(1333,14093884498194169839678),(1334,1144051210724032608),(1335,15301812341),(1336,287236245327382478658266857508),(1338,1387155418501275701),(1340,3383607),(1342,4686035998005652668447),(1343,3416445),(1344,7564052382712138514580),(1345,14093884498193834369086),(1348,1860056471401062422),(1351,13577312605488242360361),(1352,1148557009912430812),(1353,3383679),(1357,118211392823446),(1358,123709488226454),(1359,1261054626854256648),(1360,3991994022093203360272890240274414771796033580),(1361,9187564039927376830671),(1362,1387177408264028189),(1363,1067421288924741716),(1364,1139543211977195725),(1366,4686036011203483729982),(1367,3121473),(1368,175925887311889),(1369,1148557009912299708),(1370,17114833145),(1371,77380661380299578292846751),(1372,111225640025578959729721392),(1373,2548021),(1374,9445881521099398504638),(1375,9408668240539762811030),(1377,11843381721201604542526),(1378,1121500773102043188),(1379,287220829493792815807532867604),(1380,18740564052032768300023828),(1381,127008023134358),(1382,16912449657),(1383,1153061709319864508),(1384,122060220391559),(1385,140202162249863),(1386,1720444884831944759),(1387,1148541614467235975),(1389,1121499673590276148),(1390,77380587593326032367927348),(1391,2629943),(1392,1139531116677685405),(1394,2393604140929220610521119093997616),(1396,9335137994716412084412),(1397,846777895552704564),(1398,968383332164452484),(1400,77380661434346622581719092),(1403,76775645023129110087983270),(1404,3416373),(1406,9445872508949925167261),(1407,118211594150023),(1408,9334881264244320411700),(1409,1148522920622260386),(1412,59487313999912299240833095701996822626),(1413,3449209),(1415,36574286156374983437443101),(1416,9445818456959310586071),(1417,3383655),(1418,1441321209106374685),(1419,11363685274753373151252),(1420,8191322743814277611670),(1421,9335052421375286984858),(1422,940927521831035346569444827156),(1425,77380550699847784177729733),(1426,124825944802264998271008838),(1427,38388006967746290587664416),(1430,4612194984565418565661),(1432,11400650854583918886972),(1433,309521886338902304169849552916),(1434,34155880916661280966967316),(1435,126035128889807458127020068),(1438,572017632325533727),(1439,13960249353),(1440,552159645380695914853813379110),(1441,4685896366076239069216),(1442,38388006981251042155921440),(1444,11843278096073809510408),(1445,1017933926738911410),(1448,238052790632479),(1454,1139514621251829812),(1455,11363716799950899028004),(1456,508962286787174429),(1458,6789226065278165745716),(1459,139103590695117),(1460,1441221703438303264),(1463,1396185707164639270),(1464,1139514621251829917),(1465,287234733911821991750637264932),(1466,126450682732565),(1467,851275997957562420),(1469,114362363814021),(1470,4686036011203080994878),(1471,10920981453922841731110),(1474,1080950232232017972),(1475,1387177410411552821),(1476,8855464076159572877366),(1481,1121496923536261172),(1483,37783433390988081404280864),(1484,4612235516959112167456),(1486,14020088513050675388461),(1487,77076954032733892203765910),(1488,8117414155484147056661),(1490,15033876534),(1491,9445872477611964604468),(1492,16107044951),(1499,828762948495392820),(1500,118211459817607),(1501,1013430876330262687),(1502,75566055071195379098968221),(1503,9408830389920510238877),(1505,968361341596360756),(1506,1387155418031472676),(1507,77078356138419625489850420),(1509,115466288296764196480933943),(1510,1720444882952634419),(1511,1148548761561579679),(1512,8302025743298779676831),(1520,1878069769794920477),(1521,15790975927630359339028),(1522,8855464076159304409142),(1524,38387674840760930791579668),(1525,14020097521898996146268),(1526,14093884498194169839647),(1528,314474553079800153585719427120),(1529,1387177408398270484),(1531,2287643989510319243286),(1535,17046683735),(1537,9408807852679107960884),(1538,4612217475622701891606),(1542,123151745196053),(1543,8449437545957482864692),(1544,175930249445405),(1548,1080989263015518292),(1549,85772041625732),(1552,626473526762809309505466318900),(1556,139650795937950),(1559,631419243840446821342454792354),(1561,1040455223410835663),(1562,123709756727494),(1563,118210788761747),(1564,118210789040275),(1565,9150553435095270719608),(1566,77075441242078467832651828),(1569,14093884496544566927422),(1570,314470321470415540720478142508),(1571,136353804124245),(1572,2393604140929220610521119093817382),(1573,1080990369707925609),(1574,35665525535645875243835414),(1576,1080925488924762133),(1577,9445746393866908729503),(1579,9445746390018416697501),(1583,77078356169959117941571636),(1585,1139511871331786804),(1586,125909249073204),(1587,16912425077),(1588,74961592138865116760277112),(1589,1148557009375502524),(1590,1080990362929848404),(1593,1031448570488758405),(1594,1148541614467629206),(1601,9445872508950931791924),(1602,1153045214563803169),(1606,108203214782563847118823462),(1607,9408979025201693687970),(1608,1148541614467727510),(1609,767592648014341266779396300853),(1611,131951059410985),(1612,828762948696850495),(1614,66497856797758229383905413),(1616,1085493419445690420),(1617,14020097521899197399100),(1621,10470203527),(1622,4612208498112744235040),(1623,14093884498194169970750),(1624,207262102978592),(1625,77380661380303427791585442),(1626,1135033560404377661),(1627,572025877991653407),(1628,1130533264211607716),(1629,77380661294708645384437919),(1630,72846562344937014544482356),(1638,328066765209693651387494501752011154227232),(1639,35061062616831362475524128),(1640,7563957791726800871560),(1641,9445746396065931976861),(1642,1139543211976999088),(1643,1148538315932745878),(1644,1116968032187777040),(1647,113812742217864),(1648,2150190453584585897409895756611588),(1651,7261716721353888740840251425882213),(1652,2251609938311388875172779078991902),(1654,112713230590085),(1655,138003139313814),(1656,127008492937366),(1657,4259615217133325877717608864581077478777798686),(1659,1441214007192395808),(1660,4686022494353931821085),(1661,61147003104702867452716371966354128924),(1662,9150242661430939549736),(1663,933445177628180507861923258416),(1664,4807223265279966923562076994928678),(1665,71335072956955161271705745),(1666,1396180759832092691),(1667,1117018059497611305),(1670,1459226208289464324),(1673,886400735277397602011667947561),(1677,140202162667727),(1678,74961333834901890245099640),(1680,118211594543263),(1681,16643981409),(1682,38387564200826136200339488),(1684,7674638256169058181253),(1686,77380587539285585618550941),(1687,125357614235780),(1690,631425893449107672498221555895),(1691,9408960997608909955229),(1692,34155954712645874571542550),(1694,309519165370220336678976094228),(1695,16107044961),(1696,1711436585662906427),(1697,9150553421901131186296),(1698,1116961435118477405),(1699,14093884496544902029359),(1702,9335178530961348853917),(1703,127008492937426),(1705,1148557009375387855),(1706,1148557008301383839),(1707,1148557009375445182),(1716,107598678076773038438522948),(1720,130857387704535),(1722,1441221708136013856),(1724,108312969494662),(1725,1441220604194979871),(1727,10920940921525859852293),(1728,122060220211335),(1729,11474343214599618478097),(1731,7932955736241568268447),(1732,118210788769887),(1733,122060220555414),(1735,16644751480),(1736,1040455223410417811),(1738,1148557009375469775),(1739,981902929958592674),(1744,262470492332633250670230126598),(1745,122060220588167),(1746,1819512527466668073),(1750,31434358922440823179313160),(1751,1148548762098712766),(1752,118211594346631),(1754,76473265944715673285705885),(1755,9150553435095270621214),(1756,127008694296791),(1760,8523395679379461947524),(1762,125358285881542),(1763,11843381719552337100862),(1764,13208332683068297371689),(1765,122060219670551),(1766,127008023117960),(1767,38388006981251042021662752),(1768,9445872508951535780027),(1771,122408425186410819356295234),(1772,1724943532630138899),(1773,1720444884832075831),(1774,1004420922860011550),(1776,17114800369),(1777,115460939060763134205345854),(1779,1391629878520086536),(1781,9408807852679108116639),(1784,111225787599528250737033264),(1787,8523395679381877997718),(1790,8412652158497523302532),(1793,17046683745),(1795,2576128491667288936085707345477676),(1796,114362967720069),(1797,13758505093),(1801,15435874401),(1802,72845455265533977341075596),(1806,4686036008454570074160),(1807,1616854392659845152),(1809,14362091606),(1811,16980582641),(1813,886461786547801479550077362208),(1814,1396180759362289695),(1815,7261909810680282510471119617310798),(1816,1396172513025081391),(1817,1153061707440185489),(1819,108203214755541699263078479),(1820,140202431144134),(1821,1441220606745362485),(1822,170427993604127),(1824,1153045214095073440),(1825,1153045213557817503),(1827,139104932864184),(1828,4237311749177358828784596970818876761342066732),(1829,140204444491960),(1832,115461677007078480159907902),(1833,9445872513900143747292),(1837,139104932995256),(1838,14093884491596093440062),(1840,129757876101284),(1841,129757876101316),(1850,83023128240212),(1854,1153054011597529264),(1857,107598678099293235598630948),(1858,1153054010859307168),(1862,563012082606710825),(1863,1711436585126035509),(1865,9445881516150320652447),(1866,1153054010859307228),(1867,1139543211977195740),(1869,1013431976714281105),(1872,991299),(1875,1148550411634614491),(1879,9445881514501254660255),(1881,77380661380295180246335647),(1886,62871706577752443885592712),(1889,16980582625),(1890,933445177517486532621052477519),(1892,35665599345142918205931542),(1893,1441185968370737169),(1896,1720444885033271351),(1897,16712081633),(1898,1607847193405104160),(1899,125909249327237),(1903,1441205210763886623),(1906,1139543212245663908),(1907,1396185707164639254),(1908,1143976435209003075),(1910,11363757332347545362452),(1913,175926021685277),(1915,123709487833223),(1916,11363739317949035880468),(1917,1013431975707672733),(1919,175925887426591),(1924,8117288054694580748349),(1928,1441221703773904944),(1930,8302034746649542385821),(1932,1135039063399170237),(1934,1157562001754292308),(1937,132506252247176),(1940,262474118076966323544475885574),(1946,1080990362929848399),(1948,59488916131983744046680402108340305926),(1949,37783285573811974187515926),(1950,1396180210076278806),(1951,1022576255735541137062188507191),(1952,127008962699430),(1954,131957436235919),(1955,11400551742402673942569),(1957,262460819745340580137078677510),(1960,1396198906136027189),(1961,262474421489161483201370275844),(1962,1441185969176043549),(1964,1148550411634647255),(1966,1441220602986995729),(1967,136351858475049),(1968,138003609215126),(1969,130857387729111),(1970,14094316844858177626215),(1971,122060220588179),(1972,11363649242107862130708),(1973,20771398479259925572409333558976823340),(1974,139653412757623),(1976,10469416981),(1981,1400652473152299037),(1982,35665525535645875176710166),(1983,1387155418031472669),(1988,11437445230550092947487),(1989,38388006967746293205024816),(1993,12027664488512300064777),(1994,309519165997544756919495245870),(1996,1819524075560099884),(1999,38387859407305048609513501),(2000,4686017994055792066591),(2001,175926021586975),(2002,175930383663135),(2006,2150190453584401461496005454520324),(2009,175928370511920),(2010,1693419988264484965),(2011,77078356133924276428005582),(2013,1711436585126027349),(2014,279808000370424893023302664236),(2015,1072087508048020365558646218760),(2016,59487456038678643604649163526769541223),(2021,11437553347727475490847),(2024,36574359997423614150819857),(2025,1148557008301646014),(2029,10920981455571303825425),(2031,11363649242107258052628),(2032,1387164214124453908),(2034,1085494518890553540),(2035,1139543212245655728),(2036,1711436585663037499),(2040,1387137825308483604),(2041,7748194942240954539450896461873196),(2043,1148550411634647238),(2045,8302030215556687446044),(2046,1711436585126035507),(2048,2194621922925911223719463556997246591612496477750804234244),(2050,3991994022093203360272889059534160422334963716),(2053,1819512527802261548),(2056,1441220607818833937),(2062,549700692145365843807275499662),(2065,1819512527668027438),(2069,107598678058758090038738980),(2070,9445872513899338105005),(2075,860288145685758111),(2077,1387155418165714973),(2079,9371648620262064889941),(2082,115457101795695841719599151),(2086,13577375657532561621039),(2087,1139547610224033888),(2088,6247705149970195509013553187291140),(2090,9372026980363782176934),(2091,1116978477548609557),(2094,1013422629388877957),(2098,9150598491985956544632),(2100,9335137992517052792977),(2103,3023169),(2104,123709756727431),(2107,108203030288100962167349295),(2109,13577312604388730724400),(2112,1148557008704381135),(2113,132506520756388),(2118,2535563671855448907461402672087084),(2120,1153054011597365424),(2122,7637744768021773295752),(2123,38387453479833145385943057),(2124,9335169517714511872120),(2125,13577312605488510992431),(2126,14093884491596093440031),(2127,8818399452329718177942),(2128,419247152002633912475140212972383449022470),(2129,125907370049669),(2132,38387195256953955764576297),(2133,1040457420286337199),(2134,1441221702901375008),(2136,279807698323486957053413761044),(2138,1130507972356915350),(2139,115457101777678691008405551),(2140,262463237855265752722788368388),(2141,139104931807316),(2142,589388335463103144206827516689917627498502),(2143,13577871053491706396720),(2144,9445872513899338244253),(2145,122113314269304002955354144),(2147,1139536613564719249),(2148,123708817047688),(2149,855784546461073431),(2150,13909408043656387338281),(2157,111225861422538290866479152),(2160,10604380193),(2162,14093884496544902553647),(2164,8301967182756440096913),(2165,1139534415615606868),(2167,1139534412997656630),(2169,1139534415614607388),(2171,123708212650120),(2173,11807303344999421444116),(2175,16643981399),(2176,8523413689382341042342),(2179,1396180759362314271),(2185,15089733899766565249030),(2190,633902378027517747959585759394),(2194,14093884491596093415511),(2196,125909249695949),(2200,132505782591621),(2202,1139535514053419196),(2204,1080995317645107374),(2209,208915598762037),(2213,1400666217383387189),(2214,1085494519158989007),(2216,7748766872050815134043690043424806),(2217,1013428127551381666),(2220,1071983719068778662),(2221,8781690632659889864870),(2224,1153060607929049303),(2227,968374535534575763),(2228,122060220711091),(2230,12214526006),(2231,14362787894),(2233,38387748731338709361197088),(2236,9371657626911563743285),(2238,38388006967746290587762729),(2241,1139543212379906212),(2243,1148557009174143191),(2247,4685981958111477760031),(2251,140204712927451),(2256,37783101313557161385992224),(2259,1441184868859109393),(2260,120410952949910),(2261,11806479219254102499369),(2264,1144052860529279200),(2265,131406069620886),(2268,123709756727446),(2269,9187564039927511089359),(2270,1387137825576951828),(2272,572025875844210717),(2273,1153054009516753069),(2276,1445725305682976790),(2277,131402243891334),(2279,38388006981251042021474335),(2280,38388006981251040142417949),(2282,172884213875458018691234231915361341915180),(2283,4686036006804967432262),(2284,8707854109071897763973),(2286,8523395679379462021252),(2287,968375087236694163),(2290,4612194984564613259293),(2291,7933050311282644934790),(2296,963856087936049173),(2297,1787965338030366724),(2302,175930249420817),(2305,1085494519159070935),(2309,15301640279),(2311,11437512783995016241174),(2313,15436030054),(2314,139103657795686),(2315,130857387671767),(2318,1441221707330674705),(2319,125359158329542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752789 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236c31a82630e89 0x2ddc19542639262 0x3c0fc9169034a 0xfc40b48b8501f6) (w 0xdc477d82631dee 0x1a5c006859104ea 0x7e48b4832a84c7 0x70c0b48b8501f6)) (q (w 0x342c88ef707e2 0x1096105848486e3 0x3400c82a104b1 0x52c0fc841484b3) (w 0x105611183431ece 0x159c2b081d5001d 0x16443c58e95001a 0x7cc03c814a83ab))) (q (q (w 0x8b41a18f670392 0x342c8822305fa 0xb1c0328260801b 0xf4c27b832a80f3) (w 0x86c2b8890320e2 0x9fc8418ab71966 0x3a540ea84d903f6 0x110217ec5910f16)) (q (w 0x319c502838506ee 0xe6417f87ca870b 0x110677f8e2d1c7a 0x24ac131838306e1) (w 0x17747f4802f0882 0x174431a899d20ee 0x10544dd838513fa 0x16444e88a0112aa)))) (q (q (q (w 0x22dc40b88291412 0x2c4c4578a7f10ee 0x1bfc6338713115a 0x15c2131ca050c26) (w 0x30c23c8f45179e 0x16440e283b9018a 0x7b41c6437189b6 0x3d9c0a5801d0786)) (q (w 0xefc4dd87d90446 0x1fc1b8892b161e 0xb1c16a88e90776 0x6d4608901113d6) (w 0x20a413189090702 0x282438988b7115e 0x11d42c8825918ce 0x280400c8a050c26))) (q (q (w 0x96629289ff0dfe 0xeec53f8b1300ed 0x10844f588af115a 0x27f490f860f1f6a) (w 0x14fc0d3800d05fa 0x7540a481eb0702 0x11d42c884d90f16 0x9641508c671412)) (q (w 0x27fc37f89550032 0xf5c12b400d8a4a 0x343b840198692 0x1de2cd800e801b) (w 0x252427781e70811 0x36e4218874b18ea 0x966269800e83cf 0x1e0c04e810d001d))))) (q (q (q (q (w 0xb9c062410d9aa6 0x4a047c1c1011e 0x4a131c5910f0a 0x4e2c887852102) (w 0x34150c2bb03cd 0x9b2006c77108ea 0x9b613383e1213e 0xd343bf913910e5)) (q (w 0x52a136c26d06a2 0x1ec03a82fd9ece 0x9b636f826c86a3 0x68c85a80a10159) (w 0x2b609182cb173e 0x144436e8421080d 0x142467642cb8a1a 0x2b61f180ac86e3))) (q (q (w 0x1dfc1a982bf0465 0x70c056405f80be 0xcec07f82ca857f 0x1e141b38fb68597) (w 0x2afc372860086a7 0xd9e6f581230dbe 0xcaa1c0c5d316cd 0x182a1c2c0f5193a)) (q (w 0xf4c2df438d875a 0xc145a543ad8b22 0x31d436e805e860b 0xf0e2c8805f9922) (w 0x38a1ebc4210b05 0xafa071c20500f6 0x13a445242bf8b22 0x130c148441585fe)))) (q (q (q (w 0x110618181250aea 0x11e68c391b304c5 0xb641dd8fa31255 0xafa241cfd31aaa) (w 0x33dc0d7892b06ce 0x96c8d583950776 0x304448485910e22 0x26ec23a84831412)) (q (w 0x14940068a0505b2 0x55c3f888d4857f 0x368c3d49197076e 0x27fa1b3c5911ece) (w 0x74c37f848383ce 0x281415f88231616 0x26ec23a83671412 0xafe29282bb001a))) (q (q (w 0x1bfc1dd8cb103a5 0x31d421889ff0786 0xd9c5048a0505b2 0xc0c15d800d08ea) (w 0x14944dd82bf0012 0x20b422784128787 0x27f41df82ad133a 0x29fc44f844107f2)) (q (w 0xe641c4882910ee 0x22bc45a83830736 0x1bfc0e988cd116e 0xb6430f89d11402) (w 0x48c4958009140a 0x209444f878c855b 0xe0c8ad8cf70cca 0xd4194832b068a)))))) (q (q (q (q (q (w 0x27f4007905d1cea 0x8ac0d084311b72 0x241e182ad13fe 0x319c50482bf0606) (w 0x368c3d4801d06ce 0x3d9c0068a050576 0x14944dd84750b22 0x6443438230855b)) (q (w 0x105c7b18f410ba6 0x205c16584828323 0x1bbc38988b7115a 0x1494502861f0576) (w 0x164400682ad0e06 0x3404567423188ea 0x5f45ae82130e26 0x19941dd82c113fe))) (q (q (w 0x461c7e9801305b2 0x187c15d8a090f0a 0xab43818525140a 0x4e1188475001a) (w 0x20a40bec2d904d5 0x1c0c00981d3116e 0x14940068a05055a 0xa340d28c3c857f)) (q (w 0x70c0b48efb0a42 0x30447af890907e2 0xcbc15d871105b2 0x20a411884750b22) (w 0x1c0c00981d3116e 0x24ac0068a05055a 0x4e3b88525057e 0x43341cc800919ed)))) (q (q (q (w 0xfe2118c8b71052 0x1da156d1ab0012 0x1e0c6ab8d53013a 0x19e414a8abc80ef) (w 0xeba14ac4d90f16 0x16443c58d9501e2 0x16443c5801481e3 0x4343408b5c802b)) (q (w 0x193473e42bf98d6 0x11d407887708597 0x3dc41bd43af8026 0x1bfc0a481d50a7e) (w 0x4c26f852513fe 0xe548d388e90ee2 0x22dc4148a0908ea 0x341d78c670e26))) (q (q (w 0xdee29289ff0dfe 0x24241198c990d4d 0x99c32981d51b46 0xaec3888591045a) (w 0x282423a800d0026 0x14944ff86ff075e 0xdee3b8837b0606 0x3abc3328fc10ee1)) (q (w 0xdec495859907c6 0x319c38988ad1626 0x14944ff86ff075e 0xdee00984750f16) (w 0xa521d7c5911085 0xdec33c84d9223a 0x4c23a878b0576 0x108400b877a852b))))) (q (q (q (q (w 0x1c4c15b83690776 0x342c880f118ce 0x1dc438180130f16 0x149414a89bb08ea) (w 0x27fc1d78474802f 0x1dc40098525002e 0x3a9c4ef800e802f 0x10b428d86790f16)) (q (w 0x27fc4fe8ff71eb2 0x3400b86170c3a 0x81a006c5250026 0x9b41a64017a3b2) (w 0x7f413042078576 0x48c103426d80fa 0x94e129834c840f 0x282a064c0c9028d))) (q (q (w 0x376c0854147a07e 0x17aa14ac6290c4a 0x168c80e42b783fa 0x48c26580a71006) (w 0x1a62053c2bb0382 0x41bc067436985f2 0x3240c241bf837e 0x13602681168193)) (q (w 0x61641487af21f5 0x282a1bdce271a45 0x337c14643bf956a 0x36d21e1c2bb1b2e) (w 0x31422582e108fa 0xf0c04884d1011e 0x1fc4958ae10382 0xf1c0df88e90d36)))) (q (q (q (w 0xefc636802d1376 0x348c1bd803f140a 0x23e15d853f0a46 0xa3416e90c711d1) (w 0x28142b985a30ece 0x46c0a540c595c2 0x17ac37081fd0a1a 0x2b4420b865516ce)) (q (w 0x52c03e90a28237 0x46c6cb850b09de 0x24ac57080c515a2 0x282c1e38c6d0d36) (w 0x27f40168ab51376 0x299450281bd0c1a 0x23c170c2bb007e 0x23e2918d2306f6))) (q (q (w 0x11ec08386bd1ef9 0xdee072839305ee 0x23c48b854b140d 0x323c2cd83e6877f) (w 0xf9e15d8d531522 0x2ac278865b0769 0x2a446478ab30f02 0x12aa1dac2bb007e)) (q (w 0x10b61c98cf90d7e 0x10b4220c02d1375 0x31b448481b91ee2 0x389c1da81470a46) (w 0xefc01f808f0a7e 0xed61f383b4811f 0x38ea1dfc1071899 0x3a40cb43e79586))))))) (q (q (q (q (q (q (w 0x1c2425584a507ce 0x6f437a8395078e 0x23c6a28a5e832f 0xc941f18206889f) (w 0xac3184207807e 0x2d7c5f983bd05aa 0x1ebc71d83fb1c62 0x1bd41ca8829102e)) (q (w 0x1c341df402b85ee 0xe5422083bd85ee 0x15240de8a6508fb 0x18346f84483889e) (w 0xb7425d912913fa 0x382c20c88e90896 0x143428886e11b2e 0x1121e9c2bb07a6))) (q (q (w 0x20840ee8af901ba 0x23a416e8275199e 0xe5470580970832 0xa3204bc2f70dea) (w 0xa3206ecbbf1a36 0x13b4283877f08ae 0xeec04b80dd0dba 0x228c1e980ff1e76)) (q (w 0x28144e88a010056 0x12b40a5807d0e1a 0x377456982070d92 0x1bb40de853f1416) (w 0x1c7204bc5491256 0x31c3cb89bb064a 0x281424180970eb2 0x113c2d5854914ca)))) (q (q (q (w 0x25e047873d011e 0x25c06ecde11415 0x110204bc44f0a92 0x25c4e88a01032e) (w 0x1cf422785490a9a 0x3784055408f811e 0x81e2ce800e812f 0xf4e7468de11a7d)) (q (w 0x924334821501f9 0x4e454786a504aa 0x3f618b80df0b62 0x27445008097082e) (w 0x29fc57c861505b2 0x227c41187e71042 0x37845028cf7104a 0x60450583d313fa))) (q (q (w 0x6f41ca85410a92 0x52c20d80fc812f 0x227c04b8da31ece 0x209457c8a7f0fce) (w 0x33dc30a88211046 0x27f46f08a0505b2 0xef450589bb07a6 0x274450083950302)) (q (w 0x25e2a48541037a 0x2b428686dd08e5 0x1c6c44f82370246 0x281467b8615104a) (w 0x24ac2d2803f072a 0x1cec8d840fd9bc2 0x23444428b088273 0x248c7f98c450303))))) (q (q (q (q (w 0x1c1439086110ba2 0x192c04c801684ab 0x9544fe84172106 0x3c1dd83c1099e) (w 0x6f42b985a307ce 0x65c4dd81230e0a 0xd7200bca0113a2 0x4764474863305ae)) (q (w 0x52c6cb8e0b2262 0x5c56884ad0a22 0x26ec09191a90272 0x24ac07e8a0b032e) (w 0x299450089d1012e 0x1cec2d581bd0dda 0x15242a68541140e 0x5e15d853f011e))) (q (q (w 0x335c190834701ad 0x1d2400784ed1636 0x10c42e983811e82 0x227c7f88576812f) (w 0xb64410882515f2 0x116405c80968133 0x2a3a04bca370702 0x209404c889f0cd2)) (q (w 0x430405540998c2a 0xaec3968c8f0f02 0x2e62918a648157 0x79437c8ed51d05) (w 0x37741c189fd0366 0x323c55980ab0c66 0xaec5028a0b1522 0xa5c67088808157)))) (q (q (q (w 0x199c38282d912d2 0x431c34e800e81af 0x228a09cc2bb15c2 0x23a403780cf1f7e) (w 0x37c06b89fd0272 0x24ac09181bd01d2 0x4cc333918f1376 0xb644e88a010156)) (q (w 0x3dc40cbca050c2a 0x5c047853f1412 0x140a12ac0b91036 0x1c7c6778dd70842) (w 0x11bc10787552046 0x42c444083830c66 0xb64382853f166a 0x78c2388088868f))) (q (q (w 0x430c7ed80b70f6a 0x20a43f687b9030a 0x1bc25d80cf1146 0xd1c4fe813911d2) (w 0x26ec4958123037a 0xb6430a8133167a 0x28044e88a0518da 0x14fc0ac8a090156)) (q (w 0xe743de4089807e 0x12cc2d6837913ca 0x208404c8a9315f2 0x6e41fd8b35103e) (w 0xb642a785430726 0x27445028c6d1212 0xed40a387051402 0x14fc12a80891412)))))) (q (q (q (q (q (w 0x206c01f8017011e 0x2822044c5230172 0x206c044808f9c4e 0x84c5b74017802e) (w 0x5e29180168113 0x42ea055d2151441 0x2fa411340b9802e 0x51e3c98b10819f)) (q (w 0x9620f1ced313f5 0xe540674227828e 0x24e2067c5730dea 0x2fa4499425597d2) (w 0xe54067825509c2 0x1712067c5730dea 0x48c8d4825982ae 0x115449581c3068f))) (q (q (w 0x1404063843d1376 0x215c5054379872a 0xf4e0ab85c2877b 0xf9e3c481670b22) (w 0x28144fd83791416 0x2e406c81e314ca 0x145205cc0170a7e 0x78e1e38a791ea2)) (q (w 0x3b0c1bcc0170049 0xc2c05e8d86889f 0x3854119814b1ece 0x3c0488e0b031a) (w 0xaec26e80a70382 0x29e01f81232352 0x15a031d0a900c5 0x2002008c03f0022)))) (q (q (q (w 0x371c1fb40579242 0x6362c98346817b 0x3a6c47942bd857a 0xe540f28e8d0766) (w 0xaf60e182bc868f 0x1bec49980ed17d1 0x18f410a90bc8767 0x2fc404083cb11ae)) (q (w 0x185416c917d14ae 0x3b45f48255124e 0x2cfa040c3950df6 0x24d4040841702ae) (w 0x3c1d980ed17d2 0xfc2b9858f0b12 0xc5a040c3950df6 0x52c57c8a7f0836))) (q (q (w 0xfec7b38da31042 0x1c6c64b90e1046e 0x2041ca80ed1d36 0x2a4c0b74081857a) (w 0x95640f863d0d96 0xd1c498843d1469 0x33e1ca80ed019e 0x33c5178e8d1481)) (q (w 0xaf401f85010102 0x3ef436590048103 0x2be44a58ff10632 0x1b440f88211626) (w 0x6bc30a82d907f6 0x24fc52e89f514aa 0xe5442b80ed0df6 0x215c52340cf857a))))) (q (q (q (q (w 0x14fc7698081019e 0x3642a98545007e 0xde405c8017089e 0xf1c1e689248103) (w 0x1c841d98705017a 0x452c88340cf872a 0x291c49f89cf0e1a 0x17342b981a7019e)) (q (w 0x134c0a485c318ae 0x51c38e800f064a 0xe5401f8aa30f26 0xf1c02b8a74819f) (w 0x4541ca8a491392 0x2e240fe8ed680af 0x13b418680e10db6 0x3bdc0ab88e50296))) (q (q (w 0x15c06380ed1d36 0x33c37d85010e0a 0x164c2e284ad02fe 0x11a02bc1c3031a) (w 0x15c52089c301da 0x33c01f81c3031a 0x2be458b835480af 0xda440f88211526)) (q (w 0x6bc1e681870396 0x1bec4f48c511272 0x10f4492430d872a 0xc34063871b064a) (w 0x18d412a430d872a 0x61c0e587d506d2 0x24cc07681af079a 0x15c18689e11482)))) (q (q (q (w 0xe5437d803f0e42 0x136c47c4057819e 0x29d457c882104ea 0x29740c685c5139e) (w 0xe5469b85930386 0xb44e74255819e 0x3b40d7847b061b 0x15c12a83e7127e)) (q (w 0x2041ca86fb019e 0x3642a2855306f2 0x5c29f80b9089e 0x1154549909c80af) (w 0x33dc1e9881f0ae6 0x282c280808f140a 0xe4c4ad878f076a 0x26ea040c909036a))) (q (q (w 0x389c1928c6d085a 0x391c0da8f710102 0x282c53289fb1212 0x20601f80d9076a) (w 0x2c4c22a8fc11255 0x31b421e89bb0776 0x12ac593881f0e0a 0x185416c8cf71416)) (q (w 0x14047698a0507ce 0x6d437a8395007e 0x5248e08a0a811f 0x3c19284d31376) (w 0x2a8c3c981470e3a 0x282c8e084408173 0x3dc404780b907ce 0x20453289fb1212)))))))) (q (q (q (q (q (q (q (w 0x9476180d88103 0x3f040d38e1e811f 0x23ec1dd818d0b26 0x185421e917d0cce) (w 0x18c4828ed3122a 0x24441ca853f0e0a 0x18e2ab8913007e 0xf9c2e191bb044d)) (q (w 0x246a05cc7890b22 0x2e4047855700c6 0x2412031c53f004a 0x3b4c48a80c7005a) (w 0x23c2ab89111236 0x20401280b900c6 0x15c01f80170a7e 0x40ec1e38f46804b))) (q (q (w 0x18e0128a0680af 0x2b240f28417146d 0x23d40b682d7090e 0x134c42e83830746) (w 0x25941e68afd0c9e 0x45840cc893b02e6 0x2063c880ed0a76 0x193c1d583d92121)) (q (w 0x45840cc896515fa 0x204047c2bb0f22 0x70c57082588103 0x33ec84e40b98b26) (w 0x2f32067c2d90c2a 0x25c6838f6919f6 0x290c2188c3908b2 0x227c28289cb019e)))) (q (q (q (w 0x209453c8a9315f2 0xf347d2881f1042 0x5644f680b91276 0xb6439d875901da) (w 0x28a4031808114b2 0x25e012853f002e 0x42ac0fe8c730355 0x174c21d90550296)) (q (w 0x71c75e40cf844a 0xb1c16e8cd911ea 0x162421b876702ae 0x11bc35041478ae6) (w 0x161444f855d08ca 0x3e943b388250a5a 0x51c74d88f505ba 0x27b45268a290a7e))) (q (q (w 0x44d20a4c3cd02b2 0x35c421b822116e2 0x36e490b860906c2 0x19943338a430862) (w 0x2e449d81730292 0x18c0408a590e76 0x9429f80171452 0x2f4204bc2bb012e)) (q (w 0x5b60e1814989b2 0x9400b8a290a7e 0x311490b8a42831b 0x32bc18a8665050a) (w 0x20843658a9315f2 0xda43ea8573103e 0x123c1e681870396 0x27b40c6893b02e6))))) (q (q (q (q (w 0xe543ac80ed0df6 0x297c03185530a8a 0x8ea0c6c025012e 0x1e5400b8a290386) (w 0x1d640128097031a 0x1b2c5498cae8357 0xda43ea881f0546 0x5cc1e681870396)) (q (w 0x63452c81ab1276 0x25c52f83950a8a 0x18c07686fb13da 0x4c467b4097804a) (w 0x1fa4410833b0492 0x20044038af914f2 0x1c341098b87072a 0xc2430a89cb14be))) (q (q (w 0x70c2c88a43015a 0x10fa056ca5905b2 0x298429f83f10386 0x5c0128a29012e) (w 0x2c403781da8263 0x18cc74d8f6711ea 0x208c4e582890f86 0xe5467b847b1042)) (q (w 0x3b437d83b714be 0xeda058ca590b22 0x28a404b8a6103aa 0x636012853f002e) (w 0x18cc0d5c41b056d 0x52c06d80e1146e 0x368c5218f6711ea 0x11ec4e581e71d36)))) (q (q (q (w 0x2c40c68a5f072a 0x24ec0b981d514b2 0x25c53085910262 0x14fc03186fb01da) (w 0x27b452680171452 0x45ca031c2bb004a 0x25e1e68be90d7a 0x16442c98a611276)) (q (w 0x39402c83930ae6 0x155c50340b1922e 0x94031891701b7 0x45840cc800e81c3) (w 0x297a098c7911552 0x245c098818d81b6 0x5c51480630162 0x290a098c53f004a))) (q (q (w 0x14ac6dc85550132 0x1714258843f140e 0x28a405880e513da 0x33dc5b0853f002e) (w 0xe4c0988a5900b2 0x1cec0128063122e 0x4cc05989ca8133 0x108452187050c2a)) (q (w 0x4f407f851119e2 0x208c3e1881f00de 0x71404c40b399ee 0x296412d80b311ea) (w 0x5c51480b10262 0x245c1c9805901ca 0x42da04cc02500c6 0x3dfc4a587bd0d96)))))) (q (q (q (q (q (w 0x14b42c28a070aaa 0x26449d83cd012e 0x207c54989ed149a 0x33dc4108af9073a) (w 0xe4c0988a5900b2 0x94031891701ca 0x2640708a5e8133 0xedc0c64099804a)) (q (w 0x245c04c80b394c2 0x14fc00b8a2900c6 0x28da04cc0250262 0x1f417980450076) (w 0x2bb46cb8a430832 0x2be418a81dd0862 0x9d440f88211626 0x1b8421f81c511ea))) (q (q (w 0x144428691b90842 0x12ac4e581231ece 0xe4c50380f90df6 0x2c448b80e500b2) (w 0x33c51b403b8576 0x310c3de8a431fc2 0x252c36586d1208a 0x3d9c50385550faa)) (q (w 0x14b42c28a9315f2 0x25c40f88211396 0x24ec1e681cb06f6 0xe4c4f68a4d0076) (w 0x2c448b80e500b2 0x14fc00b8a2900c6 0x4c452c87590132 0x14fc09880b3004a)))) (q (q (q (w 0x18c48b80171452 0x199c18e4017804a 0xe7c0ef40258e0a 0x26644f90be80c7) (w 0x2b92059c66f23a9 0x17ac2f386330b9e 0x23542258421006a 0x108459240cf8836)) (q (w 0x1a8c61a85cf1132 0x33c258815711fa 0x46e421f40e18836 0x1c3483b8aa08263) (w 0x1bd45988eec8267 0x4de03e8136831b 0x76e1ca86f51b9d 0x3bb20efc81b1451))) (q (q (w 0x79e1d080e51bce 0x89e54e91b912c9 0x95654e91b9001d 0x9b42f5828f0cc1) (w 0x9b615d827684b3 0x2c0a13bc2bb16ed 0xaec5ae42858576 0xade15d8cba8513)) (q (w 0x2f1a179c2bb0811 0xaec6cb43098576 0xc7615d8dc0862f 0x3082192c2bb185d) (w 0xaec81b43478576 0xe7615d8d2c86f3 0x454a1cfc2bb15b9 0xaec8ee43ab8576))))) (q (q (q (q (w 0xed615d89028767 0x3ea1e9c2bb07b9 0xaec15740fb8576 0xf7615d8404855f) (w 0x2ada116c2bb0459 0xaec3f843e78576 0x18615d8060880b 0x3aca204c2bb15d9)) (q (w 0xaec04e44198576 0xd0615d8340813b 0x620b1c2bb02c5 0xaec1ec40198576) (w 0x63e15d818e87b3 0x15204ac2bb0129 0xaec08640558576 0x98e15d8262821b))) (q (q (w 0x11e21d6c2bb0759 0xaec1b3442d8576 0x1de15d807686cf 0x6b215dc2bb057d) (w 0x41c0f341ad80de 0x9846bc8f2283cf 0xcea130c14b00fa 0x41c126870d1576)) (q (w 0x1946e68a42849b 0x79e0d481e7049a 0x1641e387d5140d 0x93617b89170726) (w 0x26a0b1c50102c5 0x11422585eb09b6 0x11603e841b03fa 0x2c45b386e118d1)))) (q (q (q (w 0x26e0ef8c3b04aa 0x298415fc2a102e1 0x10fe0ef89cb049a 0x77c07c80450135) (w 0x13fc20787bc8137 0x2be442790451fc2 0x1b2c36886d71526 0x207c410857f0b0a)) (q (w 0x72c04b83690faa 0x25e07686fb079a 0xec0918a9d2131 0x293400b80971276) (w 0x1640ef8a0713da 0x28dc52c89170726 0x95a01dc43f0136 0xb9c0fa807f0692))) (q (q (w 0x34d40e48a9d0296 0x35546d18f67050a 0x3f4c15081eb1f6e 0xec53085910f0a) (w 0x2b1a01dc1df087e 0x26c16389cb078e 0x281c07686fb1fce 0x3c45308059122e)) (q (w 0x335204dc1df0076 0x1e448b081cf062e 0x7d6202921e839f 0xbb40e485931d2e) (w 0x13641d1809b039e 0xee0ef803b0f22 0xdb4014846d010d 0x1eb41fb815f02c2))))))) (q (q (q (q (q (q (w 0x2f8c16e82cf1042 0x32b44e980ef17c2 0xe4c37d8a4d14b2 0x420c1ee402994be) (w 0x76c59989cb03ba 0x3b437d80170e42 0x21e0ef84d9140e 0x24ec5f9870d0991)) (q (w 0x9fc11683e71396 0x290c0438a610f16 0xe4c07c9203008a 0xec01484d914be) (w 0x281c076891700b2 0x3c8a022c01703be 0x10340918d8704a6 0x272c1dd893b05ea))) (q (q (w 0x2d148e781b701de 0xe4c37d872103b6 0x16401d802914be 0x77c50380ed122e) (w 0xba41304087802e 0x24ec74982b7095a 0x1c344008a79220e 0x297c4e5835f17e6)) (q (w 0xebc521878b0b22 0x2984244921f0866 0xa426c8045010e 0x3b448b80590076) (w 0x26e0ef8017140e 0x98412a8345026d 0x3d9c17491c30296 0x487c219809b045a)))) (q (q (q (w 0x29842c8878b0912 0xa426c8045010e 0x5c48b80590076 0xee0ef8a0701da) (w 0x4f47d281dd00f1 0x2be43e3881f178a 0x41c407881514f2 0xd7c17b8709220e)) (q (w 0x262022c0ed1396 0x112c2f588250962 0x1f420d81fd07f2 0x3d9c47a814b05ba) (w 0x199c0a38e9b1b46 0xeac4538f631486 0x24ec1e68173008a 0x29845038a590172))) (q (q (w 0x77c01d8569076e 0x1160228a0680f3 0x18343518ce71349 0x10c44d540878cce) (w 0x227c0438a430133 0xfe440f88251626 0x3d9c47a814b05ba 0x1822043ce9b1b46)) (q (w 0x199c5218431044a 0x11404381470cca 0x5cc1e68079146e 0xedc53080b91276) (w 0x296401d81df0ad2 0x1e542c88376808b 0x9d447a81c70476 0x297c1ca87ab1042))))) (q (q (q (q (w 0x3b400b8a59008a 0x11601d81df140e 0xec0ef8569011d 0x5b449d4079808a) (w 0x20a41d581cb20ca 0x328c0c688c91396 0x1e452f83950e42 0xec02281d514c2)) (q (w 0x281c07686fb002e 0x8a4521403b83be 0x459c23684590886 0x9c27f86cb0daa) (w 0x3dfc4a58315027e 0x213c0af81610d86 0x208458987cf15f2 0x93467b89cb103e))) (q (q (w 0xec37d8a4d0eb2 0x16452c839301f2 0x5c50380ed122e 0x29841b382be804f) (w 0x245c02c8029004e 0x5c0ef8a0701da 0x9c5b08a36804f 0x9e48b803b14b2)) (q (w 0x15c34a83ab1395 0x480c4ee8a430572 0x245c01d8a071fce 0x9c0788a6109b2) (w 0x164c6fb402983be 0x24ec10580ff0862 0x441c5b78ee71486 0x77c50390a90e12)))) (q (q (q (w 0x2c474b40458076 0x1144e583ab2132 0x28dc7ef880114f2 0x3b40788a610052) (w 0x245c01d81df140e 0xbd43e84029804e 0x6dc4e583bb1276 0x1c848e08b45239e)) (q (w 0x96c50386fb002e 0x245c1c980590076 0x1d1a022c02914be 0x12b419d814b01fe) (w 0x200449d8a7915a6 0x3b45f9870d03ce 0x136448b803b140e 0x1e2c422859114be))) (q (q (w 0x290c0228a610052 0x15e01381df2406 0xb2c0a5841b051d 0x272c1168da31ece) (w 0x29843c5859100ae 0x15e0ef8027008a 0x19403cc2eb017d 0x48c09e81c9015e)) (q (w 0x8cc0418b1901fe 0x8b46d1816104ce 0x20244e587c70f5a 0x28dc5218fdf0042) (w 0x7ac42280571086 0x11453085910f16 0xe4c01384d90052 0x3b400b891700b2)))))) (q (q (q (q (q (w 0xec12d81df140e 0x83c09584fe8043 0x1854122831114a2 0xeac4538f631486) (w 0x227c2828ff11396 0x2c4c5498af9109e 0x207c410882514f2 0x5cc1e68fa506d2)) (q (w 0x58c53080b91276 0x1bec00b873b0ad2 0x840ef8a0701da 0x175c01d8a5905b2) (w 0x2b40d09064804f 0x164c47a87951d36 0x69c0b981bb0476 0x5c52f83951a7a))) (q (q (w 0xec0ef8a0701da 0x3ca2014ca590042 0x1b2c3688069208a 0x14147b48b7f0496) (w 0x29e45498af90fce 0xe4440f88211046 0xf3418f80971f4a 0x2e44b4893b02e6)) (q (w 0x28dc6838a6103ca 0xa42b48027076e 0x293400b8a5905b2 0x77c50380ed13da) (w 0x202013c0210076 0x7545308a070ad2 0xa60ef8021004e 0x164c78a8123044d)))) (q (q (q (w 0x272c41481cb1276 0x1c84651818d1192 0x29840148a5f072a 0x8401384d903aa) (w 0x77c50386fb01da 0x2abc8d54021802e 0x9e1ca83cd1946 0x10b4160818b02f1)) (q (w 0x1cb41a98fd3230e 0xee42b80368053 0x1bd452380271265 0x15e22383f8808b) (w 0x384a040c3931335 0x21e0108083807e 0x10e448480ff0271 0x20a440b88e90102))) (q (q (w 0x310c19e88d705ba 0xf1c333870d05ee 0x23a403f83c28103 0xb8406281bf0236) (w 0x1afc4db890915c2 0xf1c33381bd0102 0x24aa040c5230042 0x23e33385230d36)) (q (w 0xf0c0e082c719a1 0x23a45708fb300fe 0x78c0df8909103e 0x27f437c860d136e) (w 0x20429183c70cce 0xdc0438e03011e 0x2e92040c0212362 0x2040108087805a))))) (q (q (q (q (w 0x31c5ba82aa8103 0x1fc87b408f878e 0x13fc47c840d012f 0x214c41086cf04ea) (w 0x3b44048af9031a 0x1bd40478a0b14ea 0xb4472409b872a 0x1b5c27f840d012e)) (q (w 0x20a413a80ed0632 0x230c42888c90f5e 0x3641ca86f51946 0xc342208ec30b56) (w 0x16ac76180d90136 0x8401f80170102 0x272204dc7310103 0x1c84628818d005a))) (q (q (w 0x3b0c06c8a05072a 0x20452e809b0b56 0x27f2040c021002e 0x1ea431986350356) (w 0x232456984ad1d1e 0x11f4015892b1bba 0x1cf429189ff1402 0x2ad43ac803f037a)) (q (w 0x215c038832f022a 0xae0108081002e 0x215c03885230881 0x1cc401080810056) (w 0xae010808110ae 0x38464b84db16f5 0xe2038c6150836 0x3f02040ce471d1a)))) (q (q (q (w 0x1c145898a931eca 0x12dc323409b8cce 0x226487d8a8f0d3e 0xf2c04d881f1002) (w 0xb6419e83bb0782 0x2b633387050c2a 0x20a443788d90c4d 0x1d6c584888b1112)) (q (w 0x1c9c02b83bb0163 0x24ac09180ad0d9a 0x199c382861513a2 0x158a056c2d9231e) (w 0x48c7b881971536 0x6f4291892b015a 0x2b616c918f0e76 0x1c1436687270161))) (q (q (w 0x185402b83bb0cce 0x2b404140b185b2 0x42c2eb87150f2e 0xce425f85ab0a02) (w 0xeec0c0875e815b 0x375c09187670162 0x83c3fb89d11256 0x29c414b88810c6e)) (q (w 0x79437c85d112d2 0x18540de852313fa 0xb648c786670e0a 0x140408580ad0106) (w 0x5c69f8339097e 0x20e70180210056 0x2b638a878f006d 0x114488857d0579))))))))) (q (q (q (q (q (q (q (q (w 0x3bec1ee4045807e 0x1c42b984b111f6 0x199c52b8a8f0136 0x69c02286150e0a) (w 0x28cc67b8c110776 0x23144148a93113e 0xeac65188c9117a 0x1bd41ca8721004e)) (q (w 0x8dc05680d90f2e 0x11616c871b0e2a 0x8dc4df80811381 0x206827802080e3) (w 0x226c1788e37151d 0x199c38286151106 0x275c29440ad8ba2 0x21dc22e83fd01ae))) (q (q (w 0x20d442d80ad15f2 0xa5c440820f0f76 0x79437c85d112d2 0x185438286670102) (w 0xce4085803f0156 0x20c02282d90a02 0x20600b80210056 0x22f4056c3bb0135)) (q (w 0x328c8be89310c2a 0xe543908027145e 0x20406c86f51d1a 0xfc00b804500e2) (w 0x20c010802b0672 0x11627782f2804f 0xd0426d83510895 0x2ac449c88f30b26)))) (q (q (q (w 0xe543d588210396 0x1c65138ec301b2 0x3641ca87211665 0x1c451a81e51d86) (w 0x272450286fb18a2 0xce400b8027144e 0x9e04180210056 0x246c49f857d0771)) (q (w 0x6ec0da81af11f2 0xeac53183951a7a 0x282c0768a5d1d86 0x20c0138a2d139e) (w 0xac01080170672 0x1b341148724804f 0x21bc3a183db0d8e 0x209c07e8b1314fe))) (q (q (w 0x27447b8881f1042 0x468469e8cf713fe 0x1cf437a83950a46 0xfc38a87811a7e) (w 0xac013803b037a 0x1cf2013c021002e 0x76c505402b9c4e 0x389c39e81bd0a46)) (q (w 0x1cf429191788077 0x16ac01d808680e3 0x20e76980368103 0x1b5420e40818102) (w 0xc644a6823f0482 0xb440538f711666 0x2c4c55883fb11d2 0xf2c41487c90f5e))))) (q (q (q (q (w 0x2d1438288c9117a 0x282c4e88ca30e42 0xac37a8523072a 0xfc70981bd0102) (w 0xec5d285010216 0x20c71380710b56 0x37840108027002e 0x68a00bc021004e)) (q (w 0x140a010c3450142 0x9e39084230b02 0xae5038017188d 0x1c84651855b0e81) (w 0x3e6433990968077 0x1ac3cf87a30fe6 0x2063258d0280e3 0x962038c06700e1))) (q (q (w 0x20e20d81fd2192 0x21e28e80171c45 0x290452e83e51391 0x21e04380368143) (w 0x2c4c5498e0702a1 0x2e6440f863d0c76 0xf0439082d919ee 0x3d72053d17d0796)) (q (w 0x3b0c01540b19692 0xac04385ab01b2 0x35e28c89fe818b 0x47c44de80471439) (w 0x21c0158857002e 0x31c5ff4047818a 0xfc06b885722da 0x314043802b008e)))) (q (q (q (w 0x215c8e08a5c808f 0x31404380471392 0xb401540478056 0x6d44e94047808e) (w 0x3eb2077c01713f2 0x3d4c2fd85f71dd2 0x18c8a186d505f6 0x2c4c57c8a7f154a)) (q (w 0x207c41085470ab2 0x6d4608806d1a7a 0x1c2c16c83a101ca 0xfc06b40638c2a) (w 0x1b442b806280db 0x11c06282d901de 0x5c158802b010e 0x11c054890a808f))) (q (q (w 0x1ddc50d4047802e 0x2a628e803680c7 0x52a077c4c5001d 0x2a4c89240f9823e) (w 0xd7440f84231f2a 0xb640dd8275014e 0x45f41e083cb0c2a 0x106c43e40a7872a)) (q (w 0x105c3d784fc81fb 0x47e42b8a1c8237 0x4ae043802b002e 0x4ac063802d1379) (w 0xac01f80171422 0x31c220412b818a 0x14641de803f13fe 0x314043802b0256)))))) (q (q (q (q (q (w 0x12c42738274818f 0x4ae74d85c511d6 0x3c46b811b119d 0x4ac2b9858d14ae) (w 0x18547468a0f1776 0x10f449681c30cce 0x43a4475411b872a 0x144c06781bb02ee)) (q (w 0x46c29f857d0b7a 0x3b41dd892d0e2a 0x199c3178705087a 0x27e450789bd0c2a) (w 0xe5402380171422 0x21c0638e8d05b2 0xac01f80c5011e 0x46c036802a8237))) (q (q (w 0x3c3198d0280db 0x3a6c2b9858d17e2 0x4ae26d81c31776 0x15f4874811901f1) (w 0x23a426d80cf0256 0x27f44dd892b014e 0x23c7468a0113a2 0x18543838cb7007e)) (q (w 0xb6431783bb0cce 0x46c0368519072a 0xac06280c7008e 0x14641de4047810e) (w 0xac00b8047023e 0x11e00b82b1010e 0xac00b8ed306e9 0x1b6c7724017808e)))) (q (q (q (w 0x1e4c054406d9ca6 0x5c01580470e2a 0x1bbc0968318802f 0x9f4143402b802e) (w 0x24ac43888e8808f 0x13c2fc40879212 0x87c1a5404f8bee 0x1b54872804e811f)) (q (w 0x29e33386ff0da2 0x3a062c00d139d 0x3453140c78b12 0x3e60068a2c819f) (w 0xaa043c0871411 0xf1c21c804b2172 0x3a400b82f7054e 0x10ec0a5402b81be))) (q (q (w 0x5c37785368097 0x1bbc13d8f1081bf 0x94208cc391002e 0x460c3248e630326) (w 0x46e3c8914d0ba6 0xc62055c0ab1489 0x5c37782f90716 0x4ae0a98862823f)) (q (w 0x28ea043c08713f5 0x48c288412d801a 0x26ec49584310273 0xdc292877108aa) (w 0x136c6e641478a4e 0x3452e415180fe 0x58e00688b082a7 0x378a0b6cea1002d))))) (q (q (q (q (w 0x2dbc649820b0ae6 0x2a4c45b8817078e 0x2a0445d4179915a 0x3c069837b0706) (w 0x2b2c4dd892b0062 0x30e46c881bb1866 0x12bc47484ef186e 0xd840ab8dcd00fe)) (q (w 0xdc4ff84311b72 0x1bbc37e85270a4a 0x5c00688b1002e 0x34e29380168063) (w 0xc60188771002d 0x5a0c0c00d1439 0xde46c3418da426 0x5e62188178832f))) (q (q (w 0x187c4fe811b1409 0x1c4c29380370c3a 0x1c0c37781790a4a 0x22c4018818d002e) (w 0x3ba08dc017001a 0xb6450240ef89a2 0x43cc0e38fa520d2 0x24244fd88e9010e)) (q (w 0x5e61e68ecb1eaa 0x25244fe838107b9 0x208c58587130c3a 0x51c4dd815702f2) (w 0xdc90984311b72 0x1bbc37e85270a4a 0x46c2808031002e 0x2b3400b800d1162)))) (q (q (q (w 0xc600b8771002e 0x25c208dc51f0215 0x149400b418d801a 0x83c1e591508347) (w 0x6ae30b86ff0ce6 0x1d74038804d0279 0x3e6416f804f0f4a 0x1b5417d80a7053e)) (q (w 0x47c4f983f70da2 0x1aac58a8663094e 0x20a40728393036a 0x2c4c45b87af0f92) (w 0x1c4c4568a93052a 0x13600b86ff0dde 0x22343b286cd1405 0x47e1e382951bb6))) (q (q (w 0x6de50287910ea5 0x199c01b8e5121e6 0xa9c07f8383023e 0x3b9c08c802b1df2) (w 0x20a445a82f7078e 0x2c4c45b87af102e 0x22b45498501052a 0x5c37f86ef0e26)) (q (w 0x3ce433884288057 0x39440db4119809e 0x3fc08b83cd048a 0xc640118383027a) (w 0x22dc3d787c90636 0x1bbc38988ad1526 0xc28080170dfe 0x20cc08c40038002))))))) (q (q (q (q (q (q (w 0x45e3dd87df0fee 0x6bc043c1bb010d 0x3d2c08b86d50006 0x1e948798b130002) (w 0x22dc3d780df0fee 0x22b45498501052a 0x5c37f86ef0e26 0x1e4455387568007)) (q (w 0x29c18a8a050706 0x1f64001905103de 0x140414a8b130f3a 0x1ebc06f88ad1526) (w 0x1bfc3778713116e 0x21a001d0f3002e 0xc8de81851f42 0x1c4c45b87af006e))) (q (q (w 0xac00b86ff0dde 0x4c2001c501009a 0x2232043c1230386 0x31b484e85850722) (w 0x72c1c18ae9140a 0x27f4043892b079a 0x303487989bb1212 0x22dc41485ed0006)) (q (w 0x22b454982951626 0x5c37f86ef0e26 0xe280804d0056 0x1184209864503fd) (w 0x1e448b08199001e 0x401b90f3140a 0x45c41888910cce 0x3f843fb87f9009e)))) (q (q (q (w 0x2c4c45b87af01be 0x22b45498501052a 0x5c37f86ef0e26 0x34342ee40018ba2) (w 0x408c18988312056 0x29e2e880170dde 0x3dc44dd80871255 0x29c0e589fb21e6)) (q (w 0x20a4001800101d2 0xa544578877116e 0x1bbc38988ad1526 0x13401580170dfe) (w 0x601880d30a02 0x38bc2c3882f10c9 0x1b3439385f70926 0xf2c3b087651f42))) (q (q (w 0x2a4c5898673053e 0x1bfc3778713115a 0x14940004003802e 0xc406985010006) (w 0x147c4fc4001802e 0x5c0008525002e 0xeac0cf89dc8003 0x27f44dd84d9039e)) (q (w 0x6d42558037140a 0x34c2f686ef0726 0x4309860f0eb2 0xae0728031002e) (w 0x27f40e782e30739 0x28143c8802b1212 0x184c30780d313f6 0x149401880170002))))) (q (q (q (q (w 0x147c4054001802e 0x600b80010057 0x428436a80690839 0x3941c981b50cc6) (w 0x2c4c45b87af0f92 0x1bbc30b8713115a 0x2422026c0170dfe 0x43cc0bc892b0172)) (q (w 0x46c0268829006e 0x6ac45b88170112 0x1c4c4568b131526 0x1bfc0b686ef0c2e) (w 0xac00b8525002e 0x34c0b68001002e 0x3450540018062 0x429280170057))) (q (q (w 0x5c2928a09002e 0x52c03a80a28003 0x25241d940319a52 0x10c422a892b010f) (w 0x18fc6b440899b72 0x147c00b40a388d2 0x15fc2c2803a814f 0x208431180bd14fe)) (q (w 0x6bc0e58187079a 0x39407683950dde 0x37e39080170dfa 0x3a60918efb04a9) (w 0x115449589bb0386 0x45e01e890913f2 0x274406f80e5002e 0x406980a701da)))) (q (q (q (w 0xdc07680170056 0x274401d40ed81a6 0x15fc2c2852514fe 0x61c5f488210c46) (w 0xe5400b86ef0396 0x68c00b81170077 0x2c742ec816e8233 0x2a4c57c8a7f062a)) (q (w 0x208423783690afe 0x2fa425391cf103e 0x1bbc0e58187079a 0x1c8400b86fd072a) (w 0x1334704411b836a 0x48c257814b04aa 0x11544958f6715a2 0x6d425589bb13f2))) (q (q (w 0x46c00b83950dde 0x68c4e880d30232 0xdc00080ed014e 0x58c00b40d381a6) (w 0x132069c0d301db 0x51c4ff86170006 0x42c2d5801713a2 0x12ac0d189d10236)) (q (w 0x5c37780e5036a 0x37c01d4003872a 0xc0d189d1022e 0x406985ab002e) (w 0x3b4053801708ea 0xe07780308003 0xddc1ef858f018d 0x48c12a401780fe)))))) (q (q (q (q (q (w 0x36e421880868063 0xf34765403b8b26 0xeac15c8694809b 0x11642778402810f) (w 0x87c1f540a78526 0x13bc8ef814f069a 0x418240c78616 0x292c07f851481a7)) (q (w 0x37e33383c7115a 0x221479e8dcb0bed 0x1b0446b88d1102e 0x3b6000836281cb) (w 0x40fd879100d9 0x41d48dd080db 0xe6c0dc83e481df 0x46e33384e28233))) (q (q (w 0x46208fcf7b1c79 0x5dc49641198aa2 0x2c9c1dd83cd158a 0x2401f8a11143a) (w 0x2d044d741318002 0x51e1e386170426 0x46a0a7c4090891 0x38e4240411b8c2a)) (q (w 0x290c0d081910862 0x84c30a846a82db 0x17e20b7c6670236 0x1b5401185fb1076) (w 0x2c4c3f383350e1e 0x208c089810f14f2 0x3b7c0818dad103e 0x1c3416c81b3078a)))) (q (q (q (w 0x52a011c6150426 0x1b841bf410f8522 0x297c15d8a188227 0x5de0008a070a32) (w 0x463280450dcd 0x2b440b58206808b 0x44598c650296 0xf4c20c83ee82d7)) (q (w 0x5e600088b31942 0x2ef20c2cf1d0e29 0x52c102833f0b3a 0x1b6c3708aff1a42) (w 0x14fc3768bc302d6 0x148c0c241878002 0x130c08741859036 0xe0c37186e115fe))) (q (q (w 0x61c5e183e502d6 0x29f44fc89091256 0x6f439d851d0232 0x1c4453280ed0426) (w 0x12fc29180dd0002 0x37669f81851036 0xb6408d86d10f61 0x2546d7410f8426)) (q (w 0x2cb462489090cca 0x1b842e786330a1a 0x81420d8c650bd6 0x2b4c2568a090296) (w 0x43c5058ddd0f02 0x84c30a80231256 0x6f43888a650e1a 0x87416c87150a02))))) (q (q (q (q (w 0x38a011c0010e36 0x148c01140958002 0x206c08a80dd10aa 0x146403140238a46) (w 0x1d403d814a81bb 0x38e256814a80eb 0xca2011c023097d 0x4290410f8002)) (q (w 0x61600083268233 0xcb20c3c0010655 0x418341918002 0x67e00081ec8333) (w 0xe9a0d1c0010605 0x410041ab8002 0x6de00082048367 0xc3a0dcc0010761))) (q (q (w 0x456241bd8002 0x7060008b64837f 0x9da0edc0011601 0x45c941e38002) (w 0x79e0008ada83cb 0xa220f6c001174d 0x45db41ef8002 0x7fe0008bc283fb)) (q (w 0xc22100c0010601 0x41d242058002 0x89e0008960840f 0x1752114c00112a5) (w 0x460142378002 0x9060008c0e847f 0xd1a126c0010645 0x457842518002)))) (q (q (q (w 0x95e0008aea84a7 0x318a12cc00118bd 0x4632425b8002 0x9de0008c8284eb) (w 0x1c5a13dc001073d 0x4298427d8002 0xa1e00087ee84ff 0x32f2115c0010455)) (q (w 0x429a42898002 0xa4600086c4851f 0xd5a079c00101e5 0x45c242938002) (w 0x3d600080f4852b 0x53210dc0010435 0x4152414d8002 0x1860008060852f))) (q (q (w 0x8720b4c00102d1 0x40fd421d8002 0x6e000801a83f7 0x220fcc00103f1) (w 0x41a140098002 0x7ce00081f2853f 0x18aa04ec0010139 0x406042a58002)) (q (w 0x29600080a48183 0x2ea02ec00100b9 0x40c740bb8002 0x88e0008222831f) (w 0xaea03bc00100ed 0x408642a78002 0xaae000838c821b 0x60a000c0010709)))))))) (q (q (q (q (q (w 0x20f43e6809f0192 0x6c413287f7211a 0x154c1cc838912ea 0x5ac10d409f8a8a) (w 0xda064c6e30332 0x19f4136416b8046 0x23820c1c2910512 0x2df455683890732)) (q (w 0x2b7c7c441998cea 0xfd20d8c3c70396 0x235c4148817025e 0x114413281b119e6) (w 0x1c3433986710ff6 0x154c2a283c70426 0x43ac26380ba825f 0x2ee504879100da))) (q (q (w 0x7440c984c700c1 0x1860fd879100da 0x18452f85250175 0xf2036c16b1da6) (w 0xdcc04f403d8a4a 0x6ec8fe83f706aa 0x864889409f8aa6 0x34143cd883d027a)) (q (w 0x208c53c8a890f86 0x41c602809f103e 0x13e42e281c31276 0xf1c386853f0aa6) (w 0x2ee0dd8159149a 0x3d40798cfd029d 0xf641c18ccc829f 0x6ec0a7814d030e)))) (q (q (q (w 0x420c00b80c911ea 0x1bcc39081fb09b2 0xf41e38ed3140e 0x5e0b5806d0e1a) (w 0x74648b80590a5d 0xf450386f3002e 0x5e036816b1da6 0xed409380d1030d)) (q (w 0x54064818b20e2 0x420c74282550ae2 0x1840fd848909b2 0x29840ea85910f16) (w 0x5ac769801702c6 0x192c0698480802b 0x453409d8e6104da 0x7ec52185d30522))) (q (q (w 0x3401e88b0802f 0x3b4c0368015002e 0x16c566401582d6 0x1861628665002f) (w 0x3f9c0f682b904d9 0x1b63c880ef00b6 0x3b4c7af806114be 0x149490189fe80c3)) (q (w 0x49e07a814a81a7 0x60a069c06101a5 0x297c324879101de 0x3b4c03080d31486) (w 0x1b603680ce80c3 0x184036817714c1 0xf4030ced31ebe 0x52a036c16b002a))))) (q (q (q (w 0x95c47a8bb9128a 0x40c1c182c705ae 0xf1c08381af0362 0x52c0648240819f) (w 0x164c77b8f1503fe 0x3b4c7af80cf1276 0x1bcc0e840c989b2 0x1b450380c9019f)) (q (w 0x5ac769801500c2 0x3249018a428193 0x1b60b58ed300da 0x193408940c982c6) (w 0x34e1f381790366 0x50c0a080691359 0x57c09e83f3003e 0x1f3c3e3881f02c2))) (q (q (w 0x3e24407881514f2 0x34c49d8107078a 0x415c02c853f0736 0x75474a8a43122e) (w 0x3b4c5268a072406 0x32453085910f16 0x3b4c00a806100da 0x1dc400ac16b022a)) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8117414167029421940869),(1,72543592750015393731592337),(3,1769950938648330244),(4,1499169),(6,2089081),(7,14631420108),(8,9187446923794593243177),(9,17114726521),(10,1085493418707566647),(11,8892402626148499947641),(12,472950223541218124266982146088),(13,100615918157854),(15,1085493416492474423),(16,38219808044221476516680770420911251497),(17,15369420897),(18,314473646385435442613838282814),(19,38388006967746293205229647),(20,5192928284428276736204644489552054),(21,8456708180),(22,16711606312),(24,1013428127350055071),(27,1835104),(28,138555177050236),(29,127008694263967),(30,69827377963063),(31,2040039),(34,9224403485428687454342),(35,13577312605488242204717),(37,8523413693779380682884),(38,1441221702498639889),(39,3991994022093203360272890240148300787284803624),(40,7674638256168252833927),(42,9408668240540165390376),(43,4361089485184458960587253675851808),(44,136349911810081),(45,1139543212849668321),(46,1085468676876992552),(47,42373807876993154327371829779601997865),(49,136903559970902),(56,172881056756101831427634025307043572883465),(57,16107118704),(58,9799082121),(59,1148557009375387838),(60,72845455256518530608234632),(62,9195003944),(63,9731907624),(64,72846230231473447740088465),(65,623994323798630733138971631656),(67,76775608125147809542758577),(68,8523409190173243244574),(71,7010591510958326538280),(73,1139543211977056444),(74,1031410636263923845),(75,123708212650024),(76,127008694263941),(77,68625756470933596199128701562516209767),(78,1153061709319905485),(79,29231449014096962879375037754977303404869658574865),(80,42207857213983384173855485752471003168),(81,7708197100479039342841568797958221),(82,139100503253032),(83,9372026980363983921367),(84,1835095),(85,126452159529056),(86,68625756453595180913601546274925764671),(88,309516443663727148636829786120),(89,21104030014093996422269803700605632556),(92,9335065932173900243101),(93,185596186744169552818971306968928245633870102568296465),(94,38387896309794898664980512),(96,1031425482019733544),(98,100064014835766),(99,42207350039853112716982608177568833576),(101,126033542186047456325828627),(102,9445872500154973216928),(103,74959156772283886418436151),(104,1148541614467227795),(105,633902378285785687336884101240),(106,1873559571419963424),(107,15435874391),(108,138555176222816),(109,1116961435118444573),(110,136903559970901),(111,113949191170649776886439991),(112,2810220604140818070616881859849966539449884720),(113,999917325447643268),(114,63641293525484742607529595456547438647),(116,68010268676066154055458973),(118,2039848),(120,1148557009375469783),(121,10537312403),(122,10537312389),(124,123153759019104),(125,68010268689594547740868765),(126,125905088323693),(129,31132127499066211769253910),(132,15033376852),(133,7181353014),(134,1148557009375576279),(135,101167016476820),(136,1396163717401862163),(138,1491011),(139,557111405685424889447839940636),(140,101166680875141),(141,4686022496006084943913),(143,270246216762384413),(147,86321663197318),(148,963857191810539654),(149,17614218290707897344691027106951520260),(150,125352782274660),(151,1416267479735343670697610355162989950778400809),(152,5152348598151371859317018006831152),(153,3991987216445864941503620972782266136431878188),(155,792728653314170920),(156,999917328065290399),(162,47192624274219782528588158063958294559),(163,933471774069999008747316764713),(164,8892344074404871012511),(165,9798992004),(166,102815344337044),(167,74961333852893748095025192),(168,1040455223410303016),(169,131949852041328),(170,119860929085644),(171,15101280465),(173,708130115659372115451963482134),(174,14093884491596093177907),(177,1032313),(178,16644751444),(179,1148554810285105371),(180,8855450583504914718852),(181,15369765046),(182,631424381885937206949856460841),(183,572019281995685929),(184,77078356133924276428005558),(185,136350046027809),(186,6287839163020111044943508718927876),(190,1441214006856851487),(192,117656200880214),(194,103366442500244),(195,103366039732372),(198,14362329209),(199,77076658781231627703132293),(200,103366442385556),(201,1139534415615680718),(202,9445881515601102069975),(203,7932924208294994952351),(204,21104030033901339282340340698035241006),(205,1071980420802404494),(206,1013431975707648145),(207,1315075283132653572),(208,140203236450511),(209,1499315),(210,1148536116372431007),(213,12685107357),(214,10330361345905977884689),(216,4685936898472885428255),(219,15369281669),(220,16980091037),(222,136901815623844),(223,136901949841558),(224,828762947421651092),(229,175930383761439),(230,5192925804921273132636621099343912),(231,1139543211977138352),(233,13872514559911377379369),(234,1148550411231879325),(235,1711436583985127484),(236,1711436586065633325),(237,1139511873076699269),(239,16644833400),(241,12685000861),(242,136901479923860),(243,136901815623813),(244,176475307556895),(245,1153061707440644256),(247,16980091054),(248,38387859416315550157430815),(249,11611185192),(250,9335079445721964536016),(251,34156213174242234534723601),(252,11074052136),(253,15369281576),(254,101167352111254),(255,118208171581587),(256,1787960941527588882),(257,881489780646695517812570234948),(258,1148557009375387807),(259,37480611392548597035008028),(260,1026915284114505769),(269,8302003219251584196766),(270,16711622696),(271,100617059360808),(272,127005338427432),(273,118209782013992),(274,127005875298344),(275,125350835830825),(276,136901949841543),(277,15504023735),(278,9408924968811555643564),(280,13909669259035871125545),(281,1035923583015108649),(282,1035927981531652230),(283,103366442500229),(284,61964717119177838510112915),(285,77380403053824951515848824),(287,1148536114828992671),(288,1031425481684263045),(290,124826276857169123924754470),(291,9445818459157528158353),(294,76473265985273361317003413),(295,1441220607818932253),(296,9335183005970855198870),(297,9445881522747390451870),(298,123709488201878),(300,9408979024653212639352),(301,139100570230931),(302,1616862092596797462),(303,828759099600601128),(304,72846082495373675332681768),(305,1148557008301646030),(308,9408807852129016660127),(309,175925551824927),(310,12483674284),(311,38388006967746293205008432),(312,38387896246749454301323311),(313,13245334270803194994789),(314,15369781381),(315,1153060609002799291),(316,38388007003782237519675484),(317,1153060609002799278),(318,17181909175),(319,1062975421309100165),(320,963856090553565245),(322,140200551833772),(323,7221260810945623479514783197495300),(325,38388007003782237519675452),(326,131956026753228),(327,2039991),(329,16711622839),(330,131951932645510),(331,37783101318042068376133636),(333,138554371768461),(335,12416639016),(336,140203236532439),(337,314474553079813667132507963450),(338,125906699345960),(339,1148557009375502551),(341,1031422182813835412),(342,96720817640513391661809705),(343,8523364151436378562692),(344,16107880560),(345,7646782895130054720405976321114141),(346,38386863008365906860605448),(353,65969227129989470451501852709714468868),(356,1013429777355882700),(361,279806488733480985624857493553),(365,10920981455571303841809),(372,132503030833192),(374,132503030603816),(375,14094708658023879335967),(382,999917327058256004),(395,119861197504711),(398,1040453574142902404),(400,1139534965237276850),(402,77077544414117043620905126),(408,42207857216468031953378351908386029718),(409,1396149973036613654),(414,38387896309803694757904416),(426,63473212974265539158703144723340951583),(428,62642445476903897112291241387849605186),(429,9335174021314205966493),(434,881448370989392170525762691149),(435,9408979020254092648631),(437,1085494518890553480),(439,1032478867289171909012273487901),(440,8228216243504421150853),(443,8302034750494611742760),(444,105015642783903),(446,9298240002964197515304),(455,8053940326),(465,5192923331156999191128259740041336),(469,123709488226487),(470,9408852905716268376214),(473,1040453574142976132),(476,1013430876867125393),(479,4353701847613021880351),(484,1143994579432841342),(487,1720444884026351671),(488,14094316844857908748319),(491,1148541614467727431),(492,132503634845736),(494,8302003221452083880068),(498,314474552710793190325012996128),(499,9445881516149850865823),(500,936857587298902149),(502,2576143351784017126993728188547103),(504,9408852907918982635677),(511,71947041444919403689405532169012740118),(512,4686036011203080773682),(513,123709488251087),(514,1139534415615680711),(515,8377266591294229977744454587965481),(516,118210855846020),(517,1139534415615606897),(522,1022575349041176426090508771347),(527,125358017388676),(530,738665108968112167),(532,1468220762757849094),(535,20771378191899166632398626289141383188),(538,59152998851748664614266525761457676297),(539,9150598493086072537208),(540,1396185707164614678),(542,4686036006804967096351),(550,38388006967746293205024828),(552,15053020595190753755202),(554,1013432517476909086),(557,1711436586065502237),(559,77380624540860126845993086),(561,37783433336941040001228877),(570,1835129),(571,21104030009141631691574042389962506284),(580,1148550411231920343),(586,38387453524891682654838822),(587,4685968447862754172966),(590,124826276857169123924820030),(591,7674737338108901113989),(596,981902929958592655),(598,122060220391571),(599,9799016488),(608,968386633115287592),(625,38387896273771601955577897),(629,1126026365982359730),(650,1022603457747123634779745738814),(651,37783101291044111454117917),(668,1396198906136027186),(698,1080982120351064196),(702,1080987620459790493),(727,15436906723),(732,77380107905922524633079953),(741,3568425521621356151583980035587682158896291869),(752,32702415033071574984971967466806770913572894900264),(769,633902076201904736819895607500),(770,11602063193991935350354824634216382410221104119837),(771,136353803845717),(790,38388006967745190941876272),(812,16711950460),(851,37783396506504934216425501),(857,7637672709877039988872),(859,77380144848943670346776751),(916,38387674912839417496821815),(924,1013431426018943109),(930,1711436585126035516),(931,72846230253995294234689669),(933,1148544913673740498),(947,4685968442362444513312),(952,1753209),(955,139104932773974),(966,13577366650333441073193),(973,1396185707164516383),(974,1751958533056086060),(977,1823994134176776196),(979,1842008532686258180),(987,3481873),(990,262470492037476332793191841836),(993,3449113),(994,10367538570177045381128),(995,3514649),(999,3416349),(1000,7932955736791659724959),(1001,3547421),(1003,3547423),(1005,3252517),(1011,3449129),(1014,3547433),(1017,1783483730447679532),(1019,1819512527466643500),(1022,2576168112700127722386565512773654),(1023,16644751446),(1030,2924855),(1032,572017631386066966),(1035,3547447),(1036,93997819861729392307134505),(1037,2031713),(1044,3547457),(1049,3318087),(1057,1148550411634589911),(1058,9445867996554876018844),(1063,3416405),(1067,17114800353),(1068,13135216812939207835715),(1073,2150173131189928875084353894891550),(1075,1085494518219137190),(1083,3416421),(1084,3449189),(1091,3481959),(1094,4259929638372505564529667108835480893705797676),(1098,4649875533854591027643909413584288548213080108),(1103,3481969),(1112,17046683769),(1125,2576175540341064627155385100779568),(1126,36574359997418663395590176),(1130,13960265861),(1135,38387859407305048609521695),(1137,37480722248666069948809260),(1152,136903559790678),(1169,4612235513110284541984),(1186,1013406683718885509),(1187,911231467998003576728762228781),(1188,123709689479301),(1197,1139547610023682263),(1203,2150190459327278751542655389589525),(1208,17047404670),(1213,4686036011203685048382),(1214,4686035991408582983709),(1230,13134644792563942072388),(1244,1085493419378278533),(1251,10920940921525658525704),(1259,107598235323386772274356229),(1266,1720444884563640379),(1269,36574359997418663529906208),(1275,38387859407305049414828063),(1298,13577312604388730732585),(1305,1441214007326769193),(1311,2576175541247758991868556340953154),(1320,111225861386506744732450857),(1330,8053899348),(1333,14093884498194169839678),(1334,1144051210724032608),(1335,15301812341),(1336,287236245327382478658266857508),(1340,3383607),(1343,3416445),(1345,14093884498193834369086),(1348,1860056471401062422),(1353,3383679),(1358,123709488226454),(1359,1261054626854256648),(1363,1067421288924741716),(1364,1139543211977195725),(1366,4686036011203483729982),(1372,111225640025578959729721392),(1382,16912449657),(1386,1720444884831944759),(1387,1148541614467235975),(1396,9335137994716412084412),(1403,76775645023129110087983270),(1406,9445872508949925167261),(1413,3449209),(1417,3383655),(1425,77380550699847784177729733),(1427,38388006967746290587664416),(1435,126035128889807458127020068),(1441,4685896366076239069216),(1442,38388006981251042155921440),(1448,238052790632479),(1460,1441221703438303264),(1465,287234733911821991750637264932),(1470,4686036011203080994878),(1476,8855464076159572877366),(1483,37783433390988081404280864),(1486,14020088513050675388461),(1488,8117414155484147056661),(1492,16107044951),(1500,118211459817607),(1509,115466288296764196480933943),(1522,8855464076159304409142),(1525,14020097521898996146268),(1526,14093884498194169839647),(1531,2287643989510319243286),(1538,4612217475622701891606),(1544,175930249445405),(1548,1080989263015518292),(1549,85772041625732),(1556,139650795937950),(1562,123709756727494),(1564,118210789040275),(1565,9150553435095270719608),(1569,14093884496544566927422),(1570,314470321470415540720478142508),(1571,136353804124245),(1572,2393604140929220610521119093817382),(1573,1080990369707925609),(1577,9445746393866908729503),(1579,9445746390018416697501),(1587,16912425077),(1590,1080990362929848404),(1594,1148541614467629206),(1602,1153045214563803169),(1606,108203214782563847118823462),(1608,1148541614467727510),(1611,131951059410985),(1617,14020097521899197399100),(1621,10470203527),(1622,4612208498112744235040),(1623,14093884498194169970750),(1626,1135033560404377661),(1628,1130533264211607716),(1641,9445746396065931976861),(1644,1116968032187777040),(1651,7261716721353888740840251425882213),(1652,2251609938311388875172779078991902),(1654,112713230590085),(1659,1441214007192395808),(1660,4686022494353931821085),(1662,9150242661430939549736),(1663,933445177628180507861923258416),(1666,1396180759832092691),(1667,1117018059497611305),(1673,886400735277397602011667947561),(1678,74961333834901890245099640),(1682,38387564200826136200339488),(1684,7674638256169058181253),(1687,125357614235780),(1692,34155954712645874571542550),(1696,1711436585662906427),(1697,9150553421901131186296),(1699,14093884496544902029359),(1702,9335178530961348853917),(1703,127008492937426),(1705,1148557009375387855),(1722,1441221708136013856),(1724,108312969494662),(1725,1441220604194979871),(1727,10920940921525859852293),(1728,122060220211335),(1729,11474343214599618478097),(1731,7932955736241568268447),(1732,118210788769887),(1733,122060220555414),(1735,16644751480),(1744,262470492332633250670230126598),(1745,122060220588167),(1746,1819512527466668073),(1750,31434358922440823179313160),(1751,1148548762098712766),(1752,118211594346631),(1755,9150553435095270621214),(1756,127008694296791),(1762,125358285881542),(1764,13208332683068297371689),(1767,38388006981251042021662752),(1772,1724943532630138899),(1773,1720444884832075831),(1776,17114800369),(1790,8412652158497523302532),(1793,17046683745),(1796,114362967720069),(1806,4686036008454570074160),(1813,886461786547801479550077362208),(1814,1396180759362289695),(1817,1153061707440185489),(1822,170427993604127),(1824,1153045214095073440),(1825,1153045213557817503),(1827,139104932864184),(1828,4237311749177358828784596970818876761342066732),(1829,140204444491960),(1837,139104932995256),(1838,14093884491596093440062),(1850,83023128240212),(1857,107598678099293235598630948),(1865,9445881516150320652447),(1866,1153054010859307228),(1867,1139543211977195740),(1869,1013431976714281105),(1889,16980582625),(1890,933445177517486532621052477519),(1892,35665599345142918205931542),(1893,1441185968370737169),(1896,1720444885033271351),(1897,16712081633),(1913,175926021685277),(1915,123709487833223),(1917,1013431975707672733),(1924,8117288054694580748349),(1930,8302034746649542385821),(1932,1135039063399170237),(1937,132506252247176),(1946,1080990362929848399),(1951,1022576255735541137062188507191),(1966,1441220602986995729),(1967,136351858475049),(1968,138003609215126),(1971,122060220588179),(1973,20771398479259925572409333558976823340),(1974,139653412757623),(1988,11437445230550092947487),(1989,38388006967746293205024816),(1993,12027664488512300064777),(1999,38387859407305048609513501),(2000,4686017994055792066591),(2002,175930383663135),(2010,1693419988264484965),(2013,1711436585126027349),(2014,279808000370424893023302664236),(2021,11437553347727475490847),(2024,36574359997423614150819857),(2025,1148557008301646014),(2029,10920981455571303825425),(2034,1085494518890553540),(2035,1139543212245655728),(2036,1711436585663037499),(2045,8302030215556687446044),(2046,1711436585126035507),(2048,2194621922925911223719463556997246591612496477750804234244),(2053,1819512527802261548),(2070,9445872513899338105005),(2086,13577375657532561621039),(2091,1116978477548609557),(2094,1013422629388877957),(2098,9150598491985956544632),(2107,108203030288100962167349295),(2109,13577312604388730724400),(2113,132506520756388),(2118,2535563671855448907461402672087084),(2122,7637744768021773295752),(2125,13577312605488510992431),(2134,1441221702901375008),(2149,855784546461073431),(2157,111225861422538290866479152),(2167,1139534412997656630),(2175,16643981399),(2176,8523413689382341042342),(2220,1071983719068778662),(2224,1153060607929049303),(2228,122060220711091),(2230,12214526006),(2231,14362787894),(2243,1148557009174143191),(2256,37783101313557161385992224),(2276,1445725305682976790),(2277,131402243891334),(2279,38388006981251042021474335),(2280,38388006981251040142417949),(2283,4686036006804967432262),(2284,8707854109071897763973),(2287,968375087236694163),(2290,4612194984564613259293),(2291,7933050311282644934790),(2297,1787965338030366724),(2309,15301640279),(2311,11437512783995016241174),(2313,15436030054),(2318,1441221707330674705),(2319,125359158329542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752789 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5400f8ed31b1d 0x390c007401582d6 0x1862b480b8803f 0x15f2034c01500e5) (w 0x15cc2778e9b0806 0x34a45dc8ed10296 0x325c46b81c709b6 0x38f40818817058e)) (q (w 0x84c1e38107035e 0x1b8c78c818680db 0x6dc20d82750bd6 0x2e60b48efb052a) (w 0x3262c98ef70386 0x1b652d806d1272 0x155c1cd81b50141 0x87452d806d122a))) (q (q (w 0x1a452c871b1d86 0x1d6400a8a0502d6 0x29c52040698bda 0x1d6400a816b00d2) (w 0x1b63848fca80d3 0x54c52e885714b1 0xac400a816b00d2 0x14944e54015802a)) (q (w 0x26fc4e48ed300d3 0x5600a89bb0046 0x7e0e18cd3003d 0x1c4c5e5845501c9) (w 0x184c06f81f10a4a 0xf1c28087090cce 0x5ac00a80a1a426 0x204c44f804681bf)))) (q (q (q (w 0x38b41df8d25111a 0x310c72e86d10b0a 0x9740d783c70e12 0x1452072c667020e) (w 0x3be1e38a790a72 0xee40e290950815 0x2da466c88f5058e 0x40e0308059243a)) (q (w 0x1554206905709fd 0xb4c04b8377040e 0x487413588f505aa 0x203c53c884f103e) (w 0x161471683bf1a4a 0x1b4435f87270ae6 0x1c241e78c431cba 0x20440d783c7149a))) (q (q (w 0x1092089c667020e 0x48741358e3d19b2 0x44c46b8829102e 0x12d424d80b48227) (w 0x21425c80b6816b 0xb7409a80b510c6 0x2a740c983b911ea 0x1b44393843901fe)) (q (w 0x2a4c3db8c431cba 0x16440f882514f2 0x24ec0308103122e 0x140452f83c70226) (w 0x487447a4085949a 0x235c11d8829038e 0xf1c6218795019e 0x1c8439d87590d2e))))) (q (q (q (q (w 0x37c5038a43010a 0x7ec00a8023022a 0x1a5c053816b01da 0x2160b58759002a) (w 0x5bc5218ec31489 0x37c0b58085002a 0x2de06c8a5e816b 0x5ac3ac80a70169)) (q (w 0xb2205ac0150d2e 0x29c65a8e411df6 0x15cc00a86970f2a 0x321451282a30a56) (w 0x28cc1fc8389034e 0x22d42b98829113e 0x2ab43ca8b7d116e 0x454388861f03a6))) (q (q (w 0x5ac38487590d2e 0x46c16c83c70e76 0x5405a8721010a 0x2e741518e4881bf) (w 0x2a2453f866d0afe 0x2084602833d041a 0x5f40d78bf7103e 0xf1c3908709020e)) (q (w 0x24ca089c6f305b2 0x45448881130192 0x25f41c7873b0d2e 0x1c8408d80df14ca) (w 0x21400a82d9016a 0x5434b80a702d6 0x1dc4042c16b0eb2 0x3260768a06816b)))) (q (q (q (w 0x311a06fc0dd1b1d 0x3b405a80c9010a 0x44e0b78a648193 0x146409ac9011431) (w 0x44c06f87210236 0x5404280c9016a 0xae0158a06810b 0xdf205ac0f91451)) (q (w 0x24ea064c16901ea 0x3fc08383ad0386 0x1e8c035813c81bf 0x1b445ce87f712ce) (w 0x29fc3e183371a0a 0x208c10b821914f2 0xfe45fb881f1042 0x6ec60282dd0de6))) (q (q (w 0x32449d40f98e1a 0x23d406f80f9078a 0x2934015811506ee 0x5c405b8a430b22) (w 0x298415080150d2e 0x112064c023010a 0x32446c586dd0dc2 0x116a022c59115ae)) (q (w 0x3b2441086d114fe 0x7da089c39b1de6 0x23d425886330cca 0x25c22585eb1b5e) (w 0x350c257841b04ea 0xeec1e2893b095a 0x245c02c839b0226 0x164401581fb0192)))))) (q (q (q (q (q (w 0x5434b8171016e 0xa84521870d0046 0x214530804501fe 0x8c05a802b0a4a) (w 0x60450c4045810a 0x11604280450193 0x214089c5190055 0x28a2022c0ed008a)) (q (w 0xaa009ca2d0026 0x54e042813b8a4a 0x3a0b7c1e902f9 0x70c1f8818f1df6) (w 0x3bdc2c884ad0296 0x1b841eb840682ef 0x18cc40f85e91972 0x5dc48b91e5049e))) (q (q (w 0x3d7c0a581b70836 0x5bc49d8ef7095a 0x84c30a8171016e 0x29842c8816d0bda) (w 0x4c022802b02a6 0x8c00a8697010a 0x5b6109816e82a7 0xac0a9818d188d)) (q (w 0x5b45234153810a 0x3bdc05c416d807e 0x1a5c0e1859306b6 0x1140a9816d127e) (w 0x2e60b58085002a 0x52c8f281b701f9 0x8c7618ef701b2 0x24fc2c984ad1416)))) (q (q (q (w 0x54022815302da 0x21405c891b02d6 0x54c42b816a808b 0x2144b84045808a) (w 0x54c0b58857008a 0x26ec0768068808b 0x14948774069808a 0x26ec1e68b27139a)) (q (w 0xb640118045137e 0x2160d78069002a 0x273c06288571395 0x2e60118045137e) (w 0x38a00fcc57003d 0x14944e58ec301c2 0x21449285931dee 0x1a430a89bb05b2))) (q (q (w 0x29c4e186670e0a 0x1a5c01189bf0eb2 0x5600a80b9008a 0x45ba011c2d91f49) (w 0x26e200ac045002a 0x136484183dd00fa 0x11d40fd8015008b 0x2160168a0680d3)) (q (w 0x212034c01500d2 0x5450280690ee2 0x2962053c52500d3 0x148c0168037008a) (w 0x29c03481fb002a 0x2e62918036808b 0x5428c802d1431 0x904079814a818b))))) (q (q (q (q (w 0x5414f80c10346 0x29c02280c481c3 0x424042404580d2 0xcc00c4069802a) (w 0x87c0fe834b1876 0x68c2928a5f03de 0xa7c06082a503f6 0x2e40344085802a)) (q (w 0xd2c73a801880d3 0x7ec0d1821f03fa 0x5414f80c1054a 0xeec3e8892a814f) (w 0x7bc504897b087a 0x27fc503802b014e 0xe0c14f822b0346 0x3b400a8045054a))) (q (q (w 0xf346db834c818b 0x2a4c54180e38776 0x3f60d18ca3117a 0x34407b84af0105) (w 0x11434b829f0182 0x298400a822301c2 0x290c48b855701fa 0x21439d86f30a4a)) (q (w 0x38403480ed018a 0xa941c1822b0446 0x1a600a8045053e 0x5415280a703dd) (w 0x319c1ac87128107 0x2804503802b0c26 0x1a44fc870b13a2 0x282400a822b13fe)))) (q (q (q (w 0x5401680450106 0x1a46238525008b 0xb600a802d008a 0x1d440c986dd0805) (w 0x116084879115d2 0x5e00b82b91fcd 0x7ba010c1c50041 0x2a9c0848045002e)) (q (w 0x5e5048a050bae 0x5c50382931cb5 0x5e5048015140a 0x24aa022c109140d) (w 0x436c01888a316a2 0xb6450486330caa 0xac503802d008a 0x5411589ff002e))) (q (q (w 0x353436e8db080d3 0xcf2041c015052a 0x2161e68f9f0d7e 0x14342b284170499) (w 0x24ac22a81230062 0x240418909010a 0xb6434b8a090a02 0x199c0068f6d0c2a)) (q (w 0xac016804500d2 0x5411589ff002e 0x3d843aa4083940e 0x9541e6856508aa) (w 0x61c0db857500ae 0x240d180690106 0xb6434b8a090a02 0xac01680450c2a))))))) (q (q (q (q (q (q (w 0x5411589ff002e 0x294402388e280af 0x33dc85689e51572 0x22d44148a93113e) (w 0x242eb88b7115a 0x8ac7b6861505b2 0x199c016800d002a 0x24ac04d881e808f)) (q (w 0xe0c1dd83cd07f6 0x1c4c35f8057067a 0x347b68667008e 0xb640048a070056) (w 0x8ac4ff80170c2a 0x54147802d002a 0x15cc5f68454802f 0x24ac02688e8808f))) (q (q (w 0x1d1c4dc812300f6 0xeac6d18f670296 0x11c50288b71052 0x1c4c4568a9308ea) (w 0x27fc30b873b18ce 0x541158f6d005a 0x5c0158a07001a 0x2b4495404d8a02)) (q (w 0x20a4026802312f6 0x1c8438988b7115a 0x347b68c670c2e 0x27fc0168a070056) (w 0x5c39d80150456 0x2e400bc015051e 0x297c1538a60809b 0x1d1c17e405794b2)))) (q (q (q (w 0x1a609185931dee 0x8ac02d80871fcd 0x9fc204405b802a 0x14447b386550dc2) (w 0x5409180310a1a 0x149400b40838b26 0x296402d8a5e810b 0x16e0268759010a)) (q (w 0x15e02d805702c6 0x368202dc08503bd 0x85452886a308ce 0x1614122849d113e) (w 0x1d9c40f88250e4e 0xb641e68fa5067a 0x21e33386150e0a 0x16c04380831275))) (q (q (w 0x2144f68a4314be 0x140408580090456 0xb402b8015065e 0x4a041c16300b7) (w 0x16c02b86971036 0xa140f7902c8027 0x4c3c28fd307c2 0x20c52f8a610e5a)) (q (w 0x1002009c01500b6 0x10da002c0050402 0x245c02bce9b0102 0x16e26c853f0aae) (w 0xe6c48b906500ad 0x1bcc004805b168a 0x136404280170026 0x1cfa02bc0150756))))) (q (q (q (q (w 0x17ac09e863309f2 0x52c12a841b01fe 0x7747b38da32106 0x29ac125805b8ae6) (w 0x2a4c53f87e70f86 0xfe440f88211046 0x15c47a806f05ae 0x4c39086f30012)) (q (w 0x541158a430e0a 0x2060428017005a 0x1a61e680691275 0x21400a83ab0102) (w 0x5411580208103 0x2040264083805a 0x90a040c08514b2 0x1f9c3e18a6b00b6))) (q (q (w 0x208c2f78a9314fe 0xfe419e881f1042 0x15c47a806f05ae 0x4c39086f30012) (w 0x290c0408a590e0a 0x2e401680150456 0xeac0348085002e 0x5452c80170172)) (q (w 0x26c3f14057810a 0x164c04188f505b6 0x361c1a6820b0172 0x2c9c49d83bb0246) (w 0x15c16c80870c2a 0x2401681a30e42 0x5c19785010216 0x21452189ed0026)))) (q (q (q (w 0x72202bc0150456 0x75426c81eb048e 0x34c00a822d0f16 0x298452c804d0f16) (w 0x432a02dc08500ae 0xa1416d81ad0416 0xa5474d82ab11ea 0x14fc2ab84f9122e)) (q (w 0x290c30a86970346 0x1f0c3f3802d0456 0x1a600a85911b46 0xa747ed82972341) (w 0x61c13688f50706 0xa540a682ab012a 0x185434b80090346 0xb400a822b1486))) (q (q (w 0x4002040c1b7003a 0x18ec36386cd0282 0x479422d815f03ae 0x20482b89170736) (w 0x740348cad1a82 0x246d18f670296 0x1bcc19785010216 0x185400989ed002e)) (q (w 0xb41158a4300b6 0x298400a804d0b22 0x207c589808500ae 0x1f9c4108a7f0f9e) (w 0x4c15680179046 0xb402d82d9002a 0x20c16d88f480d3 0x8fc1f182690416)))))) (q (q (q (q (q (w 0x208c3f380691276 0x4c16c81a3055a 0x8ac521805b0c2a 0x540268591005a) (w 0x1a6042805714c2 0x245c0db80f5030d 0x33dc127814b0706 0x68c00b8da31ece)) (q (w 0xb4009805b0012 0x298400a804d0b22 0x17a009c08500ae 0xeec009893b0246) (w 0x2984026859100d2 0x8ac0d1808500ae 0x541478015005a 0x4c0b286070027))) (q (q (w 0xa3c00981650a32 0x1c244e54013802a 0xb3419e40158dfa 0x2e402240178f7a) (w 0x52c08c8378805b 0x68c09181ff069a 0x52a022c223053e 0x38a026c25b03b6)) (q (w 0x7e40c840578346 0x219a02dc2950296 0x3cc093405f8442 0xb6076802c80d3) (w 0x3fc21088190665 0x206109850d0a16 0x20e0fe8cab0465 0x45a40908069030d)))) (q (q (q (w 0x18fc30240858a22 0xf940d884951686 0x1c84378839b172e 0x25610983c70c22) (w 0x26e3338213092d 0xdc00982270059 0x14944fe402d8152 0x7d474a40a78026)) (q (w 0x2a6009879109b2 0xf642c7819304ed 0x1ce2056c1cf0152 0x5240a58dc50856) (w 0x13640e181ff1e2a 0x28da060c0131dee 0x28d401680a71da6 0x1bac05140c58026))) (q (q (w 0x487c13d40a38c1e 0x34626c843100be 0x15fc0cc80a30f79 0x2ab45be8d470932) (w 0x2a4c43b83cd11be 0x22dc4148d75115a 0x1c4c4578a7f03b2 0x31439086fd0dd6)) (q (w 0x1d3426386b68147 0xb940f787910326 0x2a456640d383de 0x22dc40b82ef0ae6) (w 0x38601688ad1526 0x2a622a80a91411 0x386070802d0a4a 0x2b344ff879101a1))))) (q (q (q (q (w 0x3842928fb50c1e 0x4c37e80c5005a 0xb4490783ec81a3 0x7c40e582ef215a) (w 0x20a40d781071f42 0x22b454988b7102e 0x314375861d0e26 0x2244ff40e18dfa)) (q (w 0x1c4c0a380e10a4a 0x31437580d10c3a 0x22601e802d0dfa 0x2a40e782c71f41) (w 0xc2054c02d1412 0x1bac05440d19552 0x89427540a98a4a 0x13bc08e91df04a2))) (q (q (w 0x88c05282370296 0x38600981a3053e 0x3840cb821f03dd 0x38e0d180a50036) (w 0x2b2054c0a90189 0x187456680ad8f22 0x2a6062802d0152 0x28c6a380050fe5)) (q (w 0x20a40d78fa11af6 0x7644568a93116e 0x1bac38988af14fe 0x1606287210dfa) (w 0x3d9c60882c704c1 0x11c08b829f0446 0x11e01686fd1376 0xf640fc81ab0321)))) (q (q (q (w 0x28e03482610296 0x1a4051811d018d 0x20a429280468147 0x1c4c4568a93116e) (w 0x1437e80c50dd6 0x11e044810b0152 0x45c495839b0b95 0x1b8402540f3805a)) (q (w 0x26421882af1872 0x1494079404b89b2 0x1bac38988b71052 0x31400280470dfa) (w 0x1605480890216 0x14944dd804b13fd 0x314002860f005a 0x1d6405140058112))) (q (q (w 0x11e0168223053e 0x1603980050ee1 0x1ce2d580ad016d 0x6e457e84371d2d) (w 0x1442044c7910ad2 0xc5c0c282371836 0x458404984370436 0x2dc76980890f22)) (q (w 0xb940e740a38b56 0x72405181ef0153 0x13647af83a30112 0x2dc19787911da6) (w 0x1cc0bf802d0b56 0x1a0c0cd40a3805a 0x45a411b818903de 0x64c2028d1d153a)))))))) (q (q (q (q (q (q (q (w 0x314c2c98e951552 0x3b4c26c8f5f1276 0x16ac05b832f0f22 0xb400280730146) (w 0x64c054827a80e7 0x61a051c791153a 0x111402180a98082 0x458426c8093062e)) (q (w 0xdc421b40938f22 0x1ec04980d31d2e 0x2240e480a31876 0x1e4476984d90746) (w 0x2260d185ab016e 0x272c044859301a1 0xb42d580b71da6 0x2862039c00500e6))) (q (q (w 0x16ac05b80730eee 0x5ea039c005005a 0x2e5c3fe8383027e 0x3a54319829b0ae6) (w 0x180c2298567039a 0x1364390873b0eb2 0x8e2044c013005a 0x33f46e284c103c6)) (q (w 0x10c41b58fe500be 0x4c26c814f0132 0x1cfc31f835480bf 0x1efc53f8a930127) (w 0x28e37887210f82 0x103420a8875050d 0x19c0358f230f46 0x19e197811500ca)))) (q (q (q (w 0x259c143880d0f35 0x19c09e84fb01d6 0x1fdc3f987db0146 0x23d405d91cf0732) (w 0xcbc08a86f106ee 0x17441e384d9149a 0x33c02f8a4304e2 0x3014390802d140e)) (q (w 0x5cc384893b020e 0x1ff409f8f0880cf 0x15cc2db85bb017a 0x224033806b805a) (w 0x1bc449d8173020e 0x13640a783c70e12 0xb450380cf00be 0x164c06040678e42))) (q (q (w 0x281c0678067015b 0x235c0494067805a 0x205c097809394fe 0x16ac7c484e3101e) (w 0x4543788721005a 0x479a05dc3c7065e 0x3066a7831d1b02 0x1efc09f8ba10279)) (q (w 0x2f454487fd0706 0x194060847f0ae6 0xdac7f2841f243e 0x2ec52180990862) (w 0x5cc0838923180a 0x1c2419787211276 0x33c1e384d9149a 0x4c033802d140e))))) (q (q (q (q (w 0xb450380cf015a 0x19e03980c5000a 0x2ee0838c050175 0x19e0168ed300cd) (w 0xa7c61d80c70295 0x1cfa063c22300d2 0x170c29f8d4108ee 0x29fc53585730afe)) (q (w 0xcf440f88211526 0x71c47a82d71d96 0xb44f686f10476 0xf3439089230e0a) (w 0x61c02183e881a3 0x41945a2842b0706 0x6b2069c02d0a7e 0x1f0c2a9812b09f2))) (q (q (w 0x1cfa075cecb1046 0x15fc0758d411ed6 0x19c45498a7f14d6 0xcf440f8821041e) (w 0x1bc16b8ecb1b5a 0x740698e9b11ea 0x368c7b380690296 0x68c4f686f10b56)) (q (w 0x248c382802d140e 0x1a2069c3cd0e42 0x47cc048806b00a2 0x275c3f988f5058e) (w 0x21dc8568ecb1f4a 0x235c46783891052 0x10dc2dd8763017a 0xf3406880d30ae6)))) (q (q (q (w 0x281c4f687211246 0x290c2e88705005a 0x14601684d90096 0x36946d682a90ecd) (w 0x4148f987a30fe6 0x1440234091879a 0x42c03980c502e6 0x1449d80671396)) (q (w 0x1bc406d91d080a3 0x14448b80d18352 0x1cc00280c51276 0x3a2028c02d1da6) (w 0xb4069c1c30b26 0x12c01040db9396 0xa7c4148f5d11ea 0xeec02b88c91b0e))) (q (q (w 0xe6c2ab8b451946 0x281c00480db122e 0x164c37889cb0346 0x19c0288ed3005a) (w 0x3140398005005a 0x29fc0ec83548043 0x27c40f88211526 0x224035837711ea)) (q (w 0x136402f814f1486 0x27b452686f10e42 0x41c60283d502b2 0x281c2a989cb002a) (w 0xad2028c0c5005a 0x194060857309f2 0x1844521809906d6 0x281c01080c500a2)))))) (q (q (q (q (q (w 0x24ec4e58107005a 0x146002817300e6 0x19e7688dd900e1 0x86c20f81f9030d) (w 0x311400b40718026 0x16142bf807108c2 0x3014032844b00ce 0x1c841ea8107005a)) (q (w 0x203c40b8092802f 0x5c09e89670f36 0x28c035837711ea 0x17c0a78a430112) (w 0x27b4526872109b2 0x30141ea802d140e 0xe0c00a893b020e 0x1bc40b98dcf0732))) (q (q (w 0x38f200bc0c51396 0x207c40b826b047a 0x15cc7688a8911ae 0x290c04c836b0182) (w 0xb402880170c22 0x41c0108073018a 0x5e002893b1396 0x146308804b1485)) (q (w 0x3140108017008e 0xb40568005005a 0x245c068893a802f 0x15642a38ce8808f) (w 0xf1c6e78cf9017a 0xb42d580590736 0x245c4f68a4d0e42 0xa7a02fc9cb002a)))) (q (q (q (w 0x155c5a2805700a2 0x1641cd805f140e 0x5c48b804702fe 0x1cc3788005005a) (w 0xb47698021018a 0x5c7698a18802f 0xb200bc02d000a 0x3b452c40219da6)) (q (w 0x3e22023c017000a 0x325c47982131b06 0x15a413e85b91392 0x14601f8a410f1e) (w 0x1c8449187050175 0x275c075405f835e 0x20841c48877017a 0xcf47d28f35188a))) (q (q (w 0x27a42d58c9711e6 0x29042e887051492 0x6bc3908923007e 0x28142a98545018a) (w 0xf3402380510072 0x5c52c802d142e 0x311419e4067800a 0x2f40018389058e)) (q (w 0x3a6c0e385730b12 0x14fc2a2855300ce 0x1c84491870513d2 0x27241498011035e) (w 0xf34028803900be 0x3145248a41140a 0x296401f802d142e 0xe0238005002e))))) (q (q (q (q (w 0x15d41048c29037d 0x473c1c181e7037a 0xe402f89c90006 0x1d6450286f700a2) (w 0xfc5208a49018a 0x1452c83cd035e 0x24e40238a17005a 0x32a001c013002e)) (q (w 0x1c17f84e90282 0x2a7c0248429106a 0x1f1c4eb8dc91a26 0x20540738877110e) (w 0x3e24502880f1026 0x1e3c13e89c9020e 0xfc52085d113d2 0x47442ab8a048023))) (q (q (w 0x245400880390de2 0x6bc1e680470006 0x1c1401680c51272 0x1452c803f1482) (w 0x3ec46a4003802e 0x70c2c9815702d2 0xf1c040802d09da 0xfc52085d11392)) (q (w 0x29640018593018a 0x5c50b802d000a 0x5c50b80d3008e 0x2a7a008c003005a) (w 0x2a7403780ff0f8a 0x7140c98c9711e6 0x3341098a050b86 0x256c13e89c902ae)))) (q (q (q (w 0x164c01f8a410f1e 0x20c1a74049942e 0x68c14981230382 0x12401c80951392) (w 0x4448a81b5008e 0x27a406285ab0006 0x296401f8a411492 0x5c50b802d000a)) (q (w 0xc30880ec8007 0x5c52c803f1482 0x147c001c0c5000a 0x2ea4010800321fe) (w 0x1604d80038006 0x111456a840d0405 0x1c4a008c0750ae6 0x28ba00bc01314de))) (q (q (w 0x8600989c1000a 0xc01681510141 0x11c29288e8808f 0x22dc4148003243a) (w 0x5405386191f6a 0x14944dd40478006 0x42023c0470093 0x23ec46d8e9b04b6)) (q (w 0x8da008c02d1ff6 0x442c983b322d2 0xb42188db902ae 0xfe41c181b50156) (w 0x20a443b8a931466 0x3f4445b88af115a 0x29c3758fb51f42 0x16ac1e38005159a))))))) (q (q (q (q (q (q (w 0xb646838015005a 0x4c0238f5f0006 0x56c27f40118092 0x4cc4b3840d0b0a) (w 0x1f5c1ff884f088a 0x235c4678ce70e52 0x136c16a825d1022 0x9ac08381cb01ca)) (q (w 0x24ec0b988f519b2 0x2dc5268103243a 0xb450386f70b56 0x125410b8a370ba2) (w 0x4c00183c70cce 0x2a4c0ae80ee808f 0xf1c0018047103e 0x15cc8e4921c808f))) (q (q (w 0x12608380c119b2 0xec4a4893b1a5e 0x11c52184311b72 0x272c08a8003005a) (w 0x1122023c0130022 0x55c4a4893b0092 0x290c2188db90076 0xc01680470c1a)) (q (w 0x4c00889cb146e 0x24ec03080588077 0xb64016802316d2 0xd9422840478006) (w 0x1b542c2857f0f4e 0x5bc03682ef0422 0x10e2024c6f70006 0x2a7c0ba8bf7086a)))) (q (q (q (w 0x144448b805901fe 0x12449d859300c2 0x1f9c3e18d051afe 0x208c53c8a9310ee) (w 0x1bdc023881f1042 0x4540168431140e 0xf1c5268a37002a 0x341c0028a4305b2)) (q (w 0xec00989cb0006 0xb42d58011016e 0x26ea01dc03d0023 0x19bc1c48399112a) (w 0x28fc1458ec5115e 0x27045f28b891f6a 0x45400186970216 0xec00986e90e42))) (q (q (w 0x8ea01dc011002a 0xb450380cf038e 0xc34b873b0f2a 0xc90e88f50eb2) (w 0x2fac7f480b2807b 0x2a4c53f8caf173a 0x1bc4390881f1042 0x281c01e80030c6a)) (q (w 0x28dc52689cb078e 0x45400a80110076 0xe0c0e540118026 0x13a00ac0e101c6) (w 0x1744715894713ca 0x2c4c45788770cce 0x22d444f88ad1526 0xee00186fd1f6a))))) (q (q (q (q (w 0x52a01ec0151599 0x3bdc25684cd1c12 0xc601685930062 0x22dc3f6824900ca) (w 0xeec6c380170416 0xb6401183f90036 0x68c001803d1a0e 0x4c37e80110012)) (q (w 0x4c60c80168037 0x6c4118b0b0a4a 0x6e00186970dfa 0x52c01a8033030d) (w 0x68c77b8031095a 0x24ec1c1802d0b26 0xc00a802319ee 0x6c05b80110012))) (q (q (w 0x6200ac02d0b56 0x30ec54f81f900ca 0x87c0fe834b01fe 0x13450381ef122e) (w 0x68c14f822301c2 0x8bc54e83308033 0x1a5c3ac81251b62 0xc601681a30006)) (q (w 0x71c0ee8fdb11e9 0x15a40348001030e 0x4c0018d07005a 0x4046c480908067) (w 0xf603781ad01fe 0x1ec2228d790151 0xe5c1c3803d11ea 0xe0c019891720ae)))) (q (q (q (w 0x341c16c8d7f13da 0x52c5038a370006 0x6e401940478026 0xf41e885108067) (w 0x3f6c0d681e101fe 0x12600182d91afe 0x1b840f783452201 0x1042858187021e)) (q (w 0x10dc12a828d1af2 0x1a5c03d8ced088a 0x30d40ab81a30006 0xb461c80310296) (w 0x1b1c1b7803c8083 0x3f6c02481e10d96 0x245c82b804111ea 0xc40a580470066))) (q (q (w 0x68c04383cd1486 0x27b4197810b0012 0xb646bf8a931042 0x55c61c8a070fce) (w 0x2c4c51b8ce7186a 0x1f0c00c8d07103e 0x16ac05b80151046 0xb4008801b0006)) (q (w 0x164c09c40318026 0x28dc67380311276 0x64683881f1626 0x2dc00a88230f86) (w 0x4400d802d0b56 0x242200ac0130006 0x16c42c890f112a 0xe644578f6710ee)))))) (q (q (q (q (q (w 0x161433783830712 0x27dc00b86a70ae6 0xc34b8b7d155a 0x1ba437e873b0012) (w 0x4c1e68223053e 0x10c457b834a8033 0x1d6462583ab044a 0x68c0018697005a)) (q (w 0x45a00dc013053e 0x2fac762904d211a 0x2e7405386350566 0x29fc44f8d7510b2) (w 0x22bc45a882910ee 0x6c00b8019116e 0x42c0048003005a 0x1bf4390873b065e))) (q (q (w 0x4c00880150dd2 0x24c4069890e802f 0x42c01680f3112a 0x8c467f8fa1065e) (w 0xb6446683890736 0x22dc41490ad0dd2 0x21dc42c80110012 0x1cec37e81d3115e)) (q (w 0xc00b8d07002a 0x2c02d40178026 0xe6c48b8045018e 0x88c02b8b970706) (w 0x2434b8759053e 0x28dc31a86f10e42 0x4232005c0130006 0x227c5f5904d20f6)))) (q (q (q (w 0x8c410882514fe 0x479448b80d31276 0x341c4f6802d140e 0x387439080091246) (w 0x18d4378800b05b2 0x5c0098003146e 0x44197810b002a 0x26ec0028a648017)) (q (w 0x5607f8a9e8023 0x2a00bc6590059 0x35fc0ba401981da 0x1c24083861b1246) (w 0xe3c5178a790fce 0x2c9c40f88231386 0x1c840d783cd0046 0x6e009800305b2))) (q (q (w 0xc4e0811b145d 0x35fc16140238026 0x1fcc44a880f0fca 0xe64337866d18da) (w 0x1431688cb071e 0x186c34b8709078e 0xb6437886351c3a 0x77404240058006)) (q (w 0x29c448284210706 0x145c8eb826f0b26 0x144e189250cce 0x6c01186f10c6a) (w 0xc08a801905b2 0x1c840168711007e 0x2c147800b002e 0x1403187fe800b))))) (q (q (q (q (w 0xa040e385c68017 0xa2c2b988eb0a7e 0x18645be8fd104f2 0xb43ac8a190f2a) (w 0x1cec1e387090d2e 0xc00586350de2 0x5e0098005141e 0xb541c4848b0265)) (q (w 0x9cc7c5844d004a 0x199c30685d123ae 0x18d400b803f1422 0x283c001800b0e42) (w 0x4c1e380051426 0x97a00bc005137a 0xb1c0c2812900a6 0xde44f583f90706))) (q (q (w 0x8941a5834f0776 0x22dc414803b1422 0x1bf437586190e26 0x18c50d8a19014a) (w 0x145098a0f0006 0xa7c00481a3065e 0x27e200cc013002e 0x19bc1c48399112a)) (q (w 0x28fc14588af1d8a 0x275437e86190e26 0x18d437887211426 0x1450780030032) (w 0xe642f0401b8026 0xeec5cb8f8b0712 0x9cc646820b0696 0x1c14333860d0ba2)))) (q (q (q (w 0x1bc431a801b026a 0xc14f80190e42 0xcbc0028a13141e 0x4c00b80090346) (w 0x9e405989f88033 0x186c50989d5147e 0x1c8400b80091246 0x283c37886351c3a)) (q (w 0xc00c82d9000a 0x79a00dc0130016 0x4d4098826f0706 0xb64005801b1432) (w 0x1450780170032 0x1600980030eb2 0x2e3ce87d9033d 0x8200bc51f0009))) (q (q (w 0xfc51780030c2a 0x660098017146e 0x1774425802f000d 0x21dc25e8111133a) (w 0x233c16e8463102e 0x376c7c5802511ae 0x1c8401685ab078e 0x199c01386350de2)) (q (w 0xc8eb84270ba2 0x1e001860d000a 0x6e00b90ff0009 0xb42d58e47016d) (w 0x12010c21d002e 0x35a011c0132416 0xfc0028023000e 0x8408a800522da))))))))) (q (q (q (q (q (q (w 0x146400840078036 0xc00280170c36 0x37f2001c0070032 0xa002c0131df6) (w 0x28da001c01b051e 0x1e0018013025a 0x1dd400782530641 0x1dc3c18d53013a)) (q (w 0xc09d4011821a 0x660b880b8802f 0x29842f685af0022 0xc0158a1914be) (w 0x81400c40118026 0x297c53085ed0022 0xc01580171432 0x12a2008c01721fe))) (q (q (w 0x3a6c06180050ac2 0x25140e384db033a 0x3e416388f519b2 0x293408a83c504d6) (w 0x272c06f85910056 0x206c05a81d514b2 0x4400b8a1914c2 0x78c04240058006)) (q (w 0x3ec00781f9034a 0x70c1f881691df6 0x3ff200cc59103aa 0x29fc74d8e2d0a7e) (w 0x207c41088f514f2 0x24ec1e2800501f2 0x37c52c86350032 0x206c05a81d50b22)))) (q (q (q (w 0x28645308a4d022a 0x5c4e5870d0056 0x1600180070022 0x1aec8e5829b017d) (w 0x1fc04b82ed1646 0x6600984d90392 0x10241748235026d 0x6425683e71d26)) (q (w 0x122490f81eb0866 0x4c2c8878b09b2 0x41dc0058e828033 0x230c58988791e7e) (w 0x1d1420884f5117a 0x183431a8cad085e 0x206c05a801914b2 0x16482b839b0aae))) (q (q (w 0x17b40158005122e 0x44378873b0ba2 0x28645308a4d000e 0xc00b89cb0e1a) (w 0x23a002c0030226 0x1e14f81a307c2 0x152008c1ef01c1 0xa7c0f981f91876)) (q (w 0x64200cc00314c2 0x2e200dc06903c6 0x30ec0a584ef1922 0x298401580c90446) (w 0x860018005002e 0xa0c0058fbd2135 0x57c0b085dd0286 0x1f4c43c889f028a))))) (q (q (q (q (w 0x232446188c5081e 0x183431a8745085e 0x27b4526800914b2 0x24ec51b86f70ba2) (w 0x155c1cd9057047e 0x88c00c801b122e 0x3240088a5f053e 0x5c530802b000e)) (q (w 0xc010801d000a 0x8b405c40078026 0xa7c015807d00ba 0x5c0028a610192) (w 0x146400180070042 0x22c2002c0030056 0x2d2003c00d0006 0x290c530881b0542))) (q (q (w 0xc0038a19000a 0x1428c8a648017 0x1607680070016 0x28ba003cb3701a9) (w 0x341c30d8615007e 0xb2005c013000a 0xc0158a0b10ae 0x390439c85c68023)) (q (w 0xc4588a60802f 0x1bc16b80b08033 0x47c49d8e3311ea 0x290c1cd86110426) (w 0x1e2c4218917016e 0x3451b81d501e2 0x4c00285910b56 0x98c34280288037)))) (q (q (q (w 0x3452f8785230e 0x760098019005a 0x36e40d0905d02a9 0x4562010c74b0862) (w 0x1e343a584310cca 0x82c109889f1486 0x28dc0be816f104a 0x14006801b14b2)) (q (w 0x3ec24f40238026 0x5dc0e1816902ae 0x24ec1f88ef7095a 0x3d7c8f289170046) (w 0x6c52c801d0c6a 0xb42c88a371396 0x140088019001a 0x1d403c401b8026))) (q (q (w 0x9a40e480af011a 0x211413381eb0466 0x12c0ea822d0f16 0x68c00684d904b2) (w 0x16446d18f670296 0x76002802d0032 0x8e0ab85c10329 0x61a012c043030d)) (q (w 0x8c012844b006a 0x68c67b83830002 0xeac39c80690012 0x16446d18f670296) (w 0x3ef43c64001800a 0xd947f48fbb138e 0x21dc53f87e7113e 0x1bdc4108823104a)))))) (q (q (q (q (q (w 0x142e886350016 0x23d403780010022 0x290c1d587391d36 0x368c7b3814b13da) (w 0x18d48f289170b22 0x440068a59146e 0xc92000c013000a 0xd148ec81870532)) (q (w 0x1ce401a810f029a 0x1b8463a8157001e 0x10c46dc81a10042 0x245c03480010e96) (w 0xd9c05b863523ca 0x3d9c0a5801d14b2 0x164400d81a31b46 0x3401685ab146e))) (q (q (w 0x4c00280110032 0x600c800d1b1e 0xc53680031c05 0x14041138a2c8017) (w 0x360018013000a 0x3e0e1801702d1 0x3c00bc16f127d 0x273c109800b14ba)) (q (w 0xc002803f148e 0x14443e38014801f 0x1bc16d84050fd6 0x7140ab88f90b86) (w 0x36449f895b08be 0x18444fa851702de 0x16ac0058a5d1476 0x4401f8a470426)))) (q (q (q (w 0x246c0098003000a 0x44e7800d001e 0x3e4c689400f8006 0x20cc3f288830492) (w 0x34e4602900b112a 0x19a437b8b7303c2 0x1c3431a8c490cd6 0x184410985d105b2)) (q (w 0x15f200ac011000a 0xee41e4808b0d66 0x3fc00a81bb11f2 0x52c0e18efb04aa) (w 0x145c77b84ad1236 0x1e3c0b78039127e 0x27d452a8501001e 0x340058a5d1476))) (q (q (w 0xfc52389cf0426 0x4c00280030002 0x29742c98016801f 0xc00289cf0426) (w 0x2c01f8a47001e 0x3e0018001001a 0x6140ee8383000d 0xa4c00481a303ca)) (q (w 0x8240de4007800a 0x8a40fe8c2903c6 0x1c03480f5024a 0xe428b891b01a6) (w 0x3400782931c8e 0x291c308800b14ba 0x401f89f51476 0x1e0018013000a))))) (q (q (w 0x4c0028501044d 0x40038857006e 0x242c00f892c800f 0x55c31a91e502de) (w 0x26f40b38a170426 0x1e2472582931bc2 0x1c4450e8135141e 0xb4000800701ba)) (w 0xc0098011000a 0x110a32 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h28 h32 h44 h64 h76 h100 h106 h116 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3563,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,(R Z4118 u106 106),Z927,Z927⟩,(R u37 (R u1 Z1677 1) 37),Z2639⟩,⟨⟨(R Z188 u76 76),Z3784,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1081 21),(R u101 Z1939 101),Z2841⟩,⟨⟨(R u12 Z513 12),Z3943,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1256,Z2170,(R u57 Z3002 57)⟩,⟨⟨Z747,Z4020,Z747,Z747⟩,Z1496,Z2399,Z3291⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,Z4134,Z969,Z969⟩,Z1765,Z2700⟩,⟨⟨Z331,Z3830,Z331,Z331⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R Z2883 u64 64)⟩,⟨⟨Z556,Z3963,Z556,Z556⟩,Z1328,(R u44 Z2235 44),(R u57 Z3106 57)⟩,⟨⟨Z774,(R Z4039 u106 106),Z774,Z774⟩,Z1519,Z2425,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1002,Z4150,Z1002,Z1002⟩,(R u100 Z1851 100),Z2771⟩,⟨⟨Z403,Z3875,Z403,Z403⟩,(R u85 Z1170 85),(R u100 Z2042 100),(R u57 Z2916 57)⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,Z1372,Z2332,(R Z3180 u64 64)⟩,⟨⟨Z805,Z4057,Z805,Z805⟩,(R u32 Z1557 32),Z2481,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1041 u116 116),Z4166,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1905,Z2803⟩,⟨⟨(R u12 Z463 12),Z3900,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1214,Z2061,(R u121 Z2942 121)⟩,⟨⟨Z697,Z4002,Z697,Z697⟩,(R (R Z1445 u76 76) u96 96),Z2359,(R Z3233 u64 64)⟩,⟨⟨Z896,Z4089,Z896,Z896⟩,Z1597,Z2573,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z4122 u106 106),Z932,Z932⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R Z272 u5 5),Z3791,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1103 85),Z1958,Z2851⟩,⟨⟨(R u12 Z519 12),(R Z3950 u106 106),(R u12 Z519 12),(R u12 Z519 12)⟩,(R u121 Z1274 121),Z2214,(R u57 Z3012 57)⟩,⟨⟨Z755,Z4025,Z755,Z755⟩,(R u32 Z1504 32),Z2409,Z3296⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,Z4138,Z979,Z979⟩,(R Z1787 u36 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z336,Z3841,Z336,Z336⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2888⟩,⟨⟨(R Z560 u76 76),Z3968,(R Z560 u76 76),(R Z560 u76 76)⟩,(R Z1338 u122 122),(R u44 (R Z2244 u36 36) 44),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z778 12),Z4043,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1533,Z2432,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3689,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1014 u28 28),Z4154,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R (R (R u100 Z1869 100) u108 108) u116 116),Z2790⟩,⟨⟨(R u1 Z417 1),Z3879,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1187 32),Z2046,(R u57 Z2921 57)⟩,⟨⟨Z645,Z3985,Z645,Z645⟩,Z1384,Z2341,(R Z3184 u64 64)⟩,⟨⟨(R (R Z824 u76 76) u96 96),Z4061,(R (R Z824 u76 76) u96 96),(R (R Z824 u76 76) u96 96)⟩,(R u32 Z1561 32),Z2485,Z3439⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3756,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1061 85),(R u37 Z1910 37),Z2812⟩,⟨⟨(R u12 Z473 12),(R Z3907 u106 106),(R u12 Z473 12),(R u12 Z473 12)⟩,Z1221,(R u57 Z2074 57),(R u57 Z2947 57)⟩,⟨⟨Z706,Z4007,Z706,Z706⟩,(R u21 Z1452 21),Z2371,Z3239⟩,⟨⟨Z901,Z4095,Z901,Z901⟩,(R Z1601 u96 96),(R Z2592 u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z944,Z4126,Z944,Z944⟩,Z1732,Z2651⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,(R u85 Z1107 85),(R u37 Z1962 37),Z2855⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,Z1288,(R (R Z2221 u108 108) u123 123),Z3052⟩,⟨⟨Z763,Z4029,Z763,Z763⟩,(R u32 Z1511 32),Z2414,Z3304⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3639,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,Z4142,Z983,Z983⟩,(R u100 Z1799 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,Z1154,Z2011,(R Z2906 u116 116)⟩,⟨⟨(R u12 Z570 12),Z3973,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1358,(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨(R u32 Z785 32),Z4047,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1545,(R u44 Z2446 44),Z3341⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,Z4158,Z1021,Z1021⟩,(R u37 (R Z1888 u5 5) 37),Z2794⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1193 32),(R u100 Z2050 100),(R u57 Z2925 57)⟩,⟨⟨Z651,Z3992,Z651,Z651⟩,(R Z1392 u123 123),Z2345,(R Z3206 u122 122)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4081 u106 106),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1569,(R u57 Z2490 57),Z3456⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1066 85),(R u37 Z1914 37),Z2823⟩,⟨⟨Z479,Z3911,Z479,Z479⟩,(R Z1233 u96 96),(R u121 Z2109 121),(R u57 Z2951 57)⟩,⟨⟨Z717,Z4011,Z717,Z717⟩,(R u85 Z1475 85),(R Z2380 u106 106),Z3252⟩,⟨⟨Z908,Z4099,Z908,Z908⟩,(R u32 Z1620 32),Z2607,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z4130,Z956,Z956⟩,(R u100 Z1751 100),Z2658⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,(R u85 Z1111 85),(R u37 Z1972 37),Z2863⟩,⟨⟨Z550,Z3959,Z550,Z550⟩,(R Z1311 u28 28),(R u44 (R u12 Z2227 12) 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z770,Z4033,Z770,Z770⟩,(R u32 Z1515 32),Z2418,Z3317⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,Z4146,Z990,Z990⟩,Z1809,Z2766⟩,⟨⟨Z392,Z3866,Z392,Z392⟩,(R u85 Z1159 85),Z2027,(R Z2910 u116 116)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z3977,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R Z1365 u28 28),(R u101 Z2320 101),Z3155⟩,⟨⟨(R u32 Z793 32),Z4052,(R u32 Z793 32),(R u32 Z793 32)⟩,(R Z1550 u96 96),Z2469,Z3399⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u116 116),Z4162,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u101 Z1894 101),Z2798⟩,⟨⟨(R u65 Z450 65),Z3896,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1200 32),(R u100 Z2054 100),(R u57 Z2929 57)⟩,⟨⟨Z671,Z3998,Z671,Z671⟩,Z1429,Z2349,Z3211⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4085,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1591,Z2554,Z3488⟩⟩,⟨⟨⟨Z179,Z3778,Z179,Z179⟩,Z1076,(R u101 Z1935 101),Z2837⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3917,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u57 Z1242 57),(R u44 Z2130 44),(R u57 Z2955 57)⟩,⟨⟨Z721,Z4015,Z721,Z721⟩,(R u85 Z1487 85),Z2391,(R Z3259 u123 123)⟩,⟨⟨Z923,(R Z4114 u106 106),Z923,Z923⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2616,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3564,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z928,(R Z4119 u106 106),Z928,Z928⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z247,Z3786,Z247,Z247⟩,(R u21 Z1082 21),(R u101 Z1940 101),Z2842⟩,⟨⟨(R u12 Z515 12),Z3944,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u121 Z1265 121),Z2185,(R u57 Z3003 57)⟩,⟨⟨Z748,Z4021,Z748,Z748⟩,Z1500,Z2401,Z3292⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,Z4135,Z970,Z970⟩,Z1782,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,Z3832,Z333,Z333⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R Z2884 u64 64)⟩,⟨⟨Z557,Z3964,Z557,Z557⟩,Z1331,(R u44 (R u12 Z2236 12) 44),(R u57 Z3111 57)⟩,⟨⟨Z775,Z4040,Z775,Z775⟩,Z1520,Z2426,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1010 u28 28),Z4151,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2776⟩,⟨⟨Z404,Z3876,Z404,Z404⟩,(R u85 Z1171 85),(R u100 Z2043 100),(R u57 Z2917 57)⟩,⟨⟨Z621,Z3982,Z621,Z621⟩,Z1373,Z2333,(R Z3181 u64 64)⟩,⟨⟨Z807,Z4058,Z807,Z807⟩,(R u32 Z1558 32),(R Z2482 u108 108),Z3434⟩⟩,⟨⟨⟨Z139,Z3752,Z139,Z139⟩,⟨(R u21 Z1044 21),Z4167,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u37 Z1906 37),Z2804⟩,⟨⟨Z469,Z3901,Z469,Z469⟩,Z1215,Z2064,(R u121 Z2943 121)⟩,⟨⟨Z698,Z4003,Z698,Z698⟩,(R (R Z1446 u76 76) u96 96),Z2365,(R Z3234 u64 64)⟩,⟨⟨Z897,Z4090,Z897,Z897⟩,Z1598,(R (R Z2588 u116 116) u122 122),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z4123 u106 106),Z936,Z936⟩,(R u101 (R u65 Z1704 65) 101),(R Z2646 u123 123)⟩,⟨⟨Z284,Z3792,Z284,Z284⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z2852⟩,⟨⟨(R u12 Z520 12),Z3951,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u121 Z1277 121),(R (R Z2217 u108 108) u123 123),(R u57 Z3013 57)⟩,⟨⟨Z756,Z4026,Z756,Z756⟩,Z1506,Z2411,Z3298⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,Z4139,Z980,Z980⟩,(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z346,Z3854,Z346,Z346⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z2893⟩,⟨⟨(R Z562 u76 76),(R Z3970 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1339 u122 122),Z2276,(R u57 Z3124 57)⟩,⟨⟨(R u32 Z780 32),Z4044,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1536,Z2435,Z3331⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1015 u28 28),Z4155,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2791⟩,⟨⟨Z429,Z3880,Z429,Z429⟩,Z1189,Z2047,(R u57 Z2922 57)⟩,⟨⟨Z647,Z3986,Z647,Z647⟩,(R Z1389 u123 123),Z2342,Z3200⟩,⟨⟨Z830,Z4062,Z830,Z830⟩,(R u32 Z1562 32),(R Z2486 u108 108),Z3446⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3758,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1062 85),(R u37 Z1911 37),Z2813⟩,⟨⟨(R u12 Z474 12),Z3908,(R u12 Z474 12),(R u12 Z474 12)⟩,Z1224,(R u57 Z2083 57),(R u57 Z2948 57)⟩,⟨⟨Z707,Z4008,Z707,Z707⟩,(R u21 Z1456 21),Z2375,Z3240⟩,⟨⟨Z903,Z4096,Z903,Z903⟩,(R Z1603 u96 96),(R (R Z2593 u116 116) u122 122),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,Z4127,Z945,Z945⟩,(R Z1734 u36 36),Z2652⟩,⟨⟨Z289,Z3820,Z289,Z289⟩,(R u85 Z1108 85),(R u37 Z1969 37),Z2856⟩,⟨⟨Z529,Z3955,Z529,Z529⟩,Z1305,(R Z2222 u123 123),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z764,Z4030,Z764,Z764⟩,(R u32 Z1512 32),Z2415,Z3307⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z4143,Z985,Z985⟩,(R u100 Z1800 100),Z2753⟩,⟨⟨Z374,Z3861,Z374,Z374⟩,(R u85 Z1156 85),Z2019,(R Z2907 u116 116)⟩,⟨⟨(R u44 (R u12 Z572 12) 44),Z3974,(R u44 (R u12 Z572 12) 44),(R u44 (R u12 Z572 12) 44)⟩,(R Z1362 u28 28),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨(R u32 Z787 32),Z4048,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1546,(R Z2459 u64 64),Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z4159,Z1023,Z1023⟩,(R u101 Z1889 101),Z2795⟩,⟨⟨(R u65 Z443 65),Z3884,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1196 32),Z2051,(R u57 Z2926 57)⟩,⟨⟨(R Z665 u69 69),(R Z3995 u106 106),(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1393 u123 123),Z2346,(R Z3207 u122 122)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4082 u106 106),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1571,(R u121 Z2516 121),Z3458⟩⟩,⟨⟨⟨Z173,Z3764,Z173,Z173⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z2824⟩,⟨⟨Z491,Z3914,Z491,Z491⟩,(R Z1234 u96 96),(R Z2112 u106 106),(R u57 Z2952 57)⟩,⟨⟨Z718,Z4012,Z718,Z718⟩,(R u85 Z1481 85),Z2382,Z3253⟩,⟨⟨Z920,Z4100,Z920,Z920⟩,(R u32 (R Z1627 u28 28) 32),Z2612,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3602,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z957,Z4131,Z957,Z957⟩,(R u100 Z1754 100),Z2660⟩,⟨⟨(R Z297 u69 69),Z3827,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1973 37),Z2866⟩,⟨⟨Z551,Z3960,Z551,Z551⟩,(R Z1312 u28 28),(R u44 Z2229 44),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z771,Z4034,Z771,Z771⟩,(R u32 Z1516 32),Z2420,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z992,Z4147,Z992,Z992⟩,Z1811,Z2767⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,(R u85 Z1166 85),Z2031,(R Z2911 u116 116)⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z3978,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,(R Z1366 u28 28),(R u101 Z2322 101),Z3158⟩,⟨⟨(R u32 (R u12 Z794 12) 32),(R Z4054 u106 106),(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,Z1553,Z2471,Z3403⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u116 116),Z4163,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u101 Z1895 101),Z2799⟩,⟨⟨Z455,Z3897,Z455,Z455⟩,Z1201,(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨⟨Z681,Z3999,Z681,Z681⟩,Z1435,Z2351,Z3227⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4086,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1592,Z2562,Z3491⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3780,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1077 21),(R u101 Z1936 101),Z2838⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3940,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u57 Z1245 57),(R u44 Z2132 44),(R u57 Z2956 57)⟩,⟨⟨Z722,Z4016,Z722,Z722⟩,(R u85 Z1488 85),Z2392,(R Z3260 u123 123)⟩,⟨⟨Z924,(R Z4115 u106 106),Z924,Z924⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2618,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,(R Z4120 u106 106),Z929,Z929⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z262,Z3787,Z262,Z262⟩,(R u21 Z1083 21),(R u101 Z1941 101),Z2849⟩,⟨⟨(R u12 Z517 12),Z3945,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u121 Z1268 121),Z2196,(R u57 Z3010 57)⟩,⟨⟨Z749,(R Z4023 u106 106),Z749,Z749⟩,(R u32 Z1501 32),Z2402,Z3293⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,Z4136,Z971,Z971⟩,Z1784,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,(R u21 Z1140 21),(R u101 Z1995 101),(R Z2885 u64 64)⟩,⟨⟨Z558,Z3965,Z558,Z558⟩,(R Z1336 u122 122),(R u44 (R u12 Z2239 12) 44),(R u57 Z3112 57)⟩,⟨⟨Z776,Z4041,Z776,Z776⟩,Z1525,Z2427,Z3326⟩⟩,⟨⟨⟨Z87,Z3668,Z87,Z87⟩,⟨(R Z1011 u28 28),Z4152,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R (R u100 Z1866 100) u108 108),Z2777⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,Z1180,(R u100 Z2044 100),(R u57 Z2918 57)⟩,⟨⟨Z622,Z3983,Z622,Z622⟩,Z1375,Z2335,(R Z3182 u64 64)⟩,⟨⟨Z812,Z4059,Z812,Z812⟩,(R u32 Z1559 32),(R Z2483 u108 108),Z3436⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1907 37),Z2806⟩,⟨⟨(R u12 Z471 12),Z3902,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1218,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z700,Z4004,Z700,Z700⟩,Z1447,Z2369,(R Z3235 u64 64)⟩,⟨⟨Z898,Z4092,Z898,Z898⟩,Z1599,(R (R Z2589 u116 116) u122 122),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z4124,Z941,Z941⟩,Z1712,Z2648⟩,⟨⟨Z285,Z3810,Z285,Z285⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z2853⟩,⟨⟨(R u12 Z522 12),Z3952,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u121 Z1280 121),(R (R Z2219 u108 108) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z761,Z4027,Z761,Z761⟩,Z1507,Z2412,Z3301⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z981,Z4140,Z981,Z981⟩,(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z3858,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1144 21),(R u101 Z2000 101),Z2899⟩,⟨⟨(R u12 Z566 12),Z3971,(R u12 Z566 12),(R u12 Z566 12)⟩,(R Z1340 u122 122),(R u37 Z2278 37),(R u121 Z3132 121)⟩,⟨⟨(R u12 Z782 12),Z4045,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1543,Z2437,Z3337⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1017,Z4156,Z1017,Z1017⟩,(R u37 Z1873 37),Z2792⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1190 32),(R u100 Z2048 100),(R u57 Z2923 57)⟩,⟨⟨Z648,Z3990,Z648,Z648⟩,(R Z1390 u123 123),Z2343,Z3204⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4063,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u32 Z1563 32),(R Z2487 u108 108),Z3447⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3759,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1064 85),(R u37 Z1912 37),Z2814⟩,⟨⟨(R u12 Z475 12),Z3909,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1227,(R u121 Z2102 121),(R u57 Z2949 57)⟩,⟨⟨Z711,Z4009,Z711,Z711⟩,(R u21 Z1461 21),(R Z2376 u106 106),Z3245⟩,⟨⟨Z904,Z4097,Z904,Z904⟩,(R u32 Z1608 32),Z2594,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z946,Z4128,Z946,Z946⟩,(R Z1735 u36 36),Z2654⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,(R u85 Z1109 85),(R u37 Z1970 37),Z2858⟩,⟨⟨Z531,Z3957,Z531,Z531⟩,(R Z1309 u28 28),(R u44 Z2224 44),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z767,Z4031,Z767,Z767⟩,(R u32 Z1513 32),Z2416,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,Z4144,Z988,Z988⟩,(R u100 Z1801 100),Z2764⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,(R u85 Z1157 85),Z2021,(R Z2908 u116 116)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z3975,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R Z1363 u28 28),(R u101 Z2316 101),(R u121 Z3144 121)⟩,⟨⟨(R u32 (R u12 Z789 12) 32),Z4049,(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,(R Z1547 u96 96),Z2463,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z4160,Z1029,Z1029⟩,(R u101 Z1890 101),Z2796⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1197 32),Z2052,(R u57 Z2927 57)⟩,⟨⟨(R Z669 u69 69),(R Z3996 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1422,Z2347,(R Z3209 u122 122)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4083,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1572,Z2537,Z3460⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3775,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1069 85),(R u101 Z1933 101),Z2829⟩,⟨⟨Z502,Z3915,Z502,Z502⟩,Z1235,(R u44 Z2119 44),(R u57 Z2953 57)⟩,⟨⟨Z719,Z4013,Z719,Z719⟩,(R u85 Z1482 85),Z2385,Z3257⟩,⟨⟨Z921,Z4101,Z921,Z921⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2613,Z3522⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z962,Z4132,Z962,Z962⟩,Z1757,Z2662⟩,⟨⟨(R Z298 u69 69),Z3828,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1129,(R u37 Z1974 37),(R Z2880 u64 64)⟩,⟨⟨Z554,Z3961,Z554,Z554⟩,(R Z1314 u28 28),(R u44 (R u12 Z2230 12) 44),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z772,Z4036,Z772,Z772⟩,Z1517,Z2421,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z996,Z4148,Z996,Z996⟩,(R u100 Z1845 100),Z2768⟩,⟨⟨Z401,Z3873,Z401,Z401⟩,(R u85 Z1167 85),(R Z2033 u36 36),(R u57 Z2914 57)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z3979,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1369,Z2325,Z3178⟩,⟨⟨(R u32 (R u12 Z796 12) 32),Z4055,(R u32 (R u12 Z796 12) 32),(R u32 (R u12 Z796 12) 32)⟩,(R u32 Z1554 32),Z2475,Z3428⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1039 u116 116),Z4164,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u101 Z1898 101),Z2801⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,(R u32 Z1202 32),(R u100 Z2056 100),(R u121 Z2940 121)⟩,⟨⟨Z687,Z4000,Z687,Z687⟩,(R (R Z1441 u76 76) u96 96),Z2353,Z3231⟩,⟨⟨Z883,Z4087,Z883,Z883⟩,Z1595,Z2563,Z3495⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3782,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1078 21),(R u101 Z1937 101),Z2839⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3941,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u57 Z1248 57),Z2135,(R u57 Z3000 57)⟩,⟨⟨Z723,Z4017,Z723,Z723⟩,(R u85 Z1490 85),Z2394,(R Z3262 u123 123)⟩,⟨⟨Z925,(R Z4116 u106 106),Z925,Z925⟩,(R u37 (R u1 Z1666 1) 37),Z2619,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z930,(R Z4121 u106 106),Z930,Z930⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z270 u5 5),Z3789,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),Z1957,Z2850⟩,⟨⟨(R u12 Z518 12),Z3948,(R u12 Z518 12),(R u12 Z518 12)⟩,(R u121 Z1271 121),Z2211,(R u57 Z3011 57)⟩,⟨⟨Z751,Z4024,Z751,Z751⟩,(R u32 Z1503 32),Z2404,Z3295⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,Z4137,Z972,Z972⟩,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z335,Z3835,Z335,Z335⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z2887⟩,⟨⟨(R Z559 u76 76),Z3967,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1337 u122 122),(R u44 (R u12 Z2242 12) 44),(R u57 Z3117 57)⟩,⟨⟨Z777,Z4042,Z777,Z777⟩,Z1532,Z2428,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1013 u28 28),Z4153,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R (R (R u100 Z1868 100) u108 108) u116 116),Z2778⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,Z2045,(R u57 Z2919 57)⟩,⟨⟨(R Z643 u5 5),Z3984,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1381,Z2339,Z3183⟩,⟨⟨Z818,Z4060,Z818,Z818⟩,(R u32 Z1560 32),(R Z2484 u108 108),Z3437⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3755,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1060 85),(R u37 Z1908 37),Z2811⟩,⟨⟨(R u12 Z472 12),Z3905,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1220,(R u57 Z2070 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z705,Z4006,Z705,Z705⟩,(R u21 Z1449 21),Z2370,(R Z3236 u64 64)⟩,⟨⟨Z899,Z4093,Z899,Z899⟩,(R Z1600 u96 96),(R (R Z2591 u116 116) u122 122),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z4125,Z943,Z943⟩,Z1729,Z2649⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z2854⟩,⟨⟨Z524,Z3953,Z524,Z524⟩,Z1282,(R (R Z2220 u108 108) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z762,Z4028,Z762,Z762⟩,Z1510,Z2413,Z3302⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,Z4141,Z982,Z982⟩,(R u100 Z1798 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z352 u69 69),Z3859,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1145 21),Z2009,Z2905⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z3972,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z1341,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨(R u32 (R u12 Z783 12) 32),Z4046,(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,Z1544,(R u44 Z2440 44),Z3339⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1020,Z4157,Z1020,Z1020⟩,(R u37 Z1875 37),Z2793⟩,⟨⟨(R u65 Z437 65),Z3882,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1191 32),(R u100 Z2049 100),(R u57 Z2924 57)⟩,⟨⟨Z650,Z3991,Z650,Z650⟩,(R Z1391 u123 123),Z2344,(R Z3205 u122 122)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4064,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1566,Z2488,Z3452⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3762,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1065 85),(R u37 Z1913 37),Z2815⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,(R Z1230 u96 96),(R u121 Z2106 121),(R u57 Z2950 57)⟩,⟨⟨Z715,Z4010,Z715,Z715⟩,Z1470,(R Z2377 u106 106),Z3247⟩,⟨⟨Z906,Z4098,Z906,Z906⟩,(R u32 Z1609 32),Z2601,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z4129,Z954,Z954⟩,(R u100 Z1750 100),Z2656⟩,⟨⟨Z291,Z3825,Z291,Z291⟩,(R u85 Z1110 85),(R u37 Z1971 37),Z2859⟩,⟨⟨Z538,Z3958,Z538,Z538⟩,(R Z1310 u28 28),(R u44 Z2226 44),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z769,Z4032,Z769,Z769⟩,(R u32 Z1514 32),Z2417,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z989,Z4145,Z989,Z989⟩,Z1808,Z2765⟩,⟨⟨Z379,Z3864,Z379,Z379⟩,(R u85 Z1158 85),Z2025,Z2909⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z3976,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,(R Z1364 u28 28),(R u101 Z2317 101),(R u121 Z3150 121)⟩,⟨⟨(R u32 Z791 32),Z4051,(R u32 Z791 32),(R u32 Z791 32)⟩,(R Z1548 u96 96),Z2464,Z3395⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z4161,Z1036,Z1036⟩,(R u101 Z1891 101),Z2797⟩,⟨⟨(R u65 Z449 65),Z3886,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1199 32),Z2053,(R u57 Z2928 57)⟩,⟨⟨(R Z670 u69 69),Z3997,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1424,Z2348,(R Z3210 u122 122)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4084,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1579,Z2541,Z3467⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3776,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z2832⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3916,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u57 Z1239 57),(R u44 Z2128 44),(R u57 Z2954 57)⟩,⟨⟨Z720,Z4014,Z720,Z720⟩,(R u85 Z1484 85),Z2390,(R Z3258 u123 123)⟩,⟨⟨Z922,Z4102,Z922,Z922⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2615,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,Z4133,Z967,Z967⟩,(R Z1763 u106 106),Z2665⟩,⟨⟨Z309,Z3829,Z309,Z309⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R Z2881 u64 64)⟩,⟨⟨Z555,Z3962,Z555,Z555⟩,Z1325,(R u44 (R u12 Z2233 12) 44),Z3105⟩,⟨⟨Z773,Z4037,Z773,Z773⟩,Z1518,Z2424,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1001,Z4149,Z1001,Z1001⟩,(R u100 Z1848 100),Z2770⟩,⟨⟨Z402,Z3874,Z402,Z402⟩,(R u85 Z1168 85),(R Z2034 u36 36),(R u57 Z2915 57)⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,Z1370,Z2329,(R Z3179 u64 64)⟩,⟨⟨(R u32 Z797 32),Z4056,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u32 Z1556 32),Z2477,Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3742,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1040 u116 116),Z4165,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u101 (R Z1904 u69 69) 101),Z2802⟩,⟨⟨(R u12 Z462 12),Z3899,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1205,Z2057,(R u121 Z2941 121)⟩,⟨⟨Z694,Z4001,Z694,Z694⟩,(R (R Z1443 u76 76) u96 96),Z2358,(R Z3232 u64 64)⟩,⟨⟨Z894,Z4088,Z894,Z894⟩,Z1596,Z2565,Z3500⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3783,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1080 21),(R u101 Z1938 101),Z2840⟩,⟨⟨Z512,Z3942,Z512,Z512⟩,(R u57 Z1251 57),Z2142,(R u57 Z3001 57)⟩,⟨⟨Z724,Z4018,Z724,Z724⟩,(R u85 Z1493 85),Z2398,(R Z3263 u123 123)⟩,⟨⟨Z926,(R Z4117 u106 106),Z926,Z926⟩,(R u37 (R u1 Z1672 1) 37),Z2620,Z3557⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
